/-
The paths of the fast paths of the correctly rounded binary64 `tgamma`
(`Mathri.Tgamma.F64.CR.Fast`) as C functions on the kernels of `Mathri.Lgamma.F64.CR.FastIRKer`,
with `ddDiv` and `e^L` (`expDD`), and their values.
-/
module

public import Mathri.Tgamma.F64.CR.Fast
public import Mathri.Lgamma.F64.CR.FastIRKer
public import Mathri.Tgamma.F64.Fn
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow Mathri.IR Mathri.Lgamma FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData

set_option maxRecDepth 20000

-- one simp set for all paths
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

/-- `(h, l)` and a word. -/
abbrev expT : Ty := .tup [.f64, .f64, .u64]

/-- The value of a path ending in `expDD`: `(h, l)` and the word of the exponent. -/
def prE (p : (Binary64 × Binary64) × Int) : Binary64 × Binary64 × BitVec 64 × Unit :=
  (p.1.1, p.1.2, BitVec.ofInt 64 p.2, ())

theorem ev_un3w (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (e : Exp Γ (.tup [.f64, .f64, .u64])) (b : Exp (.u64 :: .f64 :: .f64 :: Γ) t) (ρ : Env Γ) :
    (Exp.unpack (ts := [.f64, .f64, .u64]) e b).evalP pool ρ =
      b.evalP pool (.cons (e.evalP pool ρ).2.2.1 (.cons (e.evalP pool ρ).2.1
        (.cons (e.evalP pool ρ).1 ρ))) := by
  simp only [Exp.evalP]
  rfl

private theorem tg_small : tgC.all small64 = true := by decide +kernel

private theorem tg_cell_word (i : ℕ) (hi : i < 64) (j : ℕ) (hj : j < 17) :
    ((col tgC j).getD (i % (col tgC j).length) 0).toNat = (row17 tgC i).getD j 0 := by
  rw [col_length, Nat.mod_eq_of_lt hi, col_get tg_small j hi]
  unfold row17
  rw [List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range hj]
  rfl

/-- The index of the cell from the bits of `y + 1.5·2^52`. -/
private theorem cell_idx (b : ℕ) :
    (((BitVec.ofNat 64 b).setWidth 32 + 16#32).toNat) % 64 =
      (((((b % 2 ^ 52 : ℕ) : Int) - 2 ^ 51) + 16) % 64).toNat := by
  have e : (16#32).toNat = 16 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, e]
  omega

def crCellB (nf : Bool) : Exp [.f64] ddT :=
  .note (.rem "Gamma(1 + t), |t| <= 1/2, as a double-double: y = 32*t, k = round(y), cell k +") <|
  .note (.rem "16,") <|
  .note (.rem "evaluated at y - k.") <|
  .let_ "y" (.mul64 (.f64 0x4040000000000000) (v# 0)) <|
  .let_ "s" (.add64 (v# 0) (.f64 0x4338000000000000)) <|
  .let_ "k" (.sub64 (v# 0) (.f64 0x4338000000000000)) <|
  cellIR nf "gam64_tgcell" (col tgC) 17 (.sub64 (v# 2) (v# 0)) (.iadd (.trunc (.bits64 (v# 1)))
      (.word 16#32))

def crCellIR (nf : Bool) {Γ : List Ty} (t : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64]) (params := ["t"])
      (nm nf "gam64_tg_cell") .hot (crCellB nf) (.tcons (t) (.tnil))

theorem crCellB_nofail (nf : Bool) : (crCellB nf).hasFail = false := by
  unfold crCellB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      t2sIR_nofail, f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail,
      ddAddDIR_nofail, lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, Bool.or_false]

theorem crCellIR_nofail (nf : Bool) {Γ : List Ty} (t : Exp Γ .f64) :
    (crCellIR nf t).hasFail = (t.hasFail) := by
  simp [crCellIR, Exp.hasFail, crCellB_nofail, Bool.or_assoc]

theorem crCellIR_eval (nf : Bool) {Γ : List Ty} (t : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (crCellIR nf t).evalP pool ρ = pr (tgFCell nf (t.evalP pool ρ)) := by
  unfold crCellIR
  rw [ev_call1]
  generalize t.evalP pool ρ = vt
  unfold crCellB tgFCell rnd52 Mathri.Tgamma.c52
  try dsimp only [List.reverseAux]
  simp only [ev_let, ev_note, ev_add, ev_sub, ev_mul, ev_var, get0, getS, ev_f64]
  refine (cellIR_eval nf _ _ _ _ _ pool _ (row17 tgC ((((ExecFloat.Binary.toNatBits
    (fw 0x4040000000000000 * vt + fw 0x4338000000000000) % 2 ^ 52 : ℕ) : Int) - 2 ^ 51 + 16) %
      64).toNat) (by simp [row17]) (by norm_num) fun j hj => ?_).trans ?_
  · simp only [ev_iadd, ev_trunc, ev_bits, ev_word, ev_var, get0, getS]
    rw [← cell_idx]
    have l : (col tgC j).length = 64 := col_length _ _
    have h := tg_cell_word _ (Nat.mod_lt ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (fw 0x4040000000000000 * vt + fw 0x4338000000000000))).setWidth 32 + 16#32).toNat
      (by norm_num : 0 < 64)) j hj
    rw [l, Nat.mod_mod] at h
    rw [l]
    exact h
  · simp only [ev_sub, ev_var, get0, getS]

def crDivB (nf : Bool) : Exp [.f64, .f64, .f64, .f64] ddT :=
  .note (.rem "(nh + nl)/(dh + dl) as a double-double: q = nh/dh, then its residual divided by") <|
  .note (.rem "dh.") <|
  .let_ "q" (.div64 (v# 3) (v# 1)) <|
  .let_ "p" (.mul64 (v# 0) (v# 2)) <|
  .let_ "e" (pdTPIR nf (v# 1) (v# 3) (v# 0)) <|
  .let_ "r" (.sub64 (.sub64 (v# 6) (v# 1)) (v# 0)) <|
  .let_ "s" (.sub64 (.add64 (v# 0) (v# 6)) (.mul64 (v# 3) (v# 4))) <|
  .tcons ((v# 4)) (.tcons (.div64 (v# 0) (v# 6)) .tnil)

def crDivIR (nf : Bool) {Γ : List Ty} (nh : Exp Γ .f64) (nl : Exp Γ .f64) (dh : Exp Γ .f64) (dl :
    Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["nh", "nl", "dh", "dl"])
      (nm nf "gam64_tg_div") .hot (crDivB nf) (.tcons (nh)
      (.tcons (nl) (.tcons (dh) (.tcons (dl) (.tnil)))))

theorem crDivB_nofail (nf : Bool) : (crDivB nf).hasFail = false := by
  unfold crDivB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      t2sIR_nofail, f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail,
      ddAddDIR_nofail, lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, crCellIR_nofail,
      Bool.or_false]

theorem crDivIR_nofail (nf : Bool) {Γ : List Ty} (nh : Exp Γ .f64) (nl : Exp Γ .f64) (dh : Exp Γ
    .f64) (dl : Exp Γ .f64) :
    (crDivIR nf nh nl dh dl).hasFail = (nh.hasFail || nl.hasFail || dh.hasFail || dl.hasFail) := by
  simp [crDivIR, Exp.hasFail, crDivB_nofail, Bool.or_assoc]

theorem crDivIR_eval (nf : Bool) {Γ : List Ty} (nh : Exp Γ .f64) (nl : Exp Γ .f64) (dh : Exp Γ
    .f64) (dl : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (crDivIR nf nh nl dh dl).evalP pool ρ = pr (ddDiv nf (nh.evalP pool ρ) (nl.evalP pool ρ)
        (dh.evalP pool ρ) (dl.evalP pool ρ)) := by
  unfold crDivIR
  rw [ev_call4]
  generalize nh.evalP pool ρ = vnh
  generalize nl.evalP pool ρ = vnl
  generalize dh.evalP pool ρ = vdh
  generalize dl.evalP pool ρ = vdl
  unfold crDivB ddDiv
  try dsimp only [List.reverseAux]
  simp only [pdTPIR_eval, fw_def, pr, ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub,
    ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_isub, ev_shr, ev_shl, ev_trunc,
    ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3,
    ev_tcons, ev_tnil, Prod.mk.eta]

private theorem tab_len : Mathri.Exp2.F64.Data.W.T0h.length = 64 ∧
    Mathri.Exp2.F64.Data.W.T0l.length = 64 ∧ Mathri.Exp2.F64.Data.W.T1h.length = 64 ∧
    Mathri.Exp2.F64.Data.W.T1l.length = 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem j_toNat (b : ℕ) :
    ((BitVec.ofNat 64 b &&& 0xfff#64).setWidth 32).toNat =
      (((((b % 2 ^ 52 : ℕ) : Int) - 2 ^ 51)) % 4096).toNat := by
  have e : (0xfff#64).toNat = 2 ^ 12 - 1 := by decide
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat b, e,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem idx0 (b : ℕ) :
    (((BitVec.ofNat 64 b &&& 0xfff#64).setWidth 32) >>> 6).toNat % 64 =
      (((((b % 2 ^ 52 : ℕ) : Int) - 2 ^ 51)) % 4096).toNat / 64 := by
  rw [BitVec.toNat_ushiftRight, j_toNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem idx1 (b : ℕ) :
    (((BitVec.ofNat 64 b &&& 0xfff#64).setWidth 32) &&& 63#32).toNat % 64 =
      (((((b % 2 ^ 52 : ℕ) : Int) - 2 ^ 51)) % 4096).toNat % 64 := by
  have e : (63#32).toNat = 2 ^ 6 - 1 := by decide
  rw [BitVec.toNat_and, j_toNat, e, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem ie_word (b : ℕ) :
    ((BitVec.ofNat 64 b &&& 0x000fffffffffffff#64) >>> 12) - 0x8000000000#64 =
      BitVec.ofInt 64 (((((b % 2 ^ 52 : ℕ) : Int) - 2 ^ 51) -
        ((((b % 2 ^ 52 : ℕ) : Int) - 2 ^ 51)) % 4096) / 4096) := by
  have e : (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 := by decide
  have e2 : (0x8000000000#64).toNat = 2 ^ 39 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_ofNat b,
    BitVec.toNat_ofInt, e, e2, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  omega

def crExpB (nf : Bool) : Exp [.f64, .f64] expT :=
  .note (.rem "exp(lh + ll) = 2^ie * (h + l): N = round(lh*4096/ln 2), ie = floor(N/4096), and") <|
  .note (.rem "r = lh + ll - N*ln2/4096 in double-double (ln2/4096 split in three words).") <|
  .let_ "tN" (.add64 (.mul64 (v# 1) (.f64 (fc.getD 5 0))) (.f64 0x4338000000000000)) <|
  .let_ "N" (.sub64 (v# 0) (.f64 0x4338000000000000)) <|
  .let_ "rh" (pdMAIR nf (.neg64 (v# 0)) (.f64 (fc.getD 2 0)) (v# 3)) <|
  .let_ "pch" (.mul64 (v# 1) (.f64 (fc.getD 3 0))) <|
  .let_ "pcl" (pdTPIR nf (v# 2) (.f64 (fc.getD 3 0)) (v# 0)) <|
  .unpack (names := ["r0h", "r0l"]) (t2sIR (v# 2) (.neg64 (v# 1))) <|
  .unpack (names := ["r", "rl"]) (f2sIR (v# 1)
      (.add64 (v# 0) (.sub64 (.sub64 (v# 7) (v# 2)) (.mul64 (v# 5) (.f64 (fc.getD 4 0)))))) <|
  .note (.rem "exp(r) = 1 + r + r^2 q(r), q(r) = 1/2 + r/6 + ... + r^5/5040.") <|
  .let_ "q" (hornIR nf (v# 1) ((List.range 6).map fun k => .f64 (fc.getD (35 + k) 0))) <|
  .let_ "r2h" (.mul64 (v# 2) (v# 2)) <|
  .let_ "r2l" (pdTPIR nf (v# 3) (v# 3) (v# 0)) <|
  .let_ "t" (pdMAIR nf (v# 1) (v# 2) (.add64 (v# 3) (.add64 (.mul64 (v# 4) (v# 3)) (.mul64 (.f64
      0x3fe0000000000000) (v# 0))))) <|
  .unpack (names := ["eh", "el"]) (f2sIR (.f64 0x3ff0000000000000) (v# 5)) <|
  .unpack (names := ["erh", "erl"]) (ddAddDIR (v# 1) (v# 0) (v# 2)) <|
  .note (.rem "j = N mod 4096; 2^(j/4096) is the product of two 64-entry table values.") <|
  .let_ "j" (.trunc (.and (.bits64 (v# 16)) (.word 0xfff#64))) <|
  .let_ "j1" (.shr (v# 0) 6) <|
  .let_ "j0" (.and (v# 1) (.word 63#32)) <|
  .unpack (names := ["th", "tl"]) (ddMulIR nf
      (.ofBits64 (.table "" Mathri.Exp2.F64.Data.W.T0h (v# 1)))
      (.ofBits64 (.table "" Mathri.Exp2.F64.Data.W.T0l (v# 1)))
      (.ofBits64 (.table "" Mathri.Exp2.F64.Data.W.T1h (v# 0)))
      (.ofBits64 (.table "" Mathri.Exp2.F64.Data.W.T1l (v# 0)))) <|
  .unpack (names := ["h", "l"]) (ddMulIR nf (v# 1) (v# 0) (v# 6) (v# 5)) <|
  .tcons ((v# 1)) (.tcons ((v# 0)) (.tcons (.isub (.shr (.and (.bits64 (v# 23)) (.word
      0x000fffffffffffff#64)) 12) (.word 0x8000000000#64)) (.tnil)))

def crExpIR (nf : Bool) {Γ : List Ty} (a : Exp Γ .f64) (b : Exp Γ .f64) : Exp Γ expT :=
  .call (ps := [.f64, .f64]) (params := ["lh", "ll"])
      (nm nf "gam64_tg_exp") .hot (crExpB nf) (.tcons (a) (.tcons (b)
      (.tnil)))

theorem crExpB_nofail (nf : Bool) : (crExpB nf).hasFail = false := by
  unfold crExpB
  cases nf <;> simp only [Exp.hasFail, t2sIR_nofail, f2sIR_nofail, ddAddDIR_nofail, ddMulIR_nofail,
    pdMAIR_nofail, pdTPIR_nofail, Bool.or_false, Bool.false_or]
  all_goals exact hornM_nofail _ _ (by simp [Exp.hasFail]) _ (fun _ => by simp [Exp.hasFail]) _

theorem crExpIR_nofail (nf : Bool) {Γ : List Ty} (a : Exp Γ .f64) (b : Exp Γ .f64) :
    (crExpIR nf a b).hasFail = (a.hasFail || b.hasFail) := by
  simp [crExpIR, Exp.hasFail, crExpB_nofail, Bool.or_assoc]

theorem crExpIR_eval (nf : Bool) {Γ : List Ty} (a : Exp Γ .f64) (b : Exp Γ .f64) (pool : Nat →
    Binary32) (ρ : Env Γ) :
    (crExpIR nf a b).evalP pool ρ = prE (expDD nf ((a.evalP pool ρ), (b.evalP pool ρ))) := by
  unfold crExpIR
  rw [ev_call2]
  generalize a.evalP pool ρ = va
  generalize b.evalP pool ρ = vb
  unfold crExpB expDD prE fcw
  try dsimp only [List.reverseAux]
  simp only [t2sIR_eval, f2sIR_eval, ddAddDIR_eval, ddMulIR_eval, hornIR_eval, pdMAIR_eval,
    pdTPIR_eval, pr, List.map_map, List.map_cons, List.map_nil, Function.comp_def, ev_var, get0,
      getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and,
      ev_iadd, ev_isub, ev_shr, ev_shl, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq, ev_expect,
      ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta,
    tab_len.1, tab_len.2.1, tab_len.2.2.1, tab_len.2.2.2, idx0, idx1, ie_word]

/-- `ddDivR`. -/
def crDivRB (nf : Bool) : Exp [.f64, .f64, .f64, .f64] ddT :=
  .note (.rem "Double-double quotient with one reciprocal r = 1/dh: q = nh*r, then its residual") <|
  .note (.rem "times r. r depends on the divisor alone.") <|
  .let_ "r" (.div64 (.f64 0x3ff0000000000000) (v# 1)) <|
  .let_ "q" (.mul64 (v# 4) (v# 0)) <|
  .let_ "p" (.mul64 (v# 0) (v# 3)) <|
  .let_ "e" (pdTPIR nf (v# 1) (v# 4) (v# 0)) <|
  .let_ "s" (.sub64 (.add64 (.sub64 (.sub64 (v# 7) (v# 1)) (v# 0)) (v# 6))
    (.mul64 (v# 2) (v# 4))) <|
  .tcons (v# 3) (.tcons (.mul64 (v# 0) (v# 4)) .tnil)

def crDivRIR (nf : Bool) {Γ : List Ty} (nh nl dh dl : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["nh", "nl", "dh", "dl"])
      (nm nf "gam64_tg_divr") .hot (crDivRB nf) (.tcons (nh)
      (.tcons (nl) (.tcons (dh) (.tcons (dl) (.tnil)))))

theorem crDivRB_nofail (nf : Bool) : (crDivRB nf).hasFail = false := by
  unfold crDivRB
  cases nf <;> simp only [Exp.hasFail, pdTPIR_nofail, Bool.or_false]

theorem crDivRIR_nofail (nf : Bool) {Γ : List Ty} (nh nl dh dl : Exp Γ .f64) :
    (crDivRIR nf nh nl dh dl).hasFail = (nh.hasFail || nl.hasFail || dh.hasFail || dl.hasFail) := by
  simp [crDivRIR, Exp.hasFail, crDivRB_nofail, Bool.or_assoc]

theorem crDivRIR_eval (nf : Bool) {Γ : List Ty} (nh nl dh dl : Exp Γ .f64)
    (pool : Nat → Binary32) (ρ : Env Γ) :
    (crDivRIR nf nh nl dh dl).evalP pool ρ = pr (ddDivR nf (nh.evalP pool ρ) (nl.evalP pool ρ)
        (dh.evalP pool ρ) (dl.evalP pool ρ)) := by
  unfold crDivRIR
  rw [ev_call4]
  generalize nh.evalP pool ρ = vnh
  generalize nl.evalP pool ρ = vnl
  generalize dh.evalP pool ρ = vdh
  generalize dl.evalP pool ρ = vdl
  unfold crDivRB ddDivR
  try dsimp only [List.reverseAux]
  simp only [pdTPIR_eval, fw_def, pr, ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub,
    ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_isub, ev_shr, ev_shl, ev_trunc,
    ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3,
    ev_tcons, ev_tnil, Prod.mk.eta]

/-- The slot `k` of `tgFac` for `n ≥ 1`, context `[l, h, l0, h0, r, x]`. -/
def crSlotPIR (k : ℕ) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  .ite (.lt64 (.f64 (facPA.getD k 0)) (v# 4)) (.sub64 (v# 5) (.f64 (facPC.getD k 0)))
    (.f64 wOne64)

/-- The slot `k` of `tgFac` for `n ≤ 0`, context `[l, h, r, x]`. -/
def crSlotNIR (k : ℕ) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .ite (.lt64 (v# 2) (.f64 (facNA.getD k 0))) (.sub64 (v# 3) (.f64 (facNC.getD k 0)))
    (.f64 wOne64)

private theorem slotP_eval (pool : Nat → Binary32) (r x h0 l0 : Binary64) (k : ℕ)
    (h l : Binary64) : (crSlotPIR k).evalP pool
      (.cons l (.cons h (.cons l0 (.cons h0 (.cons r (.cons x .nil)))))) = tgFac true x r k := by
  simp only [crSlotPIR, tgFac, ev_ite, ev_lt, ev_sub, ev_var, get0, getS, ev_f64, fw_def,
    decide_eq_true_eq]
  rfl

private theorem slotN_eval (pool : Nat → Binary32) (r x : Binary64) (k : ℕ) (h l : Binary64) :
    (crSlotNIR k).evalP pool (.cons l (.cons h (.cons r (.cons x .nil)))) = tgFac false x r k := by
  simp only [crSlotNIR, tgFac, ev_ite, ev_lt, ev_sub, ev_var, get0, getS, ev_f64, fw_def,
    decide_eq_true_eq]
  rfl

def crChainPB (nf : Bool) : Exp [.f64, .f64, .f64, .f64] ddT :=
  .note (.rem "Multiply h + l by the factors x - k, k = 1 .. 8, that are in range for n = r.") <|
  chainIR nf crSlotPIR (.tcons (v# 1) (.tcons (v# 0) .tnil)) (List.range 8)

def crChainPIR (nf : Bool) {Γ : List Ty} (x r h l : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["x", "r", "h", "l"])
      (nm nf "gam64_tg_chainp") .hot (crChainPB nf) (.tcons (x)
      (.tcons (r) (.tcons (h) (.tcons (l) (.tnil)))))

theorem crChainPIR_nofail (nf : Bool) {Γ : List Ty} (x r h l : Exp Γ .f64) :
    (crChainPIR nf x r h l).hasFail = (x.hasFail || r.hasFail || h.hasFail || l.hasFail) := by
  have b : (crChainPB nf).hasFail = false :=
    chainIR_nofail nf _ (fun _ => by simp [crSlotPIR, Exp.hasFail]) _ _
      (by simp [Exp.hasFail])
  simp [crChainPIR, Exp.hasFail, b, Bool.or_assoc]

def crChainNB (nf : Bool) : Exp [.f64, .f64] ddT :=
  .note (.rem "The product of t = x - r and the factors x + k in range for n = r <= -2.") <|
  chainIR nf crSlotNIR (.tcons (.sub64 (v# 1) (v# 0)) (.tcons (.f64 0) .tnil)) (List.range 8)

def crChainNIR (nf : Bool) {Γ : List Ty} (x r : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64]) (params := ["x", "r"])
      (nm nf "gam64_tg_chainn") .hot (crChainNB nf) (.tcons (x) (.tcons (r)
      (.tnil)))

theorem crChainNIR_nofail (nf : Bool) {Γ : List Ty} (x r : Exp Γ .f64) :
    (crChainNIR nf x r).hasFail = (x.hasFail || r.hasFail) := by
  have b : (crChainNB nf).hasFail = false :=
    chainIR_nofail nf _ (fun _ => by simp [crSlotNIR, Exp.hasFail]) _ _
      (by simp [Exp.hasFail])
  simp [crChainNIR, Exp.hasFail, b, Bool.or_assoc]

theorem crChainPIR_eval (nf : Bool) {Γ : List Ty} (x r h l : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : (crChainPIR nf x r h l).evalP pool ρ =
      pr (ddChain nf (h.evalP pool ρ, l.evalP pool ρ)
        ((List.range 8).map (tgFac true (x.evalP pool ρ) (r.evalP pool ρ)))) := by
  unfold crChainPIR
  rw [ev_call4]
  generalize x.evalP pool ρ = vx
  generalize r.evalP pool ρ = vr
  generalize h.evalP pool ρ = vh
  generalize l.evalP pool ρ = vl
  exact chainIR_eval nf _ pool _ _ (slotP_eval pool vr vx vh vl) _ _ (vh, vl)
    (by simp only [ev_tcons, ev_tnil, ev_var, get0, getS, pr])

theorem crChainNIR_eval (nf : Bool) {Γ : List Ty} (x r : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : (crChainNIR nf x r).evalP pool ρ =
      pr (ddChain nf (x.evalP pool ρ - r.evalP pool ρ, fw 0)
        ((List.range 8).map (tgFac false (x.evalP pool ρ) (r.evalP pool ρ)))) := by
  unfold crChainNIR
  rw [ev_call2]
  generalize x.evalP pool ρ = vx
  generalize r.evalP pool ρ = vr
  exact chainIR_eval nf _ pool _ _ (slotN_eval pool vr vx) _ _ (vx - vr, fw 0)
    (by simp only [ev_tcons, ev_tnil, ev_sub, ev_var, get0, getS, ev_f64, pr])

def crMidB (nf : Bool) : Exp [.f64] ddT :=
  .note (.rem "|x| < 8.5: n = round(x), t = x - n, G = Gamma(1 + t); recurrence factors from x") <|
  .note (.rem "to t.") <|
  .let_ "s" (.add64 (v# 0) (.f64 0x4338000000000000)) <|
  .let_ "n" (.sub64 (v# 0) (.f64 0x4338000000000000)) <|
  .let_ "t" (.sub64 (v# 2) (v# 0)) <|
  .unpack (names := ["gh", "gl"]) (crCellIR nf (v# 0)) <|
  .note (.rem "n = 1: G is the result. n = 2: one factor. Larger n: G times a chain of 8 slots.") <|
  .ite (.lt64 (.f64 0x3fe0000000000000) (v# 3))
    (.ite (.lt64 (.f64 (facPA.getD 1 0)) (v# 3))
      (.unpack (names := ["ph", "pl"]) (crChainPIR nf (v# 5) (v# 3) (.f64 wOne64) (.f64 0)) <|
        ddMulIR nf (v# 3) (v# 2) (v# 1) (v# 0))
      (.ite (.lt64 (.f64 (facPA.getD 0 0)) (v# 3))
        (ddMDIR nf (v# 1) (v# 0) (.sub64 (v# 5) (.f64 (facPC.getD 0 0))))
        (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.note (.rem "n <= 0: divide G by D, the product of x, x + 1, ..., in double-double.") <|
     .unpack (names := ["dh", "dl"]) (.ite (.lt64 (v# 3) (.f64 (facNA.getD 1 0)))
        (crChainNIR nf (v# 5) (v# 3))
        (.ite (.lt64 (v# 3) (.f64 (facNA.getD 0 0)))
          (ddMDIR nf (v# 2) (.f64 0) (v# 5))
          (.tcons (v# 2) (.tcons (.f64 0) .tnil)))) <|
    crDivRIR nf (v# 3) (v# 2) (v# 1) (v# 0))

def crMidIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64]) (params := ["x"])
      (nm nf "gam64_tg_mid") .dontCare (crMidB nf) (.tcons (x) (.tnil))

theorem crMidB_nofail (nf : Bool) : (crMidB nf).hasFail = false := by
  unfold crMidB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      t2sIR_nofail, f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail,
      ddAddDIR_nofail, lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, crCellIR_nofail,
      crDivRIR_nofail, crExpIR_nofail, crChainPIR_nofail, crChainNIR_nofail, ddMDIR_nofail,
      Bool.or_false]

theorem crMidIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) :
    (crMidIR nf x).hasFail = (x.hasFail) := by
  simp [crMidIR, Exp.hasFail, crMidB_nofail, Bool.or_assoc]

theorem crMidIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (crMidIR nf x).evalP pool ρ = pr (tgFastMid nf (x.evalP pool ρ)) := by
  unfold crMidIR
  rw [ev_call1]
  generalize x.evalP pool ρ = vx
  unfold crMidB tgFastMid rnd52 Mathri.Tgamma.c52
  try dsimp only [List.reverseAux]
  have h05 : (f64w wHalf64 : Binary64) = fw 0x3fe0000000000000 := rfl
  simp only [ev_let, ev_note, ev_un2, ev_ite, ev_lt, ev_add, ev_sub, ev_var, get0, getS, ev_f64,
    crCellIR_eval, pr, h05, fw_def, decide_eq_true_eq]
  split_ifs <;> simp only [crChainPIR_eval, crChainNIR_eval, crDivRIR_eval, ddMulIR_eval,
    ddMDIR_eval, ev_un2, ev_ite, ev_lt, ev_sub, ev_var, get0, getS, ev_f64, ev_tcons, ev_tnil,
    pr, h05, fw_def, decide_eq_true_eq, Prod.mk.eta, *, ↓reduceIte]

def crStirB (nf : Bool) : Exp [.f64] expT :=
  .note (.rem "x >= 8.5: Gamma(x) = exp(Stirling's series for log Gamma(x)).") <|
  .unpack (names := ["lh", "ll"]) (lnDDIR nf (v# 0) (.f64 0)) <|
  .unpack (names := ["sh", "sl"]) (lgfStirIR nf (v# 2) (v# 1) (v# 0)) <|
  crExpIR nf (v# 1) (v# 0)

def crStirIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ expT :=
  .call (ps := [.f64]) (params := ["x"])
      (nm nf "gam64_tg_stir") .dontCare (crStirB nf) (.tcons (x) (.tnil))

theorem crStirB_nofail (nf : Bool) : (crStirB nf).hasFail = false := by
  unfold crStirB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      t2sIR_nofail, f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail,
      ddAddDIR_nofail, lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, crCellIR_nofail,
      crDivIR_nofail, crExpIR_nofail, crChainPIR_nofail, crChainNIR_nofail, crMidIR_nofail,
      Bool.or_false]

theorem crStirIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) :
    (crStirIR nf x).hasFail = (x.hasFail) := by
  simp [crStirIR, Exp.hasFail, crStirB_nofail, Bool.or_assoc]

theorem crStirIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (crStirIR nf x).evalP pool ρ = prE (tgFastStir nf (x.evalP pool ρ)) := by
  unfold crStirIR
  rw [ev_call1]
  generalize x.evalP pool ρ = vx
  unfold crStirB tgFastStir
  try dsimp only [List.reverseAux]
  simp only [lnDDIR_eval, lgfStirIR_eval, crExpIR_eval, fw_def, pr, ev_var, get0, getS, ev_f64,
    ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_isub,
    ev_shr, ev_shl, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite,
    ev_let, ev_note, ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta]

def crReflB (nf : Bool) : Exp [.f64] expT :=
  .note (.rem "Reflection for x <= -8.5: with y = -x, t = x - round(x), at = |t|:") <|
  .note (.rem "|Gamma(x)| = Gamma(1+t) Gamma(1-t) / (at * y * Gamma(y)).") <|
  .let_ "s" (.add64 (v# 0) (.f64 0x4338000000000000)) <|
  .let_ "n" (.sub64 (v# 0) (.f64 0x4338000000000000)) <|
  .let_ "t" (.sub64 (v# 2) (v# 0)) <|
  .let_ "y" (.neg64 (v# 3)) <|
  .let_ "at" (absD (v# 1)) <|
  .unpack (names := ["gph", "gpl"]) (crCellIR nf (v# 2)) <|
  .unpack (names := ["gmh", "gml"]) (crCellIR nf (.neg64 (v# 4))) <|
  .unpack (names := ["q0h", "q0l"]) (ddMulIR nf (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .note (.rem "Q = Gamma(1+t) Gamma(1-t) / (at * y); result exp(log Q - log Gamma(y)).") <|
  .let_ "aty" (.mul64 (v# 6) (v# 7)) <|
  .unpack (names := ["qh", "ql"])
    (crDivIR nf (v# 2) (v# 1) (v# 0) (pdTPIR nf (v# 7) (v# 8) (v# 0))) <|
  .unpack (names := ["lqh", "lql"]) (lnDDIR nf (v# 1) (v# 0)) <|
  .unpack (names := ["lyh", "lyl"]) (lnDDIR nf (v# 12) (.f64 0)) <|
  .unpack (names := ["sh", "sl"]) (lgfStirIR nf (v# 14) (v# 1) (v# 0)) <|
  .unpack (names := ["eh", "el"]) (ddAddIR (v# 5) (v# 4) (.neg64 (v# 1)) (.neg64 (v# 0))) <|
  crExpIR nf (v# 1) (v# 0)

def crReflIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ expT :=
  .call (ps := [.f64]) (params := ["x"])
      (nm nf "gam64_tg_refl") .dontCare (crReflB nf) (.tcons (x) (.tnil))

theorem crReflB_nofail (nf : Bool) : (crReflB nf).hasFail = false := by
  unfold crReflB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      t2sIR_nofail, f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail,
      ddAddDIR_nofail, lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, crCellIR_nofail,
      crDivIR_nofail, crExpIR_nofail, crChainPIR_nofail, crChainNIR_nofail, crMidIR_nofail,
      crStirIR_nofail, Bool.or_false]

theorem crReflIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) :
    (crReflIR nf x).hasFail = (x.hasFail) := by
  simp [crReflIR, Exp.hasFail, crReflB_nofail, Bool.or_assoc]

theorem crReflIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (crReflIR nf x).evalP pool ρ = prE (tgFastRefl nf (x.evalP pool ρ)) := by
  unfold crReflIR
  rw [ev_call1]
  generalize x.evalP pool ρ = vx
  unfold crReflB tgFastRefl rnd52 Mathri.Tgamma.c52
  try dsimp only [List.reverseAux]
  simp only [crCellIR_eval, ddMulIR_eval, crDivIR_eval, lnDDIR_eval, lgfStirIR_eval, ddAddIR_eval,
    crExpIR_eval, pdTPIR_eval, absD_eval, pr, ddNeg, ev_var, get0, getS, ev_f64, ev_word, ev_neg,
      ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_isub, ev_shr,
      ev_shl, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note,
      ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta]

end Mathri.Tgamma
