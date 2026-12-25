/-
The paths of the fast paths of the correctly rounded binary64 `lgamma`
(`Mathri.Lgamma.F64.CR.FastPDef`) as C functions on the kernels of `….CR.FastIRKer`, and their
values; `….CR.FastIR` dispatches on them.
-/
module

public import Mathri.Lgamma.F64.CR.FastPDef
public import Mathri.Lgamma.F64.CR.FastIRKer
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow Mathri.IR FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData

set_option maxRecDepth 20000

-- one simp set for all paths
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

/-- Three doubles: `(h, l, e)`. -/
abbrev tripleT : Ty := .tup [.f64, .f64, .f64]

/-- The value of a path with its width. -/
def pr3 (p : (Binary64 × Binary64) × Binary64) : Binary64 × Binary64 × Binary64 × Unit :=
  (p.1.1, p.1.2, p.2, ())

/-- The column `j` of `H` of the zero cells, `32` rows. -/
def lgfZcol (f : List Nat → Nat) : List (BitVec 64) :=
  (List.range 32).map fun i => BitVec.ofNat 64 (f (zf.getD i []))

private theorem zcol_get (f : List Nat → Nat) (h : ∀ i < 32, f (zf.getD i []) < 2 ^ 64) {i : ℕ}
    (hi : i < 32) : ((lgfZcol f).getD (i % (lgfZcol f).length) 0).toNat = f (zf.getD i []) := by
  have l : (lgfZcol f).length = 32 := by unfold lgfZcol; rw [List.length_map, List.length_range]
  have e : (lgfZcol f).getD i 0 = BitVec.ofNat 64 (f (zf.getD i [])) := by
    unfold lgfZcol
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [l, Nat.mod_eq_of_lt hi, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h i hi)]

private theorem lg_small : lgC.all small64 = true := by decide +kernel

private theorem lg_cell_word (i : ℕ) (hi : i < 64) (j : ℕ) (hj : j < 17) :
    ((col lgC j).getD (i % (col lgC j).length) 0).toNat = (row17 lgC i).getD j 0 := by
  rw [col_length, Nat.mod_eq_of_lt hi, col_get lg_small j hi]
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

def lgCellB (nf : Bool) : Exp [.f64] ddT :=
  .note (.rem "log Gamma(1 + t), |t| <= 1/2, from the cell k = round(64 t) of width 1/64.") <|
  .let_ "y" (.mul64 (.f64 0x4040000000000000) (v# 0)) <|
  .let_ "s" (.add64 (v# 0) (.f64 0x4338000000000000)) <|
  .let_ "k" (.sub64 (v# 0) (.f64 0x4338000000000000)) <|
  cellIR nf "gam64_lgcell" (col lgC) 17 (.sub64 (v# 2) (v# 0)) (.iadd (.trunc (.bits64 (v# 1)))
      (.word 16#32))

def lgfCellIR (nf : Bool) {Γ : List Ty} (t : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64]) (params := ["t"]) (nm nf "gam64_lg_cell") .hot (lgCellB nf) (.tcons (t)
      (.tnil))

theorem lgCellB_nofail (nf : Bool) : (lgCellB nf).hasFail = false := by
  unfold lgCellB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail, ddAddDIR_nofail,
      lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, Bool.or_false]

theorem lgfCellIR_nofail (nf : Bool) {Γ : List Ty} (t : Exp Γ .f64) :
    (lgfCellIR nf t).hasFail = (t.hasFail) := by
  simp [lgfCellIR, Exp.hasFail, lgCellB_nofail, Bool.or_assoc]

theorem lgfCellIR_eval (nf : Bool) {Γ : List Ty} (t : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (lgfCellIR nf t).evalP pool ρ = pr (lgFCell nf (t.evalP pool ρ)) := by
  unfold lgfCellIR
  rw [ev_call1]
  generalize t.evalP pool ρ = vt
  unfold lgCellB
  try dsimp only [List.reverseAux]
  simp only [lgFCell, rnd52, ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul,
    ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq,
    ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta,
        fw_def]
  refine (cellIR_eval nf _ _ _ _ _ pool _ (row17 lgC ((((ExecFloat.Binary.toNatBits
    (fw 0x4040000000000000 * vt + fw 0x4338000000000000) % 2 ^ 52 : ℕ) : Int) - 2 ^ 51 + 16) %
      64).toNat) (by simp [row17]) (by norm_num) fun j hj => ?_).trans ?_
  · simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div,
    ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq,
    ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta,
        fw_def]
    rw [← cell_idx]
    have l : (col lgC j).length = 64 := col_length _ _
    have h := lg_cell_word _ (Nat.mod_lt ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (fw 0x4040000000000000 * vt + fw 0x4338000000000000))).setWidth 32 + 16#32).toNat
      (by norm_num : 0 < 64)) j hj
    rw [l, Nat.mod_mod] at h
    rw [l]
    exact h
  · simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div,
    ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq,
    ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta,
        fw_def]

def lgLnAbsB (nf : Bool) : Exp [.f64] ddT :=
  .note (.rem "log |x| for tiny x.") <|
  .let_ "a" (absD (v# 0)) <|
  .ite (.ult (.bits64 (v# 0)) (.word 0x0010000000000000#64))
    (.note (.rem "Subnormal |x|: log(|x| * 2^54) - log(2^54).") <|
     .unpack (names := ["lh", "ll"]) (lnDDIR nf (.mul64 (v# 0) (.f64 0x4350000000000000)) (.f64 0))
         <|
    .unpack (names := ["ch", "cl"]) (lnDDIR nf (.f64 0x4350000000000000) (.f64 0)) <|
    ddAddIR (v# 3) (v# 2) (.neg64 (v# 1)) (.neg64 (v# 0)))
    (lnDDIR nf (v# 0) (.f64 0))

def lgLnAbsIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_lg_lnabs") .cold (lgLnAbsB nf) (.tcons (x)
      (.tnil))

theorem lgLnAbsB_nofail (nf : Bool) : (lgLnAbsB nf).hasFail = false := by
  unfold lgLnAbsB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail, ddAddDIR_nofail,
      lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, lgfCellIR_nofail, Bool.or_false]

theorem lgLnAbsIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) :
    (lgLnAbsIR nf x).hasFail = (x.hasFail) := by
  simp [lgLnAbsIR, Exp.hasFail, lgLnAbsB_nofail, Bool.or_assoc]

def lgTinyB (nf : Bool) : Exp [.f64] ddT :=
  .note (.rem "Tiny |x|: log |Gamma(x)| = -log |x| - g * x, g Euler's constant.") <|
  .unpack (names := ["lh", "ll"]) (lgLnAbsIR nf (v# 0)) <|
  .unpack (names := ["h", "l"]) (ddAddDIR (.neg64 (v# 1)) (.neg64 (v# 0)) (.neg64 (.mul64 (.f64
      (fc.getD 9 0)) (v# 2))))
      <|
  .tcons ((v# 1)) (.tcons ((v# 0)) .tnil)

def lgfTinyIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_lg_tiny") .cold (lgTinyB nf) (.tcons (x)
      (.tnil))

theorem lgTinyB_nofail (nf : Bool) : (lgTinyB nf).hasFail = false := by
  unfold lgTinyB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail, ddAddDIR_nofail,
      lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, lgfCellIR_nofail, lgLnAbsIR_nofail,
      Bool.or_false]

theorem lgfTinyIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) :
    (lgfTinyIR nf x).hasFail = (x.hasFail) := by
  simp [lgfTinyIR, Exp.hasFail, lgTinyB_nofail, Bool.or_assoc]

def lgBigB (nf : Bool) : Exp [.f64, .f64, .f64] ddT :=
  .note (.rem
    "Huge x >= 2^52: x (log x - 1) - log(x)/2 + log(2 pi)/2, in units of 2^520") <|
  .note (.rem
    "so that nothing overflows.") <|
  .unpack (names := ["mh", "ml"]) (ddAddDIR (v# 1) (v# 0) (.f64 0xbff0000000000000)) <|
  .unpack (names := ["ah", "al"]) (ddMulDIR nf (v# 1) (v# 0) (.mul64 (v# 4) (.f64
      0x1f70000000000000))) <|
  .unpack (names := ["bh", "bl"]) (ddAddIR (v# 1) (v# 0) (.mul64 (v# 5) (.f64 0x9f60000000000000))
      (.mul64 (v# 4) (.f64
      0x9f60000000000000))) <|
  .unpack (names := ["ch", "cl"]) (ddAddIR (v# 1) (v# 0) (.mul64 (.f64 (fc.getD 7 0)) (.f64
      0x1f70000000000000)) (.mul64
      (.f64 (fc.getD 8 0)) (.f64 0x1f70000000000000))) <|
  .tcons (.mul64 (v# 1) (.f64 0x6070000000000000)) (.tcons (.mul64 (v# 0) (.f64
      0x6070000000000000)) .tnil)

def lgfBigIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (lh : Exp Γ .f64) (ll : Exp Γ .f64) : Exp Γ
    ddT :=
  .call (ps := [.f64, .f64, .f64]) (params := ["x", "lh", "ll"]) (nm nf "gam64_lg_big") .cold
      (lgBigB nf) (.tcons (x) (.tcons
      (lh) (.tcons (ll) (.tnil))))

theorem lgBigB_nofail (nf : Bool) : (lgBigB nf).hasFail = false := by
  unfold lgBigB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail, ddAddDIR_nofail,
      lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, lgfCellIR_nofail, lgLnAbsIR_nofail,
      lgfTinyIR_nofail, Bool.or_false]

theorem lgfBigIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (lh : Exp Γ .f64) (ll : Exp Γ
    .f64) :
    (lgfBigIR nf x lh ll).hasFail = (x.hasFail || lh.hasFail || ll.hasFail) := by
  simp [lgfBigIR, Exp.hasFail, lgBigB_nofail, Bool.or_assoc]

def lgStirB (nf : Bool) : Exp [.f64] ddT :=
  .note (.rem "x >= 8.5: Stirling's series; another form from 2^52 on.") <|
  .unpack (names := ["lh", "ll"]) (lnDDIR nf (v# 0) (.f64 0)) <|
  .ite (.ult (.bits64 (v# 2)) (.word 0x4330000000000000#64))
    (lgfStirIR nf (v# 2) (v# 1) (v# 0))
    (lgfBigIR nf (v# 2) (v# 1) (v# 0))

def lgStirIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_lg_stir") .dontCare (lgStirB nf) (.tcons (x)
      (.tnil))

theorem lgStirB_nofail (nf : Bool) : (lgStirB nf).hasFail = false := by
  unfold lgStirB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail, ddAddDIR_nofail,
      lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, lgfCellIR_nofail, lgLnAbsIR_nofail,
      lgfTinyIR_nofail, lgfBigIR_nofail, Bool.or_false]

theorem lgStirIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) :
    (lgStirIR nf x).hasFail = (x.hasFail) := by
  simp [lgStirIR, Exp.hasFail, lgStirB_nofail, Bool.or_assoc]

def lgReflB (nf : Bool) : Exp [.f64] ddT :=
  .note (.rem "Reflection for x <= -17.5: y = -x, t = round(y) - y.") <|
  .let_ "y" (.neg64 (v# 0)) <|
  .let_ "t" (.sub64 (.sub64 (.add64 (v# 0) (.f64 0x4330000000000000)) (.f64 0x4330000000000000)) (v#
      0)) <|
  .unpack (names := ["yh", "yl"]) (lnDDIR nf (v# 1) (.f64 0)) <|
  .note (.rem
    "\nlog |Gamma(x)| = log Gamma(1 + t) + log Gamma(1 - t) - log |t| - log y - log Gamma(y).") <|
  .unpack (names := ["g1h", "g1l"]) (lgfCellIR nf (v# 2)) <|
  .unpack (names := ["g2h", "g2l"]) (lgfCellIR nf (.neg64 (v# 4))) <|
  .unpack (names := ["gh", "gl"]) (ddAddIR (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (names := ["th", "tl"]) (lnDDIR nf (absD (v# 8)) (.f64 0)) <|
  .unpack (names := ["rh", "rl"]) (ddAddIR (v# 3) (v# 2) (.neg64 (v# 1)) (.neg64 (v# 0))) <|
  .unpack (names := ["uh", "ul"]) (ddAddIR (v# 1) (v# 0) (.neg64 (v# 11)) (.neg64 (v# 10))) <|
  .unpack (names := ["sh", "sl"]) (lgfStirIR nf (v# 15) (v# 13) (v# 12)) <|
  ddAddIR (v# 3) (v# 2) (.neg64 (v# 1)) (.neg64 (v# 0))

def lgReflIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_lg_refl") .dontCare (lgReflB nf) (.tcons (x)
      (.tnil))

theorem lgReflB_nofail (nf : Bool) : (lgReflB nf).hasFail = false := by
  unfold lgReflB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail, ddAddDIR_nofail,
      lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, lgfCellIR_nofail, lgLnAbsIR_nofail,
      lgfTinyIR_nofail, lgfBigIR_nofail, lgStirIR_nofail, Bool.or_false]

theorem lgReflIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) :
    (lgReflIR nf x).hasFail = (x.hasFail) := by
  simp [lgReflIR, Exp.hasFail, lgReflB_nofail, Bool.or_assoc]

/-- The slot `j` for `n ≥ 3` (`lgSlotP`), context `[l, h, r, x]`. -/
def lgSlotPIR (j : ℕ) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .ite (.lt64 (.f64 (lfPA.getD j 0)) (v# 2)) (.sub64 (v# 3) (.f64 (lfPC.getD j 0)))
    (.f64 0x3ff0000000000000)

/-- The slot `j` for `n ≤ 0` (`lgSlotN`), context `[l, h, r, x]`. -/
def lgSlotNIR (j : ℕ) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  absD (.ite (.lt64 (v# 2) (.f64 (lfNA.getD j 0))) (.sub64 (v# 3) (.f64 (lfNC.getD j 0)))
    (.f64 0x3ff0000000000000))

private theorem slotP_eval (pool : Nat → Binary32) (r x : Binary64) (j : ℕ) (h l : Binary64) :
    (lgSlotPIR j).evalP pool (.cons l (.cons h (.cons r (.cons x .nil)))) = lgSlotP x r j := by
  simp only [lgSlotPIR, lgSlotP, ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub,
    ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt,
    ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3, ev_tcons, ev_tnil,
    Prod.mk.eta, fw_def]

private theorem slotN_eval (pool : Nat → Binary32) (r x : Binary64) (j : ℕ) (h l : Binary64) :
    (lgSlotNIR j).evalP pool (.cons l (.cons h (.cons r (.cons x .nil)))) = lgSlotN x r j := by
  simp only [lgSlotNIR, lgSlotN, absD_eval, ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add,
    ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table,
    ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3, ev_tcons,
        ev_tnil,
    Prod.mk.eta, fw_def]

def lgChainPB (nf : Bool) : Exp [.f64, .f64] ddT :=
  .note (.rem "Product (x - 1)(x - 2)... of the recurrence; a factor out of range is 1.") <|
  chainIR nf lgSlotPIR (.tcons (.sub64 (v# 1) (.f64 0x3ff0000000000000)) (.tcons (.f64 0) .tnil))
      (List.range 6)

def lgfChainPIR (nf : Bool) {Γ : List Ty} (x r : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64]) (params := ["x", "r"]) (nm nf "gam64_lg_chainp") .hot (lgChainPB nf)
      (.tcons x (.tcons r
    .tnil))

theorem lgfChainPIR_nofail (nf : Bool) {Γ : List Ty} (x r : Exp Γ .f64) :
    (lgfChainPIR nf x r).hasFail = (x.hasFail || r.hasFail) := by
  have b : (lgChainPB nf).hasFail = false :=
    chainIR_nofail nf _ (fun _ => by simp [lgSlotPIR, Exp.hasFail, absD_nofail]) _ _
      (by simp [Exp.hasFail, absD_nofail])
  simp [lgfChainPIR, Exp.hasFail, b]

/-- The first `n` slots of the chain of `n ≤ 0`, context `[r, x]`. -/
def lgChainNPreB (nf : Bool) (n : ℕ) : Exp [.f64, .f64] ddT :=
  chainIR nf lgSlotNIR (.tcons (absD (.sub64 (v# 1) (v# 0))) (.tcons (.f64 0) .tnil)) (List.range n)

/-- The chain of `n ≤ 0`. Without FMA its first 8 slots are a C function of their own
(`Mathri.Emit.Vec.isFramed`): all 17 take a stack frame past a page on 8 lanes. -/
def lgChainNB (nf : Bool) : Exp [.f64, .f64] ddT :=
  .note (.rem "Product |t| |x| |x + 1|... of the recurrence; a factor out of range is 1.") <|
  if nf then
    chainIR nf lgSlotNIR (.call (ps := [.f64, .f64]) "gam64_lg_chainn_frame_nofma" .dontCare
      (lgChainNPreB nf 8) (.tcons (v# 1) (.tcons (v# 0) .tnil))) ((List.range 17).drop 8)
  else lgChainNPreB nf 17

def lgfChainNIR (nf : Bool) {Γ : List Ty} (x r : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64]) (params := ["x", "r"]) (nm nf "gam64_lg_chainn") .hot (lgChainNB nf)
      (.tcons x (.tcons r
    .tnil))

theorem lgfChainNIR_nofail (nf : Bool) {Γ : List Ty} (x r : Exp Γ .f64) :
    (lgfChainNIR nf x r).hasFail = (x.hasFail || r.hasFail) := by
  have p (n : ℕ) : (lgChainNPreB nf n).hasFail = false :=
    chainIR_nofail nf _ (fun _ => by simp [lgSlotNIR, Exp.hasFail, absD_nofail]) _ _
      (by simp [Exp.hasFail, absD_nofail])
  have b : (lgChainNB nf).hasFail = false := by
    unfold lgChainNB
    split_ifs
    · exact chainIR_nofail nf _ (fun _ => by simp [lgSlotNIR, Exp.hasFail, absD_nofail]) _ _
        (by simp [Exp.hasFail, p])
    · exact p 17
  simp [lgfChainNIR, Exp.hasFail, b]

theorem lgfChainPIR'_eval (nf : Bool) {Γ : List Ty} (x r : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : (lgfChainPIR nf x r).evalP pool ρ =
      pr (Mathri.Tgamma.ddChain nf (x.evalP pool ρ - fw 0x3ff0000000000000, fw 0)
        ((List.range 6).map (lgSlotP (x.evalP pool ρ) (r.evalP pool ρ)))) := by
  unfold lgfChainPIR
  rw [ev_call2]
  generalize x.evalP pool ρ = vx
  generalize r.evalP pool ρ = vr
  exact chainIR_eval nf _ pool _ _ (slotP_eval pool vr vx) _ _
    (vx - fw 0x3ff0000000000000, fw 0) (by simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg,
      ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc,
      ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3,
      ev_tcons, ev_tnil, Prod.mk.eta, fw_def, pr])

private theorem lgChainNPreB_eval (nf : Bool) (n : ℕ) (pool : Nat → Binary32) (r x : Binary64) :
    (lgChainNPreB nf n).evalP pool (.cons r (.cons x .nil)) =
      pr (Mathri.Tgamma.ddChain nf (ExecFloat.Binary.abs (x - r), fw 0)
        ((List.range n).map (lgSlotN x r))) :=
  chainIR_eval nf _ pool _ _ (slotN_eval pool r x) _ _
    (ExecFloat.Binary.abs (x - r), fw 0) (by simp only [absD_eval, ev_var, get0, getS, ev_f64,
      ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd,
      ev_shr, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let,
      ev_note, ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta, fw_def, pr])

theorem lgfChainNIR'_eval (nf : Bool) {Γ : List Ty} (x r : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : (lgfChainNIR nf x r).evalP pool ρ =
      pr (Mathri.Tgamma.ddChain nf
        (ExecFloat.Binary.abs (x.evalP pool ρ - r.evalP pool ρ), fw 0)
        ((List.range 17).map (lgSlotN (x.evalP pool ρ) (r.evalP pool ρ)))) := by
  unfold lgfChainNIR
  rw [ev_call2]
  generalize x.evalP pool ρ = vx
  generalize r.evalP pool ρ = vr
  unfold lgChainNB
  split_ifs
  · rw [show List.range 17 = List.range 8 ++ (List.range 17).drop 8 from rfl, List.map_append,
      Mathri.Tgamma.ddChain_append]
    refine chainIR_eval nf _ pool _ _ (slotN_eval pool vr vx) _ _ _ ?_
    rw [ev_call2]
    exact lgChainNPreB_eval nf 8 pool vr vx
  · exact lgChainNPreB_eval nf 17 pool vr vx

/-- The chain of `n ≥ 2` (`n = round(x)`): `x - 1`, and the slots from `n = 3` on. -/
def lgfPosIR (nf : Bool) {Γ : List Ty} (x n : Exp Γ .f64) : Exp Γ ddT :=
  .note (.rem "Product (x - 1)(x - 2)... down to the argument of the cell (round(x) >= 2).") <|
  .ite (.lt64 (.f64 0x4004000000000000) n) (lgfChainPIR nf x n)
    (.tcons (.sub64 x (.f64 0x3ff0000000000000)) (.tcons (.f64 0) .tnil))

/-- The chain of `n ≤ 0` (`lgNegChain`), `t = x - n`. -/
def lgfNegIR (nf : Bool) {Γ : List Ty} (x n t : Exp Γ .f64) : Exp Γ ddT :=
  .note (.rem "Product |t| |x| |x + 1|... up to the argument of the cell (round(x) <= 0).") <|
  .ite (.lt64 (.f64 0xbfe0000000000000) n) (.tcons (absD t) (.tcons (.f64 0) .tnil))
    (.ite (.lt64 (.f64 0xbff8000000000000) n) (ddMDIR nf (absD t) (.f64 0) (absD x))
      (lgfChainNIR nf x n))

theorem lgfPosIR_nofail (nf : Bool) {Γ : List Ty} (x n : Exp Γ .f64) :
    (lgfPosIR nf x n).hasFail = (x.hasFail || n.hasFail) := by
  simp only [lgfPosIR, Exp.hasFail, lgfChainPIR_nofail]
  cases x.hasFail <;> cases n.hasFail <;> rfl

theorem lgfNegIR_nofail (nf : Bool) {Γ : List Ty} (x n t : Exp Γ .f64) :
    (lgfNegIR nf x n t).hasFail = (x.hasFail || n.hasFail || t.hasFail) := by
  simp only [lgfNegIR, Exp.hasFail, absD_nofail, ddMDIR_nofail, lgfChainNIR_nofail]
  cases x.hasFail <;> cases n.hasFail <;> cases t.hasFail <;> rfl

theorem lgfPosIR_eval (nf : Bool) {Γ : List Ty} (x n : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : (lgfPosIR nf x n).evalP pool ρ =
      pr (if decide (fw 0x4004000000000000 < n.evalP pool ρ) then
        Mathri.Tgamma.ddChain nf (x.evalP pool ρ - fw 0x3ff0000000000000, fw 0)
          ((List.range 6).map (lgSlotP (x.evalP pool ρ) (n.evalP pool ρ)))
      else (x.evalP pool ρ - fw 0x3ff0000000000000, fw 0)) := by
  simp only [lgfPosIR, ev_note, ev_ite, ev_lt, ev_f64, ev_tcons, ev_tnil, ev_sub, lgfChainPIR'_eval]
  split_ifs <;> rfl

theorem lgfNegIR_eval (nf : Bool) {Γ : List Ty} (x n t : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) (ht : t.evalP pool ρ = x.evalP pool ρ - n.evalP pool ρ) :
    (lgfNegIR nf x n t).evalP pool ρ =
      pr (lgNegChain nf (x.evalP pool ρ) (n.evalP pool ρ)
        (x.evalP pool ρ - n.evalP pool ρ)) := by
  simp only [lgfNegIR, lgNegChain, ev_note, ev_ite, ev_lt, ev_f64, ev_tcons, ev_tnil, absD_eval,
    ddMDIR_eval, lgfChainNIR'_eval, ht]
  split_ifs <;> rfl

def lgMidB (nf : Bool) : Exp [.f64] ddT :=
  .note (.rem "-17.5 < x < 8.5 away from the zeros: with n = round(x), t = x - n and") <|
  .note (.rem "G = log Gamma(1 + t) from a cell, the recurrence adds the log of a product of") <|
  .note (.rem "factors.") <|
  .let_ "s" (.add64 (v# 0) (.f64 0x4338000000000000)) <|
  .let_ "n" (.sub64 (v# 0) (.f64 0x4338000000000000)) <|
  .let_ "t" (.sub64 (v# 2) (v# 0)) <|
  .unpack (names := ["gh", "gl"]) (lgfCellIR nf (v# 0)) <|
  .ite (.lt64 (.f64 0x3ff8000000000000) (v# 3))
    (.note (.rem "n >= 2: G + log(product).") <|
     .unpack (names := ["ph", "pl"]) (lgfPosIR nf (v# 5) (v# 3)) <|
    .unpack (names := ["dh", "dl"]) (f2sIR (v# 1) (v# 0)) <|
    .unpack (names := ["lh", "ll"]) (lnDDIR nf (v# 1) (v# 0)) <|
    ddAddIR (v# 7) (v# 6) (v# 1) (v# 0))
    (.ite (.lt64 (.f64 0x3fe0000000000000) (v# 3))
      (.note (.rem "n = 1: the result is G.") <|
       .tcons ((v# 1)) (.tcons ((v# 0)) .tnil))
      (.note (.rem "n <= 0: G - log(product).") <|
       .unpack (names := ["ph", "pl"]) (lgfNegIR nf (v# 5) (v# 3) (v# 2)) <|
      .unpack (names := ["dh", "dl"]) (f2sIR (v# 1) (v# 0)) <|
      .unpack (names := ["lh", "ll"]) (lnDDIR nf (v# 1) (v# 0)) <|
      ddAddIR (v# 7) (v# 6) (.neg64 (v# 1)) (.neg64 (v# 0))))

def lgfMidIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_lg_mid") .dontCare (lgMidB nf) (.tcons (x)
      (.tnil))

theorem lgMidB_nofail (nf : Bool) : (lgMidB nf).hasFail = false := by
  unfold lgMidB
  cases nf <;> simp only [Exp.hasFail, f2sIR_nofail, ddAddIR_nofail, lnDDIR_nofail,
      lgfCellIR_nofail, lgfPosIR_nofail, lgfNegIR_nofail, Bool.or_false]

theorem lgfMidIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) :
    (lgfMidIR nf x).hasFail = (x.hasFail) := by
  simp [lgfMidIR, Exp.hasFail, lgMidB_nofail, Bool.or_assoc]

/-- The words of `H` of the zero cell `z`, as `lgFZero` reads them. -/
def zfH (z : List Nat) : List Nat := zfPad (zfScale (zfExp (z.getD 3 0)) (z.drop 4))

/-- `2^e` of the variable `v = u·2^e`. -/
def zfPow (z : List Nat) : Nat := (1023 + zfExp (z.getD 3 0)) * 2 ^ 52

private theorem zfH_def (z : List Nat) :
    zfPad (zfScale (zfExp (z.getD 3 0)) (z.drop 4)) = zfH z := rfl

private theorem zfPow_def (z : List Nat) : (1023 + zfExp (z.getD 3 0)) * 2 ^ 52 = zfPow z := rfl

private theorem zf_words :
    ((List.range 32).all fun i => decide ((zfH (zf.getD i [])).length = 18) &&
      small64 (zfH (zf.getD i [])) && small64 (zf.getD i []) &&
      decide (zfPow (zf.getD i []) < 2 ^ 64)) = true := by
  decide +kernel

private theorem zf_row (i : ℕ) (hi : i < 32) :
    (zfH (zf.getD i [])).length = 18 ∧ small64 (zfH (zf.getD i [])) = true ∧
      small64 (zf.getD i []) = true ∧ zfPow (zf.getD i []) < 2 ^ 64 := by
  have h := List.all_eq_true.1 zf_words i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The column `k < 4` of a zero cell at the row `j`. -/
theorem zc_get (k : ℕ) {i : ℕ} (hi : i < 32) :
    ((lgfZcol fun z => z.getD k 0).getD (i % (lgfZcol fun z => z.getD k 0).length) 0).toNat =
      (zf.getD i []).getD k 0 :=
  zcol_get (fun z => z.getD k 0) (fun i hi => getD_small (zf_row i hi).2.2.1 k) hi

private theorem zp_get {i : ℕ} (hi : i < 32) :
    ((lgfZcol zfPow).getD (i % (lgfZcol zfPow).length) 0).toNat = zfPow (zf.getD i []) :=
  zcol_get zfPow (fun i hi => (zf_row i hi).2.2.2) hi

private theorem zh_get (k : ℕ) {i : ℕ} (hi : i < 32) :
    ((lgfZcol fun z => (zfH z).getD k 0).getD
        (i % (lgfZcol fun z => (zfH z).getD k 0).length) 0).toNat = (zfH (zf.getD i [])).getD k 0 :=
  zcol_get (fun z => (zfH z).getD k 0) (fun i hi => getD_small (zf_row i hi).2.1 k) hi

def lgZeroB (nf : Bool) : Exp [.u32, .f64] tripleT :=
  .note (.rem
    "Near a zero of log |Gamma|: with u = x - c, the result is a0 + u * H(u),") <|
  .note (.rem
    "H a cell polynomial in v = u * 2^e; a0 and c are from the table of the zero.") <|
  .let_ "u" (.sub64 (v# 1) (tabIR (lgfZcol fun z => z.getD 0 0) (v# 0))) <|
  .let_ "v" (.mul64 (v# 0) (tabIR (lgfZcol zfPow) (v# 1))) <|
  .unpack (names := ["ph", "pl"]) (cellIR nf "gam64_lgzcell" (fun k => lgfZcol fun z => (zfH z).getD
      k 0) 18 (v# 0)
    (v# 2)) <|
  .unpack (names := ["qh", "ql"]) (ddMulDIR nf (v# 1) (v# 0) (v# 3)) <|
  .unpack (names := ["h", "l"]) (ddAddIR (v# 1) (v# 0) (tabIR (lgfZcol fun z => z.getD 1 0) (v# 6))
      (tabIR (lgfZcol fun z => z.getD 2 0) (v# 6))) <|
  .tcons ((v# 1)) (.tcons ((v# 0)) (.tcons (.add64 (.mul64 (absD (v# 1)) (.f64
      0x3be0000000000000)) (.mul64 (absD (tabIR (lgfZcol fun z => z.getD 1 0) (v# 8))) (.f64
      0x3b70000000000000))) (.tnil)))

def lgZeroIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (j : Exp Γ .u32) : Exp Γ tripleT :=
  .call (ps := [.f64, .u32]) (params := ["x", "j"]) (nm nf "gam64_lg_zero") .dontCare (lgZeroB nf)
      (.tcons (x) (.tcons
      (j) (.tnil)))

theorem lgZeroB_nofail (nf : Bool) : (lgZeroB nf).hasFail = false := by
  unfold lgZeroB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail, ddAddDIR_nofail,
      lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, lgfCellIR_nofail, lgLnAbsIR_nofail,
      lgfTinyIR_nofail, lgfBigIR_nofail, lgStirIR_nofail, lgReflIR_nofail, lgfChainPIR_nofail,
      lgfChainNIR_nofail, lgfMidIR_nofail, Bool.or_false]

theorem lgZeroIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (j : Exp Γ .u32) :
    (lgZeroIR nf x j).hasFail = (x.hasFail || j.hasFail) := by
  simp [lgZeroIR, Exp.hasFail, lgZeroB_nofail, Bool.or_assoc]

theorem lgZeroIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (j : Exp Γ .u32) (pool : Nat →
    Binary32) (ρ : Env Γ) :
    (lgZeroIR nf x j).evalP pool ρ = pr3 (lgFZero nf (zf.getD ((j.evalP pool ρ).toNat % 32) [])
        (x.evalP pool ρ), lgEWZ (lgFZero nf (zf.getD ((j.evalP pool ρ).toNat % 32) []) (x.evalP
        pool ρ)).1 (fw ((zf.getD ((j.evalP pool ρ).toNat % 32) []).getD 1 0))) := by
  unfold lgZeroIR
  rw [ev_callC]
  generalize x.evalP pool ρ = vx
  generalize j.evalP pool ρ = vj
  have hr : vj.toNat % 32 < 32 := Nat.mod_lt _ (by norm_num)
  set i := vj.toNat % 32 with hi
  have m : ∀ (f : List Nat → Nat), vj.toNat % (lgfZcol f).length = i % (lgfZcol f).length := by
    intro f
    have l : (lgfZcol f).length = 32 := by unfold lgfZcol; rw [List.length_map, List.length_range]
    rw [l, hi, Nat.mod_mod]
  have zc : ∀ {Δ : List Ty} (e : Exp Δ .u32) (σ : Env Δ), e.evalP pool σ = vj → ∀ k,
      (tabIR (lgfZcol fun z => z.getD k 0) e).evalP pool σ = fw ((zf.getD i []).getD k 0) := by
    intro Δ e σ he k
    simp only [tabIR, Exp.evalP, he, m, zc_get k hr, fw_def]
  have zp : ∀ {Δ : List Ty} (e : Exp Δ .u32) (σ : Env Δ), e.evalP pool σ = vj →
      (tabIR (lgfZcol zfPow) e).evalP pool σ = fw (zfPow (zf.getD i [])) := by
    intro Δ e σ he
    simp only [tabIR, Exp.evalP, he, m, zp_get hr, fw_def]
  have H : ∀ {Δ : List Ty} (v : Exp Δ .f64) (e : Exp Δ .u32) (σ : Env Δ), e.evalP pool σ = vj →
      (cellIR nf "gam64_lgzcell" (fun k => lgfZcol fun z => (zfH z).getD k 0) 18 v e).evalP pool σ =
        pr (cell4 nf (zfH (zf.getD i [])) (v.evalP pool σ)) := by
    intro Δ v e σ he
    refine cellIR_eval nf _ _ _ _ _ pool σ _ (zf_row i hr).1 (by norm_num) fun k _ => ?_
    rw [he, m, zh_get k hr]
  unfold lgZeroB
  try dsimp only [List.reverseAux]
  simp only [lgFZero, lgEWZ, lgE, lgEZ, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    pr, pr3, fw_def, zc, zp, H, ddMulDIR_eval, ddAddIR_eval, absD_eval, zfH_def, zfPow_def]

theorem lgLnAbsIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (lgLnAbsIR nf x).evalP pool ρ = pr (lgFastLnAbs nf (x.evalP pool ρ)) := by
  unfold lgLnAbsIR
  rw [ev_call1]
  generalize x.evalP pool ρ = vx
  have e : (0x0010000000000000#64).toNat = 0x0010000000000000 := by decide
  unfold lgLnAbsB
  try dsimp only [List.reverseAux]
  simp only [lgFastLnAbs, absD_eval, lnDDIR_eval, ddAddIR_eval, ev_var, get0, getS, ev_f64,
    ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr,
    ev_trunc, ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2,
    ev_un3, ev_tcons, ev_tnil, Prod.mk.eta, pr, word64_toNat, e, decide_eq_true_eq, ddNeg, ddAdd]
  split_ifs <;> rfl

theorem lgfTinyIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (lgfTinyIR nf x).evalP pool ρ = pr (lgFastTiny nf (x.evalP pool ρ)) := by
  unfold lgfTinyIR
  rw [ev_call1]
  generalize x.evalP pool ρ = vx
  unfold lgTinyB
  try dsimp only [List.reverseAux]
  simp only [lgFastTiny, fcw, lgLnAbsIR_eval, ddAddDIR_eval, ev_var, get0, getS, ev_f64, ev_word,
    ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc,
    ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3,
    ev_tcons, ev_tnil, Prod.mk.eta, pr, ddNeg]

theorem lgfBigIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (lh : Exp Γ .f64) (ll : Exp Γ
    .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (lgfBigIR nf x lh ll).evalP pool ρ = pr (lgFastBig nf (x.evalP pool ρ) ((lh.evalP pool ρ),
        (ll.evalP pool ρ))) := by
  unfold lgfBigIR
  rw [ev_call3]
  generalize x.evalP pool ρ = vx
  generalize lh.evalP pool ρ = vlh
  generalize ll.evalP pool ρ = vll
  unfold lgBigB
  try dsimp only [List.reverseAux]
  simp only [lgFastBig, fcw, ddAddDIR_eval, ddMulDIR_eval, ddAddIR_eval, ev_var, get0, getS,
    ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd,
    ev_shr, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note,
    ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta, pr]

theorem lgStirIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (lgStirIR nf x).evalP pool ρ = pr (lgFastStir nf (x.evalP pool ρ)) := by
  unfold lgStirIR
  rw [ev_call1]
  generalize x.evalP pool ρ = vx
  have e : (0x4330000000000000#64).toNat = 0x4330000000000000 := by decide
  unfold lgStirB
  try dsimp only [List.reverseAux]
  simp only [lgFastStir, lnDDIR_eval, lgfStirIR_eval, lgfBigIR_eval, ev_var, get0, getS, ev_f64,
    ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr,
    ev_trunc, ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2,
    ev_un3, ev_tcons, ev_tnil, Prod.mk.eta, pr, word64_toNat, e, decide_eq_true_eq]
  split_ifs <;> rfl

theorem lgReflIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (lgReflIR nf x).evalP pool ρ = pr (lgFastRefl nf (x.evalP pool ρ)) := by
  unfold lgReflIR
  rw [ev_call1]
  generalize x.evalP pool ρ = vx
  unfold lgReflB
  try dsimp only [List.reverseAux]
  simp only [lgFastRefl, absD_eval, lnDDIR_eval, lgfCellIR_eval, ddAddIR_eval,
    lgfStirIR_eval, ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div,
      ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq,
      ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta,
          pr,
      ddNeg]

theorem lgfMidIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (lgfMidIR nf x).evalP pool ρ = pr (lgFastMid nf (x.evalP pool ρ)) := by
  unfold lgfMidIR
  rw [ev_call1]
  generalize x.evalP pool ρ = vx
  unfold lgMidB lgFastMid rnd52
  try dsimp only [List.reverseAux]
  by_cases h1 : fw 0x3ff8000000000000 < vx + fw 0x4338000000000000 - fw 0x4338000000000000
  · simp only [lgfCellIR_eval, ev_let, ev_note, ev_un2, ev_ite, ev_lt, ev_f64, ev_var, get0, getS,
      ev_add,
      ev_sub, h1, decide_true, ↓reduceIte]
    simp only [lgfPosIR_eval, f2sIR_eval, lnDDIR_eval, ddAddIR_eval, ev_var, get0, getS, pr,
      Prod.mk.eta]
  by_cases h2 : fw 0x3fe0000000000000 < vx + fw 0x4338000000000000 - fw 0x4338000000000000
  · simp only [lgfCellIR_eval, ev_let, ev_note, ev_un2, ev_ite, ev_lt, ev_f64, ev_var, get0, getS,
      ev_add,
      ev_sub, ev_tcons, ev_tnil, pr, Prod.mk.eta, h1, h2, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [lgfCellIR_eval, ev_let, ev_note, ev_un2, ev_ite, ev_lt, ev_f64, ev_var, get0, getS,
      ev_add,
      ev_sub, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [lgfNegIR_eval]
    · simp only [f2sIR_eval, lnDDIR_eval, ddAddIR_eval, ev_neg, ev_var, get0, getS, pr,
        Prod.mk.eta, ddNeg]
    · simp only [ev_var, get0, getS]

end Mathri.Lgamma
