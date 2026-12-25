/-
The parts of the binary64 `tgamma_cr` and `tgamma_in` programs that both use:

* `tgCellBody`: the accurate path `tgamma_cell` on `x`, cold, one C function for all four programs:
  the engine's inputs (`l64AccW` as `tgL64IR`), the word program `tgAccIR`, the sign word, returned
  with the cell of `|Γ(x)|` (`tgCellBody_eval`); `tgCellCall` calls it;
* `tgTinyIR`: the cell of a tiny `|Γ(x)|` (`tgTinyW`, `tgTinyIR_eval`);
* `tgTableIR`: the cell of `(n - 1)!` at a positive integer `n` (`tgTableIR_eval`);
* `tgUnderIR`: the sign word of `Γ(x)` at a non-integer `x ≤ -184`, from the word of `|x|`
  (`tgUnder_sign`).
-/
module

public import Mathri.Tgamma.F64.CR.Core
public import Mathri.Tgamma.F64.CR.TinyW
public import Mathri.Tgamma.F64.CR.IntData
public import Mathri.Tgamma.F64.CR.FastIR
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.Real.GammaBounds
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow Mathri.IR Mathri.Lgamma FloatLib.Floats
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Tgamma.F64.CR.IntData (tgInt)

set_option maxRecDepth 20000

/-! ## `l64AccW` -/

/-- `l64AccW a`, context `[a]`. -/
def tgL64B : Exp [.f64] .u64 :=
  .note (.rem "Bits of a > 0 as input of the logarithm: a subnormal a is scaled by 2^52 and") <|
  .note (.rem "marked by bit 63.") <|
  .ite (.ult (.bits64 (v# 0)) (.word 0x0010000000000000#64))
    (.or (.bits64 (.mul64 (v# 0) (.f64 0x4330000000000000))) (.word 0x8000000000000000#64))
    (.bits64 (v# 0))

/-- The call of `tgL64B`. -/
def tgL64IR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.f64]) (params := ["a"]) "gam64_l64" .hot tgL64B (.tcons a .tnil)

theorem tgL64IR_eval {Γ : List Ty} (a : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (tgL64IR a).evalP pool ρ = ow (Mathri.Log2.l64AccW (a.evalP pool ρ)) := by
  unfold tgL64IR
  rw [ev_call1]
  generalize a.evalP pool ρ = y
  have h : ∀ b : BitVec 64, ow b.toNat = b := fun b => BitVec.ofNat_toNat 64 b |>.trans (by simp)
  unfold Mathri.Log2.l64AccW Mathri.Log2.l64Pre
  rw [h]
  have e1 : (d64 Mathri.Log2.w2p52 : Binary64) = fw 0x4330000000000000 := rfl
  have eor : ∀ {Δ : List Ty} (a c : Exp Δ .u64) (σ : Env Δ) (q : Nat → Binary32),
      (Exp.or a c).evalP q σ = a.evalP q σ ||| c.evalP q σ := fun _ _ _ _ => rfl
  simp only [tgL64B, ev_note, ev_ite, ev_ult, ev_bits, ev_word, eor, ev_mul, ev_var, get0,
    ev_f64, Mathri.Log2.wMinN, decide_eq_true_eq, e1]
  split_ifs
  · rfl
  · rw [BitVec.or_zero]

/-! ## The accurate path -/

/-- **The accurate path** `tgamma_cell`: the sign word and the cell of `|Γ(x)|`. -/
def tgCellBody : Exp [.f64] (.tup [.u64, .u64]) :=
  -- [w, x]
  .note (.rem "Accurate path: inputs w = bits(x), r = bits(1/|x|), wt = bits(x - round(x)), and") <|
  .note (.rem "the") <|
  .note (.rem "logarithm inputs of |x| and |x - round(x)|.") <|
  .let_ "w" (.bits64 (v# 0)) <|
  -- [r, w, x]
  .let_ "r" (.bits64 (.div64 (.f64 0x3ff0000000000000) (absD (v# 1)))) <|
  -- [wt, r, w, x]
  .let_ "wt" (.bits64 (.sub64 (v# 2) (.sub64 (.add64 (v# 2) (.f64 0x4338000000000000))
    (.f64 0x4338000000000000)))) <|
  -- [lx, wt, r, w, x]
  .let_ "lx" (tgL64IR (absD (v# 3))) <|
  -- [lt, lx, wt, r, w, x]
  .let_ "lt" (tgL64IR (absD (.ofBits64 (v# 1)))) <|
  -- [n, lt, lx, wt, r, w, x]
  .note (.rem "\nn = the cell of |Gamma(x)| from the word program; s = the sign word of") <|
  .note (.rem "Gamma(x).") <|
  .let_ "n" (tgAccIR Mathri.Pow.F64.CR.AccData.D _) <|
  -- [s, n, lt, lx, wt, r, w, x]
  .let_ "s" (.ite (.lt64 (v# 6) (.f64 0))
    (.call (ps := [.f64]) (params := ["x"]) "gam64_tg_sign" .hot tgSignIRB (.tcons (v# 6) .tnil))
    (.word 0#64)) <|
  .tcons (v# 0) (.tcons (v# 1) .tnil)

/-- The call of the accurate path. -/
def tgCellCall {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ (.tup [.u64, .u64]) :=
  .call (ps := [.f64]) (params := ["x"]) "tgamma_cell" .cold tgCellBody (.tcons x .tnil)

/-- **The accurate path's words** are `tgSgn x` and `tgAccN x`. -/
theorem tgCellBody_eval (x : Binary64)
    (hin : LgIn (ExecFloat.Binary.toNatBits x)
      (ExecFloat.Binary.toNatBits (tgOne / ExecFloat.Binary.abs x))
      (ExecFloat.Binary.toNatBits (tgTt x))
      (Mathri.Log2.l64AccW (ExecFloat.Binary.abs x))
      (Mathri.Log2.l64AccW (ExecFloat.Binary.abs (tgTt x))))
    (hV : |(lgV Mathri.Pow.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x)
      (ExecFloat.Binary.toNatBits (tgOne / ExecFloat.Binary.abs x))
      (ExecFloat.Binary.toNatBits (tgTt x))).1| < 2 ^ 202) :
    tgCellBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      (tgSgn x, (ow (tgAccN x), ())) := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hpool
  set w := ExecFloat.Binary.toNatBits x with hw
  set r := ExecFloat.Binary.toNatBits (tgOne / ExecFloat.Binary.abs x) with hr
  set wt := ExecFloat.Binary.toNatBits (tgTt x) with hwt
  set lx := Mathri.Log2.l64AccW (ExecFloat.Binary.abs x) with hlx
  set lt := Mathri.Log2.l64AccW (ExecFloat.Binary.abs (tgTt x)) with hlt
  have b : ∀ y : Binary64, word64 y = ow (ExecFloat.Binary.toNatBits y) := fun _ => rfl
  have e1 : (fw 0x3ff0000000000000 : Binary64) = tgOne := rfl
  have eT : (x - (x + fw 0x4338000000000000 - fw 0x4338000000000000)) = tgTt x := rfl
  have eo : (fw (ow wt).toNat : Binary64) = tgTt x := by
    show ExecFloat.Binary.ofNatBits (ow wt).toNat = tgTt x
    rw [hwt, ow_toNat (toNatBits_lt64 _), ExecFloat.Binary.ofNatBits_toNatBits]
  -- the values of the `let`s, each in the environment of the ones before
  have vw : (Exp.bits64 (v# 0) : Exp [.f64] .u64).evalP pool (.cons x .nil) = ow w := by
    rw [ev_bits, ev_var, get0]
  have vr : (Exp.bits64 (.div64 (.f64 0x3ff0000000000000) (absD (v# 1))) :
      Exp [.u64, .f64] .u64).evalP pool (.cons (ow w) (.cons x .nil)) = ow r := by
    rw [ev_bits, ev_div, ev_f64, absD_eval, ev_var, getS, get0, e1]
  have vwt : (Exp.bits64 (.sub64 (v# 2) (.sub64 (.add64 (v# 2) (.f64 0x4338000000000000))
      (.f64 0x4338000000000000))) : Exp [.u64, .u64, .f64] .u64).evalP pool
      (.cons (ow r) (.cons (ow w) (.cons x .nil))) = ow wt := by
    simp only [ev_bits, ev_sub, ev_add, ev_f64, ev_var, getS, get0]
    rw [eT]
  have vlx : (tgL64IR (absD (v# 3)) : Exp [.u64, .u64, .u64, .f64] .u64).evalP pool
      (.cons (ow wt) (.cons (ow r) (.cons (ow w) (.cons x .nil)))) = ow lx := by
    rw [tgL64IR_eval, absD_eval, ev_var, getS, getS, getS, get0]
  have vlt : (tgL64IR (absD (.ofBits64 (v# 1))) : Exp [.u64, .u64, .u64, .u64, .f64] .u64).evalP
      pool (.cons (ow lx) (.cons (ow wt) (.cons (ow r) (.cons (ow w) (.cons x .nil))))) =
      ow lt := by
    rw [tgL64IR_eval, absD_eval, ev_ofBits, ev_var, getS, get0]
    change ow (Mathri.Log2.l64AccW (ExecFloat.Binary.abs (fw (ow wt).toNat))) = ow lt
    rw [eo]
  have hA := tgAccIR_eval pool Mathri.Lgamma.lgData
    (Γ := [.u64, .u64, .u64, .u64, .u64, .f64])
    (.cons (ow lt) (.cons (ow lx) (.cons (ow wt) (.cons (ow r) (.cons (ow w) (.cons x .nil))))))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ hin hV
  have eN : tg_accurate_word Mathri.Pow.F64.CR.AccData.D w r wt = tgAccN x := rfl
  rw [eN] at hA
  have hs : ∀ ρ : Env [.u64, .u64, .u64, .u64, .u64, .u64, .f64],
      ρ.get (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) = x →
      (Exp.ite (.lt64 (v# 6) (.f64 0))
        (.call (ps := [.f64]) (params := ["x"]) "gam64_tg_sign" .hot tgSignIRB
          (.tcons (v# 6) .tnil))
        (.word 0#64)).evalP pool ρ = tgSgn x := by
    intro ρ h
    simp only [ev_ite, ev_lt, ev_call1, tgSignIRB_eval, ev_var, ev_f64, ev_word, h]
    rfl
  unfold tgCellBody
  rw [ev_note, ev_note, ev_note, ev_let, vw, ev_let, vr, ev_let, vwt, ev_let, vlx, ev_let, vlt,
    ev_note, ev_note, ev_let, hA, ev_let, hs _ rfl]
  simp only [ev_tcons, ev_tnil, ev_var, get0, getS]

/-! ## The tiny path -/

/-- `tgTinyW x`, context `[x]`. -/
def tgTinyB : Exp [.f64] .u64 :=
  -- [a, x]
  .note (.rem "Cell of |Gamma(x)| ~ 1/|x| for tiny |x|: a = bits of |x|, normalized if") <|
  .note (.rem "subnormal (u),") <|
  .note (.rem "j = the biased exponent of the result, f = the significand field of u.") <|
  .let_ "a" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  -- [u, a, x]
  .let_ "u" (.ite (.eq (.shr (v# 0) 52) (.word 0#64))
    (.bits64 (.mul64 (absD (v# 1)) (.f64 0x4330000000000000))) (v# 0)) <|
  -- [j, u, a, x]
  .let_ "j" (.isub (.ite (.eq (.shr (v# 1) 52) (.word 0#64)) (.word 2096#64) (.word 2044#64))
    (.shr (v# 0) 52)) <|
  -- [f, j, u, a, x]
  .let_ "f" (.and (v# 1) (.word 0x000fffffffffffff#64)) <|
  .note (.rem "f = 0: x is a power of 2; else k comes from the reciprocal of the significand.") <|
  .note (.rem "j > 2045 overflows.") <|
  .ite (.eq (v# 0) (.word 0#64))
    (.ite (.ult (.word 2045#64) (v# 1)) (.word 0xffe0000000000000#64)
      (.isub (.shl (.iadd (v# 1) (.word 2#64)) 53)
        (.xor (.shr (.bits64 (v# 4)) 63) (.word 1#64))))
    (.ite (.ult (.word 2045#64) (v# 1)) (.word 0xffe0000000000000#64)
      -- [k, f, j, u, a, x]
      (.let_ "k" (.isub (.bits64 (.div64 (.f64 0x3ff0000000000000)
          (.ofBits64 (.or (v# 0) (.word 0x3ff0000000000000#64)))))
          (.word 0x3fd0000000000000#64)) <|
        .iadd (.shl (v# 2) 53)
          (.isub (.iadd (v# 0) (v# 0))
            (.shr (.isub (.word 0#64)
              (.imul (v# 0) (.or (v# 1) (.word 0x0010000000000000#64)))) 63))))

/-- The call of `tgTinyB`. -/
def tgTinyIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.f64]) (params := ["x"]) "gam64_tg_tiny" .hot tgTinyB (.tcons x .tnil)

theorem tgTinyIR_eval {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ) :
    (tgTinyIR x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      tgTinyW (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold tgTinyIR
  rw [ev_call1]
  generalize x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = y
  unfold tgTinyB tgTinyW tinyJ tinyU tinyQ
  have e1 : (fw 0x3ff0000000000000 : Binary64) = tgOne := rfl
  have e2 : (fw 0x4330000000000000 : Binary64) = tg2p52 := rfl
  have b : ∀ z : Binary64, word64 z = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) :=
    fun _ => rfl
  have eor : ∀ {Δ : List Ty} (a c : Exp Δ .u64) (σ : Env Δ) (q : Nat → Binary32),
      (Exp.or a c).evalP q σ = a.evalP q σ ||| c.evalP q σ := fun _ _ _ _ => rfl
  have exor : ∀ {Δ : List Ty} (a c : Exp Δ .u64) (σ : Env Δ) (q : Nat → Binary32),
      (Exp.xor a c).evalP q σ = a.evalP q σ ^^^ c.evalP q σ := fun _ _ _ _ => rfl
  have emul : ∀ {Δ : List Ty} (a c : Exp Δ .u64) (σ : Env Δ) (q : Nat → Binary32),
      (Exp.imul a c).evalP q σ = a.evalP q σ * c.evalP q σ := fun _ _ _ _ => rfl
  simp only [ev_let, ev_note, ev_ite, ev_eq, ev_ult, ev_and, eor, exor, ev_iadd, ev_isub, emul,
    ev_shl, ev_shr, ev_bits, ev_word, ev_mul, ev_div, ev_ofBits, ev_var, get0, getS, ev_f64,
    absD_eval, decide_eq_true_eq, e1, e2]
  simp only [BitVec.ult, decide_eq_true_eq]
  rfl

/-! ## The table -/

/-- The cells of `(n - 1)!`, at index `n`. -/
def tgTbl : List (BitVec 64) :=
  0#64 :: tgInt.map (BitVec.ofNat 64) ++ List.replicate 84 0#64

/-- The cell of `(n - 1)!` at the positive integer `x = n`. -/
def tgTableIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .u64 :=
  .note (.rem "(n - 1)! from a table, indexed by the low bits of n + 1.5*2^52.") <|
  .table "" tgTbl (.trunc (.bits64 (.add64 x (.f64 0x4338000000000000))))

private theorem tbl_len : tgTbl.length = 256 := by decide +kernel

private theorem int_len : tgInt.length = 171 := by decide +kernel

theorem tgTableIR_eval {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ)
    {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 171) (hx : Fin64 (x.evalP pool ρ))
    (hv : val (x.evalP pool ρ) = n) :
    (tgTableIR x).evalP pool ρ = BitVec.ofNat 64 (tgInt.getD (n - 1) 0) := by
  have magic : Fin64 (fw 0x4338000000000000) ∧
      val (fw 0x4338000000000000) = (6755399441055744 : ℚ) :=
    of_decodes (by decide +kernel)
  unfold tgTableIR
  rw [ev_note, ev_table, ev_trunc, ev_bits, ev_add, ev_f64]
  set y := x.evalP pool ρ
  have n2 : (n : ℝ) ≤ 171 := by exact_mod_cast h2
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have s : |val y + val (fw 0x4338000000000000)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hv, magic.2, abs_of_nonneg (by positivity)]
    push_cast
    refine le_trans (b := (2 : ℝ) ^ (53 : ℤ)) ?_ (zpow_le_zpow_right₀ one_le_two (by norm_num))
    rw [show (2 : ℝ) ^ (53 : ℤ) = 9007199254740992 by norm_num]
    linarith only [n2]
  have fs := add_fin hx magic.1 s
  have vs : val (y + fw 0x4338000000000000) = ((n : ℤ) + 6755399441055744 : ℤ) := by
    rw [add_val fs, hv, magic.2]
    push_cast
    have e : (n : ℝ) + 6755399441055744 = (((n : ℤ) + 6755399441055744 : ℤ) : ℝ) := by
      push_cast; ring
    rw [e]
    exact roundAt_of_onGrid (onGrid_int _ (by
      rw [abs_of_nonneg (by omega)]; omega))
  have hb := toNatBits_int _ fs _ vs (by omega) (by omega)
  have i : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y + fw 0x4338000000000000))).setWidth 32 =
      BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    generalize ExecFloat.Binary.toNatBits (y + fw 0x4338000000000000) = B at hb
    omega
  have ei : ∀ z : BitVec 64, (BitVec.setWidth 32 z) = BitVec.setWidth 32 z := fun _ => rfl
  change tgTbl.getD ((BitVec.setWidth 32 (BitVec.ofNat 64
    (ExecFloat.Binary.toNatBits (y + fw 0x4338000000000000)))).toNat % tgTbl.length) 0 = _
  rw [i, BitVec.toNat_ofNat, tbl_len, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : n < 256)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have lm : m < tgInt.length := by
    rw [int_len]; omega
  simp [tgTbl, List.getD_eq_getElem?_getD, List.getElem?_append_left, lm]

/-! ## The sign where `Γ(x)` rounds to zero -/

/-- The sign word of `Γ(x)` from the word `a` of `|x|`: negative when `⌊|x|⌋` is even. -/
def tgUnderW (a : BitVec 64) : BitVec 64 :=
  ((((a &&& 0x000fffffffffffff#64 ||| 0x0010000000000000#64) >>>
    ((1075#64 - a >>> 52).toNat % 64)) &&& 1#64) ^^^ 1#64) <<< 63

/-- `tgUnderW` of the word `a`. -/
def tgUnderIR {Γ : List Ty} (a : Exp Γ .u64) : Exp Γ .u64 :=
  .note (.rem "Sign of Gamma(x), x <= -184: negative when floor(|x|) is even (its parity bit).") <|
  .shl (.xor (.and (.shrv
    (.or (.and a (.word 0x000fffffffffffff#64)) (.word 0x0010000000000000#64))
    (.isub (.word 1075#64) (.shr a 52))) (.word 1#64)) (.word 1#64)) 63

theorem tgUnderIR_eval {Γ : List Ty} (a : Exp Γ .u64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (tgUnderIR a).evalP pool ρ = tgUnderW (a.evalP pool ρ) := by
  simp only [tgUnderIR, tgUnderW, Exp.evalP]

/-- `tgUnderW` at `a = 2^52·e + f`: the parity of `(2^52 + f) / 2^(1075 - e)`. -/
private theorem under_nat {a : ℕ} (ha : a < 2 ^ 63) (e1 : 1030 ≤ a / 2 ^ 52)
    (e2 : a / 2 ^ 52 < 1075) :
    tgUnderW (BitVec.ofNat 64 a) =
      sgw (decide (((2 ^ 52 + a % 2 ^ 52) / 2 ^ (1075 - a / 2 ^ 52)) % 2 = 0)) := by
  have a64 : a < 2 ^ 64 := by omega
  have hf : a % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have m : BitVec.ofNat 64 a &&& 0x000fffffffffffff#64 ||| 0x0010000000000000#64 =
      BitVec.ofNat 64 (2 ^ 52 + a % 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    have h := Nat.two_pow_add_eq_or_of_lt hf 1
    rw [Nat.mul_one] at h
    simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt a64, Nat.mod_eq_of_lt (show 2 ^ 52 + a % 2 ^ 52 < 2 ^ 64 by omega),
      show 4503599627370495 % 2 ^ 64 = 2 ^ 52 - 1 by norm_num,
      show 4503599627370496 % 2 ^ 64 = 2 ^ 52 by norm_num,
      Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm]
    exact h.symm
  have sh : (1075#64 - BitVec.ofNat 64 a >>> 52).toNat % 64 = 1075 - a / 2 ^ 52 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a64,
      Nat.shiftRight_eq_div_pow, show (1075#64).toNat = 1075 from rfl]
    omega
  unfold tgUnderW
  rw [m, sh]
  set q := (2 ^ 52 + a % 2 ^ 52) / 2 ^ (1075 - a / 2 ^ 52) with hq
  have q64 : q < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have b : (BitVec.ofNat 64 (2 ^ 52 + a % 2 ^ 52) >>> (1075 - a / 2 ^ 52)) &&& 1#64 =
      BitVec.ofNat 64 (q % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 2 ^ 52 + a % 2 ^ 52 < 2 ^ 64 by omega),
      Nat.shiftRight_eq_div_pow, ← hq, show 1 % 2 ^ 64 = 1 by norm_num, Nat.and_one_is_mod,
      Nat.mod_eq_of_lt (show q % 2 < 2 ^ 64 by omega)]
  rw [b]
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> rfl

/-- **The sign word of `Γ(x)`** at a non-integer `x ≤ -184`. -/
theorem tgUnder_sign {x : Binary64} (fx : Fin64 x) (hx : val x ≤ -184)
    (hni : ∀ j : ℤ, val x ≠ j) :
    tgUnderW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) =
      sgw (decide (Real.Gamma (val x) < 0)) := by
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 63 with ha
  have a63 : a < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  have eat : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = a := toNatBits_abs64 x
  have neg : val x < 0 := by linarith only [hx]
  have av : wordVal a = -val x := by
    rw [← eat, ← val_eq_wordVal (abs_fin fx) (by rw [eat]; exact a63), val_abs fx,
      abs_of_neg neg]
  have a52 : 2 ^ 52 ≤ a := by
    by_contra c
    have m := wordVal_lt (not_le.1 c)
    have v : wordVal (2 ^ 52) = 2 ^ (-1022 : ℤ) := by
      unfold wordVal wordAbs
      rw [ite_eq_right (by norm_num), show (2 : ℕ) ^ 52 % 2 ^ 52 = 0 by norm_num,
        show (2 : ℕ) ^ 52 / 2 ^ 52 = 1 by norm_num, Nat.add_zero, Nat.cast_pow,
        Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ two_ne_zero]
      norm_num
    rw [v, av] at m
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    linarith only [m, this, hx]
  have wa : wordAbs a = -val x := by
    rw [← av]; unfold wordVal; rw [ite_eq_right (not_lt.2 a52)]
  set e := a / 2 ^ 52 with he
  set mm := 2 ^ 52 + a % 2 ^ 52 with hmm
  have wa' : (mm : ℝ) * 2 ^ ((e : ℤ) - 1075) = -val x := by rw [← wa]; rfl
  have mlt : mm < 2 ^ 53 := by
    have : a % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    omega
  have e2 : e < 1075 := by
    by_contra c
    obtain ⟨d, hd⟩ : ∃ d : ℕ, e = 1075 + d := ⟨e - 1075, by omega⟩
    refine hni (-((mm * 2 ^ d : ℕ) : ℤ)) ?_
    have : (e : ℤ) - 1075 = (d : ℤ) := by omega
    rw [this, zpow_natCast] at wa'
    push_cast
    linarith only [wa']
  have e1 : 1030 ≤ e := by
    by_contra c
    have l : (2 : ℝ) ^ ((e : ℤ) - 1075) ≤ 2 ^ (-46 : ℤ) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have m53 : (mm : ℝ) ≤ 2 ^ 53 := by exact_mod_cast mlt.le
    have := mul_le_mul m53 l (zpow_nonneg zero_le_two _) (by positivity)
    rw [wa', show (2 : ℝ) ^ 53 * 2 ^ (-46 : ℤ) = 128 by norm_num [zpow_neg]] at this
    linarith only [this, hx]
  rw [under_nat a63 e1 e2, ← he, ← hmm]
  set n := mm / 2 ^ (1075 - e) with hn
  have ex : -val x = (mm : ℝ) / ((2 ^ (1075 - e) : ℕ) : ℝ) := by
    rw [← wa', Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ← zpow_natCast (2 : ℝ),
      ← zpow_neg]
    congr 2
    omega
  have fl : ⌊-val x⌋₊ = n := by rw [ex, Nat.floor_div_eq_div]
  have h1 : (n : ℝ) ≤ -val x := fl ▸ Nat.floor_le (by linarith only [hx])
  have h2 : -val x < n + 1 := fl ▸ Nat.lt_floor_add_one _
  have h3 : (n : ℝ) ≠ -val x := fun c =>
    hni (-(n : ℤ)) (by push_cast; linarith only [c])
  have g := Mathri.Real.gamma_neg_iff (x := val x) (n := n) (by linarith only [h2])
    (by linarith only [lt_of_le_of_ne h1 h3])
  rw [decide_eq_decide.2 g]

end Mathri.Tgamma
