/-
The binary64 correctly rounded `atanh` with a fast path (`atanhFastFn`), and its correctness from that of
its slow path (`atanhFastFn_spec`): for `2^-26 ≤ |x| < 1`, half the `log` of the argument of
`Mathri.Asinh.F64.CR.AtanhFastX`, `x` with its sign.
-/
module

public import Mathri.Asinh.F64.CR.FastXFn
public import Mathri.Asinh.F64.CR.AtanhFastX
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `2^-26 ≤ |x| < 1`, by the word. -/
def atDomIR : Exp [.f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e50000000000000#64))
    (.word 0x01a0000000000000#64)

/-- `(T, X)`, on `[x, …]`. -/
def atXIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- n: [x, …]
  .note (.rem "(T, X) with X + T ~= (1 + x)/(1 - x), so that atanh(x) = log(X + T)/2.\nFirst 1 + x \
      = n + nl exactly.") <|
  .let_ "n" (.add64 (.f64 wOne64) (v# 0))
  -- nl: [n, x, …]
  (.let_ "nl" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne64)))
  -- D: [nl, n, x, …]
  (.note (.rem "1 - x = D + dl exactly") <| .let_ "D" (.add64 (.f64 wOne64) (.neg64 (v# 2)))
  -- dl: [D, nl, n, x, …]
  (.let_ "dl" (.sub64 (.neg64 (v# 3)) (.sub64 (v# 0) (.f64 wOne64)))
  -- X: [dl, D, nl, n, x, …]
  (.note (.rem "X = n/D, and T = (remainder of the division + nl - X*dl)/D") <|
  .let_ "X" (.div64 (v# 3) (v# 1))
  -- [X, dl, D, nl, n, x, …]
  (.tcons (.mul64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 2) (v# 4)) (.fma64 (.neg64 (v# 0)) (v# 1) (v# 3)))
      (.fma64 (.f64 wHalfFs) (v# 0) (.f64 wHalfFs)))
    (.tcons (v# 0) .tnil))))))

/-- `(h + l)/2`. -/
def atFinIR : Exp FsCtx .f64 := .mul64 (.add64 (v# 3) (v# 1)) (.f64 wHalfFs)

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def atanhFastFn (g : Fn1D) (cold name : String) : Fn1D := fsFn atDomIR atXIR atFinIR g cold name

/-! ## Its meaning -/

theorem atXIR_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    atXIR.evalP pool (.cons x ρ) = ((atX x).2, (atX x).1, ()) := by
  unfold atXIR
  simp only [Exp.evalP, Env.get]
  rfl

/-- The test on the word of `x`. -/
def atDom (x : Binary64) : Bool :=
  decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
    0x3e50000000000000#64).toNat < (0x01a0000000000000#64).toNat)

theorem atanhFastFn_run (g : Fn1D) (cold name : String) (x : Binary64) :
    (atanhFastFn g cold name).run x = if atDom x = true then
      lfDD fsP (atX x).1 (atX x).2 (fun y => y * d64 wHalfFs) (g.run x) else g.run x := by
  unfold atanhFastFn
  refine fsFn_run x g cold name ?_ (atXIR_eval x _ _) ?_
  · simp only [atDomIR, Exp.evalP, Env.get]; rfl
  · intros
    simp only [atFinIR, Exp.evalP, Env.get]

private theorem wa_top : wordAbs 0x7ff0000000000000 = 2 ^ (1023 : ℤ) / (1 / 2) := by
  unfold wordAbs; norm_num
private theorem wa_lt1 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem wa_m26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num

/-- What the test says. -/
theorem atDom_spec {x : Binary64} (h : atDom x = true) :
    Fin64 x ∧ 1 / 2 ^ 26 ≤ |val x| ∧ |val x| ≤ 1 - 1 / 2 ^ 53 := by
  have h1 := of_decide_eq_true h
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, ha, show (0x3e50000000000000#64).toNat = 0x3e50000000000000 from rfl,
    show (0x01a0000000000000#64).toNat = 0x01a0000000000000 from rfl] at h1
  have h3 : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3fefffffffffffff := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have c26 := word_cmp hf (c := 0x3e50000000000000) (by norm_num)
  have c1 := word_cmp hf (c := 0x3fefffffffffffff) (by norm_num)
  rw [wa_m26] at c26; rw [wa_lt1] at c1
  refine ⟨hf, ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le h3.1 with h | h
    · exact (c26.2.2 h).le
    · exact (c26.2.1 h.symm).ge
  · rcases Nat.lt_or_eq_of_le h3.2 with h | h
    · exact (c1.1 h).le
    · exact (c1.2.1 h).le

/-- `|log((1 + x)/(1 - x))|` is at least `|x|`. -/
theorem at_log_ge {x : ℝ} (h1 : |x| < 1) : |x| ≤ |Real.log ((1 + x) / (1 - x))| := by
  have side : ∀ {t : ℝ}, 0 ≤ t → t < 1 → t ≤ Real.log ((1 + t) / (1 - t)) := by
    intro t h0 ht
    have hT : 0 < (1 + t) / (1 - t) := div_pos (by linarith only [h0]) (by linarith only [ht])
    have k := (Mathri.Real.log_bounds hT).1
    rw [one_div_div] at k
    have e : (1 - t) / (1 + t) ≤ 1 - t := by
      rw [div_le_iff₀ (by linarith only [h0])]
      have := mul_nonneg (show 0 ≤ 1 - t by linarith only [ht]) h0; linarith only [this]
    linarith only [k, e]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at h1 ⊢
    exact (side h h1).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at h1 ⊢
    have k := side (t := -x) (by linarith only [h]) h1
    rw [show (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ by rw [inv_div]; ring_nf, Real.log_inv] at k
    exact k.trans (neg_le_abs _)

/-- The fast path, from its slow path. -/
private theorem atFast_spec {x slow : Binary64} (hd : atDom x = true)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.artanh (val x))) :
    Fin64 (lfDD fsP (atX x).1 (atX x).2 (fun y => y * d64 wHalfFs) slow) ∧
      val (lfDD fsP (atX x).1 (atX x).2 (fun y => y * d64 wHalfFs) slow) =
        Model.roundAt fmt (Real.artanh (val x)) := by
  obtain ⟨hx, h26, h1⟩ := atDom_spec hd
  have hA := atX_spec hx h26 h1
  have h1' : |val x| < 1 := by linarith only [h1]
  obtain ⟨x1, x2⟩ := abs_lt.1 h1'
  have hZ0 : 0 < (1 + val x) / (1 - val x) := div_pos (by linarith only [x1]) (by linarith only [x2])
  have hY := h26.trans (at_log_ge h1')
  have hR : Real.artanh (val x) = Real.log ((1 + val x) / (1 - val x)) * 2 ^ (-1 : ℤ) := by
    rw [Real.artanh_eq_half_log ⟨x1.le, x2.le⟩]; norm_num; ring
  refine fsDD_of hA.toFsArg hZ0 (by linarith only [hY]) (fun y fy vy => ?_) hs
  set ℓ := Real.log ((1 + val x) / (1 - val x))
  have m1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 27 := by
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -27)
    rwa [show (2 : ℝ) ^ (-27 : ℤ) = 1 / 2 ^ 27 by norm_num] at h2
  have hh := roundAt_mul_two_zpow (v := ℓ) (-1) (m1.trans (by linarith only [hY])) (by
    rw [abs_mul, show |(2 : ℝ) ^ (-1 : ℤ)| = 1 / 2 by norm_num]
    exact m1.trans (by linarith only [hY]))
  obtain ⟨f5, v5⟩ := of_decodes (w := wHalfFs) (q := 1 / 2) (by decide +kernel)
  have v5' : val (d64 wHalfFs) = 2 ^ (-1 : ℤ) := by rw [v5]; norm_num
  have eq : val y * val (d64 wHalfFs) = Model.roundAt fmt (Real.artanh (val x)) := by
    rw [vy, v5', hR, hh]
  have fz : Fin64 (y * d64 wHalfFs) := mul_fin fy f5 (by
    rw [abs_mul, v5', show |(2 : ℝ) ^ (-1 : ℤ)| = 1 / 2 by norm_num, ← le_div_iff₀ (by norm_num)]
    refine le_of_lt ?_
    have hw := toNatBits_lt64 y
    have h2 := (word_cmp fy (c := 0x7ff0000000000000) (by norm_num)).1 (by
      have := (fin_iff_word64 y).1 fy; omega)
    rw [wa_top] at h2; exact h2)
  exact ⟨fz, by rw [mul_exact fz (by rw [eq]; exact onGrid_roundAt _), eq]⟩

/-- **`atanh_cr` with its fast path is correctly rounded**, around a slow path that is. -/
theorem atanhFastFn_spec {g : Fn1D} (hg : AtanhSpec64CR g.run) (cold name : String) :
    AtanhSpec64CR (atanhFastFn g cold name).run := by
  have hr := atanhFastFn_run g cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ atDom x = true → (atanhFastFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : atDom x = true
    · rw [hr, ite_eq_left hd]; exact atFast_spec hd (hs x hx h1)
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => hx ⟨(atDom_spec h).1, (atDom_spec h).2.2.trans (by norm_num)⟩)]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (atDom_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Asinh
