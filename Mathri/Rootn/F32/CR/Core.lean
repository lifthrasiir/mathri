/-
The core of `rootnf_cr` (`rtCore_spec`): on `yd = 1/(double)n`, `X^yd = R·q` with
`|q - 1| ≤ 2^-42` (`yd_rel`), so `E` is within `2^-40·R` of `R = X^(1/n)` on the core's middle path
and the tail (`Mathri.Rootn.rtTail_spec`) gives `RN(R)` or a word `c` with `RN(p) = c` for a `p`
just below `R`. Below and above the middle path `|n| = 1` (for `|n| ≥ 2`, `R ∈ [2^-75, 2^75]`,
`R_n2`), where `R = X^yd` rounds to `+0` or `+∞`.
-/
module

public import Mathri.Rootn.F32.CR.Tail
public import Mathri.Rootn.F32.Shell
public import Mathri.Pow.F32.CR.Spec
public import Mathri.Rootn.Spec
import Mathri.Rootn.F32.P0.Mag
import Mathri.Pow.F32.Kernel
import Mathri.Pow.F32.CR.Far
import Mathri.Log2.F32.Spec
import Mathri.F64.Cvt
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 Mathri.Pow Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-! ## `yd = 1/(double)n` -/

/-- A nonzero word is a nonzero integer. -/
theorem toInt_ne' {n : BitVec 64} (hn : n ≠ 0) : n.toInt ≠ 0 := by
  intro h; apply hn; exact BitVec.eq_of_toInt_eq (by rw [h]; rfl)

/-- `|2^d - 1| ≤ 1/2^42` for `|d| ≤ 1/2^43`. -/
private theorem two_rpow_43 {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 43) : |(2 : ℝ) ^ d - 1| ≤ 1 / 2 ^ 42 := by
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have := Mathri.Real.ln2_mem.2
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 43 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 43 * (7 / 10) := mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 43 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith

/-- **`X^yd` against `R = X^(1/n)`**: `X^yd = R·q` with `|q - 1| ≤ 2^-42`. -/
theorem yd_rel {X : ℝ} (hx0 : 0 < X) (hℓ : |Real.logb 2 X| ≤ 150) {n : BitVec 64} (hn : n ≠ 0) :
    ∃ q : ℝ, X ^ val (ydOf n) = X ^ ((1 : ℝ) / n.toInt) * q ∧ |q - 1| ≤ 1 / 2 ^ 42 := by
  obtain ⟨-, hyb, -⟩ := ydOf_spec hn
  refine ⟨(2 : ℝ) ^ ((val (ydOf n) - 1 / (n.toInt : ℝ)) * Real.logb 2 X), ?_, two_rpow_43 ?_⟩
  · rw [rpow_eq_two_rpow hx0, rpow_eq_two_rpow hx0, ← Mathri.Real.two_rpow_add]; congr 1; ring
  · rw [abs_mul]
    calc |val (ydOf n) - 1 / (n.toInt : ℝ)| * |Real.logb 2 X| ≤ 1 / 2 ^ 51 * 150 :=
          mul_le_mul hyb hℓ (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 ^ 43 := by norm_num

/-- For `|n| ≥ 2`, `R ∈ [2^-75, 2^75]`. -/
theorem R_n2 {X : ℝ} (hx0 : 0 < X) (hℓ : |Real.logb 2 X| ≤ 150) {N : ℤ} (hN : 2 ≤ |N|) :
    (2 : ℝ) ^ (-75 : ℤ) ≤ X ^ ((1 : ℝ) / N) ∧ X ^ ((1 : ℝ) / N) ≤ 2 ^ (75 : ℤ) := by
  have hN' : (2 : ℝ) ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hN
  have hs : |1 / (N : ℝ) * Real.logb 2 X| ≤ 75 := by
    rw [abs_mul, abs_div, abs_one]
    calc 1 / |(N : ℝ)| * |Real.logb 2 X| ≤ 1 / 2 * 150 :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) hN') hℓ (abs_nonneg _) (by norm_num)
      _ = 75 := by norm_num
  rw [rpow_eq_two_rpow hx0, ← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_int]
  have := abs_le.1 hs
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)⟩

/-! ## The core -/

/-- `+0` is `RN` of a positive real below `2^-150`. -/
private theorem rn32_tiny {r : ℝ} (h0 : 0 < r) (h : r < 2 ^ (-150 : ℤ)) : RN32 (ofW32 0#32) r := by
  have h' : r < 1 / 2 ^ 150 := by rw [show (1 : ℝ) / 2 ^ 150 = 2 ^ (-150 : ℤ) by norm_num]; exact h
  refine ⟨fun _ => ⟨zero_w32.1, ?_⟩, fun hr => ?_⟩
  · rw [zero_w32.2, roundAt_tiny (by rw [abs_of_pos h0]; exact h')]
  · rw [abs_of_pos h0, ovf32_eq] at hr; linarith only [hr, h']

set_option maxHeartbeats 400000 in
/-- **The core, for any tail**: a property `P` of the core's word holds when it holds of `+0` for
`R < 2^-150`, of `+∞` for `R ≥ ovf32`, and of the tail's word on every `E` within `2^-40·R` of
`R ∈ [2^-160, 2^130]`. -/
theorem rtCore_specG {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {tail : Binary64 → Binary64 → BitVec 32 → BitVec 32}
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n ≠ 0) (P : BitVec 32 → Prop)
    (h0 : F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) < 2 ^ (-150 : ℤ) → P 0#32)
    (hinf : ovf32 ≤ F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) → P 0x7f800000#32)
    (ht : ∀ e : Binary64, Fin64 e → 1 / 2 ^ 160 ≤ F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) →
      F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) ≤ 2 ^ 130 →
      |val e - F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)| ≤
        1 / 2 ^ 40 * F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) →
      P (tail e (ydOf n) ax)) :
    P (pwMag lg E tail ax (ydOf n)) := by
  set R := F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) with hRd0
  set X := F32.val (ofW32 ax) with hXd
  have hℓ := Mathri.Log2.abs_logb2_le hxf hx0
  obtain ⟨hyf, hyb, hy1⟩ := ydOf_spec hn
  have hy : |val (ydOf n)| ≤ 2 ^ (128 : ℤ) := by
    have : |1 / (n.toInt : ℝ)| ≤ 1 := by
      have h1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (toInt_ne' hn)
      rw [abs_div, abs_one, div_le_one (by linarith)]; exact h1
    have := abs_sub_abs_le_abs_sub (val (ydOf n)) (1 / (n.toInt : ℝ))
    have h2 : (1 : ℝ) + 1 / 2 ^ 51 ≤ 2 ^ (128 : ℤ) := by norm_num
    linarith
  obtain ⟨htf, hmid, -, -⟩ := pwT_specG hL hxf hx0 hyf hy
  obtain ⟨-, hlo, hhi, hcore⟩ := pwCore_specG hL hE hxf hx0 hyf hy
  obtain ⟨q, hRq, hq⟩ := yd_rel hx0 hℓ hn
  rw [← hXd] at hℓ hmid hlo hhi hcore
  have hRdef : X ^ ((1 : ℝ) / n.toInt) = R := rfl
  rw [hRdef] at hRq
  have hR0 : 0 < R := Real.rpow_pos_of_pos hx0 _
  have hq' := abs_le.1 hq
  -- for `|n| ≥ 2`, `X^yd ∈ [2^-77, 2^77]`
  have hn2 : 2 ≤ |n.toInt| → (2 : ℝ) ^ (-77 : ℤ) ≤ X ^ val (ydOf n) ∧
      X ^ val (ydOf n) ≤ 2 ^ (77 : ℤ) := by
    intro h2
    obtain ⟨a, b⟩ := R_n2 hx0 hℓ h2
    rw [hRdef] at a b
    rw [hRq]
    have k1 : (2 : ℝ) ^ (-77 : ℤ) ≤ 2 ^ (-75 : ℤ) * (1 - 1 / 2 ^ 42) := by norm_num
    have k2 : (2 : ℝ) ^ (75 : ℤ) * (1 + 1 / 2 ^ 42) ≤ 2 ^ (77 : ℤ) := by norm_num
    have m1 := mul_le_mul a (show 1 - 1 / 2 ^ 42 ≤ q by linarith only [hq'.1]) (by norm_num) hR0.le
    have m2 := mul_le_mul b (show q ≤ 1 + 1 / 2 ^ 42 by linarith only [hq'.2])
      (by linarith only [hq'.1]) (by positivity)
    exact ⟨k1.trans m1, m2.trans k2⟩
  have hn1 : |n.toInt| = 1 → X ^ val (ydOf n) = R := by
    intro h; rw [hy1 h]
  have hone : |n.toInt| = 1 ∨ 2 ≤ |n.toInt| := by
    have := Int.one_le_abs (toInt_ne' hn); omega
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  unfold pwMag
  simp only []
  generalize pwT lg ax (ydOf n) = t at htf hmid hlo hhi hcore ⊢
  by_cases h1 : t < f64w wM151
  · -- `+0`, for `|n| = 1`
    have h1' : val t < -151 := by rw [lt_iff htf hM151f, hM151] at h1; exact h1
    simp only [decide_eq_true h1, ite_true]
    have hR := hlo h1'
    rcases hone with ho | ho
    · rw [hn1 ho] at hR
      exact h0 hR
    · have := (hn2 ho).1
      have : (2 : ℝ) ^ (-150 : ℤ) < 2 ^ (-77 : ℤ) := by norm_num
      linarith
  · have h1' : -151 ≤ val t := by
      rw [lt_iff htf hM151f, hM151] at h1; exact not_lt.1 h1
    simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
    by_cases h2 : t < f64w w128
    · have h2' : val t < 128 := by rw [lt_iff htf h128f, h128] at h2; exact h2
      simp only [decide_eq_true h2, ite_true]
      obtain ⟨hEf, hEb⟩ := hcore h1' h2'
      have hd := abs_le.1 (hmid h1' h2')
      -- `X^yd ∈ [2^-152, 2^129]`
      have hXY := rpow_eq_two_rpow hx0 (val (ydOf n))
      have hY1 : (1 : ℝ) / 2 ^ 152 ≤ X ^ val (ydOf n) := by
        rw [hXY]
        calc (1 : ℝ) / 2 ^ 152 = 2 ^ ((-152 : ℤ) : ℝ) := by rw [Mathri.Real.two_rpow_int]; norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hd.2, h1'])
      have hY2 : X ^ val (ydOf n) ≤ 2 ^ 129 := by
        rw [hXY]
        calc _ ≤ (2 : ℝ) ^ ((129 : ℤ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hd.1, h2'])
          _ = 2 ^ 129 := by rw [Mathri.Real.two_rpow_int]; norm_num
      rw [hRq] at hY1 hY2 hEb
      have q2 : R * q ≤ R * 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hq'.2]) hR0.le
      have q12 : R * (1 / 2) ≤ R * q :=
        mul_le_mul_of_nonneg_left (by linarith only [hq'.1]) hR0.le
      have hRlo : 1 / 2 ^ 160 ≤ R := by linarith only [hY1, q2]
      have hRhi : R ≤ 2 ^ 130 := by linarith only [hY2, q12]
      have hEb' : |val (pwE E t) - R| ≤ 1 / 2 ^ 40 * R := by
        have a := abs_le.1 hEb
        have k1 : 1 / 2 ^ 41 * (R * q) ≤ 1 / 2 ^ 41 * (R * (1 + 1 / 2 ^ 42)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hq'.2]) hR0.le)
            (by norm_num)
        have u1 : R * (q - 1) ≤ R * (1 / 2 ^ 42) := mul_le_mul_of_nonneg_left hq'.2 hR0.le
        have u2 : R * (-(1 / 2 ^ 42)) ≤ R * (q - 1) := mul_le_mul_of_nonneg_left hq'.1 hR0.le
        have e1 : R * (q - 1) = R * q - R := by ring
        have e2 : 1 / 2 ^ 41 * (R * (1 + 1 / 2 ^ 42)) = R * (1 / 2 ^ 41 + 1 / 2 ^ 83) := by ring
        have e3 : R * (1 / 2 ^ 42) = 1 / 2 ^ 42 * R := by ring
        have e4 : R * (-(1 / 2 ^ 42)) = -(1 / 2 ^ 42 * R) := by ring
        have e5 : R * (1 / 2 ^ 41 + 1 / 2 ^ 83) = (1 / 2 ^ 41 + 1 / 2 ^ 83) * R := by ring
        rw [abs_le]
        constructor <;> linarith only [a.1, a.2, k1, u1, u2, e1, e2, e3, e4, e5, hR0]
      exact ht _ hEf hRlo hRhi hEb'
    · -- `+∞`, for `|n| = 1`
      have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
      simp only [decide_eq_false h2, Bool.false_eq_true, ite_false]
      have hR := hhi h2'
      rcases hone with ho | ho
      · rw [hn1 ho] at hR
        exact hinf hR
      · have := (hn2 ho).2
        have : (2 : ℝ) ^ (77 : ℤ) < ovf32 := by rw [ovf32_eq]; norm_num
        linarith


/-- **The core of `rootnf_cr`**: `RN(R)` below `2^31`, or `c + 2^31` with `c` the word of `RN(p)`
for a `p` just below `R`, `R ≤ 2^130`. -/
theorem rtCore_spec {lg : Binary32 → Binary64} (hL : PwLogSpec lg)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n ≠ 0) :
    let m := pwMag lg E rtTail ax (ydOf n)
    let R := F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)
    (m.toNat < 2 ^ 31 ∧ RN32 (ofW32 m) R) ∨
      ∃ c : ℕ, ∃ p : ℝ, c < 0x7f800000 ∧ m.toNat = c + 2 ^ 31 ∧
        F32.wordVal c = Model.roundAt F32.fmt p ∧ p ≤ R ∧ R * (1 - 1 / 2 ^ 38) ≤ p ∧
        R ≤ 2 ^ 130 := by
  intro m R
  have hR0 : 0 < R := Real.rpow_pos_of_pos hx0 _
  refine rtCore_specG hL hE hxf hx0 hn (fun m => (m.toNat < 2 ^ 31 ∧ RN32 (ofW32 m) R) ∨
      ∃ c : ℕ, ∃ p : ℝ, c < 0x7f800000 ∧ m.toNat = c + 2 ^ 31 ∧
        F32.wordVal c = Model.roundAt F32.fmt p ∧ p ≤ R ∧ R * (1 - 1 / 2 ^ 38) ≤ p ∧
        R ≤ 2 ^ 130) (fun h => .inl ⟨by decide, rn32_tiny hR0 h⟩) (fun h => .inl ⟨by decide, ?_⟩)
    (fun e hEf hRlo hRhi hEb' => ?_)
  · refine ⟨fun h' => ?_, fun _ => ?_⟩
    · rw [abs_of_pos hR0] at h'; linarith only [h, h']
    · unfold infOf32; rw [ite_eq_right (not_lt.2 hR0.le)]; rfl
  · rcases rtTail_spec hEf hRlo hRhi hEb' (ydOf n) ax with h | ⟨c, p, a, b, d, e, f⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, p, a, b, d, e, f, hRhi⟩

end Mathri.Rootn
