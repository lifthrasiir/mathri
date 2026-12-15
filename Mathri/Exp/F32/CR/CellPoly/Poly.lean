/-
The accuracy of the kernel's real result `Q = T[j]·2^e·(1 + P(r))` of the CellPoly `mathri_expf_cr`,
for `k = 64e + j` and `|r| ≤ 1/63` (the reduction of `expf` is not exact, and reaches a little past
`1/64`): `|Q - 2^(k/64 + r)| ≤ 15·2^-54·2^(k/64 + r)` (`efCPQ_acc`), as `Mathri.Exp2.e2CPQ_acc` for
`|r| ≤ 1/64`.

The polynomial is compared with the Taylor polynomial of degree 9 of `exp(r·L₀)`, `L₀ = ln2Lo`
(`Mathri.Real.ln2Lo`, within `2^-127` below `log 2`). That comparison, `EfPolyOK`, is a bound on one
polynomial with rational coefficients, which FloatLib's `interval` proves for each instance. The
Taylor remainder and the error of `L₀` add less than `2^-80`.
-/
module

public import Mathri.Exp2.F32.CR.Err
import Mathri.Exp2.F32.Kernel
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats Finset

/-- The polynomial `P` is within `3·2^-52` of the Taylor polynomial of degree 9 of `exp(r·L₀)` on
`|r| ≤ 1/63`. -/
def EfPolyOK (c1 c2 c3 c4 c5 : ℚ) : Prop :=
  ∀ r ∈ Set.Icc (-(1 / 63 : ℝ)) (1 / 63),
    |e2PolyR (c1 : ℝ) c2 c3 c4 c5 r -
      ∑ m ∈ range 9, (r * ((Mathri.Real.ln2Lo : ℚ) : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ)| ≤
      3 / 2 ^ 52

/-- **The polynomial against `2^r - 1`** on `|r| ≤ 1/63`. -/
theorem efCPPoly_real {c1 c2 c3 c4 c5 : ℚ} (hP : EfPolyOK c1 c2 c3 c4 c5) {r : ℝ}
    (hr : |r| ≤ 1 / 63) :
    |e2PolyR (c1 : ℝ) c2 c3 c4 c5 r - ((2 : ℝ) ^ r - 1)| ≤ 3 / 2 ^ 52 + 1 / 2 ^ 80 := by
  obtain ⟨hL1, hL2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2
  set L0 : ℝ := ((Mathri.Real.ln2Lo : ℚ) : ℝ) with hL0d
  have hgap : L - L0 ≤ 1 / 2 ^ 127 := by
    have : ((Mathri.Real.ln2Hi : ℚ) : ℝ) - L0 = 1 / 2 ^ 127 := by
      rw [hL0d]; unfold Mathri.Real.ln2Hi Mathri.Real.ln2Lo; push_cast; norm_num
    linarith only [hL2, this]
  have hL00 : 0 ≤ L - L0 := by linarith only [hL1]
  have hL0p : 0 < L0 := by rw [hL0d]; unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have hL0h : L0 ≤ 7 / 10 := by rw [hL0d]; unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have hra := abs_le.1 hr
  have hE := hP r ⟨hra.1, hra.2⟩
  -- the Taylor remainder at `t = r·L₀`
  set t := r * L0 with ht
  have hta : |t| ≤ 1 / 90 := by
    rw [ht, abs_mul, abs_of_pos hL0p]
    calc |r| * L0 ≤ 1 / 63 * (7 / 10) := mul_le_mul hr hL0h hL0p.le (by norm_num)
      _ ≤ 1 / 90 := by norm_num
  have hT := Real.exp_bound (x := t) (hta.trans (by norm_num)) (n := 10) (by norm_num)
  have hT' : |t| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ 1 / 2 ^ 82 := by
    have : |t| ^ 10 ≤ (1 / 90) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hta 10
    have hf : ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) = 11 / 36288000 := by
      simp [Nat.factorial]; norm_num
    rw [hf]
    calc |t| ^ 10 * (11 / 36288000) ≤ (1 / 90) ^ 10 * (11 / 36288000) := by gcongr
      _ ≤ 1 / 2 ^ 82 := by norm_num
  have hsum : ∑ m ∈ range 10, t ^ m / (m.factorial : ℝ) =
      1 + ∑ m ∈ range 9, t ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    rw [sum_range_succ']; simp; ring
  rw [hsum] at hT
  -- `exp(r·L)` against `exp(r·L₀)`
  have hd : |r * (L - L0)| ≤ 1 / 63 * (1 / 2 ^ 127) := by
    rw [abs_mul, abs_of_nonneg hL00]; exact mul_le_mul hr hgap hL00 (by norm_num)
  have he1 := Real.abs_exp_sub_one_le (x := r * (L - L0)) (hd.trans (by norm_num))
  have hexp : Real.exp (r * L) = Real.exp t * Real.exp (r * (L - L0)) := by
    rw [← Real.exp_add, ht]; ring_nf
  have het : Real.exp t ≤ 2 := by
    have := Real.exp_le_exp.2 (show t ≤ 1 / 2 by linarith only [(abs_le.1 hta).2])
    exact this.trans (by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)])
  have hdiff : |Real.exp (r * L) - Real.exp t| ≤ 2 * (2 * (1 / 63 * (1 / 2 ^ 127))) := by
    rw [hexp, show Real.exp t * Real.exp (r * (L - L0)) - Real.exp t =
      Real.exp t * (Real.exp (r * (L - L0)) - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos t)]
    exact mul_le_mul het (he1.trans (by linarith only [hd])) (abs_nonneg _) (by norm_num)
  rw [Mathri.Real.two_rpow_eq, mul_comm r (Real.log 2)]
  rw [show Real.log 2 * r = r * L by ring]
  set S := ∑ m ∈ range 9, t ^ (m + 1) / ((m + 1).factorial : ℝ)
  set p := e2PolyR (c1 : ℝ) c2 c3 c4 c5 r
  have e : p - (Real.exp (r * L) - 1) =
      (p - S) + ((1 + S) - Real.exp t) + (Real.exp t - Real.exp (r * L)) := by ring
  rw [e]
  have a1 := abs_add_le ((p - S) + ((1 + S) - Real.exp t)) (Real.exp t - Real.exp (r * L))
  have a2 := abs_add_le (p - S) ((1 + S) - Real.exp t)
  have b2 : |(1 + S) - Real.exp t| ≤ 1 / 2 ^ 82 := by
    rw [abs_sub_comm]; exact hT.trans hT'
  have b3 : |Real.exp t - Real.exp (r * L)| ≤ 2 * (2 * (1 / 63 * (1 / 2 ^ 127))) := by
    rw [abs_sub_comm]; exact hdiff
  have hE' : |p - S| ≤ 3 / 2 ^ 52 := hE
  have : (1 : ℝ) / 2 ^ 82 + 2 * (2 * (1 / 63 * (1 / 2 ^ 127))) ≤ 1 / 2 ^ 80 := by norm_num
  linarith only [a1, a2, b2, b3, hE', this]

/-- `2^r` is at least `62/63` on `|r| ≤ 1/63`. -/
private theorem two_rpow_ge {r : ℝ} (hr : |r| ≤ 1 / 63) : 62 / 63 ≤ (2 : ℝ) ^ r := by
  obtain ⟨-, hL2⟩ := Mathri.Real.ln2_mem
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [hL2, this]
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Mathri.Real.two_rpow_eq]
  have h := Real.add_one_le_exp (r * Real.log 2)
  have : -(7 / 630 : ℝ) ≤ r * Real.log 2 := by
    have := abs_le.1 hr
    nlinarith only [this.1, this.2, hL, hL0]
  linarith only [h, this]

/-- **The accuracy of the kernel's real result**: for `|x - k/64| ≤ 1/63`,
`|Q - 2^x| ≤ 15·2^-54·2^x`. -/
theorem efCPQ_acc {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : CPInst W c1 c2 c3 c4 c5)
    (hP : EfPolyOK c1 c2 c3 c4 c5) {x : ℝ} {k : ℤ} (hr : |x - k / 64| ≤ 1 / 63) :
    |e2CPQ W c1 c2 c3 c4 c5 k (x - k / 64) - (2 : ℝ) ^ x| ≤ 15 / 2 ^ 54 * (2 : ℝ) ^ x := by
  set r := x - k / 64 with hrd
  set j := (k % 64).toNat with hjd
  have hj : j < 64 := by omega
  have hkj : (k : ℝ) = 64 * (k / 64 : ℤ) + j := by
    have : k = 64 * (k / 64) + (j : ℤ) := by rw [hjd]; omega
    exact_mod_cast this
  obtain ⟨-, htab⟩ := e2Tab_spec hI.tab
  obtain ⟨-, hT1, -, hTe⟩ := htab j hj
  have hT : e2TabV W j = val (ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat : Binary64) := rfl
  set T := e2TabV W j
  rw [← hT] at hT1 hTe
  set S := (2 : ℝ) ^ ((j : ℝ) / 64)
  set E := (2 : ℝ) ^ (k / 64 : ℤ)
  set G := (2 : ℝ) ^ r
  have hE0 : 0 < E := zpow_pos (by norm_num) _
  have hS0 : 0 < S := Mathri.Real.two_rpow_pos _
  have hG0 : 0 < G := Mathri.Real.two_rpow_pos _
  have hG1 : 62 / 63 ≤ G := two_rpow_ge hr
  -- `2^x = E·S·G`
  have hx : (2 : ℝ) ^ x = E * S * G := by
    have : x = (((k / 64 : ℤ) : ℝ) + (j : ℝ) / 64) + r := by rw [hrd, hkj]; ring
    rw [this, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]
  -- the polynomial and the table
  have hp := efCPPoly_real hP hr
  set p := e2PolyR (c1 : ℝ) c2 c3 c4 c5 r
  have hQ : e2CPQ W c1 c2 c3 c4 c5 k r = E * (T * (1 + p)) := by
    unfold e2CPQ; rw [← hjd]; ring
  rw [hQ, hx]
  -- `|T - S| ≤ T·u` gives `T ≤ S/(1 - u)`
  have hTS : T * (1 - 1 / 2 ^ 53) ≤ S := by
    have := (abs_le.1 hTe).2; linarith only [this]
  have hdecomp : E * (T * (1 + p)) - E * S * G = E * ((T - S) * (1 + p) + S * ((1 + p) - G)) := by
    ring
  rw [hdecomp, abs_mul, abs_of_pos hE0]
  have hpG : |(1 + p) - G| ≤ 3 / 2 ^ 52 + 1 / 2 ^ 80 := by
    rw [show (1 + p) - G = p - (G - 1) by ring]; exact hp
  have h1p : |1 + p| ≤ G + (3 / 2 ^ 52 + 1 / 2 ^ 80) := by
    have := abs_le.1 hpG
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hG0]
  have hT1' : T ≤ S * (2 ^ 53 / (2 ^ 53 - 1)) := by
    rw [show S * (2 ^ 53 / (2 ^ 53 - 1)) = S / (1 - 1 / 2 ^ 53) by field_simp]
    rw [le_div_iff₀ (by norm_num)]; exact hTS
  have hTSa : |T - S| ≤ S * (2 ^ 53 / (2 ^ 53 - 1)) / 2 ^ 53 := by
    refine hTe.trans ?_
    exact div_le_div_of_nonneg_right hT1' (by norm_num)
  have t1 : |(T - S) * (1 + p)| ≤ S * (2 ^ 53 / (2 ^ 53 - 1)) / 2 ^ 53 *
      (G + (3 / 2 ^ 52 + 1 / 2 ^ 80)) := by
    rw [abs_mul]; exact mul_le_mul hTSa h1p (abs_nonneg _) (by positivity)
  have t2 : |S * ((1 + p) - G)| ≤ S * (3 / 2 ^ 52 + 1 / 2 ^ 80) := by
    rw [abs_mul, abs_of_pos hS0]; exact mul_le_mul_of_nonneg_left hpG hS0.le
  have tot : |(T - S) * (1 + p) + S * ((1 + p) - G)| ≤ 15 / 2 ^ 54 * (S * G) := by
    refine (abs_add_le _ _).trans ?_
    -- in units of `S·G`, with `1 ≤ G·63/62`
    have hc : (3 / 2 ^ 52 + 1 / 2 ^ 80 : ℝ) ≤ (3 / 2 ^ 52 + 1 / 2 ^ 80) * (63 / 62) * G := by
      have : (1 : ℝ) ≤ 63 / 62 * G := by linarith only [hG1]
      nlinarith only [this]
    have hSG : 0 ≤ S * G := (mul_pos hS0 hG0).le
    have e1 : S * (2 ^ 53 / (2 ^ 53 - 1)) / 2 ^ 53 * (G + (3 / 2 ^ 52 + 1 / 2 ^ 80)) ≤
        S * G * ((2 ^ 53 / (2 ^ 53 - 1)) / 2 ^ 53 * (1 + (3 / 2 ^ 52 + 1 / 2 ^ 80) * (63 / 62))) := by
      have := mul_le_mul_of_nonneg_left hc hS0.le
      have hk : (0 : ℝ) ≤ (2 ^ 53 / (2 ^ 53 - 1)) / 2 ^ 53 := by norm_num
      nlinarith only [this, hk, hS0, hG0]
    have e2 : S * (3 / 2 ^ 52 + 1 / 2 ^ 80) ≤ S * G * ((3 / 2 ^ 52 + 1 / 2 ^ 80) * (63 / 62)) := by
      have := mul_le_mul_of_nonneg_left hc hS0.le
      linarith only [this]
    have num : (2 ^ 53 / (2 ^ 53 - 1)) / 2 ^ 53 * (1 + (3 / 2 ^ 52 + 1 / 2 ^ 80) * (63 / 62)) +
        (3 / 2 ^ 52 + 1 / 2 ^ 80) * (63 / 62) ≤ (15 / 2 ^ 54 : ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_left num hSG
    linarith only [t1, t2, e1, e2, this]
  calc E * |(T - S) * (1 + p) + S * ((1 + p) - G)| ≤ E * (15 / 2 ^ 54 * (S * G)) :=
        mul_le_mul_of_nonneg_left tot hE0.le
    _ = 15 / 2 ^ 54 * (E * S * G) := by ring

end Mathri.Exp
