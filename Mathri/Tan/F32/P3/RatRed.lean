/-
The Cody–Waite reduction of `x` modulo π/2 on binary32 with FMA, for the rational `tanf`:

    t  = fma(x, 2/π, 0x1.8p23)             -- k = t - 0x1.8p23 = round(2x/π), t's low bit its parity
    kf = t - 0x1.8p23                       -- exact
    r  = fma(kf, -P3, fma(kf, -P2, fma(kf, -P1, x)))   -- the innermost FMA is exact

`tanRedG` takes the quotient word `tf` and the step `st` as arguments, for the program without
FMA (`Mathri.Tan.F32.NoFma.Rat`), whose quotient is off by up to `κ` more.

`tanRedG_spec` (and its instance `tanRed_spec`) gives `r` within `εred` relative of
`ρ = x - k·π/2`, with `δ ≤ |ρ| ≤ B0`, from facts
about the constants and the distance `δ` from binary32 values to nonzero multiples of π/2. It is
`Mathri.Sin.sinCW_spec`'s reduction with π/2 for π: the first step is exact because `|x| ≥ 1/2`
when `k ≠ 0` (a multiple of `2^-24`), `P1` is a multiple of `2^-23` and `|x - k·P1| < 1`.
-/
module

public import Mathri.Sin.F32.CW
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Tan

open Mathri.F32 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The reduced argument, for the quotient word `tf x` and the step `st kf P acc`. -/
def tanRedG (tf : Binary32 → Binary32) (st : Binary32 → Binary32 → Binary32 → Binary32)
    (SH NP1 NP2 NP3 x : Binary32) : Binary32 :=
  st (tf x - SH) NP3 (st (tf x - SH) NP2 (st (tf x - SH) NP1 x))

/-- The reduced argument, with FMA. -/
def tanRed (IP SH NP1 NP2 NP3 x : Binary32) : Binary32 :=
  tanRedG (fun x => ExecFloat.Binary.fma x IP SH) ExecFloat.Binary.fma SH NP1 NP2 NP3 x

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem tanRedG_spec
    {tf : Binary32 → Binary32} {st : Binary32 → Binary32 → Binary32 → Binary32}
    {SH NP1 NP2 NP3 : Binary32} {ip p1 p2 p3 M B0 δ τ2 τ εred κ : ℝ} {m1 Kmax : ℤ}
    (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 NP2) (hP3f : Fin32 NP3)
    (hSH : val SH = 12582912) (hκ : 0 ≤ κ) (hκ2 : κ < 1 / 2)
    (htf : ∀ x : Binary32, Fin32 x → |val x| ≤ M → Fin32 (tf x) ∧ ∃ n : ℤ, val (tf x) = n ∧
      |(n : ℝ) - (val x * ip + 12582912)| ≤ 1 / 2 + κ ∧ 8388608 ≤ n ∧ n < 16777216)
    (hst : ∀ (k : ℤ) (kf b c : Binary32), val kf = k → |k| ≤ Kmax →
      (b = NP1 ∨ b = NP2 ∨ b = NP3) → Fin32 kf → Fin32 b → Fin32 c →
      |val kf * val b + val c| ≤ 2 ^ (127 : ℤ) →
      Fin32 (st kf b c) ∧ val (st kf b c) = Model.roundAt fmt (val kf * val b + val c))
    (hP1 : val NP1 = -p1) (hP2 : val NP2 = -p2) (hP3 : val NP3 = -p3)
    (hm1 : p1 = m1 * 2 ^ (-23 : ℤ))
    (hdist : ∀ x : Binary32, Fin32 x → |val x| ≤ M → ∀ k : ℤ, k ≠ 0 → |k| ≤ Kmax →
      δ ≤ |val x - k * (Real.pi / 2)|)
    (hip1 : |ip| ≤ 1 - 2 * κ) (hKmax : M * |ip| + (1 / 2 + κ) ≤ Kmax)
    (hB0 : Real.pi / 2 * (1 / 2 + κ + M * |2 / Real.pi - ip|) ≤ B0)
    (h1 : B0 + Kmax * |Real.pi / 2 - p1| < 1)
    (hτ2 : |Real.pi / 2 - p1 - p2| ≤ τ2) (hKτ2 : Kmax * τ2 ≤ 1)
    (hτ : |Real.pi / 2 - p1 - p2 - p3| ≤ τ) (hKτ : Kmax * τ ≤ 1)
    (hδ : 0 < δ)
    (hεred : u * (2 + u) + ((1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η) / δ ≤ εred)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) (hxδ : δ ≤ |val x|) :
    Fin32 (tanRedG tf st SH NP1 NP2 NP3 x) ∧
      ∃ k : ℤ, (ExecFloat.Binary.toNatBits (tf x) : ℤ) % 2 = k % 2 ∧
        δ ≤ |val x - k * (Real.pi / 2)| ∧ |val x - k * (Real.pi / 2)| ≤ B0 ∧
        |val (tanRedG tf st SH NP1 NP2 NP3 x) - (val x - k * (Real.pi / 2))| ≤
          εred * |val x - k * (Real.pi / 2)| := by
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hτ
  have hτ20 : 0 ≤ τ2 := (abs_nonneg _).trans hτ2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hK0 : (0 : ℝ) ≤ Kmax := by linarith [mul_nonneg hM0 (abs_nonneg ip)]
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hπ0 : 0 < Real.pi / 2 := by have := Real.pi_pos; linarith only [this]
  unfold tanRedG
  -- the quotient `k`
  obtain ⟨htf, n, hn, hnz, hnlo, hnhi⟩ := htf x hx hM
  have hpar := toNatBits_mod_two _ htf n hn hnlo hnhi
  generalize tf x = t at htf hn hpar ⊢
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k + 12582912 := ⟨n - 12582912, by ring⟩
  push_cast at hnz hn
  have hk : |val x * ip - k| ≤ 1 / 2 + κ := by
    rw [abs_le] at hnz ⊢; constructor <;> linarith [hnz.1, hnz.2]
  have hkr1 : (-4194304 : ℝ) ≤ k := by exact_mod_cast (by omega : (-4194304 : ℤ) ≤ k)
  have hkr2 : (k : ℝ) < 4194304 := by exact_mod_cast (by omega : k < (4194304 : ℤ))
  have hkx : |(k : ℝ)| ≤ |val x * ip| + (1 / 2 + κ) := by
    have := abs_sub_abs_le_abs_sub (k : ℝ) (val x * ip)
    rw [abs_sub_comm] at this; linarith only [hk, this]
  have hkK : |(k : ℝ)| ≤ Kmax := by
    have : |val x * ip| ≤ M * |ip| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
    linarith only [hKmax, hkx, this]
  have hkKi : |k| ≤ Kmax := by exact_mod_cast hkK
  -- `kf = t - 1.5·2^23 = k` exactly
  have hkfin : Fin32 (t - SH) := sub_fin htf hSHf (by
    rw [hn, hSH, two_127, abs_le]; constructor <;> linarith only [hkr1, hkr2])
  have hkf : val (t - SH) = k := by
    have hk24 : |k| < 2 ^ 24 := by
      rw [abs_lt]; constructor <;> omega
    rw [sub_exact hkfin (by rw [hn, hSH]; simpa using onGrid_of_int k 0 hk24 (by norm_num)),
      hn, hSH]
    ring
  generalize t - SH = kf at hkfin hkf ⊢
  -- the exact reduced argument `ρ = x - k·π/2`
  have hρB0 : |val x - k * (Real.pi / 2)| ≤ B0 := by
    have e : val x - k * (Real.pi / 2) =
        Real.pi / 2 * ((val x * ip - k) + val x * (2 / Real.pi - ip)) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos hπ0]
    refine le_trans ?_ hB0
    apply mul_le_mul_of_nonneg_left _ hπ0.le
    refine (abs_add_le _ _).trans (add_le_add hk ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  -- first Cody–Waite step, exact: `r1 = x - k·p1`
  have hxkp1 : |val x - k * p1| < 1 := by
    have e : val x - k * p1 = (val x - k * (Real.pi / 2)) + k * (Real.pi / 2 - p1) := by ring
    rw [e]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add hρB0 ?_)) h1
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hkK (abs_nonneg _)
  have hs1 := hst k kf NP1 x hkf hkKi (Or.inl rfl) hkfin hP1f hx (by
    rw [hkf, hP1, show (k : ℝ) * -p1 + val x = val x - k * p1 by ring, two_127]
    linarith [abs_le.mp hxkp1.le])
  have hr1fin : Fin32 (st kf NP1 x) := hs1.1
  have hg1 : OnGrid (val x - k * p1) := by
    by_cases hk0 : k = 0
    · simpa [hk0] using onGrid_val hx
    -- `|x| ≥ 1/2`, so `x` is a multiple of `2^-24`; `p1` is one of `2^-23`
    have hx1 : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      rw [abs_mul] at hkx
      have h3 : |val x| * |ip| ≤ |val x| * (1 - 2 * κ) :=
        mul_le_mul_of_nonneg_left hip1 (abs_nonneg _)
      rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
      by_contra hlt
      have h4 : |val x| * (1 - 2 * κ) < 1 / 2 * (1 - 2 * κ) :=
        mul_lt_mul_of_pos_right (not_le.1 hlt) (by linarith only [hκ2])
      linarith only [hk1, hkx, h3, h4]
    obtain ⟨mx, hmx⟩ := exists_int_of_le (onGrid_val hx) (-1) hx1
    have e : val x - k * p1 = ((mx - 2 * k * m1 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
      rw [hmx, hm1]; push_cast
      rw [show (-23 : ℤ) = 1 + (-24) by norm_num, zpow_add₀ (by norm_num)]
      norm_num; ring
    rw [e]
    apply onGrid_of_int _ _ _ (by norm_num)
    have : |((mx - 2 * k * m1 : ℤ) : ℝ)| * 2 ^ (-24 : ℤ) < 1 := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-24 : ℤ)), ← abs_mul, ← e]
      exact hxkp1
    have h24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 16777216 := by norm_num
    rw [h24] at this
    have : |((mx - 2 * k * m1 : ℤ) : ℝ)| < 16777216 := by linarith only [this]
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have hr1 : val (st kf NP1 x) = val x - k * p1 := by
    rw [hs1.2, hkf, hP1, show (k : ℝ) * -p1 + val x = val x - k * p1 by ring]
    exact roundAt_of_onGrid hg1
  generalize st kf NP1 x = r1 at hr1fin hr1 ⊢
  -- second Cody–Waite step: one rounding, against `ρ`
  have hδρ : δ ≤ |val x - k * (Real.pi / 2)| := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp only [Int.cast_zero, zero_mul, sub_zero]; exact hxδ
    · exact hdist x hx hM k hk0 hkKi
  generalize hρ : val x - k * (Real.pi / 2) = ρ at hρB0 hδρ
  have hz2 : |(k : ℝ) * -p2 + val r1 - ρ| ≤ Kmax * τ2 := by
    rw [hr1, ← hρ, show (k : ℝ) * -p2 + (val x - k * p1) - (val x - k * (Real.pi / 2)) =
      k * (Real.pi / 2 - p1 - p2) by ring, abs_mul]
    exact mul_le_mul hkK hτ2 (abs_nonneg _) hK0
  have h4 : 0 ≤ (Kmax : ℝ) * |Real.pi / 2 - p1| := mul_nonneg hK0 (abs_nonneg _)
  have hs2 := hst k kf NP2 r1 hkf hkKi (Or.inr (Or.inl rfl)) hkfin hP2f hr1fin (by
    rw [hkf, hP2, two_127]
    have h1' := abs_sub_abs_le_abs_sub ((k : ℝ) * -p2 + val r1) ρ
    linarith only [h1', h1, h4, hz2, hKτ2, hρB0])
  have hr2fin : Fin32 (st kf NP2 r1) := hs2.1
  have hr2err : |val (st kf NP2 r1) - (val kf * val NP2 + val r1)| ≤
      u * |val kf * val NP2 + val r1| + η := by
    rw [hs2.2]; exact round_err _
  rw [hkf, hP2] at hr2err
  generalize st kf NP2 r1 = r2 at hr2fin hr2err ⊢
  -- third Cody–Waite step: one more rounding
  have hz3 : |(k : ℝ) * -p3 + val r2 - ρ| ≤ u * |ρ| + (u * Kmax * τ2 + η) + Kmax * τ := by
    have e : (k : ℝ) * -p3 + val r2 - ρ =
        (val r2 - ((k : ℝ) * -p2 + val r1)) + k * (Real.pi / 2 - p1 - p2 - p3) := by
      rw [hr1, ← hρ]; ring
    have h7 : |(k : ℝ) * (Real.pi / 2 - p1 - p2 - p3)| ≤ Kmax * τ := by
      rw [abs_mul]; exact mul_le_mul hkK hτ (abs_nonneg _) hK0
    have h8 : |val r2 - ((k : ℝ) * -p2 + val r1)| ≤ u * (|ρ| + Kmax * τ2) + η := by
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * -p2 + val r1) ρ
      have h5 : |(k : ℝ) * -p2 + val r1| ≤ |ρ| + Kmax * τ2 := by linarith only [hz2, this]
      exact hr2err.trans (by gcongr)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    exact (add_le_add h8 h7).trans_eq (by ring)
  have hs3 := hst k kf NP3 r2 hkf hkKi (Or.inr (Or.inr rfl)) hkfin hP3f hr2fin (by
    rw [hkf, hP3, two_127]
    have h1' := abs_sub_abs_le_abs_sub ((k : ℝ) * -p3 + val r2) ρ
    have hu1 : u ≤ 1 := by unfold u; norm_num
    have h9 : u * |ρ| ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hu1 (abs_nonneg ρ)
      linarith only [this, hρB0, h1, h4]
    have h10 : u * Kmax * τ2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hK0 hτ20)
      linarith only [this, hKτ2]
    have hη1 : η ≤ 1 := by unfold η; norm_num
    linarith only [h1', hz3, hρB0, h1, h4, hKτ, hKτ2, h9, h10, hη1])
  have hrfin : Fin32 (st kf NP3 r2) := hs3.1
  have hrerr : |val (st kf NP3 r2) - (val kf * val NP3 + val r2)| ≤
      u * |val kf * val NP3 + val r2| + η := by
    rw [hs3.2]; exact round_err _
  rw [hkf, hP3] at hrerr
  generalize st kf NP3 r2 = r at hrfin hrerr ⊢
  refine ⟨hrfin, k, by omega, ?_⟩
  rw [hρ]
  refine ⟨hδρ, hρB0, ?_⟩
  set c := (1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η with hc
  have hr1' : |val r - ρ| ≤ u * (2 + u) * |ρ| + c := by
    have := abs_sub_abs_le_abs_sub ((k : ℝ) * -p3 + val r2) ρ
    calc |val r - ρ| ≤ |val r - ((k : ℝ) * -p3 + val r2)| + |(k : ℝ) * -p3 + val r2 - ρ| :=
          abs_sub_le _ _ _
      _ ≤ (u * |(k : ℝ) * -p3 + val r2| + η) + |(k : ℝ) * -p3 + val r2 - ρ| :=
          add_le_add hrerr (le_refl _)
      _ ≤ (u * (|ρ| + |(k : ℝ) * -p3 + val r2 - ρ|) + η) + |(k : ℝ) * -p3 + val r2 - ρ| := by
          gcongr; linarith only [this]
      _ = u * |ρ| + η + (1 + u) * |(k : ℝ) * -p3 + val r2 - ρ| := by ring
      _ ≤ u * |ρ| + η + (1 + u) * (u * |ρ| + (u * Kmax * τ2 + η) + Kmax * τ) := by
          gcongr
      _ = u * (2 + u) * |ρ| + c := by rw [hc]; ring
  have hc0 : 0 ≤ c := by rw [hc]; have := mul_nonneg hu0 hK0; positivity
  have h2' : c ≤ c / δ * |ρ| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hδρ hc0
  calc |val r - ρ| ≤ u * (2 + u) * |ρ| + c / δ * |ρ| := hr1'.trans (add_le_add (le_refl _) h2')
    _ = (u * (2 + u) + c / δ) * |ρ| := by ring
    _ ≤ εred * |ρ| := mul_le_mul_of_nonneg_right (by rw [hc] at *; exact hεred) (abs_nonneg _)


set_option maxRecDepth 4000 in
theorem tanRed_spec
    {IP SH NP1 NP2 NP3 : Binary32} {ip p1 p2 p3 M B0 δ τ2 τ εred : ℝ} {m1 Kmax : ℤ}
    (hIPf : Fin32 IP) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 NP2) (hP3f : Fin32 NP3)
    (hIP : val IP = ip) (hSH : val SH = 12582912)
    (hP1 : val NP1 = -p1) (hP2 : val NP2 = -p2) (hP3 : val NP3 = -p3)
    (hm1 : p1 = m1 * 2 ^ (-23 : ℤ))
    (hdist : ∀ x : Binary32, Fin32 x → |val x| ≤ M → ∀ k : ℤ, k ≠ 0 → |k| ≤ Kmax →
      δ ≤ |val x - k * (Real.pi / 2)|)
    (hMip : M * |ip| ≤ 2097152) (hip1 : |ip| ≤ 1) (hKmax : M * |ip| + 1 / 2 ≤ Kmax)
    (hB0 : Real.pi / 2 * (1 / 2 + M * |2 / Real.pi - ip|) ≤ B0)
    (h1 : B0 + Kmax * |Real.pi / 2 - p1| < 1)
    (hτ2 : |Real.pi / 2 - p1 - p2| ≤ τ2) (hKτ2 : Kmax * τ2 ≤ 1)
    (hτ : |Real.pi / 2 - p1 - p2 - p3| ≤ τ) (hKτ : Kmax * τ ≤ 1)
    (hδ : 0 < δ)
    (hεred : u * (2 + u) + ((1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η) / δ ≤ εred)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) (hxδ : δ ≤ |val x|) :
    Fin32 (ExecFloat.Binary.fma x IP SH) ∧ Fin32 (tanRed IP SH NP1 NP2 NP3 x) ∧
      ∃ k : ℤ, (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x IP SH) : ℤ) % 2 = k % 2 ∧
        δ ≤ |val x - k * (Real.pi / 2)| ∧ |val x - k * (Real.pi / 2)| ≤ B0 ∧
        |val (tanRed IP SH NP1 NP2 NP3 x) - (val x - k * (Real.pi / 2))| ≤
          εred * |val x - k * (Real.pi / 2)| := by
  have htf : ∀ x : Binary32, Fin32 x → |val x| ≤ M → Fin32 (ExecFloat.Binary.fma x IP SH) ∧
      ∃ n : ℤ, val (ExecFloat.Binary.fma x IP SH) = n ∧
        |(n : ℝ) - (val x * ip + 12582912)| ≤ 1 / 2 + 0 ∧ 8388608 ≤ n ∧ n < 16777216 := by
    intro y hy hyM
    have hsmall : |val y * val IP| ≤ 2097152 := by
      rw [abs_mul, hIP]
      exact (mul_le_mul_of_nonneg_right hyM (abs_nonneg ip)).trans hMip
    obtain ⟨htf, n, hn, hnz, hnlo, hnhi⟩ := shift_round_c (c := 0) (by norm_num) hy hIPf hSHf
      (by rw [hSH]; norm_num) hsmall
    simp only [Nat.cast_zero, add_zero] at hnz
    rw [hIP] at hnz
    rw [add_zero]
    exact ⟨htf, n, hn, hnz, hnlo, hnhi⟩
  refine ⟨(htf x hx hM).1, ?_⟩
  exact tanRedG_spec hSHf hP1f hP2f hP3f hSH (κ := 0) le_rfl (by norm_num) htf
    (fun _ kf b c _ _ _ hkf hb hc hr =>
      have h : Fin32 (ExecFloat.Binary.fma kf b c) := fma_fin hkf hb hc hr
      ⟨h, fma_val h⟩)
    hP1 hP2 hP3 hm1 hdist (by rw [mul_zero, sub_zero]; exact hip1) (by rw [add_zero]; exact hKmax)
    (by rw [add_zero]; exact hB0) h1 hτ2 hKτ2 hτ hKτ hδ hεred x hx hM hxδ

end Mathri.Tan
