/-
`cos` on binary32 for `|x| ≤ M`: reduction modulo π centred on the zeros of `cos`, by the
three-constant Cody–Waite of `Mathri.Sin.F32.CW` with halved constants, then the odd kernel of
`sin`, as in `sin`'s programs `p3` and `p5`.

    v  = fma(x, 1/π, 1/2)
    t  = v + 0x1.8p23                      -- j = t - 0x1.8p23 is round(x/π + 1/2), t's low bit its parity
    kf = t - 0x1.8p23                      -- exact
    mf = fma(kf, 2, -1)                    -- m = 2j - 1, odd, exact
    r  = fma(mf, -Q3, fma(mf, -Q2, fma(mf, -Q1, x)))   -- Q = P/2; the innermost FMA is exact for |x| ≥ 1
    y  = K(r)
    return y with its sign flipped when t's word is odd

`x = ρ + mπ/2` with `m = 2j - 1`, so `cos x = (-1)^j sin ρ`: the zeros of `cos` are those of `sin ρ`,
where the odd kernel keeps its relative error. Below 1 the first FMA may round, but then `m = ±1`
and `|ρ| > 1/2`, so its error is relative too (`ε1`). `cosCW_spec` proves the relative error from
facts about the constants, the kernel's relative error on `[rlo, B]` and the distance `δ` from
binary32 values to odd multiples of π/2.
-/
module

public import Mathri.Sin.F32.CW
public import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- A finite `y = RN(z)` with `z` near `1.5·2^23` is the nearest integer to `z`, of the binade
`[2^23, 2^24)`. -/
private theorem round_int23 {z : ℝ} (hzlo : 10485760 ≤ z) (hzhi : z ≤ 14680065) {y : Binary32}
    (hy : Fin32 y) (hval : val y = Model.roundAt fmt z) :
    ∃ n : ℤ, val y = n ∧ |(n : ℝ) - z| ≤ 1 / 2 ∧ 8388608 ≤ n ∧ n < 16777216 := by
  obtain ⟨n0, hn0a, hn0b⟩ : ∃ n0 : ℤ, (n0 : ℝ) ≤ z + 1 / 2 ∧ z + 1 / 2 < n0 + 1 :=
    ⟨⌊z + 1 / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have hn0g : OnGrid (n0 : ℝ) := by
    have h1 : (n0 : ℝ) < 16777216 := by linarith only [hzhi, hn0a]
    have h2 : (0 : ℝ) < n0 := by linarith only [hzlo, hn0b]
    have h3 : |n0| < 2 ^ 24 := by
      rw [abs_lt]; constructor
      · have : (0 : ℤ) < n0 := by exact_mod_cast h2
        linarith only [this]
      · have : n0 < (16777216 : ℤ) := by exact_mod_cast h1
        norm_num; exact this
    simpa using onGrid_of_int n0 0 h3 (by norm_num)
  have hnear : |val y - z| ≤ 1 / 2 := by
    rw [hval]
    refine (Model.abs_roundAt_sub_le_abs_sub fmt ((onGrid_iff _).2 hn0g) z).trans ?_
    rw [abs_le]; constructor <;> linarith only [hn0b, hn0a]
  have hnear' := abs_le.mp hnear
  have hge : (2 : ℝ) ^ (23 : ℤ) ≤ |val y| := by
    rw [abs_of_pos (by linarith only [hzlo, hnear'])]; norm_num; linarith only [hzlo, hnear']
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hy) 23 hge
  norm_num at hn
  rw [hn] at hnear'
  refine ⟨n, hn, by rw [← hn]; exact hnear, ?_, ?_⟩
  · have : (8388608 : ℝ) ≤ n := by linarith only [hzlo, hnear']
    exact_mod_cast this
  · have : (n : ℝ) < 16777216 := by linarith only [hzhi, hnear']
    exact_mod_cast this

/-- The program, as a function of its constants and its kernel. -/
def cosCWF (IP H SH TWO NONE NQ1 NQ2 NQ3 : Binary32) (K : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  flipSign
    (K (ExecFloat.Binary.fma
      (ExecFloat.Binary.fma (ExecFloat.Binary.fma x IP H + SH - SH) TWO NONE) NQ3
      (ExecFloat.Binary.fma
        (ExecFloat.Binary.fma (ExecFloat.Binary.fma x IP H + SH - SH) TWO NONE) NQ2
        (ExecFloat.Binary.fma
          (ExecFloat.Binary.fma (ExecFloat.Binary.fma x IP H + SH - SH) TWO NONE) NQ1 x))))
    (ExecFloat.Binary.fma x IP H + SH)

/-- The program with the quotient `tv x ≈ x·ip + 1/2` and the steps `st`: `cosCWF` is the instance
with FMA. -/
def cosCWG (tv : Binary32 → Binary32) (st : Binary32 → Binary32 → Binary32 → Binary32)
    (SH TWO NONE NQ1 NQ2 NQ3 : Binary32) (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  flipSign
    (K (st (st (tv x + SH - SH) TWO NONE) NQ3
      (st (st (tv x + SH - SH) TWO NONE) NQ2
        (st (st (tv x + SH - SH) TWO NONE) NQ1 x))))
    (tv x + SH)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cosCWG_spec
    {tv : Binary32 → Binary32} {st : Binary32 → Binary32 → Binary32 → Binary32}
    {SH TWO NONE NQ1 NQ2 NQ3 : Binary32} {K : Binary32 → Binary32}
    {ip q1 q2 q3 M B0 B rlo δ τ1 τ2 τ ev εk εred Lmin ε : ℝ} {m1 Kmax : ℤ}
    (hSHf : Fin32 SH) (hTWOf : Fin32 TWO) (hNONEf : Fin32 NONE)
    (hQ1f : Fin32 NQ1) (hQ2f : Fin32 NQ2) (hQ3f : Fin32 NQ3)
    (htv : ∀ y : Binary32, Fin32 y → |val y| ≤ M →
      Fin32 (tv y) ∧ |val (tv y) - (val y * ip + 1 / 2)| ≤ ev)
    (hst : ∀ (n : ℤ) (a b c : Binary32), val a = n → |n| ≤ Kmax →
      (b = TWO ∨ b = NQ1 ∨ b = NQ2 ∨ b = NQ3) → Fin32 a → Fin32 b → Fin32 c →
      |val a * val b + val c| ≤ 2 ^ (127 : ℤ) →
      Fin32 (st a b c) ∧ val (st a b c) = Model.roundAt fmt (val a * val b + val c))
    (hSH : val SH = 12582912) (hTWO : val TWO = 2)
    (hNONE : val NONE = -1)
    (hQ1 : val NQ1 = -q1) (hQ2 : val NQ2 = -q2) (hQ3 : val NQ3 = -q3) (hm1 : q1 = m1 * 2 ^ (-23 : ℤ))
    (hK : ∀ r, Fin32 r → rlo ≤ |val r| → |val r| ≤ B →
      Fin32 (K r) ∧ |val (K r) - Real.sin (val r)| ≤ εk * |Real.sin (val r)|)
    (hdist : ∀ x : Binary32, Fin32 x → |val x| ≤ M → ∀ m : ℤ, m % 2 = 1 → |m| ≤ Kmax →
      δ ≤ |val x - m * (Real.pi / 2)|)
    (hMip : M * |ip| ≤ 1048576) (hip2 : |ip| ≤ 1 / 2)
    (hev : u * (M * |ip| + 1 / 2) + η ≤ ev) (hev4 : ev ≤ 1 / 4)
    (hKmax : 2 * (M * |ip|) + 1 + 2 * ev ≤ Kmax) (hK24 : Kmax < 2 ^ 23)
    (hB0 : Real.pi * (1 / 2 + ev + M * |1 / Real.pi - ip|) ≤ B0)
    (h2 : B0 + Kmax * τ1 < 2) (hτ1 : |Real.pi / 2 - q1| ≤ τ1) (hτ11 : τ1 ≤ 1 / 4)
    (hτ2 : |Real.pi / 2 - q1 - q2| ≤ τ2) (hKτ2 : Kmax * τ2 ≤ 1)
    (hτ : |Real.pi / 2 - q1 - q2 - q3| ≤ τ) (hKτ : Kmax * τ ≤ 1)
    (hδ : 0 < δ)
    (hεred : u * (2 + u) + (u + 2 * (u * τ1 + η)) * (1 + u) ^ 2 +
      ((1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η) / δ ≤ εred)
    (hrlo : rlo ≤ δ * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hL : ∀ t ∈ Set.Icc 0 (B0 ^ 2), Lmin ≤ sinL t) (hLmin : 0 < Lmin) (hεk : 0 ≤ εk)
    (hmain : εk + (1 + εk) * εred / Lmin ≤ ε)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    Fin32 (cosCWG tv st SH TWO NONE NQ1 NQ2 NQ3 K x) ∧
      |val (cosCWG tv st SH TWO NONE NQ1 NQ2 NQ3 K x) - Real.cos (val x)| ≤
        ε * |Real.cos (val x)| := by
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hu1 : u ≤ 1 / 2 ^ 24 := by unfold u; norm_num
  have hη1 : η ≤ 1 / 2 ^ 150 := by unfold η; norm_num
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hτ
  have hτ10 : 0 ≤ τ1 := (abs_nonneg _).trans hτ1
  have hτ20 : 0 ≤ τ2 := (abs_nonneg _).trans hτ2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hMip0 : 0 ≤ M * |ip| := mul_nonneg hM0 (abs_nonneg _)
  have hev0 : 0 ≤ ev := le_trans (by positivity) hev
  have hK0 : (0 : ℝ) ≤ Kmax := by linarith only [hKmax, hMip0, hev0]
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hεred0 : 0 ≤ εred := le_trans (by positivity) hεred
  unfold cosCWG
  -- `v = x·ip + 1/2`, up to `ev`
  have hxip : |val x * ip| ≤ M * |ip| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM (abs_nonneg ip)
  obtain ⟨hvf, hv⟩ := htv x hx hM
  generalize tv x = v at hvf hv ⊢
  have hv' := abs_le.mp hv
  have hxip' := abs_le.mp hxip
  -- `t = v + 1.5·2^23`, rounded to the nearest integer `j + 1.5·2^23`
  have htf : Fin32 (v + SH) := add_fin hvf hSHf (by
    rw [hSH, two_127, abs_le]; constructor <;> linarith only [hev, hev4, hv', hxip'])
  obtain ⟨n, hn, hnz, hnlo, hnhi⟩ :=
    round_int23 (z := val v + 12582912) (by linarith only [hMip, hev4, hv', hxip']) (by linarith only [hMip, hev4, hv', hxip']) htf (by rw [add_val htf, hSH])
  generalize v + SH = t at htf hn ⊢
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j + 12582912 := ⟨n - 12582912, by ring⟩
  push_cast at hnz hn
  have hj : |(j : ℝ) - (val x * ip + 1 / 2)| ≤ 1 / 2 + ev := by
    have := abs_le.mp hnz
    rw [abs_le]; constructor <;> linarith only [hv', this]
  have hj' := abs_le.mp hj
  -- `kf = t - 1.5·2^23 = j` exactly
  have hkfin : Fin32 (t - SH) := sub_fin htf hSHf (by
    rw [hn, hSH, two_127, abs_le]; constructor <;> linarith only [hev, hev4, hxip', hj'])
  have hkf : val (t - SH) = j := by
    have hj24 : |j| < 2 ^ 24 := by rw [abs_lt]; constructor <;> omega
    rw [sub_exact hkfin (by rw [hn, hSH]; simpa using onGrid_of_int j 0 hj24 (by norm_num)),
      hn, hSH]
    ring
  generalize t - SH = kf at hkfin hkf ⊢
  -- `mf = 2j - 1` exactly
  set m : ℤ := 2 * j - 1 with hm
  have hmodd : m % 2 = 1 := by omega
  have hmr : (m : ℝ) = 2 * j - 1 := by rw [hm]; push_cast; ring
  have hmK : |(m : ℝ)| ≤ Kmax := by
    rw [hmr, abs_le]; constructor <;> linarith only [hKmax, hxip', hj']
  have hmKi : |m| ≤ Kmax := by exact_mod_cast hmK
  have hm24 : |m| < 2 ^ 24 := by
    omega
  have hjK : |j| ≤ Kmax := by
    rw [abs_le] at hmKi ⊢; omega
  have hmfs := hst j kf TWO NONE hkf hjK (Or.inl rfl) hkfin hTWOf hNONEf (by
    rw [hkf, hTWO, hNONE, show (j : ℝ) * 2 + -1 = m by rw [hmr]; ring, two_127]
    have : (m : ℝ) ≤ |(m : ℝ)| := le_abs_self _
    have : -(m : ℝ) ≤ |(m : ℝ)| := neg_le_abs _
    rw [abs_le]; constructor <;> linarith only [hev, hev4, hxip', hj', hmr])
  have hmfin := hmfs.1
  have hmf : val (st kf TWO NONE) = m := by
    rw [hmfs.2, hkf, hTWO, hNONE, show (j : ℝ) * 2 + -1 = m by rw [hmr]; ring]
    exact roundAt_of_onGrid (by simpa using onGrid_of_int m 0 hm24 (by norm_num))
  generalize st kf TWO NONE = mf at hmfin hmf ⊢
  -- the exact reduced argument `ρ = x - mπ/2`
  have hρB0 : |val x - m * (Real.pi / 2)| ≤ B0 := by
    have e : val x - m * (Real.pi / 2) =
        Real.pi * (((val x * ip + 1 / 2) - j) + val x * (1 / Real.pi - ip)) := by
      rw [hmr]; field_simp; ring
    rw [e, abs_mul, abs_of_pos hπ0]
    refine le_trans ?_ hB0
    apply mul_le_mul_of_nonneg_left _ hπ0.le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_sub_comm]; linarith only [hj]
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  generalize hρ : val x - m * (Real.pi / 2) = ρ at hρB0
  have hδρ : δ ≤ |ρ| := by rw [← hρ]; exact hdist x hx hM m hmodd hmKi
  obtain ⟨ε1, hε1⟩ : ∃ e : ℝ, e = u + 2 * (u * τ1 + η) := ⟨_, rfl⟩
  have hε10 : 0 ≤ ε1 := by rw [hε1]; positivity
  -- first Cody–Waite step: exact for `|x| ≥ 1`, one relative rounding below
  have hxmq1 : |val x - m * q1| < 2 := by
    have e : val x - m * q1 = ρ + m * (Real.pi / 2 - q1) := by rw [← hρ]; ring
    rw [e]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add hρB0 ?_)) h2
    rw [abs_mul]; exact mul_le_mul hmK hτ1 (abs_nonneg _) hK0
  have hs1 := hst m mf NQ1 x hmf hmKi (Or.inr (Or.inl rfl)) hmfin hQ1f hx (by
    rw [hmf, hQ1, show (m : ℝ) * -q1 + val x = val x - m * q1 by ring, two_127]
    linarith [abs_le.mp hxmq1.le])
  have hr1fin := hs1.1
  have hr1 : |val (st mf NQ1 x) - (val x - m * q1)| ≤ ε1 * |ρ| := by
    have hz : val mf * val NQ1 + val x = val x - m * q1 := by rw [hmf, hQ1]; ring
    by_cases hx1 : (2 : ℝ) ^ (0 : ℤ) ≤ |val x|
    · -- `x` is a multiple of `2^-23`, and so is `q1`
      obtain ⟨mx, hmx⟩ := exists_int_of_le (onGrid_val hx) 0 hx1
      have e : val x - m * q1 = ((mx - m * m1 : ℤ) : ℝ) * 2 ^ (-23 : ℤ) := by
        rw [hmx, hm1]; push_cast; norm_num; ring
      have hg : OnGrid (val x - m * q1) := by
        rw [e]
        apply onGrid_of_int _ _ _ (by norm_num)
        have : |((mx - m * m1 : ℤ) : ℝ)| * 2 ^ (-23 : ℤ) < 2 := by
          rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-23 : ℤ)), ← abs_mul, ← e]
          exact hxmq1
        have h23 : (2 : ℝ) ^ (-23 : ℤ) = 1 / 8388608 := by norm_num
        rw [h23] at this
        have : |((mx - m * m1 : ℤ) : ℝ)| < 16777216 := by linarith only [this]
        rw [← Int.cast_abs] at this
        exact_mod_cast this
      rw [hs1.2, hz, roundAt_of_onGrid hg, sub_self, abs_zero]
      exact mul_nonneg hε10 (abs_nonneg _)
    · -- `|x| < 1`: `j ∈ {0, 1}`, `m = ±1`, `|ρ| > 1/2`
      push Not at hx1
      rw [zpow_zero] at hx1
      have hx1' := abs_lt.mp hx1
      have hipx : |val x * ip| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |val x| * |ip| ≤ 1 * (1 / 2) := mul_le_mul hx1.le hip2 (abs_nonneg _) (by norm_num)
          _ = 1 / 2 := by ring
      have hipx' := abs_le.mp hipx
      have hj0 : 0 ≤ j := by
        have : (-1 : ℝ) < j := by linarith only [hev4, hj', hipx']
        have : (-1 : ℤ) < j := by exact_mod_cast this
        omega
      have hj1 : j ≤ 1 := by
        have : (j : ℝ) < 2 := by linarith only [hev4, hj', hipx']
        have : j < (2 : ℤ) := by exact_mod_cast this
        omega
      have hm1' : |(m : ℝ)| = 1 := by
        rcases (show j = 0 ∨ j = 1 by omega) with h | h <;> simp [hm, h]
      have hρ12 : 1 / 2 ≤ |ρ| := by
        have : |(m : ℝ)| * (Real.pi / 2) ≤ |val x| + |ρ| := by
          rw [← abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2), ← abs_mul]
          have e : (m : ℝ) * (Real.pi / 2) = val x - ρ := by rw [← hρ]; ring
          rw [e]; exact abs_sub _ _
        rw [hm1', one_mul] at this
        linarith [Real.pi_gt_three]
      have herr : |val (st mf NQ1 x) - (val mf * val NQ1 + val x)| ≤
          u * |val mf * val NQ1 + val x| + η := by rw [hs1.2]; exact round_err _
      rw [hz] at herr
      have hxq : |val x - m * q1| ≤ |ρ| + τ1 := by
        have e : val x - m * q1 = ρ + m * (Real.pi / 2 - q1) := by rw [← hρ]; ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add (le_refl _) ?_)
        rw [abs_mul, hm1', one_mul]; exact hτ1
      calc _ ≤ u * |val x - m * q1| + η := herr
        _ ≤ u * (|ρ| + τ1) + η := by gcongr
        _ = u * |ρ| + (u * τ1 + η) := by ring
        _ ≤ u * |ρ| + (u * τ1 + η) * (2 * |ρ|) := by
            have hp : 0 ≤ u * τ1 + η := by positivity
            have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * |ρ| by linarith only [hρ12]) hp
            linarith only [this]
        _ = ε1 * |ρ| := by rw [hε1]; ring
  generalize st mf NQ1 x = r1 at hr1fin hr1 ⊢
  -- second Cody–Waite step: one rounding
  have hz2 : |(m : ℝ) * -q2 + val r1 - ρ| ≤ Kmax * τ2 + ε1 * |ρ| := by
    have e : (m : ℝ) * -q2 + val r1 - ρ =
        (val r1 - (val x - m * q1)) + m * (Real.pi / 2 - q1 - q2) := by rw [← hρ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : |(m : ℝ) * (Real.pi / 2 - q1 - q2)| ≤ Kmax * τ2 := by
      rw [abs_mul]; exact mul_le_mul hmK hτ2 (abs_nonneg _) hK0
    linarith only [hr1, this]
  have hε1s : ε1 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hτ11 hu0
    rw [hε1]; lin
  have hs2 := hst m mf NQ2 r1 hmf hmKi (Or.inr (Or.inr (Or.inl rfl))) hmfin hQ2f hr1fin (by
    rw [hmf, hQ2, two_127]
    have h1 := abs_sub_abs_le_abs_sub ((m : ℝ) * -q2 + val r1) ρ
    have : ε1 * |ρ| ≤ 1 * |ρ| := mul_le_mul_of_nonneg_right hε1s (abs_nonneg _)
    linarith only [h1, h2, hz2, hKτ2, hρB0, this, mul_nonneg hK0 hτ10])
  have hr2fin := hs2.1
  have hr2err : |val (st mf NQ2 r1) - (val mf * val NQ2 + val r1)| ≤
      u * |val mf * val NQ2 + val r1| + η := by rw [hs2.2]; exact round_err _
  rw [hmf, hQ2] at hr2err
  generalize st mf NQ2 r1 = r2 at hr2fin hr2err ⊢
  -- third Cody–Waite step: one more rounding
  have hz3 : |(m : ℝ) * -q3 + val r2 - ρ| ≤
      (u * (1 + ε1) + ε1) * |ρ| + (u * Kmax * τ2 + η) + Kmax * τ := by
    have e : (m : ℝ) * -q3 + val r2 - ρ =
        (val r2 - ((m : ℝ) * -q2 + val r1)) + (val r1 - (val x - m * q1)) +
          m * (Real.pi / 2 - q1 - q2 - q3) := by rw [← hρ]; ring
    have h7 : |(m : ℝ) * (Real.pi / 2 - q1 - q2 - q3)| ≤ Kmax * τ := by
      rw [abs_mul]; exact mul_le_mul hmK hτ (abs_nonneg _) hK0
    have h8 : |val r2 - ((m : ℝ) * -q2 + val r1)| ≤ u * ((1 + ε1) * |ρ| + Kmax * τ2) + η := by
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * -q2 + val r1) ρ
      have h5 : |(m : ℝ) * -q2 + val r1| ≤ (1 + ε1) * |ρ| + Kmax * τ2 := by linarith only [hz2, this]
      exact hr2err.trans (by gcongr)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) h7).trans ?_
    linarith [h8, hr1]
  have hs3 := hst m mf NQ3 r2 hmf hmKi (Or.inr (Or.inr (Or.inr rfl))) hmfin hQ3f hr2fin (by
    rw [hmf, hQ3, two_127]
    have h1 := abs_sub_abs_le_abs_sub ((m : ℝ) * -q3 + val r2) ρ
    have hρ2 : |ρ| ≤ 2 := by have := mul_nonneg hK0 hτ10; lin
    have hc2 : u * (1 + ε1) + ε1 ≤ 2 := by
      have := mul_le_mul_of_nonneg_left (show 1 + ε1 ≤ 2 by linarith only [hε1s]) hu0
      lin
    have h9 : (u * (1 + ε1) + ε1) * |ρ| ≤ 2 * 2 :=
      mul_le_mul hc2 hρ2 (abs_nonneg _) (by norm_num)
    have h10 : u * Kmax * τ2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 by lin) (mul_nonneg hK0 hτ20)
      lin
    have h11 : |(m : ℝ) * -q3 + val r2| ≤ 2 + (4 + (1 + η) + 1) := by
      lin
    lin)
  have hrfin := hs3.1
  have hrerr : |val (st mf NQ3 r2) - (val mf * val NQ3 + val r2)| ≤
      u * |val mf * val NQ3 + val r2| + η := by rw [hs3.2]; exact round_err _
  rw [hmf, hQ3] at hrerr
  generalize st mf NQ3 r2 = r at hrfin hrerr ⊢
  -- relative error of the reduction
  have hred : |val r - ρ| ≤ εred * |ρ| := by
    set c := (1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η with hc
    have h1 : |val r - ρ| ≤ (u * (2 + u) + ε1 * (1 + u) ^ 2) * |ρ| + c := by
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * -q3 + val r2) ρ
      calc |val r - ρ| ≤ |val r - ((m : ℝ) * -q3 + val r2)| + |(m : ℝ) * -q3 + val r2 - ρ| :=
            abs_sub_le _ _ _
        _ ≤ (u * |(m : ℝ) * -q3 + val r2| + η) + |(m : ℝ) * -q3 + val r2 - ρ| :=
            add_le_add hrerr (le_refl _)
        _ ≤ (u * (|ρ| + |(m : ℝ) * -q3 + val r2 - ρ|) + η) + |(m : ℝ) * -q3 + val r2 - ρ| := by
            gcongr; linarith only [this]
        _ = u * |ρ| + η + (1 + u) * |(m : ℝ) * -q3 + val r2 - ρ| := by ring
        _ ≤ u * |ρ| + η + (1 + u) * ((u * (1 + ε1) + ε1) * |ρ| + (u * Kmax * τ2 + η) + Kmax * τ) := by
            gcongr
        _ = (u * (2 + u) + ε1 * (1 + u) ^ 2) * |ρ| + c := by rw [hc]; ring
    have hc0 : 0 ≤ c := by rw [hc]; have := mul_nonneg hu0 hK0; positivity
    have h2 : c ≤ c / δ * |ρ| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left hδρ hc0
    calc |val r - ρ| ≤ (u * (2 + u) + ε1 * (1 + u) ^ 2) * |ρ| + c / δ * |ρ| :=
          h1.trans (add_le_add (le_refl _) h2)
      _ = (u * (2 + u) + ε1 * (1 + u) ^ 2 + c / δ) * |ρ| := by ring
      _ ≤ εred * |ρ| := mul_le_mul_of_nonneg_right (by rw [hc, hε1]; exact hεred) (abs_nonneg _)
  obtain ⟨hyf, hyρ⟩ := kernel_finish hK hδ hεred0 hrlo hB hL hLmin hεk hmain hrfin hδρ hρB0 hred
  -- the sign: `cos x = (-1)^j sin ρ`, and the low bit of `t` is the parity of `j`
  have hpar := toNatBits_mod_two t htf (j + 12582912) (by rw [hn]; push_cast; ring)
    (by omega) (by omega)
  have hcx : Real.cos (val x) = (-1) ^ j * Real.sin ρ := by
    have e : val x = (ρ - Real.pi / 2) + j * Real.pi := by rw [← hρ, hmr]; ring
    rw [e, Real.cos_add_int_mul_pi, Real.cos_sub_pi_div_two]
  rw [flipSign_eq, hcx]
  rcases Int.emod_two_eq_zero_or_one j with hj2 | hj2
  · have hb : ¬ ExecFloat.Binary.toNatBits t % 2 = 1 := by omega
    have hpow : ((-1 : ℝ)) ^ j = 1 := Even.neg_one_zpow (Int.even_iff.2 hj2)
    simp only [hb, ite_false]
    rw [hpow, one_mul]
    exact ⟨hyf, hyρ⟩
  · have hb : ExecFloat.Binary.toNatBits t % 2 = 1 := by omega
    have hpow : ((-1 : ℝ)) ^ j = -1 := Odd.neg_one_zpow (Int.odd_iff.2 hj2)
    simp only [hb, ite_true]
    rw [hpow, neg_one_mul, val_neg hyf, abs_neg,
      show -val (K r) - -Real.sin ρ = -(val (K r) - Real.sin ρ) by ring, abs_neg]
    exact ⟨neg_fin hyf, hyρ⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- `cosCWG_spec` for the program with FMA: every step is one FMA. -/
theorem cosCW_spec

    {IP H SH TWO NONE NQ1 NQ2 NQ3 : Binary32} {K : Binary32 → Binary32}
    {ip q1 q2 q3 M B0 B rlo δ τ1 τ2 τ ev εk εred Lmin ε : ℝ} {m1 Kmax : ℤ}
    (hIPf : Fin32 IP) (hHf : Fin32 H) (hSHf : Fin32 SH) (hTWOf : Fin32 TWO) (hNONEf : Fin32 NONE)
    (hQ1f : Fin32 NQ1) (hQ2f : Fin32 NQ2) (hQ3f : Fin32 NQ3)
    (hIP : val IP = ip) (hH : val H = 1 / 2) (hSH : val SH = 12582912) (hTWO : val TWO = 2)
    (hNONE : val NONE = -1)
    (hQ1 : val NQ1 = -q1) (hQ2 : val NQ2 = -q2) (hQ3 : val NQ3 = -q3) (hm1 : q1 = m1 * 2 ^ (-23 : ℤ))
    (hK : ∀ r, Fin32 r → rlo ≤ |val r| → |val r| ≤ B →
      Fin32 (K r) ∧ |val (K r) - Real.sin (val r)| ≤ εk * |Real.sin (val r)|)
    (hdist : ∀ x : Binary32, Fin32 x → |val x| ≤ M → ∀ m : ℤ, m % 2 = 1 → |m| ≤ Kmax →
      δ ≤ |val x - m * (Real.pi / 2)|)
    (hMip : M * |ip| ≤ 1048576) (hip2 : |ip| ≤ 1 / 2)
    (hev : u * (M * |ip| + 1 / 2) + η ≤ ev) (hev4 : ev ≤ 1 / 4)
    (hKmax : 2 * (M * |ip|) + 1 + 2 * ev ≤ Kmax) (hK24 : Kmax < 2 ^ 23)
    (hB0 : Real.pi * (1 / 2 + ev + M * |1 / Real.pi - ip|) ≤ B0)
    (h2 : B0 + Kmax * τ1 < 2) (hτ1 : |Real.pi / 2 - q1| ≤ τ1) (hτ11 : τ1 ≤ 1 / 4)
    (hτ2 : |Real.pi / 2 - q1 - q2| ≤ τ2) (hKτ2 : Kmax * τ2 ≤ 1)
    (hτ : |Real.pi / 2 - q1 - q2 - q3| ≤ τ) (hKτ : Kmax * τ ≤ 1)
    (hδ : 0 < δ)
    (hεred : u * (2 + u) + (u + 2 * (u * τ1 + η)) * (1 + u) ^ 2 +
      ((1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η) / δ ≤ εred)
    (hrlo : rlo ≤ δ * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hL : ∀ t ∈ Set.Icc 0 (B0 ^ 2), Lmin ≤ sinL t) (hLmin : 0 < Lmin) (hεk : 0 ≤ εk)
    (hmain : εk + (1 + εk) * εred / Lmin ≤ ε)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    Fin32 (cosCWF IP H SH TWO NONE NQ1 NQ2 NQ3 K x) ∧
      |val (cosCWF IP H SH TWO NONE NQ1 NQ2 NQ3 K x) - Real.cos (val x)| ≤
        ε * |Real.cos (val x)| := by
  have e : cosCWF IP H SH TWO NONE NQ1 NQ2 NQ3 K x =
      cosCWG (fun y => ExecFloat.Binary.fma y IP H) (fun a b c => ExecFloat.Binary.fma a b c)
        SH TWO NONE NQ1 NQ2 NQ3 K x := rfl
  rw [e]
  refine cosCWG_spec (htv := ?_) (hst := ?_) hSHf hTWOf hNONEf hQ1f hQ2f hQ3f hSH hTWO hNONE hQ1 hQ2
    hQ3 hm1 hK hdist hMip hip2 hev hev4 hKmax hK24 hB0 h2 hτ1 hτ11 hτ2 hKτ2 hτ hKτ hδ hεred hrlo hB
    hL hLmin hεk hmain x hx hM
  · intro y hy hyM
    have hxip : |val y * ip| ≤ M * |ip| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hyM (abs_nonneg ip)
    have hvf : Fin32 (ExecFloat.Binary.fma y IP H) := fma_fin hy hIPf hHf (by
      rw [hIP, hH, two_127]
      have := abs_add_le (val y * ip) (1 / 2)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith only [hev, hev4, hxip, this])
    refine ⟨hvf, ?_⟩
    have h := fma_err hvf
    rw [hIP, hH] at h
    refine h.trans (le_trans ?_ hev)
    gcongr
    have := abs_add_le (val y * ip) (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith only [hxip, this]
  · intro n a b c _ _ _ hkff hbf hcf hr
    exact ⟨fma_fin hkff hbf hcf hr, fma_val (fma_fin hkff hbf hcf hr)⟩

end Mathri.Cos
