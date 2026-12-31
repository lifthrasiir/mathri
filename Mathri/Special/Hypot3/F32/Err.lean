/-
The errors of the kernel of `hypot3f`: the sum of the three exact squares, rounded twice (`sum_spec`), and its root
(`root_err`), and the squares sorted (`Sq`, `max_spec`, `min_spec`).
-/
module

public import Mathri.Special.Hypot3.F32.Fn
import Mathri.Special.Cathetus.F32.Words
import Mathri.Special.F32.RootRound
import Mathri.Special.F64.RootScale
public import Mathri.Hypot.F32.Err
import Mathri.Hypot.F32.CR.Spec
import Mathri.F64.FastSum
import Mathri.F64.Next
import Mathri.F64.Sign
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.Hypot3.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Hypot.F32
open Mathri.Special.Hypot3
open Mathri.Hypot (IsInf32 ovf32)
open Mathri.F32 (inf32 zero32)
open Mathri.Special.Cathetus.F32 (wAbs_toNat fin_iff_wAbs inf_iff_wAbs nan_wAbs)

set_option exponentiation.threshold 2000

/-- `√s` for a sum of three squares rounded twice. -/
private theorem sqrt_chain2 {N s r u η : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 50) (hN : 0 < N)
    (hηh : η ≤ u * Real.sqrt N / 2 ^ 40) (hs0 : 0 ≤ s) (hs : |s - N| ≤ (2 * u + u ^ 2) * N)
    (hr : |r - Real.sqrt s| ≤ u * Real.sqrt s + η) :
    |r - Real.sqrt N| ≤ (2 + 1 / 2 ^ 28) * u * Real.sqrt N := by
  set h := Real.sqrt N with hh
  set q := Real.sqrt s with hq
  have h0 : 0 < h := Real.sqrt_pos.2 hN
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have hN' : N = h ^ 2 := (Real.sq_sqrt hN.le).symm
  have hs' : s = q ^ 2 := (Real.sq_sqrt hs0).symm
  obtain ⟨v, hv⟩ : ∃ v, v = 2 * u + u ^ 2 := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have u2 : u ^ 2 ≤ u / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_right hu hu0
    rw [sq]; linarith only [this]
  have hv1 : v ≤ 1 / 2 ^ 48 := by rw [hv]; linarith only [u2, hu, hu0]
  have h1 : |q ^ 2 - h ^ 2| ≤ v * h ^ 2 := by
    rw [← hs', ← hN', hv]; exact hs
  have h1' := abs_le.1 h1
  have h2 : (1 - v) * h ≤ q := by
    have hsq : ((1 - v) * h) ^ 2 ≤ q ^ 2 := by
      have : (1 - v) ^ 2 ≤ 1 - v := by nlinarith only [hv0, hv1]
      nlinarith only [this, h1'.1, sq_nonneg h]
    exact (pow_le_pow_iff_left₀ (by nlinarith only [hv1, h0]) q0 (by norm_num)).1 hsq
  have h3 : |q - h| ≤ v * (1 / 2 + v) * h := by
    have hqh : q + h ≥ (2 - v) * h := by linarith only [h2]
    have hprod : |q - h| * (q + h) ≤ v * h ^ 2 := by
      rw [← abs_of_nonneg (show 0 ≤ q + h by linarith only [q0, h0]), ← abs_mul,
        show (q - h) * (q + h) = q ^ 2 - h ^ 2 by ring]
      exact h1
    have hd := abs_nonneg (q - h)
    have h4 : |q - h| * ((2 - v) * h) ≤ v * h ^ 2 := (mul_le_mul_of_nonneg_left hqh hd).trans hprod
    have h5 : |q - h| * (2 - v) ≤ v * h := by
      refine le_of_mul_le_mul_right ?_ h0
      linarith only [h4]
    have h6 : 1 ≤ (1 / 2 + v) * (2 - v) := by nlinarith only [hv0, hv1]
    have h7 : v * h ≤ v * (1 / 2 + v) * h * (2 - v) := by
      have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hv0 h0.le)
      linarith only [this]
    exact le_of_mul_le_mul_right (h5.trans h7) (by linarith only [hv1])
  have h8 : |q - h| ≤ u * (1 + 1 / 2 ^ 40) * h := by
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
    have e : v * (1 / 2 + v) = u + u ^ 2 / 2 + v ^ 2 := by rw [hv]; ring
    have v2 : v ^ 2 ≤ u / 2 ^ 45 := by
      have a : v ≤ 3 * u := by rw [hv]; linarith only [u2, hu0]
      have := mul_le_mul hv1 a hv0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 48)
      rw [sq]; linarith only [this, hu0]
    linarith only [e, v2, u2, hu0]
  have h9 := abs_le.1 h8
  have hqh : q ≤ h + u * (1 + 1 / 2 ^ 40) * h := by linarith only [h9.2]
  have huq : u * q ≤ u * (h + u * (1 + 1 / 2 ^ 40) * h) := mul_le_mul_of_nonneg_left hqh hu0
  have huh : 0 ≤ u * h := mul_nonneg hu0 h0.le
  have huuh : u ^ 2 * h ≤ u / 2 ^ 50 * h := mul_le_mul_of_nonneg_right u2 h0.le
  have := abs_sub_le r q h
  linarith only [this, hr, huq, h8, hηh, huuh, huh]

/-- A square of a finite binary32: a binary64, an integer times `2^(2e)`. -/
theorem sq_int {x : Binary32} (hx : F32.Fin32 x) :
    ∃ k e : ℤ, F32.val x ^ 2 = (k : ℝ) ^ 2 * 2 ^ (2 * e) ∧ |k| < 2 ^ 24 ∧ -149 ≤ e := by
  obtain ⟨k, e, hv, hk, he⟩ := F32.onGrid_val hx
  refine ⟨k, e, ?_, hk, he⟩
  rw [hv, mul_pow, ← zpow_natCast (2 ^ e), ← zpow_mul, mul_comm e]; rfl

/-- The relative error of a rounding well inside the normal range. -/
theorem rel_err {z : ℝ} (h : z = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ z) :
    |Model.roundAt fmt z - z| ≤ 2 ^ (-53 : ℤ) * z := by
  rcases h with h | h
  · rw [h, roundAt_of_onGrid onGrid_zero]; simp
  have z0 : 0 < z := (two_zpow_pos _).trans_le h
  obtain ⟨E, h1, h2⟩ := exists_mem_Ico_zpow z0 (one_lt_two (α := ℝ))
  have hE : -1000 ≤ E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt h2)
    omega
  have := Mathri.Special.RootFaithful.roundAt_sub_le_half_ulp z0.ne' (E := E + 1) (by omega)
    (by rwa [abs_of_pos z0])
  refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 (two_zpow_pos _).le))
  rw [← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- A square of a finite binary32, in binary64: its word is nonnegative. -/
def Sq (a : Binary64) : Prop :=
  Fin64 a ∧ ExecFloat.Binary.toNatBits a < 2 ^ 63 ∧
    ∃ k e : ℤ, val a = (k : ℝ) ^ 2 * 2 ^ (2 * e) ∧ |k| < 2 ^ 24 ∧ -149 ≤ e ∧ val a ≤ 2 ^ (256 : ℤ)

theorem sq_nn {a : Binary64} (h : Sq a) : 0 ≤ val a := by
  obtain ⟨-, -, k, e, v, -⟩ := h
  rw [v]; exact mul_nonneg (sq_nonneg _) (two_zpow_pos _).le

/-- Zero, or at least `2^-298`. -/
theorem sq_low {a : Binary64} (h : Sq a) : val a = 0 ∨ (2 : ℝ) ^ (-298 : ℤ) ≤ val a := by
  obtain ⟨-, -, k, e, v, -, he, -⟩ := h
  by_cases hk : k = 0
  · left; rw [v, hk]; simp
  · right
    have k1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (0 : ℤ) < k ^ 2 := by positivity
      exact_mod_cast (show (1 : ℤ) ≤ k ^ 2 by omega)
    rw [v]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans
      (le_mul_of_one_le_left (two_zpow_pos _).le k1)

theorem sq_sqF {x : Binary32} (hx : F32.Fin32 x) : Sq (sqF x) := by
  obtain ⟨f, v⟩ := sqF_spec hx
  obtain ⟨k, e, hv, hk, he⟩ := sq_int hx
  have bd : val (sqF x) ≤ 2 ^ (256 : ℤ) := by
    refine v ▸ (sq_le hx).trans (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_mul]; rfl
  refine ⟨f, ?_, k, e, v.trans hv, hk, he, bd⟩
  by_cases h0 : F32.val x = 0
  · unfold sqF X64
    rw [abs_zero_word hx h0]
    decide +kernel
  · by_contra c
    have := (val_word_sign (sqF x) f).2.1 (not_lt.1 c)
    rw [v] at this
    exact absurd this (not_le.2 (by positivity))

theorem sq_wordVal {a : Binary64} (h : Sq a) :
    val a = wordVal (word a).toNat := by
  rw [show (word a).toNat = _ from toNat_ofNat_bits a]
  exact val_eq_wordVal h.1 h.2.1

theorem max_spec {a b : Binary64} (ha : Sq a) (hb : Sq b) :
    Sq (maxW a b) ∧ val (maxW a b) = max (val a) (val b) := by
  unfold maxW
  simp only [decide_eq_true_eq]
  split_ifs with h
  · have := wordVal_le h.le
    rw [← sq_wordVal ha, ← sq_wordVal hb] at this
    exact ⟨hb, (max_eq_right this).symm⟩
  · have := wordVal_le (not_lt.1 h)
    rw [← sq_wordVal ha, ← sq_wordVal hb] at this
    exact ⟨ha, (max_eq_left this).symm⟩

theorem min_spec {a b : Binary64} (ha : Sq a) (hb : Sq b) :
    Sq (minW a b) ∧ val (minW a b) = min (val a) (val b) := by
  unfold minW
  simp only [decide_eq_true_eq]
  split_ifs with h
  · have := wordVal_le h.le
    rw [← sq_wordVal ha, ← sq_wordVal hb] at this
    exact ⟨ha, (min_eq_left this).symm⟩
  · have := wordVal_le (not_lt.1 h)
    rw [← sq_wordVal ha, ← sq_wordVal hb] at this
    exact ⟨hb, (min_eq_right this).symm⟩

set_option maxRecDepth 8000 in
/-- **The sum `s` of the squares** is within `2·2^-53` of `x² + y² + z²`, relatively. -/
theorem sum_spec {x y z : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) (hz : F32.Fin32 z)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2) :
    let s := sqF x + sqF y + sqF z
    let N := F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2
    (Fin64 s ∧ (2 : ℝ) ^ (-298 : ℤ) ≤ val s ∧ val s ≤ 2 ^ (900 : ℤ) ∧
      |val s - N| ≤ (2 * 2 ^ (-53 : ℤ) + (2 ^ (-53 : ℤ)) ^ 2) * N) ∧ (2 : ℝ) ^ (-298 : ℤ) ≤ N := by
  intro s' N'
  have sP := sq_sqF hx
  have sQ := sq_sqF hy
  have sR := sq_sqF hz
  have vP := (sqF_spec hx).2
  have vQ := (sqF_spec hy).2
  have vR := (sqF_spec hz).2
  obtain ⟨N, hN⟩ : ∃ N, N = val (sqF x) + val (sqF y) + val (sqF z) := ⟨_, rfl⟩
  have eN : F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2 = N := by rw [hN, vP, vQ, vR]
  have hN0 : 0 < N := eN ▸ h0
  have P0 := sq_nn sP
  have Q0 := sq_nn sQ
  have R0 := sq_nn sR
  have le256 : ∀ {a : Binary64}, Sq a → val a ≤ 2 ^ (256 : ℤ) := fun h => by
    obtain ⟨-, -, -, -, -, -, -, c⟩ := h; exact c
  have PB := le256 sP
  have QB := le256 sQ
  have RB := le256 sR
  have T0 := two_zpow_pos (256 : ℤ)
  have T : (8 : ℝ) * 2 ^ (256 : ℤ) ≤ 2 ^ (900 : ℤ) := by
    rw [show (900 : ℤ) = 256 + 644 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) T0.le
  have T' : (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have low : ∀ {a : ℝ}, (a = 0 ∨ (2 : ℝ) ^ (-298 : ℤ) ≤ a) → a = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ a :=
    fun h => h.imp id (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have low2 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a = 0 ∨ (2 : ℝ) ^ (-298 : ℤ) ≤ a) →
      (b = 0 ∨ (2 : ℝ) ^ (-298 : ℤ) ≤ b) → a + b = 0 ∨ (2 : ℝ) ^ (-298 : ℤ) ≤ a + b := by
    intro a b a0 b0 ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · left; rw [ha, hb, add_zero]
      · right; linarith only [hb, a0]
    · right; linarith only [ha, b0]
  -- `P + Q`
  have f1 : Fin64 (sqF x + sqF y) := add_fin sP.1 sQ.1 (by
    rw [abs_of_nonneg (by linarith only [P0, Q0])]; linarith only [PB, QB, T, T', T0])
  have v1 := add_val f1
  have r1 := rel_err (low (low2 P0 Q0 (sq_low sP) (sq_low sQ)))
  rw [← v1] at r1
  have s10 : 0 ≤ val (sqF x + sqF y) := v1 ▸ roundAt_nonneg (by linarith only [P0, Q0])
  have s1low : val (sqF x + sqF y) = 0 ∨ (2 : ℝ) ^ (-298 : ℤ) ≤ val (sqF x + sqF y) := by
    rcases low2 P0 Q0 (sq_low sP) (sq_low sQ) with h | h
    · left; rw [v1, h]; exact roundAt_of_onGrid onGrid_zero
    · right
      have g : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
        simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
      rw [v1, ← roundAt_of_onGrid g]; exact Model.roundAt_mono fmt h
  have u1 : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 ^ 50 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have u0 := two_zpow_pos (-53 : ℤ)
  have s1B : val (sqF x + sqF y) ≤ 4 * 2 ^ (256 : ℤ) := by
    have a := abs_le.1 r1
    have b := mul_le_mul u1 (add_le_add PB QB) (by linarith only [P0, Q0]) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 50)
    generalize (2 : ℝ) ^ (256 : ℤ) = T at PB QB T0 b ⊢
    generalize (2 : ℝ) ^ (-53 : ℤ) = e at a b
    linarith only [a.2, b, PB, QB, T0]
  -- `s`
  have f2 : Fin64 (sqF x + sqF y + sqF z) := add_fin f1 sR.1 (by
    rw [abs_of_nonneg (by linarith only [s10, R0])]; linarith only [s1B, RB, T, T', T0])
  have v2 := add_val f2
  have s2low := low2 s10 R0 s1low (sq_low sR)
  have r2 := rel_err (low s2low)
  rw [← v2] at r2
  set s := sqF x + sqF y + sqF z with hsdef
  have hsN : |val s - N| ≤ (2 * 2 ^ (-53 : ℤ) + (2 ^ (-53 : ℤ)) ^ 2) * N := by
    have a := abs_le.1 r1
    have b := abs_le.1 r2
    have c := mul_le_mul_of_nonneg_left (show val (sqF x + sqF y) + val (sqF z) ≤
      N + 2 ^ (-53 : ℤ) * (val (sqF x) + val (sqF y)) by rw [hN]; linarith only [a.2]) u0.le
    have d := mul_le_mul_of_nonneg_left (show val (sqF x) + val (sqF y) ≤ N by
      rw [hN]; linarith only [R0]) u0.le
    have d2 := mul_le_mul_of_nonneg_left d u0.le
    rw [abs_le]
    constructor <;> nlinarith only [a.1, a.2, b.1, b.2, c, d, d2, hN]
  have s0' : 0 ≤ val s := v2 ▸ roundAt_nonneg (by linarith only [s10, R0])
  have gs : (2 : ℝ) ^ (-298 : ℤ) ≤ val s := by
    rcases s2low with h | h
    · exfalso
      have a := abs_le.1 r1
      have hz' : val (sqF x + sqF y) = 0 := le_antisymm (by linarith only [h, R0]) s10
      have hR : val (sqF z) = 0 := by linarith only [h, hz', R0, s10]
      have : val (sqF x) + val (sqF y) = 0 := by
        rcases low2 P0 Q0 (sq_low sP) (sq_low sQ) with c | c
        · exact c
        · have g : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
            simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
          have := Model.roundAt_mono fmt c
          rw [roundAt_of_onGrid g, ← v1, hz'] at this
          exact absurd this (not_le.2 (two_zpow_pos _))
      linarith only [this, hR, hN, hN0]
    · have g : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
        simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
      rw [v2, ← roundAt_of_onGrid g]; exact Model.roundAt_mono fmt h
  have hs0 : 0 < val s := (two_zpow_pos _).trans_le gs
  have sB : val s ≤ 2 ^ (900 : ℤ) := by
    have g : OnGrid ((2 : ℝ) ^ (900 : ℤ)) := by
      simpa using onGrid_of_int 1 900 (by norm_num) (by norm_num)
    rw [v2, ← roundAt_of_onGrid g]
    exact Model.roundAt_mono fmt (by linarith only [s1B, RB, T, T0])
  have hNg : (2 : ℝ) ^ (-298 : ℤ) ≤ N := by
    rcases low2 (by linarith only [P0, Q0]) R0 (low2 P0 Q0 (sq_low sP) (sq_low sQ)) (sq_low sR) with h | h
    · linarith only [h, hN, hN0]
    · rwa [← hN] at h
  simp only [N', eN]
  exact ⟨⟨f2, gs, sB, hsN⟩, hNg⟩

/-- **The root `r` of such an `s`** is as near to `√N`. -/
theorem root_err {s : Binary64} {N : ℝ} (f2 : Fin64 s) (gs : (2 : ℝ) ^ (-298 : ℤ) ≤ val s)
    (hsN : |val s - N| ≤ (2 * 2 ^ (-53 : ℤ) + (2 ^ (-53 : ℤ)) ^ 2) * N) (hNg : (2 : ℝ) ^ (-298 : ℤ) ≤ N) :
    let r := ExecFloat.Binary.sqrt s
    Fin64 r ∧ val r = Model.roundAt fmt (Real.sqrt (val s)) ∧ (2 : ℝ) ^ (-149 : ℤ) ≤ val r ∧
      |val r - Real.sqrt N| ≤ (2 + 1 / 2 ^ 28) * 2 ^ (-53 : ℤ) * Real.sqrt N := by
  intro r'
  have hs0 : 0 < val s := (two_zpow_pos _).trans_le gs
  have hN0 : 0 < N := (two_zpow_pos _).trans_le hNg
  have u0 := two_zpow_pos (-53 : ℤ)
  have u1 : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 ^ 50 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨r, hr_def⟩ : ∃ r, r = ExecFloat.Binary.sqrt s := ⟨_, rfl⟩
  have fr : Fin64 r := hr_def ▸ sqrt_fin f2 hs0.le
  have vr : val r = Model.roundAt fmt (Real.sqrt (val s)) := hr_def ▸ sqrt_val f2 hs0.le
  have r149 : (2 : ℝ) ^ (-149 : ℤ) ≤ val r := by
    have g2 : OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
      simpa using onGrid_of_int 1 (-149) (by norm_num) (by norm_num)
    rw [vr, ← roundAt_of_onGrid g2]
    refine Model.roundAt_mono fmt (Real.le_sqrt_of_sq_le ?_)
    rw [← zpow_natCast, ← zpow_mul, show (-149 : ℤ) * ((2 : ℕ) : ℤ) = -298 by norm_num]; exact gs
  have r0 : 0 ≤ val r := (two_zpow_pos _).le.trans r149
  have herr : |val r - Real.sqrt N| ≤ (2 + 1 / 2 ^ 28) * 2 ^ (-53 : ℤ) * Real.sqrt N := by
    have hsq : (2 : ℝ) ^ (-149 : ℤ) ≤ Real.sqrt N := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← zpow_natCast, ← zpow_mul, show (-149 : ℤ) * ((2 : ℕ) : ℤ) = -298 by norm_num]; exact hNg
    have hηh : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * Real.sqrt N / 2 ^ 40 := by
      have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * 2 ^ (-149 : ℤ) / 2 ^ 40 := by
        rw [← zpow_add₀ (by norm_num), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
          ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact this.trans (by gcongr)
    have hr : |val r - Real.sqrt (val s)| ≤ 2 ^ (-53 : ℤ) * Real.sqrt (val s) + 2 ^ (-1075 : ℤ) := by
      have := round_err (Real.sqrt (val s))
      rwa [← vr, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    exact sqrt_chain2 u0.le u1 hN0 hηh hs0.le hsN hr
  subst hr_def
  exact ⟨fr, vr, r149, herr⟩

end Mathri.Special.Hypot3.F32
