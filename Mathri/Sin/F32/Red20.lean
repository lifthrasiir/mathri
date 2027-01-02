/-
The reduction of the scalar `sinf` and `cosf` at the `pN` tiers, in binary64 for a binary32 `|x| < 2^20`:

    k0 = fma(x, P, C)                             x/π + C to the nearest 1/64, C = 1.5·2^46 (+ 1/2)
    r  = fma(x, Q, fma(x, P, C - k0))             P = RN64(1/π), Q = RN64(1/π - P)

Then `x/π = K/64 + ρ` with `K + c` (`C = c/64`) the low bits of `k0`'s word, `|ρ| ≤ 2^-7 + 2^-30`, and `r` is
`ρ` within `2^-51·|ρ| + 2^-100·|x|` (`red20`).
-/
module

public import Mathri.F64.Cvt
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `k0`, with `C` the binary64 of the word `w`. -/
def r20K (w : Nat) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883) (ExecFloat.Binary.ofNatBits w)

/-- The reduced argument, in units of `π`. -/
def r20R (w : Nat) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0xbc76b01ec5417056)
    (ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883)
      (ExecFloat.Binary.ofNatBits w - r20K w x))

private def qP : ℚ := 5734161139222659 / 2 ^ 54
private def qQ : ℚ := -6386095692542038 / 2 ^ 108

private theorem pq_pi : |(qP : ℝ) + qQ - 1 / Real.pi| ≤ 1 / 2 ^ 109 ∧ |(qQ : ℝ)| ≤ 2e-17 := by
  constructor
  · have h0 := Real.pi_pos
    have h1 := Mathri.Real.piLo_lt
    have h2 := Mathri.Real.lt_piHi
    unfold Mathri.Real.piLo at h1; unfold Mathri.Real.piHi at h2
    have e : (qP : ℝ) + qQ - 1 / Real.pi = ((qP + qQ) * Real.pi - 1) / Real.pi := by field_simp
    rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
    unfold qP qQ
    push_cast at h1 h2 ⊢
    constructor <;> linarith only [h1, h2]
  · unfold qQ; push_cast; norm_num [abs_le]

/-- What a reduction `R w x = (k0, r)` promises, `w` the word of `C = c/64`: `x/π = K/64 + ρ` with `K + c` the
low bits of `k0`'s word, and `r` close to `ρ`. -/
def RedOK (R : Nat → Binary32 → Binary64 × Binary64) : Prop :=
  ∀ {w : ℕ} {c : ℤ}, Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) →
    val (ExecFloat.Binary.ofNatBits w : Binary64) = c / 64 → 6755399441055744 ≤ c → c ≤ 6755399441055776 →
    ∀ {x : Binary32}, F32.Fin32 x → |F32.val x| < 1048576 →
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (R w x).1 : ℤ) % 128 = (K + c) % 128 ∧ Fin64 (R w x).2 ∧
      |F32.val x / Real.pi - K / 64| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 30 ∧
      |val (R w x).2 - (F32.val x / Real.pi - K / 64)| ≤
        1 / 2 ^ 51 * |F32.val x / Real.pi - K / 64| + |F32.val x| / 2 ^ 100

/-- **The reduction.** -/
theorem red20 {w : ℕ} {c : ℤ} (hw : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64))
    (vw : val (ExecFloat.Binary.ofNatBits w : Binary64) = c / 64)
    (hc1 : 6755399441055744 ≤ c) (hc2 : c ≤ 6755399441055776) {x : Binary32} (hx : F32.Fin32 x)
    (h2 : |F32.val x| < 1048576) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (r20K w x) : ℤ) % 128 = (K + c) % 128 ∧ Fin64 (r20R w x) ∧
      |F32.val x / Real.pi - K / 64| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 30 ∧
      |val (r20R w x) - (F32.val x / Real.pi - K / 64)| ≤
        1 / 2 ^ 51 * |F32.val x / Real.pi - K / 64| + |F32.val x| / 2 ^ 105 := by
  obtain ⟨fP, vP⟩ := of_decodes (w := 0x3fd45f306dc9c883) (q := qP) (by decide +kernel)
  obtain ⟨fQ, vQ⟩ := of_decodes (w := 0xbc76b01ec5417056) (q := qQ) (by decide +kernel)
  obtain ⟨xf, xv⟩ := ext_spec hx
  obtain ⟨hpq, hQ⟩ := pq_pi
  have hc1r : (6755399441055744 : ℝ) ≤ c := by exact_mod_cast hc1
  have hc2r : (c : ℝ) ≤ 6755399441055776 := by exact_mod_cast hc2
  have h1023 : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  set X := F32.val x with hX
  have hPb : |(qP : ℝ)| ≤ 1 / 3 := by unfold qP; push_cast; norm_num [abs_le]
  have hXP : |X * qP| ≤ 349526 := by
    rw [abs_mul]; exact (mul_le_mul h2.le hPb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨z1, z2⟩ := abs_le.1 hXP
  -- `k0`
  have fk : Fin64 (r20K w x) := fma_fin xf fP hw (by
    rw [xv, vP, vw]
    refine (abs_le.2 ⟨?_, ?_⟩).trans h1023 <;> linarith only [z1, z2, hc1r, hc2r])
  have vk := fma_val (a := extF x) fk
  rw [xv, vP, vw] at vk
  change val (r20K w x) = _ at vk
  -- the integer `N = 64·k0`
  set Z := X * qP + c / 64 with hZ
  have hg : ∀ N : ℤ, |N| ≤ 2 ^ 53 → OnGrid ((N : ℝ) / 64) := fun N hN => by
    have := onGrid_of_int_le N (-6) hN (by norm_num)
    rwa [show (N : ℝ) * 2 ^ (-6 : ℤ) = N / 64 by norm_num; ring] at this
  have hn0 := abs_sub_round (64 * Z)
  have hr0 : |val (r20K w x) - Z| ≤ 1 / 128 := by
    have hb : |round (64 * Z)| ≤ 2 ^ 53 := by
      have : |((round (64 * Z) : ℤ) : ℝ)| ≤ 2 ^ 53 := by
        rw [abs_le] at hn0 ⊢; constructor <;> linarith only [hn0.1, hn0.2, hZ, z1, z2, hc1r, hc2r]
      exact_mod_cast this
    rw [vk]
    refine (round_nearest (hg _ hb) Z).trans ?_
    rw [show ((round (64 * Z) : ℤ) : ℝ) / 64 - Z = -(64 * Z - round (64 * Z)) / 64 by ring, abs_div,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith only [hn0]
  obtain ⟨r1, r2⟩ := abs_le.1 hr0
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (r20K w x) = N / 64 := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fk) 46 (by
      rw [abs_of_pos (by linarith only [r1, hZ, z1, hc1r])]
      rw [show (2 : ℝ) ^ (46 : ℤ) = 70368744177664 by norm_num]; linarith only [r1, hZ, z1, hc1r])
    exact ⟨n, by rw [hn]; norm_num; ring⟩
  have hNlo : (4503599627370496 : ℤ) ≤ N := by
    have : (4503599627370496 : ℝ) ≤ N := by linarith only [hN, r1, hZ, z1, hc1r]
    exact_mod_cast this
  have hNhi : N < 9007199254740992 := by
    have : (N : ℝ) < 9007199254740992 := by linarith only [hN, r2, hZ, z2, hc2r]
    exact_mod_cast this
  have hword := toNatBits_mod_normal (r20K w x) fk N (-6) (by rw [hN]; norm_num; ring) hNlo hNhi (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℤ, N = K + c := ⟨N - c, by ring⟩
  have hKr : (N : ℝ) = K + c := by exact_mod_cast hK
  have hKb : |X * qP - K / 64| ≤ 1 / 128 := by
    rw [abs_sub_comm, show (K : ℝ) / 64 - X * qP = val (r20K w x) - Z by rw [hN, hKr, hZ]; ring]; exact hr0
  -- `C - k0`, exactly
  have hKB : |K| ≤ 2 ^ 53 := by rw [abs_le]; constructor <;> omega
  have ev : val (ExecFloat.Binary.ofNatBits w : Binary64) - val (r20K w x) = ((-K : ℤ) : ℝ) / 64 := by
    rw [vw, hN, hKr]; push_cast; ring
  have hK64 : |(K : ℝ) / 64| ≤ 349527 := by
    have := abs_sub_abs_le_abs_sub ((K : ℝ) / 64) (X * qP)
    rw [abs_sub_comm] at this; linarith only [this, hKb, hXP]
  have fn : Fin64 (ExecFloat.Binary.ofNatBits w - r20K w x) := sub_fin hw fk (by
    rw [ev, Int.cast_neg, neg_div, abs_neg]; linarith only [hK64, h1023])
  have vn : val (ExecFloat.Binary.ofNatBits w - r20K w x) = -((K : ℝ) / 64) := by
    rw [sub_exact fn (by rw [ev]; exact hg _ (by rwa [abs_neg])), ev]; push_cast; ring
  -- the two steps
  set ρ := X / Real.pi - K / 64 with hρ
  have hXpi : |X * qP - X / Real.pi| ≤ 2.1e-17 * |X| := by
    rw [show X * qP - X / Real.pi = (qP + qQ - 1 / Real.pi) * X - qQ * X by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul_of_nonneg_right hpq (abs_nonneg X), mul_le_mul_of_nonneg_right hQ (abs_nonneg X),
      abs_nonneg X]
  have hd : |X * qP - K / 64| ≤ |ρ| + 2.1e-17 * |X| := by
    have := abs_add_le ρ (X * qP - X / Real.pi)
    rw [show ρ + (X * qP - X / Real.pi) = X * qP - K / 64 by rw [hρ]; ring] at this
    linarith only [this, hXpi]
  have hρb : |ρ| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 30 := by
    have := abs_sub (X * qP - K / 64) (X * qP - X / Real.pi)
    rw [show X * qP - K / 64 - (X * qP - X / Real.pi) = ρ by rw [hρ]; ring] at this
    linarith only [this, hXpi, hKb, h2]
  set a := ExecFloat.Binary.fma (extF x) (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883)
    (ExecFloat.Binary.ofNatBits w - r20K w x) with ha
  have ea : val (extF x) * val (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883 : Binary64) +
      val (ExecFloat.Binary.ofNatBits w - r20K w x) = X * qP - K / 64 := by rw [xv, vP, vn]; ring
  have fa : Fin64 a := fma_fin xf fP fn (by rw [ea]; linarith only [hKb, h1023])
  have va := roundAt_err (X * qP - K / 64)
  rw [← ea, show Model.roundAt fmt _ = val a from (fma_val fa).symm, ea] at va
  have eb : val (extF x) * val (ExecFloat.Binary.ofNatBits 0xbc76b01ec5417056 : Binary64) + val a =
      X * qQ + val a := by rw [xv, vQ]
  have hXQ : |X * qQ| ≤ 2e-17 * |X| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
  have hu : u = 1 / 2 ^ 53 := by norm_num
  rw [hu] at va
  have hη := η_le
  have hη0 : 0 ≤ η := by positivity
  have hab := abs_sub_abs_le_abs_sub (val a) (X * qP - K / 64)
  have fr : Fin64 (r20R w x) := fma_fin xf fQ fa (by
    rw [eb]; refine (abs_add_le _ _).trans ?_
    linarith only [hXQ, hab, va, hKb, h2, hη, h1023])
  have vr := roundAt_err (X * qQ + val a)
  rw [← eb, show Model.roundAt fmt _ = val (r20R w x) from (fma_val fr).symm, eb, hu] at vr
  -- tiny values: the absolute parts of the roundings
  have hηX : 3 * η ≤ |X| / 2 ^ 110 ∨ X = 0 := by
    by_cases h0 : X = 0
    · exact .inr h0
    · left
      have hm : (2 : ℝ) ^ (-149 : ℤ) ≤ |X| := by
        obtain ⟨n, e, hv, -, he⟩ := F32.onGrid_val hx
        rw [← hX] at hv
        have hn : n ≠ 0 := by rintro rfl; rw [hv] at h0; simp at h0
        rw [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
        have h3 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
        exact h3.trans (le_mul_of_one_le_left (by positivity) h1)
      have e1 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
      rw [e1] at hm
      have : η ≤ 1 / 2 ^ 270 := by
        rw [show (1 : ℝ) / 2 ^ 270 = 2 ^ (-270 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [this, hm]
  refine ⟨K, by omega, fr, hρb, ?_⟩
  change |val (r20R w x) - ρ| ≤ 1 / 2 ^ 51 * |ρ| + |X| / 2 ^ 105
  rcases hηX with hηX | h0
  · have t1 := abs_add_le (X * qQ) (val a)
    have e : val (r20R w x) - ρ = (val (r20R w x) - (X * qQ + val a)) + (val a - (X * qP - K / 64)) +
        (qP + qQ - 1 / Real.pi) * X := by rw [hρ]; ring
    have t2 := abs_add_three (val (r20R w x) - (X * qQ + val a)) (val a - (X * qP - K / 64))
      ((qP + qQ - 1 / Real.pi) * X)
    rw [← e, abs_mul _ X] at t2
    have t3 := mul_le_mul_of_nonneg_right hpq (abs_nonneg X)
    linarith only [t1, t2, t3, vr, va, hd, hab, hXQ, hηX, abs_nonneg X, abs_nonneg ρ, hη0]
  · -- `x = 0`: all is exact
    have hK0 : K = 0 := by
      have h3 : |(K : ℝ)| < 1 := by
        rw [h0, zero_mul, zero_sub, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at hKb
        linarith only [hKb]
      by_contra h
      have : (1 : ℝ) ≤ |(K : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      linarith only [this, h3]
    have gz : OnGrid 0 := by simpa using onGrid_int 0 (by norm_num)
    have a0 : val a = 0 := by
      rw [ha, fma_exact fa (by rw [ea, h0, hK0]; simpa using gz), ea, h0, hK0]; simp
    have b0 : val (r20R w x) = 0 := by
      unfold r20R
      rw [fma_exact fr (by rw [eb, h0, a0]; simpa using gz), eb, h0, a0]; simp
    have r0 : ρ = 0 := by rw [hρ, h0, hK0]; simp
    rw [b0, r0, h0]; simp

/-- The reduction with FMA. -/
def r20 (w : Nat) (x : Binary32) : Binary64 × Binary64 := (r20K w x, r20R w x)

theorem r20_ok : RedOK r20 := fun hw vw h1 h2 x hx hb => by
  obtain ⟨K, a, b, c, d⟩ := red20 hw vw h1 h2 hx hb
  exact ⟨K, a, b, c, d.trans (by linarith only [abs_nonneg (F32.val x)])⟩

end Mathri.Sin.Row
