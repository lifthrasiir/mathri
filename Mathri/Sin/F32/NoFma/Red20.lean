/-
The reduction of `Mathri.Sin.F32.Red20` without FMA, for a binary32 `|x| < 2^20`:

    k0 = x·P + C                                  P = RN64(1/π)
    r  = ((x·P1 + (C - k0)) + x·P2) + x·P3        1/π = P1 + P2 + P3 to 2^-116

`P1` and `P2` have 28 and 29 bits, so that `x·P1` and `x·P2` are exact, and so is the first sum. It keeps
the promise of `red20` (`r20N_ok`).
-/
module

public import Mathri.Sin.F32.Red20
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `k0`, with `C` the binary64 of the word `w`. -/
def r20KN (w : Nat) (x : Binary32) : Binary64 :=
  extF x * ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883 + ExecFloat.Binary.ofNatBits w

/-- The reduced argument, in units of `π`. -/
def r20RN (w : Nat) (x : Binary32) : Binary64 :=
  extF x * ExecFloat.Binary.ofNatBits 0x3fd45f306e000000 + (ExecFloat.Binary.ofNatBits w - r20KN w x) +
    extF x * ExecFloat.Binary.ofNatBits 0xbdeb1bbead000000 +
    extF x * ExecFloat.Binary.ofNatBits 0xbc080f62a0b82b2d

/-- The reduction without FMA. -/
def r20N (w : Nat) (x : Binary32) : Binary64 × Binary64 := (r20KN w x, r20RN w x)

private def qP : ℚ := 5734161139222659 / 2 ^ 54
private def q1 : ℚ := 170891319 / 2 ^ 29
private def q2 : ℚ := -454803117 / 2 ^ 61
private def q3 : ℚ := -6772315718691629 / 2 ^ 115

private theorem q_pi : |(q1 : ℝ) + q2 + q3 - 1 / Real.pi| ≤ 1 / 2 ^ 109 ∧
    |(q1 : ℝ) + q2 - 1 / Real.pi| ≤ 1.71e-19 ∧ |(q1 : ℝ) - 1 / Real.pi| ≤ 2e-10 ∧
    |(qP : ℝ) - 1 / Real.pi| ≤ 2.1e-17 := by
  have h0 := Real.pi_pos
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  unfold Mathri.Real.piLo at h1; unfold Mathri.Real.piHi at h2
  have key : ∀ q b : ℝ, |q * Real.pi - 1| ≤ b * Real.pi → |q - 1 / Real.pi| ≤ b := fun q b h => by
    have e : q - 1 / Real.pi = (q * Real.pi - 1) / Real.pi := by field_simp
    rwa [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_⟩ <;> rw [abs_le] <;>
    simp only [q1, q2, q3, qP] <;> push_cast at h1 h2 ⊢ <;> constructor <;> linarith only [h1, h2]

/-- `x·P1 - K/64` is a binary64. -/
private theorem grid1 {X : ℝ} {n e K : ℤ} (hX : X = n * 2 ^ e) (hn : |n| < 2 ^ 24) (he : -149 ≤ e)
    (h2 : |X| < 1048576) (hρ : |X / Real.pi - K / 64| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 30)
    (hv : |X * q1 - K / 64| ≤ 1 / 2 ^ 6) : OnGrid (X * q1 + -((K : ℝ) / 64)) := by
  have hq : ∀ m : ℤ, X * q1 = ((n * 170891319 : ℤ) : ℝ) * 2 ^ (e - 29) := fun _ => by
    rw [hX, zpow_sub₀ (by norm_num)]; unfold q1; push_cast; norm_num; ring
  by_cases hK : K = 0
  · rw [hK, hq 0]; norm_num
    have := onGrid_of_int_le (n * 170891319) (e - 29) (by
      rw [abs_mul, show |(170891319 : ℤ)| = 170891319 from rfl]; omega) (by omega)
    push_cast at this; exact this
  have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hK
  have hXl : 1 / 2 ^ 6 < |X| := by
    have a := abs_sub_abs_le_abs_sub ((K : ℝ) / 64) (X / Real.pi)
    rw [abs_sub_comm (_ / 64), abs_div, abs_div, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at a
    have b : 1 / 2 ^ 6 - 1 / 2 ^ 7 - 1 / 2 ^ 30 ≤ |X| / Real.pi := by linarith only [a, hρ, hK1]
    rw [le_div_iff₀ Real.pi_pos] at b
    linarith only [b, Real.pi_gt_three]
  have h2e := two_zpow_pos e
  have hXa : |X| = |(n : ℝ)| * 2 ^ e := by rw [hX, abs_mul, abs_of_pos h2e]
  have hn' : |(n : ℝ)| < 2 ^ 24 := by rw [← Int.cast_abs]; exact_mod_cast hn
  have e1 : -30 < e := by
    have : (2 : ℝ) ^ (-6 : ℤ) < 2 ^ (24 + e) := by
      rw [zpow_add₀ (by norm_num)]
      have := mul_lt_mul_of_pos_right hn' h2e
      norm_num at this ⊢; linarith only [this, hXl, hXa]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have e2 : e < 20 := by
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; refine mod_cast Int.one_le_abs ?_
      rintro rfl; rw [hXa] at hXl; norm_num at hXl
    have : (2 : ℝ) ^ e < 2 ^ (20 : ℤ) := by
      have := le_mul_of_one_le_left h2e.le hn1
      norm_num; linarith only [this, h2, hXa]
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = 23 - e := ⟨(23 - e).toNat, by omega⟩
  have hd52 : d ≤ 52 := by omega
  have eJ : (2 : ℝ) ^ d * 2 ^ (e - 29) = 1 / 64 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hd]; norm_num
  have ev : X * q1 + -((K : ℝ) / 64) = ((n * 170891319 - K * 2 ^ d : ℤ) : ℝ) * 2 ^ (e - 29) := by
    rw [hq 0]; push_cast; rw [sub_mul, mul_assoc (K : ℝ), eJ]; ring
  rw [ev]
  refine onGrid_of_int_le _ _ ?_ (by omega)
  rw [← sub_eq_add_neg] at ev
  rw [ev, abs_mul, abs_of_pos (two_zpow_pos _), show (1 : ℝ) / 2 ^ 6 = 1 / 64 by norm_num, ← eJ] at hv
  have h3 := le_of_mul_le_mul_right hv (two_zpow_pos (e - 29))
  have h4 : |n * 170891319 - K * 2 ^ d| ≤ 2 ^ d := by exact_mod_cast h3
  exact h4.trans ((pow_le_pow_right₀ (by norm_num) hd52).trans (by norm_num))

/-- `k0` and `C - k0`. -/
private theorem r20KN_ok {w : ℕ} {c : ℤ} (hw : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64))
    (vw : val (ExecFloat.Binary.ofNatBits w : Binary64) = c / 64) (hc1 : 6755399441055744 ≤ c)
    (hc2 : c ≤ 6755399441055776) {x : Binary32} (hx : F32.Fin32 x) (h2 : |F32.val x| < 1048576) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (r20KN w x) : ℤ) % 128 = (K + c) % 128 ∧
      Fin64 (ExecFloat.Binary.ofNatBits w - r20KN w x) ∧
      val (ExecFloat.Binary.ofNatBits w - r20KN w x) = -((K : ℝ) / 64) ∧
      |F32.val x / Real.pi - K / 64| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 30 := by
  obtain ⟨fP, vP⟩ := of_decodes (w := 0x3fd45f306dc9c883) (q := qP) (by decide +kernel)
  obtain ⟨xf, xv⟩ := ext_spec hx
  obtain ⟨-, -, -, hP⟩ := q_pi
  have hc1r : (6755399441055744 : ℝ) ≤ c := by exact_mod_cast hc1
  have hc2r : (c : ℝ) ≤ 6755399441055776 := by exact_mod_cast hc2
  have h1023 : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη := η_le
  have hη0 : 0 ≤ η := by positivity
  set X := F32.val x with hXd
  have hX0 := abs_nonneg X
  have bnd : ∀ {q b : ℝ}, |q| ≤ b → |X * q| ≤ b * |X| := fun h => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h hX0
  -- `T = RN(x·P)`
  have hPb : |(qP : ℝ)| ≤ 1 / 3 := by unfold qP; push_cast; norm_num [abs_le]
  have hXP0 := bnd hPb
  have ft : Fin64 (extF x * ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883) := mul_fin xf fP (by
    rw [xv, vP]; linarith only [hXP0, h2, h1023])
  have et := roundAt_err (X * qP)
  rw [← vP, ← xv, ← mul_val ft, xv, vP, hu] at et
  set T := val (extF x * ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883) with hT
  have hTX : |T - X / Real.pi| ≤ 7e-11 := by
    have a := abs_sub_le T (X * qP) (X / Real.pi)
    have b := bnd hP
    rw [mul_sub, mul_one_div] at b
    linarith only [a, b, et, hXP0, h2, hη]
  have hXP : |T| ≤ 349527 := by
    have a := abs_sub_abs_le_abs_sub T (X * qP)
    linarith only [a, et, hXP0, h2, hη]
  obtain ⟨z1, z2⟩ := abs_le.1 hXP
  set Z := T + c / 64 with hZ
  -- `k0`
  have fk : Fin64 (r20KN w x) := add_fin ft hw (by
    rw [← hT, vw]
    refine (abs_le.2 ⟨?_, ?_⟩).trans h1023 <;> linarith only [z1, z2, hc1r, hc2r])
  have vk := add_val fk
  rw [← hT, vw, ← hZ] at vk
  change val (r20KN w x) = _ at vk
  -- the integer `N = 64·k0`
  have hg : ∀ N : ℤ, |N| ≤ 2 ^ 53 → OnGrid ((N : ℝ) / 64) := fun N hN => by
    have := onGrid_of_int_le N (-6) hN (by norm_num)
    rwa [show (N : ℝ) * 2 ^ (-6 : ℤ) = N / 64 by norm_num; ring] at this
  have hn0 := abs_sub_round (64 * Z)
  have hr0 : |val (r20KN w x) - Z| ≤ 1 / 128 := by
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
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (r20KN w x) = N / 64 := by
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
  have hword := toNatBits_mod_normal (r20KN w x) fk N (-6) (by rw [hN]; norm_num; ring) hNlo hNhi (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℤ, N = K + c := ⟨N - c, by ring⟩
  have hKr : (N : ℝ) = K + c := by exact_mod_cast hK
  have hKb : |T - K / 64| ≤ 1 / 128 := by
    rw [abs_sub_comm, show (K : ℝ) / 64 - T = val (r20KN w x) - Z by rw [hN, hKr, hZ]; ring]; exact hr0
  -- `C - k0`, exactly
  have hKB : |K| ≤ 2 ^ 53 := by rw [abs_le]; constructor <;> omega
  have ev : val (ExecFloat.Binary.ofNatBits w : Binary64) - val (r20KN w x) = ((-K : ℤ) : ℝ) / 64 := by
    rw [vw, hN, hKr]; push_cast; ring
  have hK64 : |(K : ℝ) / 64| ≤ 349528 := by
    have := abs_sub_abs_le_abs_sub ((K : ℝ) / 64) (T)
    rw [abs_sub_comm] at this; linarith only [this, hKb, hXP]
  have fn : Fin64 (ExecFloat.Binary.ofNatBits w - r20KN w x) := sub_fin hw fk (by
    rw [ev, Int.cast_neg, neg_div, abs_neg]; linarith only [hK64, h1023])
  have vn : val (ExecFloat.Binary.ofNatBits w - r20KN w x) = -((K : ℝ) / 64) := by
    rw [sub_exact fn (by rw [ev]; exact hg _ (by rwa [abs_neg])), ev]; push_cast; ring
  set ρ := X / Real.pi - K / 64 with hρ
  have hρb : |ρ| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 30 := by
    have := abs_sub (T - K / 64) (T - X / Real.pi)
    rw [show T - K / 64 - (T - X / Real.pi) = ρ by rw [hρ]; ring] at this
    linarith only [this, hTX, hKb]
  exact ⟨K, by omega, fn, vn, hρb⟩

/-- **The reduction without FMA.** -/
theorem r20N_ok : RedOK r20N := by
  intro w c hw vw hc1 hc2 x hx h2
  obtain ⟨K, hword, fn, vn, hρb⟩ := r20KN_ok hw vw hc1 hc2 hx h2
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3fd45f306e000000) (q := q1) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0xbdeb1bbead000000) (q := q2) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0xbc080f62a0b82b2d) (q := q3) (by decide +kernel)
  obtain ⟨xf, xv⟩ := ext_spec hx
  obtain ⟨h123, h12, h1, -⟩ := q_pi
  have h1023 : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη := η_le
  have hη0 : 0 ≤ η := by positivity
  obtain ⟨n, e, hX, hn, he⟩ := F32.onGrid_val hx
  set X := F32.val x with hXd
  have hX0 := abs_nonneg X
  have bnd : ∀ {q b : ℝ}, |q| ≤ b → |X * q| ≤ b * |X| := fun h => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h hX0
  set ρ := X / Real.pi - K / 64 with hρ
  -- `x·P1 + (C - k0)`, exactly
  have b1 := bnd h1
  rw [mul_sub, mul_one_div] at b1
  have hB1 : |X * q1 - K / 64| ≤ 1 / 2 ^ 6 := by
    have := abs_add_le (X * q1 - X / Real.pi) ρ
    rw [show X * q1 - X / Real.pi + ρ = X * q1 - K / 64 by rw [hρ]; ring] at this
    linarith only [this, b1, hρb, h2]
  have g1 : OnGrid (X * q1) := by
    have := onGrid_of_int_le (n * 170891319) (e - 29) (by
      rw [abs_mul, show |(170891319 : ℤ)| = 170891319 from rfl]; omega) (by omega)
    rwa [show X * q1 = ((n * 170891319 : ℤ) : ℝ) * 2 ^ (e - 29) by
      rw [hX, zpow_sub₀ (by norm_num)]; unfold q1; push_cast; norm_num; ring]
  have g2 : OnGrid (X * q2) := by
    have := onGrid_of_int_le (n * -454803117) (e - 61) (by
      rw [abs_mul, show |(-454803117 : ℤ)| = 454803117 from rfl]; omega) (by omega)
    rwa [show X * q2 = ((n * -454803117 : ℤ) : ℝ) * 2 ^ (e - 61) by
      rw [hX, zpow_sub₀ (by norm_num)]; unfold q2; push_cast; norm_num; ring]
  have hq1 : |(q1 : ℝ)| ≤ 1 := by unfold q1; push_cast; norm_num [abs_le]
  have hq2 : |(q2 : ℝ)| ≤ 2e-10 := by unfold q2; push_cast; norm_num [abs_le]
  have hq3 : |(q3 : ℝ)| ≤ 1.71e-19 := by unfold q3; push_cast; norm_num [abs_le]
  have m1 := bnd hq1
  have m2 := bnd hq2
  have m3 := bnd hq3
  have fa : Fin64 (extF x * ExecFloat.Binary.ofNatBits 0x3fd45f306e000000) := mul_fin xf f1 (by
    rw [xv, v1]; linarith only [m1, h2, h1023])
  have va : val (extF x * ExecFloat.Binary.ofNatBits 0x3fd45f306e000000) = X * q1 := by
    rw [mul_exact fa (by rw [xv, v1]; exact g1), xv, v1]
  have fc : Fin64 (extF x * ExecFloat.Binary.ofNatBits 0xbdeb1bbead000000) := mul_fin xf f2 (by
    rw [xv, v2]; linarith only [m2, h2, h1023])
  have vc : val (extF x * ExecFloat.Binary.ofNatBits 0xbdeb1bbead000000) = X * q2 := by
    rw [mul_exact fc (by rw [xv, v2]; exact g2), xv, v2]
  have fe : Fin64 (extF x * ExecFloat.Binary.ofNatBits 0xbc080f62a0b82b2d) := mul_fin xf f3 (by
    rw [xv, v3]; linarith only [m3, h2, h1023])
  have ve := mul_val fe
  rw [xv, v3] at ve
  have fb : Fin64 (extF x * ExecFloat.Binary.ofNatBits 0x3fd45f306e000000 +
      (ExecFloat.Binary.ofNatBits w - r20KN w x)) := add_fin fa fn (by
    rw [va, vn, ← sub_eq_add_neg]; linarith only [hB1, h1023])
  have vb : val (extF x * ExecFloat.Binary.ofNatBits 0x3fd45f306e000000 +
      (ExecFloat.Binary.ofNatBits w - r20KN w x)) = X * q1 - K / 64 := by
    rw [add_exact fb (by rw [va, vn]; exact grid1 hX hn he h2 hρb hB1), va, vn, sub_eq_add_neg]
  set b := extF x * ExecFloat.Binary.ofNatBits 0x3fd45f306e000000 + (ExecFloat.Binary.ofNatBits w - r20KN w x)
  have b12 := bnd h12
  have hB : |X * q1 - K / 64 + X * q2| ≤ |ρ| + 1.71e-19 * |X| := by
    have := abs_add_le ρ (X * (q1 + q2 - 1 / Real.pi))
    rw [show ρ + X * (q1 + q2 - 1 / Real.pi) = X * q1 - K / 64 + X * q2 by rw [hρ]; ring] at this
    linarith only [this, b12]
  have fd : Fin64 (b + extF x * ExecFloat.Binary.ofNatBits 0xbdeb1bbead000000) := add_fin fb fc (by
    rw [vb, vc]; linarith only [hB, hρb, h2, h1023])
  have vd := add_val fd
  rw [vb, vc] at vd
  set d := b + extF x * ExecFloat.Binary.ofNatBits 0xbdeb1bbead000000
  have ed := roundAt_err (X * q1 - K / 64 + X * q2)
  have ee := roundAt_err (X * q3)
  rw [← vd, hu] at ed
  rw [← ve, hu] at ee
  set E := extF x * ExecFloat.Binary.ofNatBits 0xbc080f62a0b82b2d
  have ad := abs_sub_abs_le_abs_sub (val d) (X * q1 - K / 64 + X * q2)
  have ae := abs_sub_abs_le_abs_sub (val E) (X * q3)
  have t1 := abs_add_le (val d) (val E)
  have fr : Fin64 (r20RN w x) := add_fin fd fe (by
    linarith only [t1, ad, ae, ed, ee, m3, hB, hρb, h2, hη, h1023])
  have vr := add_val fr
  change val (r20RN w x) = _ at vr
  have er := roundAt_err (val d + val E)
  rw [← vr, hu] at er
  refine ⟨K, hword, fr, hρb, ?_⟩
  change |val (r20RN w x) - ρ| ≤ 1 / 2 ^ 51 * |ρ| + |X| / 2 ^ 100
  by_cases h0 : X = 0
  · -- `x = 0`: all is zero
    have hK0 : K = 0 := by
      have h3 : |(K : ℝ)| < 1 := by
        rw [hρ, h0, zero_div, zero_sub, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at hρb
        linarith only [hρb]
      by_contra h
      have : (1 : ℝ) ≤ |(K : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      linarith only [this, h3]
    have d0 : val d = 0 := by rw [vd, h0, hK0]; simp [Model.roundAt_zero]
    have e0 : val E = 0 := by rw [ve, h0]; simp [Model.roundAt_zero]
    have r0 : ρ = 0 := by rw [hρ, h0, hK0]; simp
    rw [vr, d0, e0, r0, h0]; simp [Model.roundAt_zero]
  · have hηX : 3 * η ≤ |X| / 2 ^ 102 := by
      have hm : (2 : ℝ) ^ (-149 : ℤ) ≤ |X| := by
        have hn : n ≠ 0 := by rintro rfl; rw [hX] at h0; simp at h0
        rw [hX, abs_mul, abs_of_pos (two_zpow_pos e)]
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
        have h3 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
        exact h3.trans (le_mul_of_one_le_left (two_zpow_pos e).le h1)
      have e1 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
      rw [e1] at hm
      have : η ≤ 1 / 2 ^ 260 := by
        rw [show (1 : ℝ) / 2 ^ 260 = 2 ^ (-260 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [this, hm]
    have b123 := bnd h123
    have e4 : val (r20RN w x) - ρ = (val (r20RN w x) - (val d + val E)) +
        (val d - (X * q1 - K / 64 + X * q2)) + (val E - X * q3) + X * (q1 + q2 + q3 - 1 / Real.pi) := by
      rw [hρ]; ring
    have t2 := abs_add_le (val (r20RN w x) - (val d + val E) + (val d - (X * q1 - K / 64 + X * q2)) +
      (val E - X * q3)) (X * (q1 + q2 + q3 - 1 / Real.pi))
    have t3 := abs_add_three (val (r20RN w x) - (val d + val E)) (val d - (X * q1 - K / 64 + X * q2))
      (val E - X * q3)
    rw [← e4] at t2
    linarith only [t1, t2, t3, er, ed, ee, ad, ae, m3, hB, b123, hηX, hX0, abs_nonneg ρ, hη0]

end Mathri.Sin.Row
