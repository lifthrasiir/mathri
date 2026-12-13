/-
The output of the accurate path of the correctly rounded binary64 `pow` (`paOut`): with
`N = 2^256 + R` and `c = 2^(ie' - 2304)`, a real `s` with `|s - N·c| < 64·c` rounds to the word
`paOut R ie'` unless that is `paUnd` (`RN64`, `±∞` from the overflow threshold up).

The word counts half steps of the grid: `J± = ⌊(N ± 64)/H⌋`, `H = 2^(203+a)` the half step in units
of `c` (`a` the subnormal shift). When `J+ = J-`, or `J+` is even (a grid point, not a midpoint,
lies in `(N - 64, N + 64]`), `s/c` is strictly within `H` of `Q·2H`, `Q = ⌊(J+ + 1)/2⌋` (`paJ_near`).
-/
module

public import Mathri.Pow.F64.CR.Acc
public import Mathri.Pow.Spec
public import Mathri.Exp2.F64.CR.AccOut

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- A real `u` strictly within `E` of `N` is strictly within `H` of `Q·2H`, `Q = ⌊(J+ + 1)/2⌋`, when
`J± = ⌊(N ± E)/H⌋` are equal or `J+` is even. -/
private theorem paJ_near {N E H : ℕ} (hE : 2 * E < H) (hEN : E ≤ N)
    (hund : ¬((N + E) / H ≠ (N - E) / H ∧ (N + E) / H % 2 = 1)) {u : ℝ} (hu : |u - N| < E) :
    |u - (((N + E) / H + 1) / 2 : ℕ) * (2 * H)| < H := by
  have hH : 0 < H := by omega
  set Jp := (N + E) / H with hJp
  set Jm := (N - E) / H with hJm
  have hp1 : Jp * H ≤ N + E := Nat.div_mul_le_self _ _
  have hp2 : N + E < (Jp + 1) * H := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hH
  have hm1 : Jm * H ≤ N - E := Nat.div_mul_le_self _ _
  have hm2 : N - E < (Jm + 1) * H := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hH
  have hm1' : (Jm : ℝ) * H ≤ N - E := by
    have := (Nat.cast_le (α := ℝ)).2 hm1; push_cast [Nat.cast_sub hEN] at this; exact this
  have hp2' : (N : ℝ) + E < (Jp + 1) * H := by exact_mod_cast hp2
  have hp1' : (Jp : ℝ) * H ≤ N + E := by exact_mod_cast hp1
  have hE' : 2 * (E : ℝ) < H := by exact_mod_cast hE
  obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
  rw [abs_lt]
  rcases Nat.even_or_odd Jp with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hQ : (Jp + 1) / 2 = m := by omega
    have hQ' : ((m : ℕ) : ℝ) * (2 * H) = Jp * H := by rw [hm]; push_cast; ring
    rw [hQ, hQ']
    constructor <;> nlinarith only [hu1, hu2, hp1', hp2', hE']
  · have hJ : Jp = Jm := by
      by_contra h
      exact hund ⟨h, by omega⟩
    have hQ : (Jp + 1) / 2 = m + 1 := by omega
    have hQ' : ((m + 1 : ℕ) : ℝ) * (2 * H) = (Jp + 1) * H := by rw [hm]; push_cast; ring
    rw [hQ, hQ']
    rw [← hJ] at hm1'
    constructor <;> nlinarith only [hu1, hu2, hm1', hp2', hE']

/-- A real within less than half of `2^K` of the grid point `M·2^K` rounds to it, when its
rounding is a multiple of `2^K`. -/
private theorem roundAt_eq_of_near64 {z : ℝ} {M K : ℤ} (hmul : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K)
    (hg : OnGrid ((M : ℝ) * 2 ^ K)) (h : |z - M * 2 ^ K| < 2 ^ K / 2) :
    Model.roundAt fmt z = M * 2 ^ K := by
  obtain ⟨m, hm⟩ := hmul
  have hK : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hr := round_nearest hg z
  have hd : |((m - M : ℤ) : ℝ)| * 2 ^ K < 1 * 2 ^ K := by
    have h1 : |(m : ℝ) * 2 ^ K - M * 2 ^ K| < 2 ^ K := by
      have h2 := abs_sub_le ((m : ℝ) * 2 ^ K) z (M * 2 ^ K)
      have h3 : |(m : ℝ) * 2 ^ K - z| ≤ |M * 2 ^ K - z| := hm ▸ hr
      rw [abs_sub_comm (M * 2 ^ K : ℝ) z] at h3
      linarith only [h, h2, h3]
    rw [show (m : ℝ) * 2 ^ K - M * 2 ^ K = ((m - M : ℤ) : ℝ) * 2 ^ K by push_cast; ring,
      abs_mul, abs_of_pos hK] at h1
    linarith only [h1]
  have h1 : |((m - M : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_right hd hK.le
  rw [← Int.cast_abs] at h1
  have h2 : |m - M| < 1 := by exact_mod_cast h1
  rw [hm, show m = M by rw [abs_lt] at h2; omega]

private theorem paOvf_le : ovf64 = (2 ^ 257 - 2 ^ 203) * (2 : ℝ) ^ (767 : ℤ) := by
  rw [ovf64_def]; norm_num

/-- `RN64` of a real `s > 0` from `ovf64 ≤ s` and the word of `+∞`. -/
theorem rn64_inf {s : ℝ} (hs : ovf64 ≤ s) : RN64 (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) s := by
  have hs0 : 0 < s := lt_of_lt_of_le (by rw [ovf64_def]; norm_num) hs
  refine ⟨fun h => absurd (abs_of_pos hs0 ▸ h) (not_lt.2 hs), fun _ => ?_⟩
  unfold infOf64; rw [ite_eq_right (not_lt.2 hs0.le)]

/-- `RN64` of `s ≥ 0` below `ovf64` from a finite word holding `RN(s)`. -/
theorem rn64_fin {s : ℝ} {w : ℕ} (hs0 : 0 ≤ s) (hs : s < ovf64)
    (hfin : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64))
    (hval : val (ExecFloat.Binary.ofNatBits w : Binary64) = Model.roundAt fmt s) :
    RN64 (ExecFloat.Binary.ofNatBits w) s :=
  ⟨fun _ => ⟨hfin, hval⟩, fun h => absurd (abs_of_nonneg hs0 ▸ h) (not_le.2 hs)⟩

/-- The half step `2^203` and `(2^256 + R + 64)/2^203 ≤ 2^54` for `R < 2^256 - 64`. -/
private theorem paJ_bounds {R sh : ℕ} (hR : R < 2 ^ 256) :
    2 ^ 53 / 2 ^ sh ≤ (2 ^ 256 + R + 64) / 2 ^ (203 + sh) ∧
      (2 ^ 256 + R + 64) / 2 ^ (203 + sh) ≤ 2 ^ 54 / 2 ^ sh := by
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  constructor
  · apply Nat.div_le_div_right
    rw [Nat.le_div_iff_mul_le (by positivity)]; norm_num; omega
  · apply Nat.div_le_div_right
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]; norm_num; omega

/-- **The output**: `paOut R ie'` holds `RN64(s)` unless it is `paUnd`, for `s` within `64·c` of
`(2^256 + R)·c`, `c = 2^(ie' - 2304)`. -/
theorem paOut_spec {R ie' : ℕ} {s : ℝ} (hR : R < 2 ^ 256)
    (hs : |s - (2 ^ 256 + R : ℕ) * (2 : ℝ) ^ ((ie' : ℤ) - 2304)| < 64 * (2 : ℝ) ^ ((ie' : ℤ) - 2304))
    (hne : paOut R ie' ≠ paUnd) :
    paOut R ie' < 2 ^ 64 ∧ RN64 (ExecFloat.Binary.ofNatBits (paOut R ie')) s := by
  set c : ℝ := (2 : ℝ) ^ ((ie' : ℤ) - 2304) with hc
  have hc0 : 0 < c := by positivity
  set N := 2 ^ 256 + R with hN
  have hNr : (N : ℝ) = 2 ^ 256 + R := by rw [hN]; push_cast; ring
  have hR' : (R : ℝ) < 2 ^ 256 := by exact_mod_cast hR
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  have hsl : (2 ^ 256 - 64) * c < s := by
    have : 2 ^ 256 * c ≤ N * c := mul_le_mul_of_nonneg_right (by rw [hNr]; linarith only [show (0:ℝ) ≤ R by positivity]) hc0.le
    linarith only [this, hs1]
  have hsu : s < (2 ^ 257 + 64) * c := by
    have : (N : ℝ) * c ≤ 2 ^ 257 * c := mul_le_mul_of_nonneg_right (by rw [hNr]; linarith only [hR']) hc0.le
    linarith only [this, hs2]
  have hs0 : 0 < s := lt_trans (by positivity) hsl
  unfold paOut at hne ⊢
  by_cases hov : 3072 ≤ ie'
  · rw [ite_eq_left hov]
    refine ⟨by norm_num, rn64_inf ?_⟩
    have hc1 : (2 : ℝ) ^ (768 : ℤ) ≤ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [paOvf_le]
    have : (2 ^ 257 - 2 ^ 203) * (2 : ℝ) ^ (767 : ℤ) ≤ (2 ^ 256 - 64) * 2 ^ (768 : ℤ) := by norm_num
    nlinarith only [this, hc1, hsl]
  rw [ite_eq_right hov] at hne ⊢
  by_cases hun : ie' < 972
  · rw [ite_eq_left hun]
    refine ⟨by norm_num, rn64_fin hs0.le ?_ ?_ ?_⟩
    · have hc1 : c ≤ (2 : ℝ) ^ (-1333 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h1 : (2 ^ 257 + 64) * (2 : ℝ) ^ (-1333 : ℤ) < ovf64 := by rw [ovf64_def]; norm_num
      have := mul_le_mul_of_nonneg_left hc1 (show (0 : ℝ) ≤ 2 ^ 257 + 64 by norm_num)
      exact (hsu.trans_le this).trans h1
    · exact (of_decodes (w := 0) (q := 0) (by decide +kernel)).1
    · rw [(of_decodes (w := 0) (q := 0) (by decide +kernel)).2]
      have hc1 : c ≤ (2 : ℝ) ^ (-1333 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hsm : s < 2 ^ (-1074 : ℤ) / 2 := by
        have h1 : (2 ^ 257 + 64) * (2 : ℝ) ^ (-1333 : ℤ) < 2 ^ (-1074 : ℤ) / 2 := by norm_num
        have h2 := mul_le_mul_of_nonneg_left hc1 (show (0 : ℝ) ≤ 2 ^ 257 + 64 by norm_num)
        exact (hsu.trans_le h2).trans h1
      have e := roundAt_eq_of_near64 (z := s) (M := 0) (K := -1074)
        (Exp2.roundAt_mul_of_step (le_refl _) (Or.inl rfl))
        (by simpa using onGrid_of_int_le 0 (-1074) (by norm_num) (le_refl _))
        (by rw [Int.cast_zero, zero_mul, sub_zero, abs_of_pos hs0]; exact hsm)
      rw [e]; simp
  rw [ite_eq_right hun] at hne ⊢
  -- the half-step count
  set sh := paSh ie' with hshd
  set H := 2 ^ (203 + sh) with hHd
  have hJdiv : ∀ M, M / 2 ^ 203 / 2 ^ sh = M / H := fun M => by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hEu : (paEU : ℕ) = 64 := rfl
  rw [hJdiv, hJdiv, hEu] at hne ⊢
  have hH : 2 * 64 < H := by
    have : 2 ^ 203 ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 * 64 < 2 ^ 203 := by norm_num
    omega
  have hund : ¬((N + 64) / H ≠ (N - 64) / H ∧ (N + 64) / H % 2 = 1) := by
    intro h; apply hne; rw [ite_eq_left h]
  rw [ite_eq_right hund]
  set Q := ((N + 64) / H + 1) / 2 with hQd
  have hnear := paJ_near hH (by rw [hN]; omega) hund (u := s / c) (by
    rw [abs_lt]; constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hc0]; push_cast; linarith only [hs1]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hc0]; push_cast; linarith only [hs2])
  obtain ⟨hJ1, hJ2⟩ := paJ_bounds (sh := sh) hR
  rw [← hN, ← hHd] at hJ1 hJ2
  -- `g = 2H·c = 2^e` is the grid step
  set e : ℤ := (ie' : ℤ) - 2100 + sh with hed
  have hgc : 2 * (H : ℝ) * c = (2 : ℝ) ^ e := by
    rw [hc, hHd, hed]; push_cast
    rw [← pow_succ', ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact congrArg (HPow.hPow (2 : ℝ)) (by push_cast; ring)
  have hHc : (H : ℝ) * c = (2 : ℝ) ^ e / 2 := by
    rw [← hgc]; ring
  -- `|s - Q·2^e| < 2^e/2`
  have hnear' : |s - (Q : ℝ) * 2 ^ e| < 2 ^ e / 2 := by
    have := mul_lt_mul_of_pos_right hnear hc0
    rw [← abs_of_pos hc0, ← abs_mul, abs_of_pos hc0] at this
    have e1 : (s / c - (Q : ℝ) * (2 * (H : ℝ))) * c = s - Q * 2 ^ e := by
      rw [← hgc]; field_simp
    rwa [e1, hHc] at this
  by_cases hnorm : 1026 ≤ ie'
  · -- normal: `a = 0`, `e = ie' - 2100`
    have hsh0 : sh = 0 := by rw [hshd, paSh, ite_eq_left hnorm]
    rw [ite_eq_left hnorm]
    rw [hsh0, pow_zero, Nat.div_one] at hJ1 hJ2
    have hQ1 : 2 ^ 52 ≤ Q := by rw [hQd]; omega
    have hQ2 : Q ≤ 2 ^ 53 := by rw [hQd]; omega
    have he : e = (ie' : ℤ) - 2100 := by rw [hed, hsh0]; ring
    -- the rounding is a multiple of `2^e` (or `2^(e-1)` just below `2^(e+52)`, where `Q = 2^52`)
    have hrnd : Model.roundAt fmt s = (Q : ℝ) * 2 ^ e := by
      have hgQ : OnGrid ((Q : ℤ) * (2 : ℝ) ^ e) := onGrid_of_int_le Q e
        (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hQ2) (by omega)
      have hcE : (2 : ℝ) ^ (e + 52) = 2 ^ 256 * c := by
        rw [hc, he, show (2 : ℝ) ^ 256 = 2 ^ (256 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        exact congrArg (HPow.hPow (2 : ℝ)) (by ring)
      by_cases hbig : e = -1074 ∨ (2 : ℝ) ^ (e + 52) ≤ s
      · have := roundAt_eq_of_near64 (M := Q) (Exp2.roundAt_mul_of_step (by omega) hbig) hgQ
          (by simpa using hnear')
        simpa using this
      · push Not at hbig
        obtain ⟨hne1074, hlt⟩ := hbig
        rw [hcE] at hlt
        -- `Q = 2^52`
        have hNs : N < 2 ^ 256 + 64 := by
          have : (N : ℝ) * c < (2 ^ 256 + 64) * c := by linarith only [hs1, hlt, hc0]
          exact_mod_cast lt_of_mul_lt_mul_right this hc0.le
        have hQ52 : Q = 2 ^ 52 := by
          rw [hQd]
          have : (N + 64) / H = 2 ^ 53 := by
            rw [hsh0, Nat.add_zero] at hHd
            rw [hHd]
            exact Nat.div_eq_of_lt_le (by rw [← pow_add]; omega) (by omega)
          rw [this]; norm_num
        have hgQ' : OnGrid (((2 * Q : ℕ) : ℤ) * (2 : ℝ) ^ (e - 1)) := onGrid_of_int_le _ _
          (by rw [abs_of_nonneg (by positivity)]; push_cast; rw [hQ52]; norm_num) (by omega)
        have e2 : (((2 * Q : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (e - 1) = Q * 2 ^ e := by
          rw [zpow_sub₀ (by norm_num)]; push_cast; ring
        have hstep : (2 : ℝ) ^ (e - 1 + 52) ≤ s := by
          have : (2 : ℝ) ^ (e - 1 + 52) = 2 ^ 255 * c := by
            rw [show e - 1 + 52 = (e + 52) - 1 by ring, zpow_sub₀ (by norm_num), hcE]; ring
          rw [this]; nlinarith only [hsl, hc0]
        have := roundAt_eq_of_near64 (M := ((2 * Q : ℕ) : ℤ))
          (Exp2.roundAt_mul_of_step (by omega) (Or.inr hstep)) hgQ' (by
            rw [e2, zpow_sub₀ (by norm_num), zpow_one]
            -- `|s - 2^256·c| < 64·c ≤ 2^e/4`
            have h2e : (2 : ℝ) ^ e = 2 ^ 204 * c := by
              rw [hc, he, show (2 : ℝ) ^ 204 = 2 ^ (204 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
              exact congrArg (HPow.hPow (2 : ℝ)) (by ring)
            have hQc : (Q : ℝ) * 2 ^ e = 2 ^ 256 * c := by
              rw [hQ52, h2e]; push_cast; ring
            have h64 : 64 * c ≤ 2 ^ e / 2 / 2 := by
              rw [h2e]; linarith only [hc0]
            rw [hQc, abs_lt]; constructor <;> nlinarith only [hs1, hs2, hlt, h64, hNr, hc0, hR'])
        rw [this, e2]
    have hval_ok : ∀ w : ℕ, Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) →
        val (ExecFloat.Binary.ofNatBits w : Binary64) = (Q : ℝ) * 2 ^ e → s < ovf64 →
        w < 2 ^ 64 → w < 2 ^ 64 ∧ RN64 (ExecFloat.Binary.ofNatBits w) s :=
      fun w hf hv hso hw => ⟨hw, rn64_fin hs0.le hso hf (by rw [hv, hrnd])⟩
    have hsQ : s < (Q : ℝ) * 2 ^ e + 2 ^ e / 2 := by linarith only [(abs_lt.1 hnear').2]
    rcases lt_or_eq_of_le hQ2 with hQ3 | hQ3
    · -- `Q < 2^53`: biased exponent `ie' - 1025`, fraction `Q - 2^52`
      have hw : Q + (ie' - 1026) * 2 ^ 52 = (if false then 2 ^ 63 else 0) + (ie' - 1025) * 2 ^ 52 + (Q - 2 ^ 52) := by
        simp only [Bool.false_eq_true, ite_false]; omega
      obtain ⟨hf, hv⟩ := val_ofNatBits_normal false (ie' - 1025) (Q - 2 ^ 52) (by omega) (by omega) (by omega)
      rw [← hw] at hf hv
      refine hval_ok _ hf ?_ ?_ (by omega)
      · rw [hv, he]; simp only [Bool.false_eq_true, ite_false, one_mul]
        rw [show 2 ^ 52 + (Q - 2 ^ 52) = Q by omega]
        exact congrArg (HMul.hMul _) (congrArg (HPow.hPow (2 : ℝ)) (by push_cast [show 1025 ≤ ie' by omega]; ring))
      · -- `s < (Q + 1/2)·2^e ≤ (2^53 - 1/2)·2^971 = ovf64`
        have hQr : (Q : ℝ) ≤ 2 ^ 53 - 1 := by
          have : Q + 1 ≤ 2 ^ 53 := hQ3
          have : (Q : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast this
          linarith only [this]
        have hel : (2 : ℝ) ^ e ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by rw [he]; omega)
        have : ovf64 = (2 ^ 53 - 1 + 1 / 2) * (2 : ℝ) ^ (971 : ℤ) := by rw [ovf64_def]; norm_num
        rw [this]
        have he0 : (0 : ℝ) < 2 ^ e := by positivity
        nlinarith only [hsQ, hQr, hel, he0]
    · -- `Q = 2^53`: the next binade, `+∞` at `ie' = 3071`
      by_cases htop : ie' = 3071
      · have hw : Q + (ie' - 1026) * 2 ^ 52 = 0x7ff0000000000000 := by rw [hQ3, htop]; norm_num
        rw [hw]
        refine ⟨by norm_num, rn64_inf ?_⟩
        have hsg : (Q : ℝ) * 2 ^ e - 2 ^ e / 2 < s := by linarith only [(abs_lt.1 hnear').1]
        have : (Q : ℝ) * 2 ^ e - 2 ^ e / 2 = ovf64 := by
          rw [hQ3, he, htop, ovf64_def]; norm_num
        linarith only [hsg, this]
      · have hw : Q + (ie' - 1026) * 2 ^ 52 = (if false then 2 ^ 63 else 0) + (ie' - 1024) * 2 ^ 52 + 0 := by
          simp only [Bool.false_eq_true, ite_false]; omega
        obtain ⟨hf, hv⟩ := val_ofNatBits_normal false (ie' - 1024) 0 (by omega) (by omega) (by norm_num)
        rw [← hw] at hf hv
        refine hval_ok _ hf ?_ ?_ (by omega)
        · rw [hv, he, hQ3]; simp only [Bool.false_eq_true, ite_false, one_mul, add_zero]
          rw [show ((ie' - 1024 : ℕ) : ℤ) - 1075 = ((ie' : ℤ) - 2100) + 1 by push_cast [show 1024 ≤ ie' by omega]; ring,
            zpow_add_one₀ (by norm_num)]
          push_cast; ring
        · have hel : (2 : ℝ) ^ e ≤ 2 ^ (970 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by rw [he]; omega)
          have : (2 ^ 53 + 1 / 2) * (2 : ℝ) ^ (970 : ℤ) < ovf64 := by rw [ovf64_def]; norm_num
          have he0 : (0 : ℝ) < 2 ^ e := by positivity
          rw [hQ3] at hsQ; push_cast at hsQ
          nlinarith only [hsQ, hel, he0, this]
  · -- subnormal: `a = 1026 - ie'`, `e = -1074`
    have hsh : sh = 1026 - ie' := by rw [hshd, paSh, ite_eq_right hnorm]
    rw [ite_eq_right hnorm, Nat.zero_mul, Nat.add_zero]
    have he : e = -1074 := by rw [hed, hsh]; push_cast [show ie' ≤ 1026 by omega]; ring
    have hQ2 : Q ≤ 2 ^ 52 := by
      have : 2 ^ 54 / 2 ^ sh ≤ 2 ^ 53 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
        have : 2 ^ 1 ≤ 2 ^ sh := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith only [this]
      rw [hQd]; omega
    obtain ⟨hf, hv⟩ := Mathri.F64.val_ofNatBits_grid false 0 Q (by omega) (by norm_num) (Or.inl rfl)
    have hw : (if false then 2 ^ 63 else 0) + 0 * 2 ^ 52 + Q = Q := by simp
    rw [hw] at hf hv
    refine ⟨by omega, rn64_fin hs0.le ?_ hf ?_⟩
    · have hel : (2 : ℝ) ^ e ≤ 1 := by rw [he]; norm_num
      have : (2 ^ 52 + 1) * (1 : ℝ) < ovf64 := by rw [ovf64_def]; norm_num
      have hQr : (Q : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hQ2
      have he0 : (0 : ℝ) < 2 ^ e := by positivity
      have hsQ : s < (Q : ℝ) * 2 ^ e + 2 ^ e / 2 := by linarith only [(abs_lt.1 hnear').2]
      nlinarith only [hsQ, hQr, hel, he0, this]
    · rw [hv]
      simp only [Bool.false_eq_true, ite_false, one_mul, Nat.cast_zero, zero_sub]
      have := roundAt_eq_of_near64 (M := Q) (Exp2.roundAt_mul_of_step (by omega) (Or.inl he))
        (onGrid_of_int_le Q e (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hQ2.trans (by norm_num))
          (by omega)) (by simpa using hnear')
      rw [← he]; simpa using this.symm

end Mathri.Pow
