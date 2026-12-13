/-
Reduction modulo π/2 into a pair `hi + lo`, for the faithful (`p = 0`) sine.

    t  = fma(x, 2/π, 0x1.8p23)          -- k = t - 0x1.8p23, t's two low bits are k mod 4
    j  = t - 0x1.8p23                    -- exact
    r1 = fma(j, -P1, x)                  -- exact
    ph = j * P2;  pl = fma(j, P2, -ph)   -- TwoProd: pl is exact
    m  = fma(j, P3, pl)
    hi = r1 - ph
    e  = (r1 - hi) - ph                  -- Fast2Sum: both steps exact
    lo = e - m

`redQ_spec`: `hi + lo` is within `redA0 + 2u²|hi|` of `ρ = x - kπ/2`, and `lo` is small.
-/
module

public import Mathri.Sin.F32.CW
public import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Sin

open Mathri.F32 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The reduction: the quotient word `t`, then `hi` and `lo`. -/
def redQ (IP SH NP1 P2 P3 x : Binary32) : Binary32 × Binary32 × Binary32 :=
  let t := ExecFloat.Binary.fma x IP SH
  let j := t - SH
  let r1 := ExecFloat.Binary.fma j NP1 x
  let ph := j * P2
  let m := ExecFloat.Binary.fma j P3 (ExecFloat.Binary.fma j P2 (-ph))
  let hi := r1 - ph
  (t, hi, (r1 - hi - ph) - m)

/-- A bound on `|m|`. -/
noncomputable def redM (Kmax p2 p3 : ℝ) : ℝ := (1 + u) * (Kmax * |p3| + u * Kmax * |p2| + η) + η

/-- The absolute part of the reduction error. -/
noncomputable def redA0 (Kmax p2 p3 τ : ℝ) : ℝ :=
  Kmax * τ + u * (Kmax * |p3| + u * Kmax * |p2| + η) + η + u * (2 * η + redM Kmax p2 p3) + η

/-- The absolute part of the bound on `|lo|`. -/
noncomputable def redL0 (Kmax p2 p3 : ℝ) : ℝ := (1 + u) * (2 * η + redM Kmax p2 p3) + η

/-- `lin`, restricted to the listed facts (a much smaller problem than `linarith` on the whole
context). -/
local macro "linG" "[" ts:term,* "]" : tactic =>
  `(tactic| (generalize u = U at *; generalize η = E at *; linarith only [$ts,*]))

private theorem u_le_half : u ≤ 1 / 2 := by rw [u_eq]; norm_num
private theorem u_nonneg : 0 ≤ u := by rw [u_eq]; norm_num
private theorem η_nonneg : 0 ≤ η := by rw [η_eq]; norm_num

set_option maxRecDepth 8000 in
/-- TwoProd with an FMA: `ph = RN(k·p2)` and `fma(j, P2, -ph) = k·p2 - ph` exactly. -/
private theorem twoProd_fma {kf P2 : Binary32} {k m2 e2 : ℤ} {p2 : ℝ}
    (hkfin : Fin32 kf) (hP2f : Fin32 P2) (hkf : val kf = k) (hP2 : val P2 = p2)
    (hm2 : p2 = m2 * 2 ^ e2) (hm2' : |m2| < 2 ^ 24) (he2 : -149 ≤ e2) (hk24 : |k| < 2 ^ 24)
    (hsmall : |(k : ℝ) * p2| ≤ 1) :
    Fin32 (kf * P2) ∧ val (kf * P2) = Model.roundAt fmt (k * p2) ∧
      Fin32 (ExecFloat.Binary.fma kf P2 (-(kf * P2))) ∧
      val (ExecFloat.Binary.fma kf P2 (-(kf * P2))) = k * p2 - val (kf * P2) := by
  have hphfin : Fin32 (kf * P2) := mul_fin hkfin hP2f (by
    rw [hkf, hP2, two_127]; linarith only [hsmall])
  have hph : val (kf * P2) = Model.roundAt fmt (k * p2) := by rw [mul_val hphfin, hkf, hP2]
  have herr := round_err ((k : ℝ) * p2)
  rw [← hph] at herr
  have hg : OnGrid ((k : ℝ) * p2 - val (kf * P2)) := by
    have hk48 : |k * m2| < 2 ^ 48 := by
      rw [abs_mul]
      calc |k| * |m2| < 2 ^ 24 * 2 ^ 24 :=
            mul_lt_mul'' hk24 hm2' (abs_nonneg _) (abs_nonneg _)
        _ = 2 ^ 48 := by norm_num
    have := onGrid_neg (round_err_onGrid (k * m2) e2 hk48 he2)
    rw [hph, hm2]; push_cast at this ⊢
    convert this using 1; ring_nf
  have hu0 := u_nonneg
  have hu1 := u_le_half
  have hη : η ≤ 1 := by rw [η_eq]; norm_num
  have hfin : Fin32 (ExecFloat.Binary.fma kf P2 (-(kf * P2))) :=
    fma_fin hkfin hP2f (neg_fin hphfin) (by
      rw [hkf, hP2, val_neg hphfin, two_127, ← sub_eq_add_neg, abs_sub_comm]
      have := mul_le_mul hu1 hsmall (abs_nonneg _) (by norm_num)
      linG [herr, this, hη])
  refine ⟨hphfin, hph, hfin, ?_⟩
  rw [fma_exact hfin, hkf, hP2, val_neg hphfin, ← sub_eq_add_neg]
  rw [hkf, hP2, val_neg hphfin, ← sub_eq_add_neg]; exact hg

set_option maxRecDepth 8000 in
/-- Fast2Sum for `hi = RN(r1 - ph)`: `(r1 - hi) - ph` is computed exactly. Either `ph = 0`, or
`r1` is a multiple of `2^-24` and `ph` is a normal number below `1/2`. -/
private theorem fast2sum_sub {r1 ph : Binary32} (hr1fin : Fin32 r1) (hphfin : Fin32 ph)
    (hlt : |val r1 - val ph| < 1) (hph : |val ph| < 1 / 2)
    (hcase : val ph = 0 ∨ ((∃ n1 : ℤ, val r1 = n1 * 2 ^ (-24 : ℤ)) ∧
      (1 : ℝ) / 2 ^ 110 ≤ |val ph|)) :
    Fin32 (r1 - ph) ∧ val (r1 - ph) = Model.roundAt fmt (val r1 - val ph) ∧
      Fin32 (r1 - (r1 - ph) - ph) ∧
      val (r1 - (r1 - ph) - ph) = val r1 - val ph - val (r1 - ph) := by
  have hu0 := u_nonneg
  have hu1 := u_le_half
  have hη : η ≤ 1 / 4 := by rw [η_eq]; norm_num
  have hhifin : Fin32 (r1 - ph) := sub_fin hr1fin hphfin (by rw [two_127]; linarith only [hlt])
  have hhi : val (r1 - ph) = Model.roundAt fmt (val r1 - val ph) := sub_val hhifin
  have herr := round_err (val r1 - val ph)
  rw [← hhi] at herr
  have hherr : |val (r1 - ph) - (val r1 - val ph)| ≤ 1 := by
    have := mul_le_mul hu1 hlt.le (abs_nonneg _) (by norm_num)
    linG [herr, this, hη]
  have hdg : OnGrid (val r1 - val (r1 - ph)) := by
    rcases hcase with h0 | ⟨⟨n1, hn1⟩, hl⟩
    · rw [hhi, h0, sub_zero, roundAt_of_onGrid (onGrid_val hr1fin), sub_self]
      exact onGrid_zero
    have hph0 : val ph ≠ 0 := by
      intro h; rw [h, abs_zero] at hl; norm_num at hl
    obtain ⟨E, hE1, hE2⟩ := exists_binade hph0
    have hEu : E ≤ -1 := by
      have : (2 : ℝ) ^ E < 2 ^ (0 : ℤ) := by rw [zpow_zero]; linarith only [hE1, hph]
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    have hEl : -126 ≤ E := by
      have h110 : (1 : ℝ) / 2 ^ 110 = 2 ^ (-110 : ℤ) := by norm_num
      rw [h110] at hl
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hl.trans_lt hE2)
      omega
    have hlt' : |val r1 - val ph| < 2 ^ ((-24 : ℤ) + 24) := by
      rw [show (-24 : ℤ) + 24 = 0 by norm_num, zpow_zero]; exact hlt
    rw [hhi]
    exact sub_round_onGrid (-24) E ⟨n1, hn1⟩ (onGrid_val hphfin) hE1 hE2 (by omega) hlt' hEl
  have e1 : val r1 - val (r1 - ph) = val ph - (val (r1 - ph) - (val r1 - val ph)) := by ring
  have hdb : |val r1 - val (r1 - ph)| ≤ 2 := by
    rw [e1]; have := abs_sub (val ph) (val (r1 - ph) - (val r1 - val ph)); linarith only [this, hph, hherr]
  have hdfin : Fin32 (r1 - (r1 - ph)) := sub_fin hr1fin hhifin (by rw [two_127]; linarith only [hdb])
  have hd : val (r1 - (r1 - ph)) = val r1 - val (r1 - ph) := sub_exact hdfin hdg
  have heg : OnGrid (val r1 - val (r1 - ph) - val ph) := by
    have := add_err_onGrid (onGrid_val hr1fin) (onGrid_neg (onGrid_val hphfin))
    rw [← sub_eq_add_neg, ← hhi] at this
    convert this using 1; ring
  have hefin : Fin32 (r1 - (r1 - ph) - ph) := sub_fin hdfin hphfin (by
    rw [hd, two_127, show val r1 - val (r1 - ph) - val ph = -(val (r1 - ph) - (val r1 - val ph)) by
      ring, abs_neg]
    linarith only [hherr])
  refine ⟨hhifin, hhi, hefin, ?_⟩
  rw [sub_exact hefin (by rw [hd]; exact heg), hd]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- `redQ_spec` for a shift `1.5·2^23 + c`, `c ≤ 1`: the quotient word is `k + c` modulo 4. -/
theorem redQ_spec_c {IP SH NP1 P2 P3 : Binary32} {c : ℕ} (hc : c ≤ 1)
    {ip p1 p2 p3 M B0 τ : ℝ} {m1 m2 e2 : ℤ} {Kmax : ℝ}
    (hIPf : Fin32 IP) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 P2) (hP3f : Fin32 P3)
    (hIP : val IP = ip) (hSH : val SH = 12582912 + c)
    (hP1 : val NP1 = -p1) (hP2 : val P2 = p2) (hP3 : val P3 = p3)
    (hm1 : p1 = m1 * 2 ^ (-23 : ℤ)) (hm2 : p2 = m2 * 2 ^ e2) (hm2' : |m2| < 2 ^ 24)
    (he2 : -149 ≤ e2)
    (hMip : M * |ip| ≤ 2097152) (hip1 : |ip| ≤ 1) (hKmax : M * |ip| + 1 / 2 ≤ Kmax)
    (hK24 : Kmax < 2 ^ 24)
    (hB0 : Real.pi / 2 * (1 / 2 + M * |2 / Real.pi - ip|) ≤ B0)
    (h1 : B0 + Kmax * |Real.pi / 2 - p1| + 2 * Kmax * |p2| + 1 / 16 < 1)
    (hp2 : (1 : ℝ) / 2 ^ 100 ≤ |p2|) (hp3 : Kmax * |p3| ≤ 1)
    (hτ : |Real.pi / 2 - p1 - p2 - p3| ≤ τ)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    ∃ k : ℤ, |(k : ℝ)| ≤ Kmax ∧
      (ExecFloat.Binary.toNatBits (redQ IP SH NP1 P2 P3 x).1 : ℤ) % 4 = (k + c) % 4 ∧
      Fin32 (redQ IP SH NP1 P2 P3 x).2.1 ∧ Fin32 (redQ IP SH NP1 P2 P3 x).2.2 ∧
      |val x - k * (Real.pi / 2)| ≤ B0 ∧
      |val (redQ IP SH NP1 P2 P3 x).2.1 + val (redQ IP SH NP1 P2 P3 x).2.2 -
          (val x - k * (Real.pi / 2))| ≤
        redA0 Kmax p2 p3 τ + u ^ 2 * (1 + 2 * u) * |val (redQ IP SH NP1 P2 P3 x).2.1| ∧
      |val (redQ IP SH NP1 P2 P3 x).2.2| ≤
        redL0 Kmax p2 p3 + u * (1 + 2 * u) * (1 + u) * |val (redQ IP SH NP1 P2 P3 x).2.1| ∧
      (k = 0 → val (redQ IP SH NP1 P2 P3 x).2.1 = val x ∧
        val (redQ IP SH NP1 P2 P3 x).2.2 = 0) := by
  have hu0 := u_nonneg
  have hu1 := u_le_half
  have hη0 := η_nonneg
  have hη1 : η ≤ 1 / 64 := by rw [η_eq]; norm_num
  have hη100 : η ≤ (1 : ℝ) / 2 ^ 100 / 4 := by rw [η_eq]; norm_num
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hπ3 : 3 < Real.pi := Real.pi_gt_three
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hK0 : (0 : ℝ) ≤ Kmax := by linarith only [hKmax, mul_nonneg hM0 (abs_nonneg ip)]
  unfold redQ
  simp only
  -- the quotient `k`
  have hsmall : |val x * val IP| ≤ 2097152 := by
    rw [abs_mul, hIP]
    exact (mul_le_mul_of_nonneg_right hM (abs_nonneg ip)).trans hMip
  obtain ⟨htf, n, hn, hnz, hnlo, hnhi⟩ := shift_round_c hc hx hIPf hSHf hSH hsmall
  rw [hIP] at hnz
  have hw4 := toNatBits_mod_four _ htf n hn hnlo hnhi
  generalize ExecFloat.Binary.fma x IP SH = t at htf hn hw4 ⊢
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k + 12582912 + c := ⟨n - 12582912 - c, by ring⟩
  push_cast at hnz hn
  have hk : |val x * ip - k| ≤ 1 / 2 := by
    rw [abs_le] at hnz ⊢; constructor <;> linarith only [hnz.1, hnz.2]
  have hkK : |(k : ℝ)| ≤ Kmax := by
    have h1 := abs_sub_abs_le_abs_sub (k : ℝ) (val x * ip)
    rw [abs_sub_comm] at h1
    have h2 : |val x * ip| ≤ M * |ip| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
    linarith only [h1, h2, hk, hKmax]
  have hk24 : |k| < 2 ^ 24 := by
    have : |(k : ℝ)| < 2 ^ 24 := hkK.trans_lt hK24
    rw [← Int.cast_abs] at this; exact_mod_cast this
  refine ⟨k, hkK, by rw [hw4]; omega, ?_⟩
  -- `j = t - 1.5·2^23 = k` exactly
  have hkfin : Fin32 (t - SH) := sub_fin htf hSHf (by
    rw [hn, hSH, two_127, abs_le]
    have := abs_lt.1 (show |(k : ℝ)| < 2 ^ 24 by
      rw [← Int.cast_abs]; exact_mod_cast hk24)
    constructor <;> linarith)
  have hkf : val (t - SH) = k := by
    rw [sub_exact hkfin (by
        rw [hn, hSH, show (k : ℝ) + 12582912 + c - (12582912 + c) = k by ring]
        simpa using onGrid_of_int k 0 hk24 (by norm_num)), hn, hSH]
    ring
  generalize t - SH = kf at hkfin hkf ⊢
  -- `ρ = x - kπ/2`
  have hρB0 : |val x - k * (Real.pi / 2)| ≤ B0 := by
    have e : val x - k * (Real.pi / 2) =
        Real.pi / 2 * ((val x * ip - k) + val x * (2 / Real.pi - ip)) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    refine le_trans ?_ hB0
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_add_le _ _).trans (add_le_add hk ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  have hB00 : 0 ≤ B0 := (abs_nonneg _).trans hρB0
  have hB34 : 3 / 4 ≤ B0 := by
    have : 0 ≤ M * |2 / Real.pi - ip| := by positivity
    have h34 : 3 / 2 * (1 / 2) ≤ Real.pi / 2 * (1 / 2 + M * |2 / Real.pi - ip|) :=
      mul_le_mul (by linarith only [hπ3]) (by linarith only [this]) (by norm_num) (by positivity)
    linarith only [h34, hB0]
  have hkp1 : |(k : ℝ) * (Real.pi / 2 - p1)| ≤ Kmax * |Real.pi / 2 - p1| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hkK (abs_nonneg _)
  have hkp2 : |(k : ℝ) * p2| ≤ Kmax * |p2| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hkK (abs_nonneg _)
  have hkp3 : |(k : ℝ) * p3| ≤ Kmax * |p3| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hkK (abs_nonneg _)
  have hkτ : |(k : ℝ) * (Real.pi / 2 - p1 - p2 - p3)| ≤ Kmax * τ := by
    rw [abs_mul]; exact mul_le_mul hkK hτ (abs_nonneg _) hK0
  have hp1n : 0 ≤ Kmax * |Real.pi / 2 - p1| := by positivity
  have hp2n : 0 ≤ Kmax * |p2| := by positivity
  -- first step, exact: `r1 = x - k·p1`
  have hxkp1 : |val x - k * p1| ≤ B0 + Kmax * |Real.pi / 2 - p1| := by
    have e : val x - k * p1 = (val x - k * (Real.pi / 2)) + k * (Real.pi / 2 - p1) := by ring
    rw [e]
    have := abs_add_le (val x - k * (Real.pi / 2)) (k * (Real.pi / 2 - p1))
    linarith only [this, hρB0, hkp1]
  have hr1g : k ≠ 0 → ∃ n1 : ℤ, val x - k * p1 = n1 * 2 ^ (-24 : ℤ) := by
    intro hk0
    have hx1 : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have h1' : |(k : ℝ)| ≤ |val x * ip| + 1 / 2 := by
        have := abs_sub_abs_le_abs_sub (k : ℝ) (val x * ip); rw [abs_sub_comm] at this
        linarith only [this, hk]
      rw [abs_mul] at h1'
      have : |val x| * |ip| ≤ |val x| * 1 := mul_le_mul_of_nonneg_left hip1 (abs_nonneg _)
      norm_num; linarith only [h1', this, hk1]
    obtain ⟨mx, hmx⟩ := exists_int_of_le (onGrid_val hx) (-1) hx1
    refine ⟨mx - 2 * k * m1, ?_⟩
    rw [hmx, hm1]; push_cast
    rw [show (-23 : ℤ) = 1 + (-24) by norm_num, zpow_add₀ (by norm_num)]
    norm_num; ring
  have hr1fin : Fin32 (ExecFloat.Binary.fma kf NP1 x) := fma_fin hkfin hP1f hx (by
    rw [hkf, hP1, show (k : ℝ) * -p1 + val x = val x - k * p1 by ring, two_127]
    linarith only [hxkp1, h1, hp2n])
  have hr1 : val (ExecFloat.Binary.fma kf NP1 x) = val x - k * p1 := by
    rw [fma_exact hr1fin, hkf, hP1]
    · ring
    rw [hkf, hP1, show (k : ℝ) * -p1 + val x = val x - k * p1 by ring]
    by_cases hk0 : k = 0
    · simpa [hk0] using onGrid_val hx
    obtain ⟨n1, e⟩ := hr1g hk0
    rw [e]
    apply onGrid_of_int _ _ _ (by norm_num)
    have : |(n1 : ℝ)| * 2 ^ (-24 : ℤ) < 1 := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-24 : ℤ)), ← abs_mul, ← e]
      linarith only [hxkp1, h1, hp2n]
    have h24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 16777216 := by norm_num
    rw [h24] at this
    have : |(n1 : ℝ)| < 16777216 := by linarith only [this]
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  generalize ExecFloat.Binary.fma kf NP1 x = r1 at hr1fin hr1 ⊢
  -- TwoProd: `ph = RN(k·p2)`, `pl = k·p2 - ph`
  obtain ⟨hphfin, hph, hplfin, hpl⟩ := twoProd_fma hkfin hP2f hkf hP2 hm2 hm2' he2 hk24
    (by linarith only [hkp2, h1, hB00, hp1n])
  have hpherr := round_err ((k : ℝ) * p2)
  rw [← hph] at hpherr
  have hukp2 : u * |(k : ℝ) * p2| ≤ Kmax * |p2| / 2 :=
    (mul_le_mul hu1 hkp2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hphb : |val (kf * P2)| ≤ 2 * (Kmax * |p2|) := by
    have hd := abs_sub_abs_le_abs_sub (val (kf * P2)) (k * p2)
    by_cases hk0 : k = 0
    · rw [hph, hk0]; simp; positivity
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have h100 : (1 : ℝ) / 2 ^ 100 ≤ Kmax * |p2| :=
      hp2.trans (le_mul_of_one_le_left (abs_nonneg _) (hk1.trans hkK))
    linG [hd, hpherr, hkp2, hukp2, h100, hη100]
  have hplb : |val (ExecFloat.Binary.fma kf P2 (-(kf * P2)))| ≤ u * Kmax * |p2| + η := by
    rw [hpl, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left hkp2 hu0
    rw [← mul_assoc] at this
    linG [hpherr, this]
  generalize ExecFloat.Binary.fma kf P2 (-(kf * P2)) = pl at hplfin hpl hplb ⊢
  -- `m = RN(k·p3 + pl)`
  have hmz : |(k : ℝ) * p3 + val pl| ≤ Kmax * |p3| + u * Kmax * |p2| + η := by
    have := abs_add_le ((k : ℝ) * p3) (val pl); linG [this, hkp3, hplb]
  have hukp : u * Kmax * |p2| ≤ 1 := by
    have : u * (Kmax * |p2|) ≤ (1 / 2) * 1 :=
      mul_le_mul hu1 (by linarith only [h1, hB00, hp1n, hp2n]) (by positivity) (by norm_num)
    rw [← mul_assoc] at this; linG [this]
  have hmfin : Fin32 (ExecFloat.Binary.fma kf P3 pl) := fma_fin hkfin hP3f hplfin (by
    rw [hkf, hP3, two_127]; linG [hmz, hukp, hp3, hη1])
  have hmv : val (ExecFloat.Binary.fma kf P3 pl) = Model.roundAt fmt (k * p3 + val pl) := by
    rw [fma_val hmfin, hkf, hP3]
  have hmerr : |val (ExecFloat.Binary.fma kf P3 pl) - (k * p3 + val pl)| ≤
      u * (Kmax * |p3| + u * Kmax * |p2| + η) + η := by
    rw [hmv]; exact (round_err _).trans (by gcongr)
  have hmb : |val (ExecFloat.Binary.fma kf P3 pl)| ≤ redM Kmax p2 p3 := by
    unfold redM
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma kf P3 pl)) (k * p3 + val pl)
    linG [this, hmerr, hmz]
  generalize ExecFloat.Binary.fma kf P3 pl = m at hmfin hmerr hmb hmv ⊢
  -- Fast2Sum: `hi = RN(r1 - ph)`, `e = r1 - ph - hi` exactly
  have hr1ph : |val r1 - val (kf * P2)| < 1 := by
    have := abs_sub (val r1) (val (kf * P2))
    rw [hr1] at this ⊢
    linarith only [this, hxkp1, hphb, h1]
  obtain ⟨hhifin, hhi, hefin, he⟩ := fast2sum_sub hr1fin hphfin hr1ph
    (by linarith only [hphb, h1, hB34, hp1n]) (by
      by_cases hk0 : k = 0
      · left; rw [hph, hk0]; simp
      right
      obtain ⟨n1, hn1⟩ := hr1g hk0
      refine ⟨⟨n1, by rw [hr1, hn1]⟩, ?_⟩
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have h100 : (1 : ℝ) / 2 ^ 100 ≤ |(k : ℝ) * p2| := by
        rw [abs_mul]; exact hp2.trans (le_mul_of_one_le_left (abs_nonneg _) hk1)
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * p2) (val (kf * P2))
      rw [abs_sub_comm] at this
      have hu2 : u * |(k : ℝ) * p2| ≤ |(k : ℝ) * p2| / 2 :=
        (mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)).trans_eq (by ring)
      have h110 : (1 : ℝ) / 2 ^ 110 ≤ 1 / 2 ^ 100 / 4 := by norm_num
      linG [this, hpherr, h100, hu2, h110, hη100])
  have hhierr := round_err (val r1 - val (kf * P2))
  rw [← hhi] at hhierr
  generalize r1 - (r1 - kf * P2) - kf * P2 = ee at hefin he ⊢
  generalize r1 - kf * P2 = hi at hhifin hhi hhierr he ⊢
  -- `|e| ≤ u(1+2u)|hi| + 2η`
  have heb : |val ee| ≤ u * (1 + 2 * u) * |val hi| + 2 * η := by
    have e1 : val ee = -(val hi - (val r1 - val (kf * P2))) := by rw [he]; ring
    have e2 : |val r1 - val (kf * P2)| ≤ |val hi| + |val ee| := by
      rw [show val r1 - val (kf * P2) = val hi + val ee by rw [he]; ring]; exact abs_add_le _ _
    have e3 : |val ee| = |val hi - (val r1 - val (kf * P2))| := by rw [e1, abs_neg]
    rw [← e3] at hhierr
    have := mul_le_mul_of_nonneg_left e2 hu0
    have h4 : |val ee| - u * |val ee| ≤ u * |val hi| + η := by linG [hhierr, this]
    have h6 : 0 ≤ u * (1 - 2 * u) * |val ee| :=
      mul_nonneg (mul_nonneg hu0 (by linG [hu1])) (abs_nonneg _)
    have h7 := mul_le_mul_of_nonneg_left h4 (by linG [hu0] : (0 : ℝ) ≤ 1 + 2 * u)
    have h8 := mul_le_mul_of_nonneg_right (by linG [hu1] : 1 + 2 * u ≤ 2) hη0
    have e4 : (1 + 2 * u) * (|val ee| - u * |val ee|) = |val ee| + u * (1 - 2 * u) * |val ee| := by
      ring
    have e5 : (1 + 2 * u) * (u * |val hi| + η) = u * (1 + 2 * u) * |val hi| + (1 + 2 * u) * η := by
      ring
    linG [h7, h8, e4, e5, h6]
  -- `lo = RN(e - m)`
  have hem : |val ee - val m| ≤ u * (1 + 2 * u) * |val hi| + 2 * η + redM Kmax p2 p3 :=
    (abs_sub _ _).trans (add_le_add heb hmb)
  have hhib : |val hi| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub (val hi) (val r1 - val (kf * P2))
    have h2 : u * |val r1 - val (kf * P2)| ≤ 1 / 2 :=
      (mul_le_mul hu1 hr1ph.le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    linG [h1, h2, hhierr, hr1ph, hη1]
  have hmb8 : redM Kmax p2 p3 ≤ 8 := by
    unfold redM
    have : (1 + u) * (Kmax * |p3| + u * Kmax * |p2| + η) ≤ 2 * 3 :=
      mul_le_mul (by linG [hu1]) (by linG [hp3, hukp, hη1]) (by positivity) (by norm_num)
    linG [this, hη1]
  have hlofin : Fin32 (ee - m) := sub_fin hefin hmfin (by
    rw [two_127]
    have : u * (1 + 2 * u) * |val hi| ≤ 4 := by
      have h2 : u * (1 + 2 * u) ≤ 1 / 2 * 2 := mul_le_mul hu1 (by linG [hu1]) (by linG [hu0]) (by norm_num)
      have := mul_le_mul hhib h2 (by positivity) (by norm_num)
      linG [this]
    linG [hem, this, hmb8, hη1])
  have hloerr : |val (ee - m) - (val ee - val m)| ≤ u * |val ee - val m| + η := by
    rw [sub_val hlofin]; exact round_err _
  have huem : u * |val ee - val m| ≤ u * (u * (1 + 2 * u) * |val hi| + 2 * η + redM Kmax p2 p3) :=
    mul_le_mul_of_nonneg_left hem hu0
  refine ⟨hhifin, hlofin, hρB0, ?_, ?_, ?_⟩
  · -- `hi + lo - ρ = kτ' - (m - (k·p3 + pl)) + (lo - (e - m))`
    have e : val hi + val (ee - m) - (val x - k * (Real.pi / 2)) =
        k * (Real.pi / 2 - p1 - p2 - p3) - (val m - (k * p3 + val pl)) +
          (val (ee - m) - (val ee - val m)) := by
      rw [he, hr1, hpl]; ring
    rw [e]
    have h1' := abs_add_le (k * (Real.pi / 2 - p1 - p2 - p3) - (val m - (k * p3 + val pl)))
      (val (ee - m) - (val ee - val m))
    have h2' := abs_sub (k * (Real.pi / 2 - p1 - p2 - p3)) (val m - (k * p3 + val pl))
    have e2 : u * (u * (1 + 2 * u) * |val hi| + 2 * η + redM Kmax p2 p3) =
        u ^ 2 * (1 + 2 * u) * |val hi| + u * (2 * η + redM Kmax p2 p3) := by ring
    unfold redA0
    linG [h1', h2', hkτ, hmerr, hloerr, huem, e2]
  · have := abs_sub_abs_le_abs_sub (val (ee - m)) (val ee - val m)
    have e2 : (1 + u) * (u * (1 + 2 * u) * |val hi| + 2 * η + redM Kmax p2 p3) =
        u * (1 + 2 * u) * (1 + u) * |val hi| + (1 + u) * (2 * η + redM Kmax p2 p3) := by ring
    unfold redL0
    linG [this, hloerr, huem, hem, e2]
  · intro hk0
    subst hk0
    have hph0 : val (kf * P2) = 0 := by rw [hph]; simp
    have hhix : val hi = val x := by
      rw [hhi, hph0, sub_zero, hr1]; simp only [Int.cast_zero, zero_mul, sub_zero]
      exact roundAt_of_onGrid (onGrid_val hx)
    refine ⟨hhix, ?_⟩
    have hpl0 : val pl = 0 := by rw [hpl, hph0]; simp
    have hm0 : val m = 0 := by rw [hmv, hpl0]; simp
    rw [sub_val hlofin, he, hph0, hm0, hhix, hr1]; simp


set_option maxRecDepth 8000 in
theorem redQ_spec {IP SH NP1 P2 P3 : Binary32}
    {ip p1 p2 p3 M B0 τ : ℝ} {m1 m2 e2 : ℤ} {Kmax : ℝ}
    (hIPf : Fin32 IP) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 P2) (hP3f : Fin32 P3)
    (hIP : val IP = ip) (hSH : val SH = 12582912)
    (hP1 : val NP1 = -p1) (hP2 : val P2 = p2) (hP3 : val P3 = p3)
    (hm1 : p1 = m1 * 2 ^ (-23 : ℤ)) (hm2 : p2 = m2 * 2 ^ e2) (hm2' : |m2| < 2 ^ 24)
    (he2 : -149 ≤ e2)
    (hMip : M * |ip| ≤ 2097152) (hip1 : |ip| ≤ 1) (hKmax : M * |ip| + 1 / 2 ≤ Kmax)
    (hK24 : Kmax < 2 ^ 24)
    (hB0 : Real.pi / 2 * (1 / 2 + M * |2 / Real.pi - ip|) ≤ B0)
    (h1 : B0 + Kmax * |Real.pi / 2 - p1| + 2 * Kmax * |p2| + 1 / 16 < 1)
    (hp2 : (1 : ℝ) / 2 ^ 100 ≤ |p2|) (hp3 : Kmax * |p3| ≤ 1)
    (hτ : |Real.pi / 2 - p1 - p2 - p3| ≤ τ)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    ∃ k : ℤ, |(k : ℝ)| ≤ Kmax ∧
      (ExecFloat.Binary.toNatBits (redQ IP SH NP1 P2 P3 x).1 : ℤ) % 4 = k % 4 ∧
      Fin32 (redQ IP SH NP1 P2 P3 x).2.1 ∧ Fin32 (redQ IP SH NP1 P2 P3 x).2.2 ∧
      |val x - k * (Real.pi / 2)| ≤ B0 ∧
      |val (redQ IP SH NP1 P2 P3 x).2.1 + val (redQ IP SH NP1 P2 P3 x).2.2 -
          (val x - k * (Real.pi / 2))| ≤
        redA0 Kmax p2 p3 τ + u ^ 2 * (1 + 2 * u) * |val (redQ IP SH NP1 P2 P3 x).2.1| ∧
      |val (redQ IP SH NP1 P2 P3 x).2.2| ≤
        redL0 Kmax p2 p3 + u * (1 + 2 * u) * (1 + u) * |val (redQ IP SH NP1 P2 P3 x).2.1| ∧
      (k = 0 → val (redQ IP SH NP1 P2 P3 x).2.1 = val x ∧
        val (redQ IP SH NP1 P2 P3 x).2.2 = 0) := by
  obtain ⟨k, h1, h2, h3⟩ := redQ_spec_c (c := 0) (by norm_num) hIPf hSHf hP1f hP2f hP3f hIP
    (by rw [hSH]; norm_num) hP1 hP2 hP3 hm1 hm2 hm2' he2 hMip hip1 hKmax hK24 hB0 h1 hp2 hp3 hτ
    x hx hM
  exact ⟨k, h1, by simpa using h2, h3⟩

end Mathri.Sin
