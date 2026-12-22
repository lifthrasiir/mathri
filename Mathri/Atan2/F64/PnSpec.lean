/-
**The binary64 `atan2` pN programs** (`Mathri.Atan2.a2TailPn` in the general case of
`Mathri.Atan2.a2Gen`) are within `2^p` ulp (`atan2G_pn`), for a polynomial kept by
`Mathri.Atan.AtanPolyOK` whose kernel bound `D` (`Mathri.Atan.pnAtanD`) satisfies

* `135/100·(D + 2^-53 + 2^-70) + 2^-52 ≤ 2^p·2^-53` (`x > 0`, `|y| ≤ |x|`: relative, with
  `arctan Q ≥ (100/135)·Q` on `[0, 1]`, `atan_ge_lin`);
* `D + 2^-52 + (2 + D + 2^-52)·2^-53 + 2^-200 ≤ 2^p·2^-53` (the cases `π/2 ± arctan Q`,
  `π - arctan Q`: absolute, the result at least `1/2`).

In the tail (`tail_core`), `r` is `RN(v)`, `v` within `δC + D·q + 2^-98 + |q - Q|` of
`C + k·arctan Q`. The tiny branch `q < 2^-27` returns `q`, within 2 ulp (`tail_tiny`); the shell's
tiny branch and clamp are within an ulp, as in `atan2_p0`.
-/
module

public import Mathri.Atan2.F64.PnTail
public import Mathri.Atan2.F64.Spec
public import Mathri.Atan2.F64.Gen
public import Mathri.Atan.F64.PnAtanKer
import Mathri.Atan.F64.PnShell
import Mathri.Atan.F64.P0.SqAsin
import Mathri.Atan.F64.P0.SqAcos
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.SpecWord
import Mathri.Real.Atan
import Mathri.F64.EFT
import Mathri.F64.Exact
import FloatLib.Tactic.Interval
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (AtanPolyOK pnAtanD pnK pnTail pnTailG_err pn_atan_poly pn_round pn_fin_rel
  pn_fin_abs pn_arctan_ge pn_ulp_le sq_sub0 sq_sub1 sq_PI2h_grid sq_PIh_grid sp64_atan_lip
  sp64_faith sp64_pi2 sp64_pi sp64_PI2h sp64_PI2l sp64_PIh sp64_PIl wPI2h wPI2l wPIh wPIl)

set_option exponentiation.threshold 2000

/-! ## `arctan` on `[0, 1]` -/

/-- `arctan t` above its Taylor polynomial of degree 11, `t ≥ 0`. -/
private theorem atan_ge_ser {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 ≤ Real.arctan t := by
  set g : ℝ → ℝ := fun s =>
    Real.arctan s - (s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11)
  have hd : ∀ s, HasDerivAt g
      (1 / (1 + s ^ 2) - (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8 - s ^ 10)) s := by
    intro s
    have h := (Real.hasDerivAt_arctan s).sub ((((((hasDerivAt_id s).sub
      ((hasDerivAt_pow 3 s).div_const 3)).add ((hasDerivAt_pow 5 s).div_const 5)).sub
      ((hasDerivAt_pow 7 s).div_const 7)).add ((hasDerivAt_pow 9 s).div_const 9)).sub
      ((hasDerivAt_pow 11 s).div_const 11))
    convert h using 1
    · funext x; simp only [g, Pi.sub_apply, Pi.add_apply, id]
    · push_cast; ring
  have hm : Monotone g := monotone_of_hasDerivAt_nonneg hd (fun s => by
    have h1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have e : (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8 - s ^ 10) * (1 + s ^ 2) = 1 - s ^ 12 := by ring
    have h12 : 0 ≤ s ^ 12 := by positivity
    rw [Pi.zero_apply, sub_nonneg, le_div_iff₀ h1, e]
    linarith only [h12])
  have := hm ht
  simp only [g, Real.arctan_zero] at this
  linarith only [this]

/-- `arctan t ≥ (100/135)·t` on `[0, 1]`. -/
theorem atan_ge_lin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 100 / 135 * t ≤ Real.arctan t := by
  have hs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      100 / 135 ≤ 1 - s / 3 + s ^ 2 / 5 - s ^ 3 / 7 + s ^ 4 / 9 - s ^ 5 / 11 := by
    interval (depth := 24)
  have h := hs (t ^ 2) ⟨sq_nonneg t, pow_le_one₀ h0 h1⟩
  have h2 := mul_le_mul_of_nonneg_left h h0
  have := atan_ge_ser h0
  have e : t * (1 - t ^ 2 / 3 + (t ^ 2) ^ 2 / 5 - (t ^ 2) ^ 3 / 7 + (t ^ 2) ^ 4 / 9 -
      (t ^ 2) ^ 5 / 11) = t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 := by ring
  linarith only [h2, this, e]

/-! ## The tail -/

section
variable {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ}

/-- **The tail** on `ku = k·q`: `RN(v)`, `v` within `δC + D·q + 2^-98 + |q - Q|` of
`C + k·arctan Q`. -/
theorem tail_core (ok : AtanPolyOK pe P ε L EP MP) {q ku ch cl : Binary64}
    (hq0 : 0 ≤ val q) (hq1 : val q ≤ 1) {k : ℝ} (hk : k = 1 ∨ k = -1) (fku : Fin64 ku)
    (vku : val ku = k * val q) (fch : Fin64 ch) (fcl : Fin64 cl) (hch : |val ch| ≤ 4)
    (hcl : |val cl| ≤ 1 / 2 ^ 52)
    (hsub : Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku))
    {Q C δC : ℝ} (hQ0 : 0 ≤ Q) (hC : |val ch + val cl - C| ≤ δC) :
    Fin64 (pnTail pe (ku * ku) ku ch cl) ∧ ∃ v : ℝ,
      val (pnTail pe (ku * ku) ku ch cl) = Model.roundAt fmt v ∧
      |v - (C + k * Real.arctan Q)| ≤ δC + pnAtanD ε L EP MP * val q + 1 / 2 ^ 98 + |val q - Q| :=
          by
  have hk2 : k * k = 1 := by rcases hk with h | h <;> rw [h] <;> norm_num
  have hka : |k| = 1 := by rcases hk with h | h <;> rw [h] <;> norm_num
  have hku : |val ku| ≤ 1 := by rw [vku, abs_mul, hka, one_mul, abs_of_nonneg hq0]; exact hq1
  obtain ⟨fw, ew0⟩ := mul_ok fku fku ((pm hku hku).trans (by norm_num))
  have hqq : val ku * val ku = val q * val q := by
    rw [vku, show k * val q * (k * val q) = (k * k) * (val q * val q) by ring, hk2, one_mul]
  rw [hqq] at ew0
  have hw0 : 0 ≤ val (ku * ku) := by rw [ew0]; exact rn_ge onGrid_zero (mul_self_nonneg _)
  have hw1 : val (ku * ku) ≤ 1 := by rw [ew0]; exact rn_le onGrid_one (by nlinarith only [hq0, hq1])
  have ew : |val (ku * ku) - val q * val q| ≤
      1 / 9007199254740992 * |val q * val q| + 1 / 2 ^ 200 := by
    rw [ew0]; exact weaken_η (roundAt_err _)
  obtain ⟨-, -, hpe, hP, -, -, -, hEP, hMP⟩ := id ok
  obtain ⟨fp, ep⟩ := hpe _ fw hw0 hw1
  obtain ⟨fy, v, hv, hvb⟩ := pnTailG_err false fw fku fch fcl
    (by rw [abs_of_nonneg hw0]; exact hw1) hku hch hcl hsub fp ep (hP _ hw0 hw1) hEP hMP
  refine ⟨fy, v, hv, ?_⟩
  set w := val (ku * ku)
  have hc := pn_atan_poly ok hq0 hq1 hw0 hw1 ew
  have hEP0 : 0 ≤ EP := (abs_nonneg _).trans ep
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans (hP _ hw0 hw1)
  have hK0 : 0 ≤ pnK EP MP := by unfold pnK; positivity
  have hkq : |val ku| = val q := by rw [vku, abs_mul, hka, one_mul, abs_of_nonneg hq0]
  have hkw : |val ku * w| ≤ val q := by
    rw [abs_mul, hkq, abs_of_nonneg hw0]
    exact mul_le_of_le_one_right hq0 hw1
  have hK := mul_le_mul_of_nonneg_left hkw hK0
  have hl := sp64_atan_lip hq0 hQ0
  have hD : (ε + L / 2 ^ 52) * val q + pnK EP MP * val q ≤ pnAtanD ε L EP MP * val q := by
    have : pnK EP MP * val q ≤ pnK EP MP * (1 + 1 / 2 ^ 50) * val q := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + 1 / 2 ^ 50 by norm_num) hK0
      exact mul_le_mul_of_nonneg_right (by linarith only [this]) hq0
    have e : pnAtanD ε L EP MP * val q =
        (ε + L / 2 ^ 52) * val q + pnK EP MP * (1 + 1 / 2 ^ 50) * val q := by
      unfold pnAtanD; ring
    linarith only [this, e]
  have e : v - (C + k * Real.arctan Q) =
      (v - (val ch + val cl + val ku + val ku * w * P w)) + (val ch + val cl - C) +
      k * (val q + val q * w * P w - Real.arctan (val q)) +
      k * (Real.arctan (val q) - Real.arctan Q) := by
    rw [vku]; ring
  rw [e]
  have s1 := abs_add_le ((v - (val ch + val cl + val ku + val ku * w * P w)) +
    (val ch + val cl - C) + k * (val q + val q * w * P w - Real.arctan (val q)))
    (k * (Real.arctan (val q) - Real.arctan Q))
  have s2 := abs_add_le ((v - (val ch + val cl + val ku + val ku * w * P w)) +
    (val ch + val cl - C)) (k * (val q + val q * w * P w - Real.arctan (val q)))
  have s3 := abs_add_le (v - (val ch + val cl + val ku + val ku * w * P w)) (val ch + val cl - C)
  rw [abs_mul, hka, one_mul] at s1 s2
  linarith only [s1, s2, s3, hvb, hK, hc, hl, hD, hC]

theorem pnAtanD_nonneg (ok : AtanPolyOK pe P ε L EP MP) : 0 ≤ pnAtanD ε L EP MP := by
  obtain ⟨-, -, hpe, hP, hε, hL0, -, -, -⟩ := id ok
  have hw := hpe (d64 wZero64) sp64_zero64.1 (le_of_eq sp64_zero64.2.symm)
    (by rw [sp64_zero64.2]; norm_num)
  have hEP0 : 0 ≤ EP := (abs_nonneg _).trans hw.2
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans (hP 0 le_rfl zero_le_one)
  simp only [pnAtanD, pnK]; positivity

/-- **The tiny branch**: `RN(Q)` within 2 ulp of `arctan Q` for `2^-55 ≤ Q`, `RN(Q) < 2^-27`. -/
theorem tail_tiny {q : Binary64} {Q : ℝ} (hQ : 1 / 2 ^ 55 ≤ Q)
    (eq : |val q - Q| ≤ Q / 2 ^ 53 + 1 / 2 ^ 200) (hq : val q < 1 / 2 ^ 27) :
    |val q - Real.arctan Q| ≤ 2 * ulp (Real.arctan Q) := by
  have hQ0 : 0 ≤ Q := le_trans (by norm_num) hQ
  have k := abs_le.1 eq
  have hQ1 : Q ≤ 1 / 2 ^ 27 * (1 + 1 / 2 ^ 51) := by linarith only [k.1, hq, hQ]
  have hQ2 : Q ^ 2 ≤ (1 / 2 ^ 27 * (1 + 1 / 2 ^ 51)) ^ 2 := pow_le_pow_left₀ hQ0 hQ1 2
  have hQ3 : Q ^ 3 / 3 ≤ Q / 2 ^ 55 := by
    have : Q ^ 3 = Q * Q ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hQ2 hQ0
    nlinarith only [this, hQ0]
  have ha1 := Real.arctan_le_self hQ0
  have ha0 := pn_arctan_ge hQ0
  set f := Real.arctan Q
  have hf : Q ≤ f * (1 + 1 / 2 ^ 54) := by nlinarith only [ha0, hQ3, hQ0]
  have hf0 : 1 / 2 ^ 56 ≤ f := by nlinarith only [ha0, hQ3, hQ]
  have hu := ulp_ge f
  rw [abs_of_nonneg (le_trans (by norm_num) hf0),
    show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [abs_le]; constructor <;> nlinarith only [k.1, k.2, ha1, ha0, hQ3, hf, hf0, hu]

/-- The shell's tiny branch: `Q` within `2^-54` relative of `arctan Q`, `Q ≤ 2^-54`. -/
theorem atan_tiny54 {Q : ℝ} (h0 : 0 ≤ Q) (h : Q ≤ 1 / 2 ^ 54) :
    |Q - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 54 := by
  have ha1 := Real.arctan_le_self h0
  have ha0 := pn_arctan_ge h0
  have hQ2 : Q ^ 2 ≤ (1 / 2 ^ 54) ^ 2 := pow_le_pow_left₀ h0 h 2
  have hQ3 : Q ^ 3 / 3 ≤ Q / 2 ^ 108 := by
    have : Q ^ 3 = Q * Q ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hQ2 h0
    nlinarith only [this, h0]
  rw [abs_of_nonneg (by linarith only [ha1])]
  nlinarith only [ha0, hQ3, h0]

/-- The shell's clamp: `RN(π/2)` or `RN(π)` within an ulp of `a2G xpos inv t`, `0 ≤ t ≤ 2^-54`. -/
private theorem clamp_faith (xpos inv : Bool) (himp : xpos = true → inv = true) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 2 ^ 54) :
    Fin64 (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) ∧
      |val (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) - a2G xpos inv t| ≤
        ulp (a2G xpos inv t) := by
  have hpi := Real.pi_gt_three
  have p2 := abs_le.1 sp64_pi2.2
  have p1 := abs_le.1 sp64_pi.2
  unfold a2G
  cases xpos <;> cases inv
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨sp64_PIh.1, ?_⟩
    have hu := ulp_ge_pow (v := Real.pi - t) (E := 1)
      (by rw [abs_of_pos (by linarith only [hpi, h1])]; norm_num; linarith only [hpi, h1])
    rw [show (2 : ℝ) ^ ((1 : ℤ) - 52) = 2 / 2 ^ 52 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [p1.1, p1.2, hu, h0, h1]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    refine ⟨sp64_PI2h.1, ?_⟩
    have hu := ulp_ge_pow (v := Real.pi / 2 + t) (E := 0)
      (by rw [abs_of_pos (by linarith only [hpi, h0])]; norm_num; linarith only [hpi, h0])
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [p2.1, p2.2, hu, h0, h1]
  · exact absurd (himp rfl) (by simp)
  · simp only [ite_true]
    refine ⟨sp64_PI2h.1, ?_⟩
    have hu := ulp_ge_pow (v := Real.pi / 2 - t) (E := 0)
      (by rw [abs_of_pos (by linarith only [hpi, h1])]; norm_num; linarith only [hpi, h1])
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [p2.1, p2.2, hu, h0, h1]

/-- The words `0` and `2^-27`. -/
private theorem zero_ok : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := sp64_zero64

private theorem w27_ok : Fin64 (d64 wPn27) ∧ val (d64 wPn27) = 1 / 2 ^ 27 := by
  have := of_decodes (w := wPn27) (q := 1 / 2 ^ 27) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- The three cases with an offset: `C + k·arctan Q`, `C = π/2` or `π`, at least `2^E`. -/
private theorem off_case (ok : AtanPolyOK pe P ε L EP MP) {p : ℤ} {q ku ch cl : Binary64}
    (hq0 : 0 ≤ val q) (hq1 : val q ≤ 1) {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (eq : |val q - Q| ≤ Q / 2 ^ 53 + 1 / 2 ^ 200) {k : ℝ} (hk : k = 1 ∨ k = -1) (fku : Fin64 ku)
    (vku : val ku = k * val q) (fch : Fin64 ch) (fcl : Fin64 cl) (hch0 : 3 / 2 ≤ val ch)
    (hch4 : val ch ≤ 4) (g1 : OnGrid (val ch - 1)) (g2 : OnGrid (val ch + 1))
    (hcl : |val cl| ≤ 1 / 2 ^ 52) {C : ℝ} (hC : |val ch + val cl - C| ≤ 1 / 2 ^ 90) {E : ℤ}
    {F : ℝ} (hE : (2 : ℝ) ^ E ≤ |C + k * Real.arctan Q|) (hF : |C + k * Real.arctan Q| ≤ F)
    (hc : (pnAtanD ε L EP MP + 1 / 2 ^ 52) + (F + (pnAtanD ε L EP MP + 1 / 2 ^ 52)) / 2 ^ 53 +
      1 / 2 ^ 200 ≤ 2 ^ p * 2 ^ (E - 52)) :
    Fin64 (pnTail pe (ku * ku) ku ch cl) ∧
      |val (pnTail pe (ku * ku) ku ch cl) - (C + k * Real.arctan Q)| ≤
        2 ^ p * ulp (C + k * Real.arctan Q) := by
  have hka : |k| = 1 := by rcases hk with h | h <;> rw [h] <;> norm_num
  have hku : |val ku| ≤ 1 := by rw [vku, abs_mul, hka, one_mul, abs_of_nonneg hq0]; exact hq1
  have hsub := sq_sub1 fch fku hch0 hch4 g1 g2 hku
  obtain ⟨fy, v, hv, hvb⟩ := tail_core ok hq0 hq1 hk fku vku fch fcl
    (by rw [abs_of_nonneg (by linarith only [hch0])]; exact hch4) hcl hsub hQ0 hC
  refine ⟨fy, ?_⟩
  have hD0 := pnAtanD_nonneg ok
  have hDq : pnAtanD ε L EP MP * val q ≤ pnAtanD ε L EP MP := mul_le_of_le_one_right hD0 hq1
  have hB : |v - (C + k * Real.arctan Q)| ≤ pnAtanD ε L EP MP + 1 / 2 ^ 52 := by
    linarith only [hvb, hDq, eq, hQ1]
  exact pn_fin_abs hv hB (ulp_ge_pow hE) hF hc

end

/-! ## The tail within `2^p` ulp -/

/-- The contract of a tail within `2^p` ulp. -/
def TailClose (tF : Binary64 → Binary64 → Bool → Bool → Binary64) (p : ℤ) : Prop :=
  ∀ (A B : Binary64) (xpos inv : Bool), Fin64 A → Fin64 B → 1 / 2 ≤ val B → val B < 1 →
    val A ≤ val B → 1 / 2 ^ 55 ≤ val A / val B →
    Fin64 (tF A B xpos inv) ∧
      |val (tF A B xpos inv) - a2G xpos inv (Real.arctan (val A / val B))| ≤
        2 ^ p * ulp (a2G xpos inv (Real.arctan (val A / val B)))

/-- **The pN tail** within `2^p` ulp. -/
theorem a2TailPn_close {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} {p : ℤ}
    (ok : AtanPolyOK pe P ε L EP MP) (hp : 1 ≤ p) (hD : pnAtanD ε L EP MP ≤ 1 / 2 ^ 21)
    (hlo : 135 / 100 * (pnAtanD ε L EP MP + 1 / 2 ^ 53 + 1 / 2 ^ 70) + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (hhi : (pnAtanD ε L EP MP + 1 / 2 ^ 52) + (2 + (pnAtanD ε L EP MP + 1 / 2 ^ 52)) / 2 ^ 53 +
      1 / 2 ^ 200 ≤ 2 ^ p / 2 ^ 53) :
    TailClose (a2TailPn pe) p := by
  intro A B xpos inv fA fB hB1 hB2 hAB hQ
  have hBp : 0 < val B := by linarith only [hB1]
  set Q := val A / val B with hQd
  have hQ0 : 0 ≤ Q := le_trans (by norm_num) hQ
  have hQ1 : Q ≤ 1 := (div_le_one hBp).2 hAB
  obtain ⟨fq, vq⟩ := div_ok fA fB hBp.ne' (by rw [abs_of_nonneg hQ0]; linarith only [hQ1])
  rw [← hQd] at vq
  set q := A / B with hqd
  have hq0 : 0 ≤ val q := by rw [vq]; exact rn_ge onGrid_zero hQ0
  have hq1 : val q ≤ 1 := by rw [vq]; exact rn_le onGrid_one hQ1
  have eq : |val q - Q| ≤ Q / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := rn_err Q; rwa [← vq, abs_of_nonneg hQ0] at this
  have fnq := neg_fin fq
  have vnq : val (-q) = -1 * val q := by rw [val_neg fq]; ring
  have vpq : val q = 1 * val q := by ring
  have h2p : (0 : ℝ) ≤ 2 ^ p := zpow_nonneg (by norm_num) _
  have hhi1 := hhi
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have ha0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0
  have ha1 : Real.arctan Q ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone hQ1
  have hp2 : (2 : ℝ) ^ p * 2 ^ ((-1 : ℤ) - 52) = 2 ^ p / 2 ^ 53 := by
    rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num]; ring
  have hp1 : (2 : ℝ) ^ p * 2 ^ ((0 : ℤ) - 52) = 2 * (2 ^ p / 2 ^ 53) := by
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 2 / 2 ^ 53 by norm_num]; ring
  have hp0 : (2 : ℝ) ^ p * 2 ^ ((1 : ℤ) - 52) = 4 * (2 ^ p / 2 ^ 53) := by
    rw [show (2 : ℝ) ^ ((1 : ℤ) - 52) = 4 / 2 ^ 53 by norm_num]; ring
  have hD00 := pnAtanD_nonneg ok
  have hDB0 : 0 ≤ pnAtanD ε L EP MP + 1 / 2 ^ 52 := by positivity
  obtain ⟨f2h, v2h⟩ := sp64_PI2h
  obtain ⟨f2l, v2l⟩ := sp64_PI2l
  obtain ⟨fph, vph⟩ := sp64_PIh
  obtain ⟨fpl, vpl⟩ := sp64_PIl
  cases xpos <;> cases inv
  · -- `π - arctan Q`
    show Fin64 (pnTail pe (-q * -q) (-q) (d64 wPIh) (d64 wPIl)) ∧ _
    simp only [a2G, Bool.false_eq_true, ite_false]
    rw [show Real.pi - Real.arctan Q = Real.pi + -1 * Real.arctan Q by ring]
    refine off_case ok hq0 hq1 hQ0 hQ1 eq (Or.inr rfl) fnq vnq fph fpl
      (by rw [vph]; norm_num) (by rw [vph]; norm_num) sq_PIh_grid.1 sq_PIh_grid.2
      (by rw [vpl]; norm_num) sp64_pi.1 (E := 1) (F := 4) ?_ ?_ ?_
    · rw [abs_of_pos (by linarith only [hpi, ha1])]; norm_num; linarith only [hpi, ha1]
    · rw [abs_of_pos (by linarith only [hpi, ha1])]; linarith only [hpi4, ha0]
    · rw [hp0]; linarith only [hhi, hDB0]
  · -- `π/2 + arctan Q`
    show Fin64 (pnTail pe (q * q) q (d64 wPI2h) (d64 wPI2l)) ∧ _
    simp only [a2G, Bool.false_eq_true, ite_false, ite_true]
    rw [show Real.pi / 2 + Real.arctan Q = Real.pi / 2 + 1 * Real.arctan Q by ring]
    refine off_case ok hq0 hq1 hQ0 hQ1 eq (Or.inl rfl) fq vpq f2h f2l
      (by rw [v2h]; norm_num) (by rw [v2h]; norm_num) sq_PI2h_grid.1 sq_PI2h_grid.2
      (by rw [v2l]; norm_num) sp64_pi2.1 (E := 0) (F := 3) ?_ ?_ ?_
    · rw [abs_of_pos (by linarith only [hpi, ha0])]; norm_num; linarith only [hpi, ha0]
    · rw [abs_of_pos (by linarith only [hpi, ha0])]; linarith only [hpi4, ha1]
    · rw [hp1]; linarith only [hhi, hDB0]
  · -- `arctan Q`
    simp only [a2G, Bool.false_eq_true, ite_false, ite_true]
    obtain ⟨f27, v27⟩ := w27_ok
    have et : a2TailPn pe A B true false =
        if q < d64 wPn27 then q else pnTail pe (q * q) q (d64 wZero64) (d64 wZero64) := rfl
    rw [et]
    by_cases ht : val q < 1 / 2 ^ 27
    · have hlt : q < d64 wPn27 := (lt_iff fq f27).2 (by rw [v27]; exact ht)
      rw [ite_eq_left hlt]
      refine ⟨fq, (tail_tiny hQ eq ht).trans ?_⟩
      have h2 : (2 : ℝ) ≤ 2 ^ p := by
        have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hp
        simpa using this
      exact mul_le_mul_of_nonneg_right h2 (by
        obtain ⟨c, -, hc, -⟩ := ulp_spec (Real.arctan Q)
        rw [hc]; positivity)
    · have hlt : ¬ q < d64 wPn27 := fun h => ht (by have := (lt_iff fq f27).1 h; rwa [v27] at this)
      rw [ite_eq_right hlt]
      have hq27 : 1 / 2 ^ 27 ≤ val q := not_lt.1 ht
      obtain ⟨fz, vz⟩ := zero_ok
      have hsub := sq_sub0 fz fq vz (by rw [abs_of_nonneg hq0]; exact hq1)
      obtain ⟨fy, v, hv, hvb⟩ := tail_core ok hq0 hq1 (Or.inl rfl) fq vpq fz fz
        (by rw [vz]; norm_num) (by rw [vz]; norm_num) hsub hQ0 (C := 0) (δC := 0)
        (by rw [vz]; norm_num)
      refine ⟨fy, ?_⟩
      rw [zero_add, one_mul] at hvb
      set D := pnAtanD ε L EP MP
      have hD0 : 0 ≤ D := hD00
      have hl := atan_ge_lin hQ0 hQ1
      have k := abs_le.1 eq
      have hQq : 1 / 2 ^ 27 * (1 - 1 / 2 ^ 52) ≤ Q := by linarith only [k.2, hq27, hQ1]
      have hf28 : 1 / 2 ^ 28 ≤ Real.arctan Q := by linarith only [hl, hQq]
      -- `D·q ≤ D·Q + 2^-74·Q + 2^-200`
      have hDq : D * val q ≤ D * Q + 1 / 2 ^ 74 * Q + 1 / 2 ^ 200 := by
        have h1 : D * val q ≤ D * (Q + Q / 2 ^ 53 + 1 / 2 ^ 200) :=
          mul_le_mul_of_nonneg_left (by linarith only [k.2]) hD0
        have h2 : D * (Q / 2 ^ 53) ≤ 1 / 2 ^ 21 * (Q / 2 ^ 53) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
        have h3 : D * (1 / 2 ^ 200) ≤ 1 / 2 ^ 21 * (1 / 2 ^ 200) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
        have e : D * (Q + Q / 2 ^ 53 + 1 / 2 ^ 200) = D * Q + D * (Q / 2 ^ 53) + D * (1 / 2 ^ 200)
            := by
          ring
        linarith only [h1, h2, h3, e]
      have hQf : (D + 1 / 2 ^ 53 + 1 / 2 ^ 70) * Q ≤
          135 / 100 * (D + 1 / 2 ^ 53 + 1 / 2 ^ 70) * Real.arctan Q := by
        have h0 : 0 ≤ D + 1 / 2 ^ 53 + 1 / 2 ^ 70 := by positivity
        have := mul_le_mul_of_nonneg_left hl h0
        nlinarith only [this, h0]
      have hb : |v - Real.arctan Q| ≤
          135 / 100 * (D + 1 / 2 ^ 53 + 1 / 2 ^ 70) * Real.arctan Q + 1 / 2 ^ 96 := by
        have h70 : 1 / 2 ^ 74 * Q ≤ 1 / 2 ^ 70 * Q := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 74 ≤ 1 / 2 ^ 70 by norm_num) hQ0
          linarith only [this]
        have e : (D + 1 / 2 ^ 53 + 1 / 2 ^ 70) * Q = D * Q + Q / 2 ^ 53 + 1 / 2 ^ 70 * Q := by ring
        linarith only [hvb, hDq, eq, k.1, k.2, hQf, h70, e]
      exact pn_fin_rel hv hb hf28 (by linarith only [hD])
        (by linarith only [hlo])
  · -- `π/2 - arctan Q`
    show Fin64 (pnTail pe (-q * -q) (-q) (d64 wPI2h) (d64 wPI2l)) ∧ _
    simp only [a2G, ite_true]
    rw [show Real.pi / 2 - Real.arctan Q = Real.pi / 2 + -1 * Real.arctan Q by ring]
    refine off_case ok hq0 hq1 hQ0 hQ1 eq (Or.inr rfl) fnq vnq f2h f2l
      (by rw [v2h]; norm_num) (by rw [v2h]; norm_num) sq_PI2h_grid.1 sq_PI2h_grid.2
      (by rw [v2l]; norm_num) sp64_pi2.1 (E := -1) (F := 2) ?_ ?_ ?_
    · rw [abs_of_pos (by linarith only [hpi, ha1])]; norm_num; linarith only [hpi, ha1]
    · rw [abs_of_pos (by linarith only [hpi, ha1])]; linarith only [hpi4, ha0]
    · rw [hp2]; exact hhi

/-- **`atan2` within `2^p` ulp** for a tail within `2^p` ulp, `p ≥ 0`, with no axiom. -/
theorem atan2G_close {tF : Binary64 → Binary64 → Bool → Bool → Binary64} {p : ℤ} (hp : 0 ≤ p)
    (hT : TailClose tF p) : Atan2Spec64 (atan2G (a2Gen (fun a b => a / b) tF)) p := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2G_ends _⟩
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, -, -, hF, hout⟩ :=
    a2Gen_cases id (fun a b => a / b) tF hy hx hy0 hx0
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 ≤ val a / val b := div_nonneg ha.le hb.le
  obtain ⟨r, fr, er, hg⟩ : ∃ r : Binary64, Fin64 r ∧
      |val r - a2F (val y) (val x)| ≤ 2 ^ p * ulp (a2F (val y) (val x)) ∧
      a2Gen (fun a b => a / b) tF (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64) = r := by
    rw [hF]
    rcases hout with ⟨hxp, hinv, hQ, -, hr⟩ | ⟨himp, hQ, hr⟩ |
        ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
    · subst hxp hinv
      replace hQ := hQ.trans (by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 54)
      have hQ1 : |val a / val b| ≤ 2 ^ (1023 : ℤ) := by
        rw [abs_of_nonneg hQ0]
        exact hQ.trans (by
          rw [show (1 : ℝ) / 2 ^ 54 = 2 ^ (-54 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      have fq := div_fin fa fb hb.ne' hQ1
      refine ⟨a / b, fq, ?_, hr⟩
      rw [div_val fb fq]
      simp only [a2G, ite_true, Bool.false_eq_true, ite_false]
      exact pn_ulp_le hp (sp64_faith (Real.arctan_nonneg.2 hQ0) (atan_tiny54 hQ0 hQ))
    · obtain ⟨f, e⟩ := clamp_faith xpos inv himp (Real.arctan_nonneg.2 hQ0)
        ((Real.arctan_le_self hQ0).trans (hQ.trans (by norm_num)))
      exact ⟨_, f, pn_ulp_le hp e, hr⟩
    · obtain ⟨f, e⟩ := hT A B xpos inv fA fB hB1 hB2 hAB hQ.le
      rw [hq] at e
      exact ⟨_, f, e, hr⟩
  obtain ⟨f, e, hu⟩ := shell64_close _ hy hx hy0 hx0 fr hg er
  refine ⟨f, ?_⟩
  rw [hu]; exact e

/-- **The binary64 `atan2` pN** within `2^p` ulp. -/
theorem atan2G_pn {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} {p : ℤ}
    (ok : AtanPolyOK pe P ε L EP MP) (hp : 1 ≤ p) (hD : pnAtanD ε L EP MP ≤ 1 / 2 ^ 21)
    (hlo : 135 / 100 * (pnAtanD ε L EP MP + 1 / 2 ^ 53 + 1 / 2 ^ 70) + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (hhi : (pnAtanD ε L EP MP + 1 / 2 ^ 52) + (2 + (pnAtanD ε L EP MP + 1 / 2 ^ 52)) / 2 ^ 53 +
      1 / 2 ^ 200 ≤ 2 ^ p / 2 ^ 53) :
    Atan2Spec64 (atan2G (a2Gen (fun a b => a / b) (a2TailPn pe))) p :=
  atan2G_close (by linarith only [hp]) (a2TailPn_close ok hp hD hlo hhi)

end Mathri.Atan2
