/-
The kernel of the table-free binary64 `tanpi` within `2^2` ulps: on `|t| ≤ 1/4`, with `s = t·t`,

    n = 4t + t·(p0 + p1·s + p2·s^2 + p3·s^3)          (Estrin)
    d = q0 + s·(q1 + s·(q2 + s·q3))                   (Horner)
    tan(π(t + K/2)) ≈ n/d (K even), -d/n (K odd)

The rational function `n/d ≈ tan(πt)` is scaled by `q0 = 1.375`, which keeps `t·(p0 + …)` within
0.07 of `4t`, exact, and `d` near 1 where the errors count most: within `3.95·2^-53` relative
(`kT_ok`), with FMA or without (`nf`), piece by piece in `S = t²`.
-/
module

public import Mathri.Pi.F64.Mod1.TanShell
public import Mathri.Real.PiSeries
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.Real.CosTaylor
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Pi.F64.P2.TanKernel

open Mathri.IR Mathri.F64 Mathri.Pi.Mod1D Mathri.Pi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

def p0 : Nat := 0x3fd475cc9eedf00c
def p1 : Nat := 0xc015e073607ab934
def p2 : Nat := 0x3ff2e4022625c633
def p3 : Nat := 0xbf9fd32027d33293
def q0 : Nat := 0x3ff6000000000000
def q1 : Nat := 0xc0190ed02ae06b92
def q2 : Nat := 0x40090396311aec12
def q3 : Nat := 0xbfd1a29ad8246e75
def four : Nat := 0x4010000000000000

variable (nf : Bool)

/-- `p0 + p1·s + p2·s^2 + p3·s^3`. -/
def pF (s : Binary64) : Binary64 :=
  fmaN nf (s * s) (fmaN nf s (f64w p3) (f64w p2)) (fmaN nf s (f64w p1) (f64w p0))

/-- The denominator. -/
def dF (s : Binary64) : Binary64 :=
  fmaN nf s (fmaN nf s (fmaN nf s (f64w q3) (f64w q2)) (f64w q1)) (f64w q0)

/-- The numerator. -/
def nF (t : Binary64) : Binary64 := fmaN nf t (pF nf (t * t)) (t * f64w four)

/-- The kernel. -/
def kT (t kf : Binary64) : Binary64 := quotF (nF nf t) (dF nf (t * t)) kf

def kTIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "tan(pi*t) as a quotient n/d: n odd in t (4*t + t*p(s)), d a polynomial in s = t^2.") <|
  .let_ "s" (.mul64 (v# 0) (v# 0)) <|
  .let_ "n" (fmaNIR nf (v# 1) (fmaNIR nf (.mul64 (v# 0) (v# 0)) (fmaNIR nf (v# 0) (.f64 p3) (.f64 p2))
      (fmaNIR nf (v# 0) (.f64 p1) (.f64 p0))) (.mul64 (v# 1) (.f64 four))) <|
  .let_ "d" (fmaNIR nf (v# 1) (fmaNIR nf (v# 1) (fmaNIR nf (v# 1) (.f64 q3) (.f64 q2)) (.f64 q1)) (.f64 q0)) <|
  quotIR (v# 1) (v# 0) (v# 4)

theorem kTIR_eval {Γ : List Ty} : KerIR (kTIR nf (Γ := Γ)) (kT nf) := fun t kf ρ => by
  simp only [kTIR, quotIR, Exp.evalP, Env.get, fmaNIR_eval, decide_eq_true_eq]; rfl

/-! ## Values -/

private theorem dp0 : Fin64 (f64w p0) ∧ val (f64w p0) = 1439755308596227 / 2 ^ 52 := by
  have h := of_decodes (w := p0) (q := 1439755308596227 / 2 ^ 52) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dp1 : Fin64 (f64w p1) ∧ val (f64w p1) = -1539440163860045 / 2 ^ 48 := by
  have h := of_decodes (w := p1) (q := -1539440163860045 / 2 ^ 48) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dp2 : Fin64 (f64w p2) ∧ val (f64w p2) = 5317247461869107 / 2 ^ 52 := by
  have h := of_decodes (w := p2) (q := 5317247461869107 / 2 ^ 52) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dp3 : Fin64 (f64w p3) ∧ val (f64w p3) = -8957859338597011 / 2 ^ 58 := by
  have h := of_decodes (w := p3) (q := -8957859338597011 / 2 ^ 58) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dq0 : Fin64 (f64w q0) ∧ val (f64w q0) = 11 / 2 ^ 3 := by
  have h := of_decodes (w := q0) (q := 11 / 2 ^ 3) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dq1 : Fin64 (f64w q1) ∧ val (f64w q1) = -3526580826551753 / 2 ^ 49 := by
  have h := of_decodes (w := q1) (q := -3526580826551753 / 2 ^ 49) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dq2 : Fin64 (f64w q2) ∧ val (f64w q2) = 3520409010796041 / 2 ^ 50 := by
  have h := of_decodes (w := q2) (q := 3520409010796041 / 2 ^ 50) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dq3 : Fin64 (f64w q3) ∧ val (f64w q3) = -4963860539010677 / 2 ^ 54 := by
  have h := of_decodes (w := q3) (q := -4963860539010677 / 2 ^ 54) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dfour : Fin64 (f64w four) ∧ val (f64w four) = 4 := by
  have h := of_decodes (w := four) (q := 4) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- The exact `p0 + p1·S + p2·S² + p3·S³`. -/
noncomputable def PP (S : ℝ) : ℝ := S * S * (S * (-8957859338597011 / 2 ^ 58) + (5317247461869107 / 2 ^ 52)) + (S * (-1539440163860045 / 2 ^ 48) + (1439755308596227 / 2 ^ 52))

/-- The exact denominator. -/
noncomputable def DQ (S : ℝ) : ℝ := S * (S * (S * (-4963860539010677 / 2 ^ 54) + (3520409010796041 / 2 ^ 50)) + (-3526580826551753 / 2 ^ 49)) + (11 / 2 ^ 3)

/-! ## Errors -/

variable {nf : Bool}

/-- `t·t` for `|t| ≤ 1/4`. -/
theorem sq_near4 {t : Binary64} (ft : Fin64 t) (h : |val t| ≤ 1 / 4) :
    Near (t * t) (val t * val t) (2 ^ (-58 : ℤ)) := by
  have h4 : |val t * val t| ≤ 1 / 16 := (pm h h).trans (by norm_num)
  have ff : Fin64 (t * t) := mul_fin ft ft (h4.trans (by norm_num))
  refine ⟨ff, ?_⟩
  rw [mul_val ff]
  rcases lt_or_eq_of_le h4 with hlt | heq
  · have := rnd_half (z := val t * val t) (-4) (by norm_num) (by
      rw [show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num]; exact hlt)
    simpa using this
  · have hv : val t * val t = 1 / 16 := by rw [← heq, abs_of_nonneg (mul_self_nonneg _)]
    have g : OnGrid (1 / 16 : ℝ) := by
      have := onGrid_of_int 1 (-4) (by norm_num) (by norm_num); convert this using 1; norm_num
    rw [hv, roundAt_of_onGrid g, sub_self, abs_zero]; positivity

private theorem abs16 {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |S| ≤ 1 / 16 ∧ |S * S| ≤ 1 / 256 := by
  have : |S| ≤ 1 / 16 := by rw [abs_of_nonneg h0]; exact h1
  exact ⟨this, (pm this this).trans (by norm_num)⟩

private theorem b_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |S * (-8957859338597011 / 2 ^ 58) + (5317247461869107 / 2 ^ 52)| ≤ 12 / 10 :=
  bnd (abs16 h0 h1).1 (b := 4 / 100) (c := 119 / 100) (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num)

private theorem a_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |S * (-1539440163860045 / 2 ^ 48) + (1439755308596227 / 2 ^ 52)| ≤ 33 / 100 := by
  rw [abs_le]; constructor <;> linarith only [h0, h1]

theorem PP_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |PP S| ≤ 34 / 100 :=
  bnd (abs16 h0 h1).2 (b_le h0 h1) (a_le h0 h1) (by norm_num)

/-- `0 ≤ 4 + PP ≤ 4.32`. -/
theorem PP4_mem {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : 0 ≤ 4 + PP S ∧ 4 + PP S ≤ 432 / 100 := by
  have h2 := abs_le.1 (PP_le h0 h1)
  have h3 := (abs_le.1 (b_le h0 h1)).2
  refine ⟨by linarith only [h2.1], ?_⟩
  have k0 := mul_le_mul_of_nonneg_left h1 h0
  have k1 := mul_le_mul_of_nonneg_left h3 (mul_nonneg h0 h0)
  unfold PP
  linarith only [k0, k1, h0]

theorem PP4_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |4 + PP S| ≤ 8 := by
  have := (abs_add_le 4 (PP S)); have h := PP_le h0 h1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this; linarith only [this, h]

private theorem h3_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |S * (-4963860539010677 / 2 ^ 54) + (3520409010796041 / 2 ^ 50)| ≤ 316 / 100 :=
  bnd (abs16 h0 h1).1 (b := 28 / 100) (c := 3127 / 1000) (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num)

private theorem h2_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) :
    |S * (S * (-4963860539010677 / 2 ^ 54) + (3520409010796041 / 2 ^ 50)) + (-3526580826551753 / 2 ^ 49)| ≤ 648 / 100 :=
  bnd (abs16 h0 h1).1 (h3_le h0 h1) (c := 6265 / 1000) (by norm_num [abs_le]) (by norm_num)

theorem DQ_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |DQ S| ≤ 8 :=
  bnd (abs16 h0 h1).1 (h2_le h0 h1) (c := 14 / 10) (by norm_num [abs_le]) (by norm_num)

/-- `1/2 ≤ DQ ≤ 7/5`: the inner factor is negative. -/
theorem DQ_mem {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : 1 / 2 ≤ DQ S ∧ DQ S ≤ 1375 / 1000 := by
  have h2 := abs_le.1 (h2_le h0 h1)
  have h3 := abs_le.1 (h3_le h0 h1)
  have h4 : S * (S * (-4963860539010677 / 2 ^ 54) + (3520409010796041 / 2 ^ 50)) + (-3526580826551753 / 2 ^ 49) ≤ 0 := by
    have := mul_le_mul h1 h3.2 (by linarith only [h0, h1]) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    linarith only [this]
  unfold DQ
  have k1 := mul_nonneg h0 (neg_nonneg.2 h4)
  have k2 := mul_le_mul h1 (neg_le_neg h2.1) (neg_nonneg.2 h4) (by norm_num : (0 : ℝ) ≤ 1 / 16)
  constructor <;> linarith only [k1, k2]

/-- **The polynomial of the numerator**, within `0.95·2^-53`. -/
theorem p_near {s : Binary64} {S : ℝ} (hs : Near s S (2 ^ (-58 : ℤ))) (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) :
    Near (pF nf s) (PP S) (95 / 100 / 2 ^ 53) := by
  obtain ⟨aS, aS2⟩ := abs16 h0 h1
  have h2 : Near (s * s) (S * S) (17 / 16 / 2 ^ 60) :=
    Near.mul (1 / 16) (1 / 16) (-7) hs hs aS aS (by norm_num) (by norm_num) (by norm_num)
  have n1 := Near.fmaN nf (e := 672 / 1000 / 2 ^ 53) (1 / 16) (547 / 100) _ (-1) (-1) hs (Near.of_val dp1)
    (Near.of_val dp0) aS (by norm_num [abs_le]) (a_le h0 h1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have n2 := Near.fmaN nf (e := 11 / 10 / 2 ^ 53) (1 / 16) (4 / 100) _ (-8) 1 hs (Near.of_val dp3)
    (Near.of_val dp2) aS (by norm_num [abs_le]) (b_le h0 h1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact Near.fmaN nf (1 / 256) (12 / 10) _ (-7) (-1) h2 n2 n1 aS2 (b_le h0 h1) (PP_le h0 h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The denominator**, within `1.453 + 4.36·H` units of `2^-53` for `S ≤ H`, and half a unit less
below 1. -/
theorem d_near {s : Binary64} {S H : ℝ} (hs : Near s S (2 ^ (-58 : ℤ))) (h0 : 0 ≤ S) (hH : S ≤ H)
    (h1 : H ≤ 1 / 16) : Near (dF nf s) (DQ S) ((1453 / 1000 + 436 / 100 * H) / 2 ^ 53) ∧
      (DQ S < 1 - 1 / 2 ^ 40 → Near (dF nf s) (DQ S) ((953 / 1000 + 436 / 100 * H) / 2 ^ 53)) := by
  have h16 := hH.trans h1
  obtain ⟨aS, -⟩ := abs16 h0 h16
  have aH : |S| ≤ H := by rw [abs_of_nonneg h0]; exact hH
  have n3 := Near.fmaN nf (e := 203 / 100 / 2 ^ 53) (1 / 16) (28 / 100) _ (-5) 2 hs (Near.of_val dq3)
    (Near.of_val dq2) aS (by norm_num [abs_le]) (h3_le h0 h16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have n2 := Near.fmaN nf (e := 436 / 100 / 2 ^ 53) (1 / 16) (316 / 100) _ (-2) 3 hs n3
    (Near.of_val dq1) aS (h3_le h0 h16) (h2_le h0 h16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hD0, hD1⟩ := DQ_mem h0 h16
  constructor
  · refine Near.fmaN nf H (648 / 100) (1375 / 1000) (-1) 1 hs n2 (Near.of_val dq0) aH (h2_le h0 h16)
      (by rw [abs_of_nonneg (by exact le_trans (by norm_num) hD0)]; exact hD1)
      (by norm_num) (by norm_num) ?_ ?_ ?_ <;> norm_num <;> linarith only [h1, h0, hH]
  · intro hD
    refine Near.fmaN nf H (648 / 100) (1 - 1 / 2 ^ 40) (-1) 0 hs n2 (Near.of_val dq0) aH (h2_le h0 h16)
      (by rw [abs_of_nonneg (by exact le_trans (by norm_num) hD0)]; exact hD.le)
      (by norm_num) (by norm_num) ?_ ?_ ?_ <;> norm_num <;> linarith only [h1, h0, hH]

private theorem n_lt : ∀ T ∈ Set.Icc (0 : ℝ) (1 / 4), T * (4 + PP (T * T)) ≤ 999 / 1000 := by
  simp only [PP]
  interval (precision := 40) (depth := 14)

/-- **The numerator**: the rounding within `ρn·|t|` units of `2^-53`, `ρn` 4.325 or, from `τ` on,
`1/(2τ)`. -/
theorem n_near {t : Binary64} (ft : Fin64 t) (h4 : |val t| ≤ 1 / 4) (hlo : (2 : ℝ) ^ (-150 : ℤ) ≤ |val t|)
    {ρn : ℝ} (hρ : 4325 / 1000 ≤ ρn ∨ ∃ τ : ℝ, 0 < τ ∧ 1 / 2 ≤ ρn * τ ∧ τ ^ 2 ≤ val t * val t) :
    Fin64 (nF nf t) ∧ |val (nF nf t) - val t * (4 + PP (val t * val t))| ≤
      |val t| * ((1293 / 1000 + ρn) / 2 ^ 53) := by
  set T := val t with hT
  have hT0 := abs_nonneg T
  have hS0 : 0 ≤ T * T := mul_self_nonneg _
  have hS1 : T * T ≤ 1 / 16 := by
    have := (pm h4 h4).trans (by norm_num : (1 / 4 : ℝ) * (1 / 4) ≤ 1 / 16)
    rwa [abs_of_nonneg hS0] at this
  obtain ⟨fp, hp⟩ := p_near (nf := nf) (sq_near4 ft h4) hS0 hS1
  have hPb := PP_le hS0 hS1
  obtain ⟨hP0, hP1⟩ := PP4_mem hS0 hS1
  have hnl := n_lt |T| ⟨hT0, h4⟩
  rw [abs_mul_abs_self] at hnl
  set S := T * T
  set pv := val (pF nf (t * t))
  have hpv : |pv| ≤ 341 / 1000 := by
    have := abs_le_of_sub hp; refine this.trans ?_; norm_num at hPb ⊢; linarith only [hPb]
  -- `4t`
  obtain ⟨f4, v4⟩ := dfour
  have g4 : OnGrid (T * 4) := by
    have := onGrid_two_mul (onGrid_two_mul (onGrid_val ft)); convert this using 1; ring
  have f4t : Fin64 (t * f64w four) := mul_fin ft f4 (by
    rw [v4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (by linarith only [h4] : |T| * 4 ≤ 1).trans (by norm_num))
  have v4t : val (t * f64w four) = T * 4 := by rw [mul_exact f4t (by rw [v4]; exact g4), v4]
  have hz1 : |T * pv| ≤ |T| * (341 / 1000) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hpv hT0
  obtain ⟨ff, δ, hδ, -, hv⟩ := fmaN_round nf ft fp f4t
    ((hz1.trans (by linarith only [h4] : |T| * (341 / 1000) ≤ 1)).trans (by norm_num))
    (by rw [v4t, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact (by linarith only [h4] : |T| * 4 ≤ 1).trans (by norm_num))
  refine ⟨ff, ?_⟩
  change |val (fmaN nf t (pF nf (t * t)) (t * f64w four)) - _| ≤ _
  rw [hv, v4t]
  have hη : η ≤ |T| * (1 / 2 ^ 80) := by
    have : η ≤ 1 / 2 ^ 300 := Mod1D.η_tiny
    have h3 := mul_le_mul_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 80)
    refine this.trans (le_trans ?_ h3); norm_num
  have e1 : |T * (pv - PP S)| ≤ |T| * (95 / 100 / 2 ^ 53) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp hT0
  rw [u_val] at hδ
  set z := T * pv + δ + T * 4
  have hz : |z - T * (4 + PP S)| ≤ |T| * (1292 / 1000 / 2 ^ 53) := by
    rw [show z - T * (4 + PP S) = T * (pv - PP S) + δ by simp only [z]; ring]
    refine (abs_add_le _ _).trans ?_
    have h3 := mul_le_mul_of_nonneg_left hz1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [e1, hδ, h3, hη, hT0]
  have ha := abs_le_of_sub hz
  rw [abs_mul, abs_of_nonneg hP0] at ha
  -- the last rounding
  have hr : |Model.roundAt fmt z - z| ≤ |T| * ((ρn + 1 / 1000) / 2 ^ 53) := by
    rcases hρ with hρ | ⟨τ, hτ0, hτ1, hτ2⟩
    · have := roundAt_err z
      rw [u_val] at this
      have h5 := mul_le_mul_of_nonneg_left hP1 hT0
      have h6 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρ (by norm_num : (0 : ℝ) ≤ 2 ^ 53)) hT0
      linarith only [this, ha, h5, h6, hη, hT0]
    · have hz0 : |z| < 2 ^ (0 : ℤ) := by
        rw [zpow_zero]; refine ha.trans_lt ?_
        have h5 : |T| * (1292 / 1000 / 2 ^ 53) ≤ 1 / 2 ^ 50 := by norm_num; linarith only [h4]
        norm_num at h5 ⊢; linarith only [hnl, h5]
      have h5 := rnd_half 0 (by norm_num) hz0
      have hτT : τ ≤ |T| := by
        refine le_of_sq_le_sq ?_ hT0
        rw [sq_abs, sq T]; exact hτ2
      have hρ0 : 0 ≤ ρn := by
        by_contra hc; push Not at hc
        have := mul_neg_of_neg_of_pos hc hτ0; linarith only [this, hτ1]
      have h6 := mul_le_mul_of_nonneg_left hτT hρ0
      rw [show (2 : ℝ) ^ ((0 : ℤ) - 54) = 1 / 2 / 2 ^ 53 by norm_num] at h5
      have h7 := div_le_div_of_nonneg_right (hτ1.trans h6) (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      linarith only [h5, h7, hT0]
  have h3 := abs_sub_le (Model.roundAt fmt z) z (T * (4 + PP S))
  linarith only [h3, hr, hz]

/-! ## Against `tan(πt)` -/

open Mathri.Real.PiSeries Mathri.Poly

/-- `4 + p0, p1, p2, p3` in units of `2^-120`. -/
def PI : List ℤ := [5741852746442692564707573882071023616,
    -7269800632196031017283964090261176320,
    1569374449690897673332702948037230592,
    -41310834666847044092342000831954944]

/-- `q0, …, q3` in the same units. -/
def QI : List ℤ := [1827688494204259325242734707885473792,
    -8326903547219364071032880774244204544,
    4156165379643876750797202261628944384,
    -366268259922863626002084311626416128]

/-- The magnitudes `π^(2i+1)/(2i+1)!`. -/
def TS : List ℤ := [4175892906503776358826876457663557747,
    6869068501417917449453903466294907457,
    3389749435648928163667557634163033624,
    796559189254067405305494254210179249,
    109190612222084930548964197629876469,
    9796983154043008565815403568745825,
    619822743939366558768220922062022,
    29130501340377403666150878686412,
    1057009280275471630846061252183,
    30503694282453480086343827554,
    716808084141874219353272627,
    13981447079017930996217024,
    229985586041122215530777]

/-- The magnitudes `π^(2i)/(2i)!`. -/
def TC : List ℤ := [1329227995784915872903807060280344576,
    6559477238624996563222824759356317910,
    5394953785264894924609473051772020885,
    1774868654090803383921846619699656113,
    312808062138752491841481003438084858,
    34303242519787390694682334059432425,
    2564844192007039781497393920951218,
    139087898491984394422924024877532,
    5719760562894829770523526751110,
    184482921649425356559702916587,
    4791509093255241624473111560,
    102359955053358473566935939,
    1830167142916550226004351]

theorem PI_ev (S : ℝ) : ev PI S / 2 ^ 120 = 4 + PP S := by
  unfold PP; simp only [PI, ev]; push_cast; ring

theorem QI_ev (S : ℝ) : ev QI S / 2 ^ 120 = DQ S := by
  unfold DQ; simp only [QI, ev]; push_cast; ring

private theorem TS_ok : tayOK 120 1 TS = true := by decide +kernel
private theorem TC_ok : tayOK 120 0 TC = true := by decide +kernel

/-! The rational function against the series, in units of `2^-53`, on each piece. -/

private theorem ap_0 {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 256) :
    |(4 + PP S) * tay 1 0 13 S - DQ S * tay 1 1 13 S| ≤ 1483 / 1000 / 2 ^ 53 := by
  have hs0 : 0 ≤ S := le_trans (by norm_num) h0
  have hs1 : S ≤ 1 / 16 := h1.trans (by norm_num)
  rw [← PI_ev, ← QI_ev]
  refine (fit2 (M := 120) (P := PI) (Q := QI) (TS := TS) (TC := TC) (b := 1) (a := 1)
    (E := 29064 * 10 ^ 52) TS_ok TC_ok (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])
    (by rw [PI_ev]; exact PP4_le hs0 hs1) (by rw [QI_ev]; exact DQ_le hs0 hs1)).trans ?_
  norm_num

private theorem ap_1 {S : ℝ} (h0 : 1 / 256 ≤ S) (h1 : S ≤ 1 / 128) :
    |(4 + PP S) * tay 1 0 13 S - DQ S * tay 1 1 13 S| ≤ 99 / 100 / 2 ^ 53 := by
  have hs0 : 0 ≤ S := le_trans (by norm_num) h0
  have hs1 : S ≤ 1 / 16 := h1.trans (by norm_num)
  rw [← PI_ev, ← QI_ev]
  refine (fit2 (M := 120) (P := PI) (Q := QI) (TS := TS) (TC := TC) (b := 3) (a := 1)
    (E := 19404 * 10 ^ 52) TS_ok TC_ok (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])
    (by rw [PI_ev]; exact PP4_le hs0 hs1) (by rw [QI_ev]; exact DQ_le hs0 hs1)).trans ?_
  norm_num

private theorem ap_2 {S : ℝ} (h0 : 1 / 128 ≤ S) (h1 : S ≤ 1 / 64) :
    |(4 + PP S) * tay 1 0 13 S - DQ S * tay 1 1 13 S| ≤ 83 / 125 / 2 ^ 53 := by
  have hs0 : 0 ≤ S := le_trans (by norm_num) h0
  have hs1 : S ≤ 1 / 16 := h1.trans (by norm_num)
  rw [← PI_ev, ← QI_ev]
  refine (fit2 (M := 120) (P := PI) (Q := QI) (TS := TS) (TC := TC) (b := 6) (a := 2)
    (E := 13003 * 10 ^ 52) TS_ok TC_ok (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])
    (by rw [PI_ev]; exact PP4_le hs0 hs1) (by rw [QI_ev]; exact DQ_le hs0 hs1)).trans ?_
  norm_num

private theorem ap_3 {S : ℝ} (h0 : 1 / 64 ≤ S) (h1 : S ≤ 3 / 128) :
    |(4 + PP S) * tay 1 0 13 S - DQ S * tay 1 1 13 S| ≤ 813 / 1000 / 2 ^ 53 := by
  have hs0 : 0 ≤ S := le_trans (by norm_num) h0
  have hs1 : S ≤ 1 / 16 := h1.trans (by norm_num)
  rw [← PI_ev, ← QI_ev]
  refine (fit2 (M := 120) (P := PI) (Q := QI) (TS := TS) (TC := TC) (b := 10) (a := 2)
    (E := 15919 * 10 ^ 52) TS_ok TC_ok (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])
    (by rw [PI_ev]; exact PP4_le hs0 hs1) (by rw [QI_ev]; exact DQ_le hs0 hs1)).trans ?_
  norm_num

private theorem ap_4 {S : ℝ} (h0 : 3 / 128 ≤ S) (h1 : S ≤ 1 / 32) :
    |(4 + PP S) * tay 1 0 13 S - DQ S * tay 1 1 13 S| ≤ 447 / 500 / 2 ^ 53 := by
  have hs0 : 0 ≤ S := le_trans (by norm_num) h0
  have hs1 : S ≤ 1 / 16 := h1.trans (by norm_num)
  rw [← PI_ev, ← QI_ev]
  refine (fit2 (M := 120) (P := PI) (Q := QI) (TS := TS) (TC := TC) (b := 14) (a := 2)
    (E := 17505 * 10 ^ 52) TS_ok TC_ok (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])
    (by rw [PI_ev]; exact PP4_le hs0 hs1) (by rw [QI_ev]; exact DQ_le hs0 hs1)).trans ?_
  norm_num

private theorem ap_5 {S : ℝ} (h0 : 1 / 32 ≤ S) (h1 : S ≤ 3 / 64) :
    |(4 + PP S) * tay 1 0 13 S - DQ S * tay 1 1 13 S| ≤ 143 / 250 / 2 ^ 53 := by
  have hs0 : 0 ≤ S := le_trans (by norm_num) h0
  have hs1 : S ≤ 1 / 16 := h1.trans (by norm_num)
  rw [← PI_ev, ← QI_ev]
  refine (fit2 (M := 120) (P := PI) (Q := QI) (TS := TS) (TC := TC) (b := 20) (a := 4)
    (E := 11199 * 10 ^ 52) TS_ok TC_ok (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])
    (by rw [PI_ev]; exact PP4_le hs0 hs1) (by rw [QI_ev]; exact DQ_le hs0 hs1)).trans ?_
  norm_num

private theorem ap_6 {S : ℝ} (h0 : 3 / 64 ≤ S) (h1 : S ≤ 7 / 128) :
    |(4 + PP S) * tay 1 0 13 S - DQ S * tay 1 1 13 S| ≤ 99 / 200 / 2 ^ 53 := by
  have hs0 : 0 ≤ S := le_trans (by norm_num) h0
  have hs1 : S ≤ 1 / 16 := h1.trans (by norm_num)
  rw [← PI_ev, ← QI_ev]
  refine (fit2 (M := 120) (P := PI) (Q := QI) (TS := TS) (TC := TC) (b := 26) (a := 2)
    (E := 9691 * 10 ^ 52) TS_ok TC_ok (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])
    (by rw [PI_ev]; exact PP4_le hs0 hs1) (by rw [QI_ev]; exact DQ_le hs0 hs1)).trans ?_
  norm_num

private theorem ap_7 {S : ℝ} (h0 : 7 / 128 ≤ S) (h1 : S ≤ 1 / 16) :
    |(4 + PP S) * tay 1 0 13 S - DQ S * tay 1 1 13 S| ≤ 92 / 125 / 2 ^ 53 := by
  have hs0 : 0 ≤ S := le_trans (by norm_num) h0
  have hs1 : S ≤ 1 / 16 := h1.trans (by norm_num)
  rw [← PI_ev, ← QI_ev]
  refine (fit2 (M := 120) (P := PI) (Q := QI) (TS := TS) (TC := TC) (b := 30) (a := 2)
    (E := 14426 * 10 ^ 52) TS_ok TC_ok (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])
    (by rw [PI_ev]; exact PP4_le hs0 hs1) (by rw [QI_ev]; exact DQ_le hs0 hs1)).trans ?_
  norm_num


private theorem sinc_ge : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
    28 / 10 ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

/-- `cos x ≤ 1 - x²/2 + x⁴/24 + x⁶/720`. -/
private theorem cos_ub (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + (x ^ 2) ^ 2 / 24 + (x ^ 2) ^ 3 / 720 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le x 5
  rw [show 5 + 1 = 2 * 2 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
  have := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  rw [show |x| ^ (2 * 2 + 2) = (x ^ 2) ^ 3 by rw [← sq_abs]; ring] at this
  norm_num at this
  linarith only [this]

private theorem remS : Real.pi ^ (2 * 12 + 3) * (1 / 4) ^ (12 + 1) / ((2 * 12 + 3).factorial : ℝ) ≤ 1 / 2 ^ 70 := by
  have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le (2 * 12 + 3)
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
  norm_num [Nat.factorial]

private theorem remC : Real.pi ^ (2 * 12 + 2) * (1 / 4) ^ (12 + 1) / ((2 * 12 + 2).factorial : ℝ) ≤ 1 / 2 ^ 66 := by
  have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le (2 * 12 + 2)
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
  norm_num [Nat.factorial]

/-- `ε`. -/
noncomputable def ε : ℝ := 395 / 100 / 2 ^ 53

/-- **The kernel on a piece**, from the piece's numbers: `S ≤ H`, `cos(πT)·T ≤ r·sin(πT)`,
`Dl ≤ d`, the fit within `ρ`, the numerator's rounding `ρn` and the errors `a` and `b` of `n` and `d`,
all errors in units of `2^-53`. -/
private theorem piece {t kf : Binary64} {K : ℤ} {H r Dl ρ ρn a b : ℝ} (ft : Fin64 t) (h4 : |val t| ≤ 1 / 4)
    (hlo : (2 : ℝ) ^ (-150 : ℤ) ≤ |val t|) (h1 : val t * val t ≤ H) (hH : H ≤ 1 / 16)
    (hr : 1 - Real.pi ^ 2 * (val t * val t) / 2 + (Real.pi ^ 2 * (val t * val t)) ^ 2 / 24 +
        (Real.pi ^ 2 * (val t * val t)) ^ 3 / 720 ≤
      r * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * (val t * val t))))
    (hD : Dl ≤ DQ (val t * val t)) (hD0 : 0 < Dl)
    (hap : |(4 + PP (val t * val t)) * tay 1 0 13 (val t * val t) -
      DQ (val t * val t) * tay 1 1 13 (val t * val t)| ≤ ρ / 2 ^ 53) (hρ : 0 ≤ ρ)
    (hρn : 4325 / 1000 ≤ ρn ∨ ∃ τ : ℝ, 0 < τ ∧ 1 / 2 ≤ ρn * τ ∧ τ ^ 2 ≤ val t * val t) (hρ0 : 0 ≤ ρn)
    (hb : 1453 / 1000 + 436 / 100 * H ≤ b * Dl ∨
      (DQ (val t * val t) < 1 - 1 / 2 ^ 40 ∧ 953 / 1000 + 436 / 100 * H ≤ b * Dl))
    (ha : r * (1293 / 1000 + ρn) + (ρ + 1 / 1000) * (10 / 28) ≤ a * Dl) (ha0 : 0 ≤ a ∧ a ≤ 4)
    (hb0 : 0 ≤ b ∧ b ≤ 4) (htot : (a + b) * (1 + 1 / 2 ^ 18) + 101 / 100 ≤ 395 / 100)
    (hw : (ExecFloat.Binary.toNatBits kf : ℤ) % 4 = K % 4) :
    Fin64 (kT nf t kf) ∧ |val (kT nf t kf) - tanV K (Real.tan (Real.pi * val t))| ≤
      ε * |tanV K (Real.tan (Real.pi * val t))| := by
  obtain ⟨fn, hn⟩ := n_near (nf := nf) ft h4 hlo hρn
  set T := val t with hT
  have hT0 := abs_nonneg T
  have hS0 : 0 ≤ T * T := mul_self_nonneg _
  have hS1 := h1.trans hH
  obtain ⟨hd1, hd2⟩ := d_near (nf := nf) (sq_near4 ft h4) hS0 h1 hH
  obtain ⟨hDl, hDh⟩ := DQ_mem hS0 hS1
  obtain ⟨hP0, hP1⟩ := PP4_mem hS0 hS1
  have hs2 := sinc_ge _ ⟨hS0, hS1⟩
  have h12 : |T| ≤ 1 / 2 := h4.trans (by norm_num)
  have hsT := sin_tay 12 h12
  have hcT := cos_tay 12 h12
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * T)
  have hub := cos_ub (Real.pi * T)
  rw [abs_mul, abs_of_pos Real.pi_pos] at hL
  rw [show (Real.pi * T) ^ 2 = Real.pi ^ 2 * (T * T) by ring] at hL hub
  have hpi := Real.pi_pos
  have hXh : 1 / 2 ≤ Real.cos (Real.pi * T) := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos hpi, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [hpi])
      (by have := mul_le_mul_of_nonneg_left h4 hpi.le; linarith only [this, hpi])
  have hX1 := Real.cos_le_one (Real.pi * T)
  have hY1 := Real.abs_sin_le_one (Real.pi * T)
  rw [Real.tan_eq_sin_div_cos]
  set S := T * T
  set X := Real.cos (Real.pi * T)
  set Y := Real.sin (Real.pi * T)
  set Z := Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)
  have hL' : |T| * Z ≤ |Y| := by simp only [Z]; linarith only [hL]
  have hX0 : 0 < X := by linarith only [hXh]
  have hY28 : 28 / 10 * |T| ≤ |Y| := by
    have := mul_le_mul_of_nonneg_left hs2 hT0; linarith only [this, hL']
  have hr0 : 0 ≤ r := by
    by_contra hc; push Not at hc
    have := mul_neg_of_neg_of_pos hc (show 0 < Z by linarith only [hs2])
    linarith only [this, hr, hub, hX0]
  have h3 : X * |T| ≤ r * |Y| := by
    have k1 := mul_le_mul_of_nonneg_right (hub.trans hr) hT0
    have k2 := mul_le_mul_of_nonneg_left hL' hr0
    linarith only [k1, k2]
  -- the fit, against the functions
  have h2 : |T * (4 + PP S) * X - DQ S * Y| ≤ |T| * ((ρ + 1 / 1000) / 2 ^ 53) := by
    have k1 : |(4 + PP S) * (X - tay 1 0 13 S)| ≤ 5 * (1 / 2 ^ 66) := by
      rw [abs_mul, abs_of_nonneg hP0, abs_sub_comm]
      exact mul_le_mul (by linarith only [hP1]) (hcT.trans remC) (abs_nonneg _) (by norm_num)
    have k2 : |DQ S * (T * tay 1 1 13 S - Y)| ≤ 2 * (|T| * (1 / 2 ^ 70)) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hDl])]
      exact mul_le_mul (by linarith only [hDh]) (hsT.trans (mul_le_mul_of_nonneg_left remS hT0))
        (abs_nonneg _) (by norm_num)
    rw [show T * (4 + PP S) * X - DQ S * Y = T * ((4 + PP S) * (X - tay 1 0 13 S) +
      ((4 + PP S) * tay 1 0 13 S - DQ S * tay 1 1 13 S)) + DQ S * (T * tay 1 1 13 S - Y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have k3 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k1 hap)) hT0
    linarith only [k2, k3, hT0]
  have hnum := num_ok (a := a / 2 ^ 53) hX0 hn h2 h3 hY28 hD0 hD (by positivity) (by positivity)
    (div_nonneg ha0.1 (by norm_num)) (by
      have := div_le_div_of_nonneg_right ha (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      linarith only [this])
  have hden : Near (dF nf (t * t)) (DQ S) (b / 2 ^ 53 * |DQ S|) := by
    rw [abs_of_nonneg (by linarith only [hDl])]
    have hbD := mul_le_mul_of_nonneg_left hD hb0.1
    rcases hb with hb | ⟨hlt, hb⟩
    · refine hd1.mono ?_
      have := div_le_div_of_nonneg_right (hb.trans hbD) (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      linarith only [this]
    · refine (hd2 hlt).mono ?_
      have := div_le_div_of_nonneg_right (hb.trans hbD) (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      linarith only [this]
  have hDa : |DQ S| = DQ S := abs_of_nonneg (by linarith only [hDl])
  refine quot_ok (V := Y / X) (D := DQ S) (a := a / 2 ^ 53) (b := b / 2 ^ 53) fn hden.1 hw ?_ ?_
    (by rw [hDa]; exact hDl) (by rw [hDa]; linarith only [hDh]) hnum hden.2
    (div_nonneg ha0.1 (by norm_num)) (div_nonneg hb0.1 (by norm_num)) ?_ ?_ ?_
  · rw [abs_div, abs_of_pos hX0, le_div_iff₀ hX0]
    have k1 := mul_le_mul_of_nonneg_left hX1 (by positivity : (0 : ℝ) ≤ 2 ^ (-160 : ℤ))
    have k2 : (2 : ℝ) ^ (-160 : ℤ) ≤ 2 ^ (-150 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [k1, k2, hlo, hY28, hT0]
  · rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0]; linarith only [hY1, hXh]
  · have := ha0.2; norm_num; linarith only [this]
  · have := hb0.2; norm_num; linarith only [this]
  · have := div_le_div_of_nonneg_right htot (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    unfold ε; linarith only [this]

/-- The kernel on `lo ≤ t² ≤ hi`. -/
private def Piece (nf : Bool) (lo hi : ℝ) : Prop :=
  ∀ {t kf : Binary64} {K : ℤ}, Fin64 t → |val t| ≤ 1 / 4 → (2 : ℝ) ^ (-150 : ℤ) ≤ |val t| →
    lo ≤ val t * val t → val t * val t ≤ hi → (ExecFloat.Binary.toNatBits kf : ℤ) % 4 = K % 4 →
    Fin64 (kT nf t kf) ∧ |val (kT nf t kf) - tanV K (Real.tan (Real.pi * val t))| ≤
      ε * |tanV K (Real.tan (Real.pi * val t))|

private theorem r_0 : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 256),
    1 - Real.pi ^ 2 * S / 2 + (Real.pi ^ 2 * S) ^ 2 / 24 + (Real.pi ^ 2 * S) ^ 3 / 720 ≤
      319 / 1000 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem D_0 : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 256), 27 / 20 ≤ DQ S := by
  simp only [DQ]
  interval (precision := 40) (depth := 14)

private theorem piece_0 : Piece nf (0) (1 / 256) := fun ft h4 hlo h0 h1 hw =>
  piece (H := 1 / 256) (r := 319 / 1000) (Dl := 27 / 20) (ρ := 1483 / 1000) (ρn := 173 / 40) (a := 8601 / 5000) (b := 1089 / 1000)
    ft h4 hlo h1 (by norm_num) (r_0 _ ⟨h0, h1⟩) (D_0 _ ⟨h0, h1⟩) (by norm_num) (ap_0 h0 h1) (by norm_num)
    (.inl (by norm_num))
    (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw

private theorem r_1 : ∀ S ∈ Set.Icc (1 / 256 : ℝ) (1 / 128),
    1 - Real.pi ^ 2 * S / 2 + (Real.pi ^ 2 * S) ^ 2 / 24 + (Real.pi ^ 2 * S) ^ 3 / 720 ≤
      63 / 200 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem D_1 : ∀ S ∈ Set.Icc (1 / 256 : ℝ) (1 / 128), 663 / 500 ≤ DQ S := by
  simp only [DQ]
  interval (precision := 40) (depth := 14)

private theorem piece_1 : Piece nf (1 / 256) (1 / 128) := fun ft h4 hlo h0 h1 hw =>
  piece (H := 1 / 128) (r := 63 / 200) (Dl := 663 / 500) (ρ := 99 / 100) (ρn := 173 / 40) (a := 1001 / 625) (b := 2243 / 2000)
    ft h4 hlo h1 (by norm_num) (r_1 _ ⟨h0, h1⟩) (D_1 _ ⟨h0, h1⟩) (by norm_num) (ap_1 h0 h1) (by norm_num)
    (.inl (by norm_num))
    (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw

private theorem r_2 : ∀ S ∈ Set.Icc (1 / 128 : ℝ) (1 / 64),
    1 - Real.pi ^ 2 * S / 2 + (Real.pi ^ 2 * S) ^ 2 / 24 + (Real.pi ^ 2 * S) ^ 3 / 720 ≤
      311 / 1000 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem D_2 : ∀ S ∈ Set.Icc (1 / 128 : ℝ) (1 / 64), 1277 / 1000 ≤ DQ S := by
  simp only [DQ]
  interval (precision := 40) (depth := 14)

private theorem piece_2 : Piece nf (1 / 128) (1 / 64) := fun ft h4 hlo h0 h1 hw =>
  piece (H := 1 / 64) (r := 311 / 1000) (Dl := 1277 / 1000) (ρ := 83 / 125) (ρn := 173 / 40) (a := 7771 / 5000) (b := 1489 / 1250)
    ft h4 hlo h1 (by norm_num) (r_2 _ ⟨h0, h1⟩) (D_2 _ ⟨h0, h1⟩) (by norm_num) (ap_2 h0 h1) (by norm_num)
    (.inl (by norm_num))
    (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw

private theorem r_3 : ∀ S ∈ Set.Icc (1 / 64 : ℝ) (3 / 128),
    1 - Real.pi ^ 2 * S / 2 + (Real.pi ^ 2 * S) ^ 2 / 24 + (Real.pi ^ 2 * S) ^ 3 / 720 ≤
      303 / 1000 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem D_3 : ∀ S ∈ Set.Icc (1 / 64 : ℝ) (3 / 128), 1229 / 1000 ≤ DQ S := by
  simp only [DQ]
  interval (precision := 40) (depth := 14)

private theorem piece_3 : Piece nf (1 / 64) (3 / 128) := fun ft h4 hlo h0 h1 hw =>
  piece (H := 3 / 128) (r := 303 / 1000) (Dl := 1229 / 1000) (ρ := 813 / 1000) (ρn := 4) (a := 3083 / 2000) (b := 2531 / 2000)
    ft h4 hlo h1 (by norm_num) (r_3 _ ⟨h0, h1⟩) (D_3 _ ⟨h0, h1⟩) (by norm_num) (ap_3 h0 h1) (by norm_num)
    (.inr ⟨1 / 8, by norm_num, by norm_num, le_trans (by norm_num) h0⟩)
    (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw

private theorem r_4 : ∀ S ∈ Set.Icc (3 / 128 : ℝ) (1 / 32),
    1 - Real.pi ^ 2 * S / 2 + (Real.pi ^ 2 * S) ^ 2 / 24 + (Real.pi ^ 2 * S) ^ 3 / 720 ≤
      147 / 500 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem D_4 : ∀ S ∈ Set.Icc (3 / 128 : ℝ) (1 / 32), 591 / 500 ≤ DQ S := by
  simp only [DQ]
  interval (precision := 40) (depth := 14)

private theorem piece_4 : Piece nf (3 / 128) (1 / 32) := fun ft h4 hlo h0 h1 hw =>
  piece (H := 1 / 32) (r := 147 / 500) (Dl := 591 / 500) (ρ := 447 / 500) (ρn := 500 / 153) (a := 14049 / 10000) (b := 6723 / 5000)
    ft h4 hlo h1 (by norm_num) (r_4 _ ⟨h0, h1⟩) (D_4 _ ⟨h0, h1⟩) (by norm_num) (ap_4 h0 h1) (by norm_num)
    (.inr ⟨153 / 1000, by norm_num, by norm_num, le_trans (by norm_num) h0⟩)
    (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw

private theorem r_5 : ∀ S ∈ Set.Icc (1 / 32 : ℝ) (3 / 64),
    1 - Real.pi ^ 2 * S / 2 + (Real.pi ^ 2 * S) ^ 2 / 24 + (Real.pi ^ 2 * S) ^ 3 / 720 ≤
      143 / 500 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem D_5 : ∀ S ∈ Set.Icc (1 / 32 : ℝ) (3 / 64), 1087 / 1000 ≤ DQ S := by
  simp only [DQ]
  interval (precision := 40) (depth := 14)

private theorem piece_5 : Piece nf (1 / 32) (3 / 64) := fun ft h4 hlo h0 h1 hw =>
  piece (H := 3 / 64) (r := 143 / 500) (Dl := 1087 / 1000) (ρ := 143 / 250) (ρn := 5000 / 1767) (a := 1273 / 1000) (b := 953 / 625)
    ft h4 hlo h1 (by norm_num) (r_5 _ ⟨h0, h1⟩) (D_5 _ ⟨h0, h1⟩) (by norm_num) (ap_5 h0 h1) (by norm_num)
    (.inr ⟨1767 / 10000, by norm_num, by norm_num, le_trans (by norm_num) h0⟩)
    (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw

private theorem r_6 : ∀ S ∈ Set.Icc (3 / 64 : ℝ) (7 / 128),
    1 - Real.pi ^ 2 * S / 2 + (Real.pi ^ 2 * S) ^ 2 / 24 + (Real.pi ^ 2 * S) ^ 3 / 720 ≤
      269 / 1000 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem D_6 : ∀ S ∈ Set.Icc (3 / 64 : ℝ) (7 / 128), 1041 / 1000 ≤ DQ S := by
  simp only [DQ]
  interval (precision := 40) (depth := 14)

private theorem piece_6 : Piece nf (3 / 64) (7 / 128) := fun ft h4 hlo h0 h1 hw =>
  piece (H := 7 / 128) (r := 269 / 1000) (Dl := 1041 / 1000) (ρ := 99 / 200) (ρn := 1000 / 433) (a := 11011 / 10000) (b := 16249 / 10000)
    ft h4 hlo h1 (by norm_num) (r_6 _ ⟨h0, h1⟩) (D_6 _ ⟨h0, h1⟩) (by norm_num) (ap_6 h0 h1) (by norm_num)
    (.inr ⟨433 / 2000, by norm_num, by norm_num, le_trans (by norm_num) h0⟩)
    (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw

private theorem r_7 : ∀ S ∈ Set.Icc (7 / 128 : ℝ) (1 / 16),
    1 - Real.pi ^ 2 * S / 2 + (Real.pi ^ 2 * S) ^ 2 / 24 + (Real.pi ^ 2 * S) ^ 3 / 720 ≤
      13 / 50 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem D_7 : ∀ S ∈ Set.Icc (7 / 128 : ℝ) (1 / 16), 199 / 200 ≤ DQ S := by
  simp only [DQ]
  interval (precision := 40) (depth := 14)

private theorem piece_7 : Piece nf (7 / 128) (1 / 16) := fun {t kf K} ft h4 hlo h0 h1 hw => by
  rcases le_or_gt (1 - 1 / 2 ^ 40) (DQ (val t * val t)) with hD | hD
  · exact piece (H := 1 / 16) (r := 13 / 50) (Dl := 1 - 1 / 2 ^ 40) (ρ := 92 / 125) (ρn := 2500 / 1169) (a := 2311 / 2000) (b := 2157 / 1250)
      ft h4 hlo h1 (by norm_num) (r_7 _ ⟨h0, h1⟩) hD (by norm_num) (ap_7 h0 h1) (by norm_num)
      (.inr ⟨1169 / 5000, by norm_num, by norm_num, le_trans (by norm_num) h0⟩)
      (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw
  · exact piece (H := 1 / 16) (r := 13 / 50) (Dl := 199 / 200) (ρ := 92 / 125) (ρn := 2500 / 1169) (a := 11613 / 10000) (b := 12317 / 10000)
      ft h4 hlo h1 (by norm_num) (r_7 _ ⟨h0, h1⟩) (D_7 _ ⟨h0, h1⟩) (by norm_num) (ap_7 h0 h1) (by norm_num)
      (.inr ⟨1169 / 5000, by norm_num, by norm_num, le_trans (by norm_num) h0⟩)
      (by norm_num) (.inr ⟨hD, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw


theorem kT_ok : TanKer (kT nf) ε := by
  intro t kf K ft h2 hlo hw
  have hS : val t * val t ≤ 1 / 16 := by
    have := (pm h2 h2).trans (by norm_num : (1 / 4 : ℝ) * (1 / 4) ≤ 1 / 16)
    rwa [abs_of_nonneg (mul_self_nonneg _)] at this
  rcases le_total (val t * val t) (1 / 256) with g1 | g1
  · exact piece_0 ft h2 hlo (mul_self_nonneg _) g1 hw
  rcases le_total (val t * val t) (1 / 128) with g2 | g2
  · exact piece_1 ft h2 hlo g1 g2 hw
  rcases le_total (val t * val t) (1 / 64) with g3 | g3
  · exact piece_2 ft h2 hlo g2 g3 hw
  rcases le_total (val t * val t) (3 / 128) with g4 | g4
  · exact piece_3 ft h2 hlo g3 g4 hw
  rcases le_total (val t * val t) (1 / 32) with g5 | g5
  · exact piece_4 ft h2 hlo g4 g5 hw
  rcases le_total (val t * val t) (3 / 64) with g6 | g6
  · exact piece_5 ft h2 hlo g5 g6 hw
  rcases le_total (val t * val t) (7 / 128) with g7 | g7
  · exact piece_6 ft h2 hlo g6 g7 hw
  exact piece_7 ft h2 hlo g7 hS hw

end Mathri.Pi.F64.P2.TanKernel
