/-
The error of the schemes that take four coefficients at a time (`Mathri.Special.BesselI.quadF`, `quadToF`),
in every rounding mode: as Horner's scheme (`Mathri.Special.BesselI.F32.Err`), `u·(11·S + 9/2·W)`, `u =
2^-53`, of the terms `S` and their sum `W` weighted by the index (`quad_est`, `quadTo_est`, `segGoQ_est`).
`t²` and `t⁴` are within `2u` and `7u` relatively, and a group of four coefficients `(d·t + c)·t² + (b·t +
a)` is within `u·(7·S + 9/2·W)`.
-/
module

public import Mathri.Special.BesselI.F32.Err
import Mathri.F64.ModeDD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselI

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 3000

private theorem η_small : η ≤ 1 / 2 ^ 1060 := by
  unfold η
  rw [show (1 : ℝ) / 2 ^ 1060 = 2 ^ (-1060 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem η0 : 0 ≤ η := by unfold η; positivity

private theorem u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

/-- The square of an inexact square. -/
private theorem sq_bd {s a y : ℝ} (s0 : 0 ≤ s) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 2 ^ 100)
    (e : |a - s| ≤ 1 / 2 ^ 52 * s + y) : |a * a - s ^ 2| ≤ 9 / 2 ^ 54 * s ^ 2 + 3 * y := by
  have hsq : 2 * s ≤ 1 + s ^ 2 := by
    have := sq_nonneg (s - 1); linarith only [this]
  have q0 : 0 ≤ s ^ 2 := sq_nonneg _
  have ys : y * (2 * s) ≤ y * (1 + s ^ 2) := mul_le_mul_of_nonneg_left hsq y0
  have yq : y * s ^ 2 ≤ 1 / 2 ^ 100 * s ^ 2 := mul_le_mul_of_nonneg_right y1 q0
  have yy : y * y ≤ 1 / 2 ^ 100 * y := mul_le_mul_of_nonneg_right y1 y0
  have d2 : (a - s) * (a - s) ≤ (1 / 2 ^ 52 * s + y) * (1 / 2 ^ 52 * s + y) := by
    rw [← abs_mul_abs_self (a - s)]
    exact mul_le_mul e e (abs_nonneg _) (by positivity)
  have d1 : |s * (a - s)| ≤ s * (1 / 2 ^ 52 * s + y) := by
    rw [abs_mul, abs_of_nonneg s0]; exact mul_le_mul_of_nonneg_left e s0
  have d1' := abs_le.1 d1
  have d0 := mul_self_nonneg (a - s)
  have e' : a * a - s ^ 2 = 2 * (s * (a - s)) + (a - s) * (a - s) := by ring
  rw [e', abs_le]
  constructor <;> linarith only [d1'.1, d1'.2, d2, d0, ys, yq, yy, q0, y0]

/-- What `t²` and `t⁴` are within. -/
structure Powers (t t2 t4 : Binary64) : Prop where
  f : Fin64 t
  t0 : 0 ≤ val t
  f2 : Fin64 t2
  f4 : Fin64 t4
  e2 : |val t2 - val t ^ 2| ≤ 1 / 2 ^ 52 * val t ^ 2 + 2 * η
  e4 : |val t4 - val t ^ 4| ≤ 7 / 2 ^ 53 * val t ^ 4 + 10 * η

theorem powers (m : Mode) {t : Binary64} (ft : Fin64 t) (t0 : 0 ≤ val t) (ht : val t ≤ 2 ^ 40) :
    Powers t (mul64M m t t) (mul64M m (mul64M m t t) (mul64M m t t)) := by
  have hb : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hη' : η ≤ 1 / 2 ^ 100 := η_small.trans (by norm_num)
  have n0 := η0
  set s := val t ^ 2 with hs
  have s0 : 0 ≤ s := sq_nonneg _
  have s1 : s ≤ 2 ^ 80 := by
    rw [hs, show (2 : ℝ) ^ 80 = (2 ^ 40) ^ 2 by norm_num]; exact pow_le_pow_left₀ t0 ht 2
  have r1 : |val t * val t| ≤ 2 ^ (1023 : ℤ) := by
    rw [← sq, ← hs, abs_of_nonneg s0]; exact (s1.trans (by norm_num)).trans hb
  obtain ⟨f2, e2⟩ := mulM_err m ft ft r1
  rw [u2, ← sq, ← hs, abs_of_nonneg s0] at e2
  change Fin64 (mul64M m t t) at f2
  change |val (mul64M m t t) - s| ≤ _ at e2
  set a := val (mul64M m t t) with ha
  have e2' := abs_le.1 e2
  have a1 : |a| ≤ 2 ^ 81 := by
    rw [abs_le]; constructor <;> linarith only [e2'.1, e2'.2, s0, s1, hη', n0]
  have r2 : |a * a| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    exact ((mul_le_mul a1 a1 (abs_nonneg _) (by positivity)).trans (by norm_num)).trans hb
  obtain ⟨f4, e4⟩ := mulM_err m f2 f2 r2
  rw [u2, ← ha] at e4
  change Fin64 (mul64M m (mul64M m t t) (mul64M m t t)) at f4
  change |val (mul64M m (mul64M m t t) (mul64M m t t)) - a * a| ≤ _ at e4
  refine ⟨ft, t0, f2, f4, e2, ?_⟩
  rw [show val t ^ 4 = s ^ 2 by rw [hs]; ring]
  -- the square of the rounded `t²`
  have q0 : 0 ≤ s ^ 2 := sq_nonneg _
  have b1 : |a * a - s ^ 2| ≤ 9 / 2 ^ 54 * s ^ 2 + 3 * (2 * η) :=
    sq_bd s0 (by linarith only [n0]) (by linarith only [η_small, (show (2 : ℝ) * (1 / 2 ^ 1060) ≤
      1 / 2 ^ 100 by norm_num)]) e2
  have b1' := abs_le.1 b1
  have aa : |a * a| ≤ (1 + 1 / 2 ^ 50) * s ^ 2 + 6 * η := by
    rw [abs_of_nonneg (mul_self_nonneg a)]; linarith only [b1'.2, q0]
  have := abs_sub_le (val (mul64M m (mul64M m t t) (mul64M m t t))) (a * a) (s ^ 2)
  linarith only [this, e4, b1, aa, q0, n0]

/-- The terms above, in the absolute error of a power. -/
private theorem eta_serS (ν : ℕ) {t q : ℝ} (t0 : 0 ≤ t) (hq : 1 ≤ t → 1 ≤ q) (q0 : 0 ≤ q)
    {j a m : ℕ} (hm : m ≤ 1000) {G : ℝ} (hG : bC ν j ≤ G) :
    4 * η * serS ν t (j + a) m ≤ 1 / 2 ^ 60 * (serS ν t (j + a) m * q + G) := by
  have H0 := serS_nonneg ν t0 (j + a) m
  have c0 := (bC_pos ν j).le
  have hη := η_small
  have n0 := η0
  have G0 : 0 ≤ G := c0.trans hG
  rcases le_total t 1 with h | h
  · have h1 : serS ν t (j + a) m ≤ 1001 * G := by
      rw [serS_eq]
      refine (Finset.sum_le_card_nsmul _ _ G fun i _ => ?_).trans ?_
      · have k1 : bC ν (j + a + i) ≤ bC ν j := by
          rw [show j + a + i = (a + i) + j by omega]; exact bC_add_le ν _ j
        exact (mul_le_of_le_one_right (bC_pos _ _).le (pow_le_one₀ t0 h)).trans (k1.trans hG)
      · rw [Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm) G0
    have k2 : 4 * η * serS ν t (j + a) m ≤ 4 * (1 / 2 ^ 1060) * (1001 * G) :=
      mul_le_mul (by linarith only [hη]) h1 H0 (by positivity)
    have := mul_nonneg H0 q0
    linarith only [k2, this, G0]
  · have k1 : serS ν t (j + a) m ≤ serS ν t (j + a) m * q := le_mul_of_one_le_right H0 (hq h)
    have k2 : 4 * η * serS ν t (j + a) m ≤ 1 / 2 ^ 60 * serS ν t (j + a) m :=
      mul_le_mul_of_nonneg_right ((by linarith only [hη] : 4 * η ≤ 4 * (1 / 2 ^ 1060)).trans
        (by norm_num)) H0
    linarith only [k1, k2, G0]

/-- The error of a product with an inexact multiplier. -/
private theorem prod_bd {h m H M er δ y : ℝ} (H0 : 0 ≤ H) (M0 : 0 ≤ M) (eh : |h - H| ≤ er)
    (em : |m - M| ≤ δ * M + y) : |h * m - H * M| ≤ er * ((1 + δ) * M + y) + H * (δ * M + y) := by
  have m1 : |m| ≤ (1 + δ) * M + y := by
    have := abs_sub_abs_le_abs_sub m M
    rw [abs_of_nonneg M0] at this; linarith only [this, em]
  have h1 : |(h - H) * m| ≤ er * ((1 + δ) * M + y) := by
    rw [abs_mul]; exact mul_le_mul eh m1 (abs_nonneg _) ((abs_nonneg _).trans eh)
  have h2 : |H * (m - M)| ≤ H * (δ * M + y) := by
    rw [abs_mul, abs_of_nonneg H0]; exact mul_le_mul_of_nonneg_left em H0
  have := abs_add_le ((h - H) * m) (H * (m - M))
  rw [show (h - H) * m + H * (m - M) = h * m - H * M by ring] at this
  linarith only [this, h1, h2]

section

variable (m : Mode) (fm : Bool) {ν : ℕ} {t t2 t4 : Binary64} (P : Powers t t2 t4)
  (hF : serF ν (val t) ≤ 2 ^ 200)
include P hF

/-- A group of four coefficients. -/
theorem grp_est {j a b c d : ℕ} {rest : List ℕ} (h : wordsOK ν j (a :: b :: c :: d :: rest) = true) :
    Est ν (val t) 7 j 3 (grpF m fm t t2 a b c d) := by
  have h2 := (wordsOK_head (wordsOK_head h).2).2
  obtain ⟨-, -, hc⟩ := (wordsOK_head h).1
  have h1 : wordsOK ν j [a, b] = true := wordsOK_take 2 h
  have h3 : wordsOK ν (j + 2) [c, d] = true := by
    have := wordsOK_take 2 h2
    rwa [show j + 1 + 1 = j + 2 by omega] at this
  have lo : Est ν (val t) 4 j 1 (maF m fm (f64w b) t (f64w a)) :=
    horn_est m fm P.f P.t0 hF (by norm_num) (by norm_num) [b] a j h1 (by simp)
  have hi : Est ν (val t) 4 (j + 2) 1 (maF m fm (f64w d) t (f64w c)) :=
    horn_est m fm P.f P.t0 hF (by norm_num) (by norm_num) [d] c (j + 2) h3 (by simp)
  have es : serS ν (val t) j 3 = serS ν (val t) (j + 2) 1 * val t ^ 2 + serS ν (val t) j 1 := by
    simp only [serS, show j + 1 + 1 = j + 2 by omega, show j + 2 + 1 = j + 3 by omega]; ring
  have ew : serW ν (val t) j 3 = (serW ν (val t) (j + 2) 1 + 2 * serS ν (val t) (j + 2) 1) *
      val t ^ 2 + serW ν (val t) j 1 := by
    simp only [serS, serW, show j + 1 + 1 = j + 2 by omega, show j + 2 + 1 = j + 3 by omega]; ring
  have G0 : bC ν j ≤ serS ν (val t) j 1 := bC_le_serS ν P.t0 1 j
  have H0 := serS_nonneg ν P.t0 (j + 2) 1
  have g0 := (bC_pos ν j).le.trans G0
  have WH := serW_nonneg ν P.t0 (j + 2) 1
  have WG := serW_nonneg ν P.t0 j 1
  have M0 : (0 : ℝ) ≤ val t ^ 2 := sq_nonneg _
  have p0 := mul_nonneg H0 M0
  have q0 := mul_nonneg WH M0
  have eη := eta_serS ν (q := val t ^ 2) P.t0 (fun h => one_le_pow₀ h) M0 (a := 2) (m := 1)
    (by norm_num) G0
  have relH := hi.rel P.t0 (by norm_num) (by norm_num : (1 : ℕ) ≤ 1000)
  have relG := lo.rel P.t0 (by norm_num) (by norm_num : (1 : ℕ) ≤ 1000)
  have hb := serS_le ν P.t0 j 3
  have WHle := serW_le ν P.t0 (j + 2) 1
  have WGle := serW_le ν P.t0 j 1
  rw [Nat.cast_one, one_mul] at WHle WGle
  unfold Est
  rw [es] at hb ⊢
  rw [ew]
  have eh := hi.2
  have eg := lo.2
  generalize serS ν (val t) (j + 2) 1 = H at *
  generalize serS ν (val t) j 1 = G at *
  generalize serW ν (val t) (j + 2) 1 = W at *
  generalize serW ν (val t) j 1 = V at *
  have pb := prod_bd H0 M0 eh P.e2
  have er1 : (4 * H + 9 / 2 * W) / 2 ^ 53 ≤ 1 / 2 ^ 40 * H := by
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith only [WHle, H0]
  have n0 := η0
  have ηH := mul_nonneg n0 H0
  have ery : (4 * H + 9 / 2 * W) / 2 ^ 53 * (2 * η) ≤ η * H :=
    (mul_le_mul_of_nonneg_right er1 (by linarith only [n0])).trans (by
      rw [show 1 / 2 ^ 40 * H * (2 * η) = 2 / 2 ^ 40 * (η * H) by ring]
      exact mul_le_of_le_one_left ηH (by norm_num))
  have bd : |val (maF m fm (f64w d) t (f64w c)) * val t2 - H * val t ^ 2| ≤
      (4 * (H * val t ^ 2) + 9 / 2 * (W * val t ^ 2)) / 2 ^ 53 * (1 + 1 / 2 ^ 52) +
        H * val t ^ 2 / 2 ^ 52 + 3 * (η * H) := by
    refine pb.trans (le_trans (le_of_eq (show _ = (4 * (H * val t ^ 2) + 9 / 2 * (W * val t ^ 2)) / 2 ^ 53 *
        (1 + 1 / 2 ^ 52) + H * val t ^ 2 / 2 ^ 52 +
        ((4 * H + 9 / 2 * W) / 2 ^ 53 * (2 * η) + 2 * (η * H)) by ring)) ?_)
    linarith only [ery]
  have q1 : W * val t ^ 2 ≤ H * val t ^ 2 := mul_le_mul_of_nonneg_right WHle M0
  have key := step_core m fm (c := G) (P := H * val t ^ 2) hi.1 P.f2 lo.1 p0 (hc.trans G0)
    (E := (4 * (H * val t ^ 2) + 9 / 2 * (W * val t ^ 2)) / 2 ^ 53 * (1 + 1 / 2 ^ 52) +
      H * val t ^ 2 / 2 ^ 52 + 3 * (η * H) + (4 * G + 9 / 2 * V) / 2 ^ 53)
    (by linarith only [eη, q1, WGle, p0, q0, g0, ηH]) (add_le_add bd eg) (hb.trans hF)
  refine ⟨key.1, key.2.trans ?_⟩
  linarith only [eη, q1, WGle, p0, q0, g0, ηH, WG]

/-- A step in `t⁴`: four coefficients below `n + 1` terms. -/
theorem step4_est {j a b c d n : ℕ} {rest : List ℕ} (h : wordsOK ν j (a :: b :: c :: d :: rest) = true)
    (hn : n ≤ 1000) {r : Binary64} (er : Est ν (val t) 11 (j + 4) n r) :
    Est ν (val t) 11 j (n + 4) (maF m fm r t4 (grpF m fm t t2 a b c d)) := by
  have eg := grp_est m fm P hF h
  obtain ⟨-, -, hc⟩ := (wordsOK_head h).1
  have es : serS ν (val t) j (n + 4) =
      serS ν (val t) (j + 4) n * val t ^ 4 + serS ν (val t) j 3 := by
    simp only [serS, show j + 1 + 1 = j + 2 by omega, show j + 2 + 1 = j + 3 by omega,
      show j + 3 + 1 = j + 4 by omega]; ring
  have ew : serW ν (val t) j (n + 4) = (serW ν (val t) (j + 4) n + 4 * serS ν (val t) (j + 4) n) *
      val t ^ 4 + serW ν (val t) j 3 := by
    simp only [serS, serW, show j + 1 + 1 = j + 2 by omega, show j + 2 + 1 = j + 3 by omega,
      show j + 3 + 1 = j + 4 by omega]; ring
  have G0 : bC ν j ≤ serS ν (val t) j 3 := bC_le_serS ν P.t0 3 j
  have H0 := serS_nonneg ν P.t0 (j + 4) n
  have g0 := (bC_pos ν j).le.trans G0
  have WH := serW_nonneg ν P.t0 (j + 4) n
  have WG := serW_nonneg ν P.t0 j 3
  have M0 : (0 : ℝ) ≤ val t ^ 4 := pow_nonneg P.t0 4
  have p0 := mul_nonneg H0 M0
  have q0 := mul_nonneg WH M0
  have eη := eta_serS ν (q := val t ^ 4) P.t0 (fun h => one_le_pow₀ h) M0 (a := 4) (m := n) hn G0
  have hb := serS_le ν P.t0 j (n + 4)
  have WHle := (serW_le ν P.t0 (j + 4) n).trans
    (mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ 1000 by exact_mod_cast hn) H0)
  have WGle := serW_le ν P.t0 j 3
  rw [Nat.cast_ofNat] at WGle
  unfold Est
  rw [es] at hb ⊢
  rw [ew]
  have eh := er.2
  have eg2 := eg.2
  generalize serS ν (val t) (j + 4) n = H at *
  generalize serS ν (val t) j 3 = G at *
  generalize serW ν (val t) (j + 4) n = W at *
  generalize serW ν (val t) j 3 = V at *
  have pb := prod_bd H0 M0 eh P.e4
  have er1 : (11 * H + 9 / 2 * W) / 2 ^ 53 ≤ 1 / 2 ^ 40 * H := by
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith only [WHle, H0]
  have n0 := η0
  have ηH := mul_nonneg n0 H0
  have ery : (11 * H + 9 / 2 * W) / 2 ^ 53 * (10 * η) ≤ η * H :=
    (mul_le_mul_of_nonneg_right er1 (by linarith only [n0])).trans (by
      rw [show 1 / 2 ^ 40 * H * (10 * η) = 10 / 2 ^ 40 * (η * H) by ring]
      exact mul_le_of_le_one_left ηH (by norm_num))
  have bd : |val r * val t4 - H * val t ^ 4| ≤
      (11 * (H * val t ^ 4) + 9 / 2 * (W * val t ^ 4)) / 2 ^ 53 * (1 + 7 / 2 ^ 53) +
        7 * (H * val t ^ 4) / 2 ^ 53 + 11 * (η * H) := by
    refine pb.trans (le_trans (le_of_eq (show _ = (11 * (H * val t ^ 4) + 9 / 2 * (W * val t ^ 4)) / 2 ^ 53 *
        (1 + 7 / 2 ^ 53) + 7 * (H * val t ^ 4) / 2 ^ 53 +
        ((11 * H + 9 / 2 * W) / 2 ^ 53 * (10 * η) + 10 * (η * H)) by ring)) ?_)
    linarith only [ery]
  have q1 : W * val t ^ 4 ≤ 1000 * (H * val t ^ 4) := by
    have := mul_le_mul_of_nonneg_right WHle M0
    linarith only [this]
  have key := step_core m fm (c := G) (P := H * val t ^ 4) er.1 P.f4 eg.1 p0 (hc.trans G0)
    (E := (11 * (H * val t ^ 4) + 9 / 2 * (W * val t ^ 4)) / 2 ^ 53 * (1 + 7 / 2 ^ 53) +
      7 * (H * val t ^ 4) / 2 ^ 53 + 11 * (η * H) + (7 * G + 9 / 2 * V) / 2 ^ 53)
    (by linarith only [eη, q1, WGle, p0, q0, g0, ηH]) (add_le_add bd eg2) (hb.trans hF)
  refine ⟨key.1, key.2.trans ?_⟩
  linarith only [eη, q1, WGle, p0, q0, g0, ηH, WG]

omit P hF in
/-- The coefficients `cs` added below by Horner's scheme. -/
theorem hornTo_est (ft : Fin64 t) (t0 : 0 ≤ val t) (hF : serF ν (val t) ≤ 2 ^ 200) {a : Binary64}
    {n : ℕ} :
    ∀ (cs : List ℕ) (j : ℕ), wordsOK ν j cs = true → n + cs.length ≤ 1000 →
      Est ν (val t) 11 (j + cs.length) n a → Est ν (val t) 11 j (n + cs.length) (hornToF m fm t a cs)
  | [], _, _, _, ea => ea
  | v :: cs, j, h, hl, ea => by
    obtain ⟨⟨f, e, hc⟩, h'⟩ := wordsOK_head h
    rw [List.length_cons] at hl ea ⊢
    rw [show j + (cs.length + 1) = j + 1 + cs.length by omega] at ea
    have ih := hornTo_est ft t0 hF cs (j + 1) h' (by omega) ea
    exact step_est m fm ft t0 hF (by omega : n + cs.length ≤ 1000) (by norm_num) le_rfl f hc e ih

/-- A segment: `quadToF` adds the coefficients `cs` below. -/
theorem quadTo_est {a : Binary64} {n : ℕ} (cs : List ℕ) :
    ∀ (j : ℕ), wordsOK ν j cs = true → n + cs.length ≤ 1000 →
      Est ν (val t) 11 (j + cs.length) n a →
      Est ν (val t) 11 j (n + cs.length) (quadToF m fm t t2 t4 a cs) := by
  fun_induction quadToF m fm t t2 t4 a cs with
  | case1 c0 c1 c2 c3 cs ih =>
    intro j h hl ea
    simp only [List.length_cons] at hl ea ⊢
    have h' := (wordsOK_head (wordsOK_head (wordsOK_head (wordsOK_head h).2).2).2).2
    rw [show j + 1 + 1 + 1 + 1 = j + 4 by omega] at h'
    rw [show j + (cs.length + 1 + 1 + 1 + 1) = j + 4 + cs.length by omega] at ea
    have er := ih (j + 4) h' (by omega) ea
    have := step4_est m fm P hF h (by omega : n + cs.length ≤ 1000) er
    rwa [show n + (cs.length + 1 + 1 + 1 + 1) = n + cs.length + 4 by omega]
  | case2 cs _ => exact fun j h hl ea => hornTo_est m fm P.f P.t0 hF cs j h hl ea

/-- All the coefficients `w :: ws`. -/
theorem quad_est (w : ℕ) (ws : List ℕ) : ∀ (j : ℕ), wordsOK ν j (w :: ws) = true → ws.length ≤ 1000 →
    Est ν (val t) 11 j ws.length (quadF m fm t t2 t4 w ws) := by
  fun_induction quadF m fm t t2 t4 w ws with
  | case1 w c1 c2 c3 c4 rest ih =>
    intro j h hl
    simp only [List.length_cons] at hl ⊢
    have h' := (wordsOK_head (wordsOK_head (wordsOK_head (wordsOK_head h).2).2).2).2
    rw [show j + 1 + 1 + 1 + 1 = j + 4 by omega] at h'
    have er := ih (j + 4) h' (by omega)
    have := step4_est m fm P hF h (by omega : rest.length ≤ 1000) er
    rwa [show rest.length + 1 + 1 + 1 + 1 = rest.length + 4 by omega]
  | case2 w ws _ =>
    exact fun j h hl => horn_est m fm P.f P.t0 hF (by norm_num) le_rfl ws w j h hl

end

/-- The index of the top coefficient that the rows `S` choose for `ax`, counted from `k`, of `k + L`. -/
def segN (ax : BitVec 32) (k L : ℕ) : List (BitVec 32 × ℕ) → ℕ
  | [] => L
  | r :: rs => if ax.toNat < r.1.toNat then min (r.2 - k) L else segN ax k L rs

private theorem segN_shift (ax : BitVec 32) (k d L : ℕ) (hd : d ≤ L) :
    ∀ S : List (BitVec 32 × ℕ), (∀ r ∈ S, k + d ≤ r.2) → segN ax k L S = d + segN ax (k + d) (L - d) S
  | [], _ => by simp only [segN]; omega
  | r :: rs, h => by
    have hr := h r List.mem_cons_self
    have ih := segN_shift ax k d L hd rs fun r' m => h r' (List.mem_cons_of_mem _ m)
    rw [segN, segN, ih]
    split_ifs
    · omega
    · rfl

/-- **The segments** of `segGoQ`, from the coefficient `k` on. -/
theorem segGoQ_est (m : Mode) (fm : Bool) {ν : ℕ} {t t2 t4 : Binary64} (P : Powers t t2 t4)
    (hF : serF ν (val t) ≤ 2 ^ 200) (ax : BitVec 32) :
    ∀ (S : List (BitVec 32 × ℕ)) (w : ℕ) (ws : List ℕ) (k : ℕ), wordsOK ν k (w :: ws) = true →
      ws.length ≤ 1000 →
      Est ν (val t) 11 k (segN ax k ws.length S) (segGoQ m fm ax t t2 t4 S w ws k)
  | [], w, ws, k, h, hl => by
    rw [segGoQ, segN]; exact quad_est m fm P hF w ws k h hl
  | r :: rs, w, ws, k, h, hl => by
    rw [segGoQ]
    split
    · rename_i hk
      obtain ⟨h1, h2, h3⟩ := hk
      have hg : ws.getD (r.2 - k - 1) 0 = ws[r.2 - k - 1] := by simp [List.getD, h2]
      have hd : ws.drop (r.2 - k - 1) = ws.getD (r.2 - k - 1) 0 :: ws.drop (r.2 - k) := by
        rw [List.drop_eq_getElem_cons h2, hg, show r.2 - k - 1 + 1 = r.2 - k by omega]
      generalize hv : ws.getD (r.2 - k - 1) 0 = v at *
      have la : (w :: ws.take (r.2 - k - 1)).length = r.2 - k := by
        rw [List.length_cons, List.length_take]; omega
      have hs : w :: ws = (w :: ws.take (r.2 - k - 1)) ++ v :: ws.drop (r.2 - k) := by
        rw [← hd, List.cons_append, List.take_append_drop]
      -- the words from the coefficient `r.2` on
      have hdrop : ∀ (n j : ℕ) (l : List ℕ), wordsOK ν j l = true → wordsOK ν (j + n) (l.drop n) = true := by
        intro n
        induction n with
        | zero => intro j l hl; exact hl
        | succ n ih =>
          intro j l hl
          cases l with
          | nil => rfl
          | cons x l =>
            rw [List.drop_succ_cons, show j + (n + 1) = j + 1 + n by omega]
            exact ih (j + 1) l (wordsOK_head hl).2
      have hw : wordsOK ν r.2 (v :: ws.drop (r.2 - k)) = true := by
        have := hdrop (r.2 - k) k _ h
        rw [show k + (r.2 - k) = r.2 by omega] at this
        rwa [show (w :: ws).drop (r.2 - k) = v :: ws.drop (r.2 - k) by
          conv => lhs; rw [hs]
          rw [List.drop_left' la]] at this
      have hw0 : wordsOK ν k (w :: ws.take (r.2 - k - 1)) = true := by
        have := wordsOK_take (r.2 - k) h
        rwa [show r.2 - k = r.2 - k - 1 + 1 by omega, List.take_succ_cons] at this
      have e2 : k + (r.2 - k) = r.2 := by omega
      -- the value of the terms above
      have key : ∃ n, segN ax k ws.length (r :: rs) = n + (r.2 - k) ∧ n + (r.2 - k) ≤ 1000 ∧
          Est ν (val t) 11 r.2 n (if ax.toNat < r.1.toNat then f64w v
            else segGoQ m fm ax t t2 t4 rs v (ws.drop (r.2 - k)) r.2) := by
        rw [segN]
        split_ifs with hax
        · exact ⟨0, by omega, by omega, leaf_est (by norm_num) hw⟩
        · have hlt : (ws.drop (r.2 - k)).length = ws.length - (r.2 - k) := List.length_drop
          have ih := segGoQ_est m fm P hF ax rs v (ws.drop (r.2 - k)) r.2 hw (by omega)
          rw [hlt] at ih
          have sh := segN_shift ax k (r.2 - k) ws.length (by omega) rs fun r' h' => by
            rw [e2]; exact of_decide_eq_true (List.all_eq_true.1 h3 r' h')
          rw [e2] at sh
          have le : ∀ S : List (BitVec 32 × ℕ), segN ax k ws.length S ≤ ws.length := by
            intro S
            induction S with
            | nil => exact le_rfl
            | cons r S ih => rw [segN]; split_ifs <;> omega
          have := le rs
          exact ⟨_, by omega, by omega, ih⟩
      obtain ⟨n, en, hm, ea⟩ := key
      have := quadTo_est m fm P hF (w :: ws.take (r.2 - k - 1)) k hw0 (by rw [la]; exact hm)
        (by rw [la, e2]; exact ea)
      rw [la, ← en] at this
      exact this
    · rw [segN]
      split_ifs with hax
      · have hlt : (ws.take (r.2 - k)).length = min (r.2 - k) ws.length := List.length_take
        have hw : wordsOK ν k (w :: ws.take (r.2 - k)) = true := by
          have := wordsOK_take (r.2 - k + 1) h
          rwa [List.take_succ_cons] at this
        have := quad_est m fm P hF w (ws.take (r.2 - k)) k hw (by omega)
        rwa [hlt] at this
      · exact segGoQ_est m fm P hF ax rs w ws k h hl

end Mathri.Special.BesselI
