/-
A pair `h + l ≈ S` times `1/π`, without FMA (`ipPair`), with `c1 + c2` within `2^-100` relatively of `1/π`:

    p = h·c1;  e = h·c1 - p (Dekker's product, exact);  t = e + (h·c2 + l·c1)

`p + t` is within `2^-57` relatively of `S/π` (`ipPair_spec`).
-/
module

public import Mathri.F64.TwoProd
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Sincpi

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(1/π)`. -/
def wIP1 : Nat := 0x3fd45f306dc9c883
/-- `RN(1/π - wIP1)`. -/
def wIP2 : Nat := 0xbc76b01ec5417056

/-- `(h + l)/π` as `(p, t)`. -/
def ipPair (h l : Binary64) : Binary64 × Binary64 :=
  let p := h * d64 wIP1
  (p, dkP h (d64 wIP1) p + (h * d64 wIP2 + l * d64 wIP1))

/-- `ipPair` in the context `[l, h, …]`. -/
def ipPairIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [p, l, h]
  .let_ "p" (.mul64 (v# 1) (.f64 wIP1))
    (.tcons (v# 0) (.tcons (.add64 (dkPCall (v# 2) (.f64 wIP1) (v# 0))
      (.add64 (.mul64 (v# 2) (.f64 wIP2)) (.mul64 (v# 1) (.f64 wIP1)))) .tnil))

theorem ipPairIR_eval {Γ : List Ty} (h l : Binary64) (ρ : Env Γ) :
    (ipPairIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h ρ)) =
      ((ipPair h l).1, (ipPair h l).2, ()) := by
  simp only [ipPairIR, Exp.evalP, Env.get, dkPCall_eval]
  rfl

/-- The constants' values. -/
def qIP1 : ℚ := 5734161139222659 / 2 ^ 54
def qIP2 : ℚ := -3193047846271019 / 2 ^ 107

/-- `(c1 + c2)·π` is `1` within `2^-90`. -/
theorem ip_near : |((qIP1 : ℝ) + qIP2) * Real.pi - 1| ≤ 1 / 2 ^ 90 := by
  obtain ⟨l, u⟩ := Mathri.Real.pi_mem96
  have c0 : (0 : ℝ) < (qIP1 : ℝ) + qIP2 := by unfold qIP1 qIP2; push_cast; norm_num
  have h1 := mul_le_mul_of_nonneg_left l c0.le
  have h2 := mul_le_mul_of_nonneg_left u c0.le
  generalize Real.pi = p at *
  rw [abs_le]
  unfold qIP1 qIP2 at *
  push_cast at *
  constructor
  · refine le_trans ?_ (sub_le_sub_right h1 1); norm_num
  · refine le_trans (sub_le_sub_right h2 1) ?_; norm_num

/-- The errors, on reals: `P ≈ H·C1`, `E = H·C1 - P`, `M1 ≈ H·C2`, `M2 ≈ L·C1`, `A ≈ M1 + M2`, `T ≈ E + A`. -/
theorem ip_real {S H L C1 C2 P E M1 M2 A T β : ℝ} (hS : 1 / 2 ^ 61 ≤ |S|) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 1 / 2 ^ 1000) (h1 : |H + L - S| ≤ 41 / 2 ^ 64 * |S|) (h2 : |L| ≤ 1 / 2 ^ 10 * |S|)
    (hC1 : |C1| ≤ 319 / 1000) (hC2 : |C2| ≤ 1 / 2 ^ 54) (hC : |(C1 + C2) * Real.pi - 1| ≤ 1 / 2 ^ 90)
    (hP : |P - H * C1| ≤ 1 / 2 ^ 53 * |H * C1| + β) (hE : E = H * C1 - P)
    (hM1 : |M1 - H * C2| ≤ 1 / 2 ^ 53 * |H * C2| + β) (hM2 : |M2 - L * C1| ≤ 1 / 2 ^ 53 * |L * C1| + β)
    (hA : |A - (M1 + M2)| ≤ 1 / 2 ^ 53 * |M1 + M2| + β) (hT : |T - (E + A)| ≤ 1 / 2 ^ 53 * |E + A| + β) :
    |P + T - S / Real.pi| ≤ 1 / 2 ^ 57 * |S / Real.pi| ∧ |T| ≤ 1 / 2 ^ 9 * |S / Real.pi| := by
  set s := |S| with hs
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hS
  have hβs : β ≤ 1 / 2 ^ 100 * s := by
    have k1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 61) := by norm_num
    have k4 : (1 : ℝ) / 2 ^ 100 * (1 / 2 ^ 61) ≤ 1 / 2 ^ 100 * s := by gcongr
    linarith only [hβ, k1, k4]
  have bH : |H| ≤ 9 / 8 * s := by
    have e : H = (H + L - S) + S - L := by ring
    have k1 := abs_sub (H + L - S + S) L
    have k2 := abs_add_le (H + L - S) S
    rw [← e] at k1
    linarith only [k1, k2, h1, h2, s0]
  have bHC : |H * C1| ≤ 2 / 5 * s := by
    rw [abs_mul]
    calc |H| * |C1| ≤ (9 / 8 * s) * (319 / 1000) := by gcongr
      _ ≤ 2 / 5 * s := by linarith only [s0]
  have bH2 : |H * C2| ≤ 1 / 2 ^ 53 * s := by
    rw [abs_mul]
    calc |H| * |C2| ≤ (9 / 8 * s) * (1 / 2 ^ 54) := by gcongr
      _ ≤ 1 / 2 ^ 53 * s := by linarith only [s0]
  have bL1 : |L * C1| ≤ 319 / 1000 * (1 / 2 ^ 10 * s) := by
    rw [abs_mul]
    calc |L| * |C1| ≤ (1 / 2 ^ 10 * s) * (319 / 1000) := by gcongr
      _ = _ := by ring
  have bE : |E| ≤ 1 / 2 ^ 53 * s := by
    rw [hE, abs_sub_comm]; linarith only [hP, bHC, hβs, s0]
  have dM : |M1 + M2 - (H * C2 + L * C1)| ≤ 1 / 2 ^ 64 * s := by
    have k := abs_add_le (M1 - H * C2) (M2 - L * C1)
    rw [show M1 - H * C2 + (M2 - L * C1) = M1 + M2 - (H * C2 + L * C1) by ring] at k
    linarith only [k, hM1, hM2, bH2, bL1, hβs, s0]
  have bM : |M1 + M2| ≤ 320 / 1000 * (1 / 2 ^ 10 * s) := by
    have k1 := abs_sub_abs_le_abs_sub (M1 + M2) (H * C2 + L * C1)
    have k2 := abs_add_le (H * C2) (L * C1)
    linarith only [k1, k2, dM, bH2, bL1, s0]
  have dA : |A - (H * C2 + L * C1)| ≤ 1 / 2 ^ 62 * s := by
    have k := abs_add_le (A - (M1 + M2)) (M1 + M2 - (H * C2 + L * C1))
    rw [show A - (M1 + M2) + (M1 + M2 - (H * C2 + L * C1)) = A - (H * C2 + L * C1) by ring] at k
    linarith only [k, hA, dM, bM, hβs, s0]
  have bA : |A| ≤ 321 / 1000 * (1 / 2 ^ 10 * s) := by
    have k := abs_sub_abs_le_abs_sub A (M1 + M2)
    linarith only [k, hA, bM, hβs, s0]
  have bEA : |E + A| ≤ 322 / 1000 * (1 / 2 ^ 10 * s) := by
    have k := abs_add_le E A
    linarith only [k, bE, bA, s0]
  have dT : |T - (E + A)| ≤ 1 / 2 ^ 63 * s := by linarith only [hT, bEA, hβs, s0]
  have bT : |T| ≤ 323 / 1000 * (1 / 2 ^ 10 * s) := by
    have k := abs_sub_abs_le_abs_sub T (E + A)
    linarith only [k, dT, bEA, s0]
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_d2
  have aS : |S / Real.pi| = s / Real.pi := by rw [abs_div, abs_of_pos hpi]
  have lS : 317 / 1000 * s ≤ s / Real.pi := by
    rw [le_div_iff₀ hpi]
    have : s * Real.pi ≤ s * 3.15 := by gcongr
    norm_num at this
    linarith only [this, s0]
  refine ⟨?_, by rw [aS]; linarith only [bT, lS, s0]⟩
  -- `(H + L)(C1 + C2)` against `S/π`
  have dC : |C1 + C2 - 1 / Real.pi| ≤ 1 / 2 ^ 90 := by
    have e : C1 + C2 - 1 / Real.pi = ((C1 + C2) * Real.pi - 1) / Real.pi := by field_simp
    rw [e, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
    have : (1 : ℝ) / 2 ^ 90 * 1 ≤ 1 / 2 ^ 90 * Real.pi := by gcongr; linarith only [hp3]
    linarith only [this, hC]
  have bLC : |L * C2| ≤ 1 / 2 ^ 64 * s := by
    rw [abs_mul]
    calc |L| * |C2| ≤ (1 / 2 ^ 10 * s) * (1 / 2 ^ 54) := by gcongr
      _ = 1 / 2 ^ 64 * s := by ring
  have bCC : |C1 + C2| ≤ 1 / 3 := by
    have k := abs_add_le C1 C2
    norm_num at hC2
    linarith only [k, hC1, hC2]
  have e : P + T - S / Real.pi = (T - (E + A)) + ((A - (H * C2 + L * C1)) + ((H + L - S) * (C1 + C2) +
      (S * (C1 + C2 - 1 / Real.pi) + -(L * C2)))) := by rw [hE]; ring
  have k1 := abs_add_le (T - (E + A)) ((A - (H * C2 + L * C1)) + ((H + L - S) * (C1 + C2) +
      (S * (C1 + C2 - 1 / Real.pi) + -(L * C2))))
  have k2 := abs_add_le (A - (H * C2 + L * C1)) ((H + L - S) * (C1 + C2) +
      (S * (C1 + C2 - 1 / Real.pi) + -(L * C2)))
  have k3 := abs_add_le ((H + L - S) * (C1 + C2)) (S * (C1 + C2 - 1 / Real.pi) + -(L * C2))
  have k4 := abs_add_le (S * (C1 + C2 - 1 / Real.pi)) (-(L * C2))
  rw [abs_neg] at k4
  have k5 : |(H + L - S) * (C1 + C2)| ≤ (41 / 2 ^ 64 * s) * (1 / 3) := by rw [abs_mul]; gcongr
  have k6 : |S * (C1 + C2 - 1 / Real.pi)| ≤ s * (1 / 2 ^ 90) := by rw [abs_mul]; gcongr
  rw [e, aS]
  linarith only [k1, k2, k3, k4, k5, k6, dT, dA, bLC, lS, s0]

/-- One rounding, with `β = 2^-1000`. -/
theorem rnI (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := by
  have h := roundAt_err z
  have h1 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have h2 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold u η at h
  rw [h1] at h
  linarith only [h, h2]

/-- **`(h + l)/π`** from `h + l ≈ S`, `2^-61 ≤ |S| ≤ 1`. -/
theorem ipPair_spec {h l : Binary64} {S : ℝ} (fh : Fin64 h) (fl : Fin64 l) (hS : 1 / 2 ^ 61 ≤ |S|)
    (hS1 : |S| ≤ 1) (h1 : |val h + val l - S| ≤ 41 / 2 ^ 64 * |S|) (h2 : |val l| ≤ 1 / 2 ^ 10 * |S|) :
    Fin64 (ipPair h l).1 ∧ Fin64 (ipPair h l).2 ∧
      |val (ipPair h l).1 + val (ipPair h l).2 - S / Real.pi| ≤ 1 / 2 ^ 57 * |S / Real.pi| ∧
      |val (ipPair h l).2| ≤ 1 / 2 ^ 9 * |S / Real.pi| := by
  obtain ⟨g1, v1⟩ := of_decodes (w := wIP1) (q := qIP1) (by decide +kernel)
  obtain ⟨g2, v2⟩ := of_decodes (w := wIP2) (q := qIP2) (by decide +kernel)
  have c1 : |(qIP1 : ℝ)| ≤ 319 / 1000 := by unfold qIP1; push_cast; norm_num [abs_le]
  have c1' : 1 / 4 ≤ |(qIP1 : ℝ)| := by unfold qIP1; push_cast; rw [le_abs]; left; norm_num
  have c2 : |(qIP2 : ℝ)| ≤ 1 / 2 ^ 54 := by unfold qIP2; push_cast; norm_num [abs_le]
  have big : ∀ {z : ℝ}, |z| ≤ 16 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    calc (16 : ℝ) = 2 ^ (4 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have rb : ∀ z : ℝ, |z| ≤ 6 → |Model.roundAt fmt z| ≤ |z| + 1 / 2 := fun z hz => by
    have k1 := rnI z
    have k2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
    linarith only [k1, k2, hz, b1]
  have bH : |val h| ≤ 5 / 4 := by
    have k1 := abs_sub (val h + val l - S + S) (val l)
    have k2 := abs_add_le (val h + val l - S) S
    rw [show val h + val l - S + S - val l = val h by ring] at k1
    linarith only [k1, k2, h1, h2, hS1]
  have bH0 : 1 / 2 ^ 62 ≤ |val h| := by
    have k1 := abs_sub_abs_le_abs_sub S (S - val h)
    rw [show S - (S - val h) = val h by ring] at k1
    have k2 := abs_add_le (val h + val l - S) (-val l)
    rw [show val h + val l - S + -val l = -(S - val h) by ring, abs_neg, abs_neg] at k2
    linarith only [k1, k2, h1, h2, hS]
  have bL : |val l| ≤ 1 := by linarith only [h2, hS1]
  have bm : ∀ {x y : ℝ}, |x| ≤ 5 / 4 → |y| ≤ 1 → |x * y| ≤ 5 / 4 := fun {x y} hx hy => by
    rw [abs_mul]
    calc |x| * |y| ≤ 5 / 4 * 1 := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
      _ = 5 / 4 := by norm_num
  have c1u : |val (d64 wIP1)| ≤ 1 := by rw [v1]; exact c1.trans (by norm_num)
  have c2u : |val (d64 wIP2)| ≤ 1 := by rw [v2]; exact c2.trans (by norm_num)
  have r1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 62 := by
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have r2 : (16 : ℝ) ≤ 2 ^ (500 : ℤ) := by
    calc (16 : ℝ) = 2 ^ (4 : ℤ) := by norm_num
      _ ≤ 2 ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have r3 : (16 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    calc (16 : ℝ) = 2 ^ (4 : ℤ) := by norm_num
      _ ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p1 := bm bH c1u
  unfold ipPair
  dsimp only
  obtain ⟨fp, fe, ee⟩ := dkP_spec fh g1 (r1.trans bH0) (bH.trans (le_trans (by norm_num) r2))
    (r1.trans (le_trans (by norm_num : (1 : ℝ) / 2 ^ 62 ≤ 1 / 4) (by rw [v1]; exact c1')))
    (c1u.trans (le_trans (by norm_num) r2)) (p1.trans (le_trans (by norm_num) r3))
  have ep := mul_val fp
  have bp := rb _ (p1.trans (by norm_num))
  rw [← ep] at bp
  have be : |val (dkP h (d64 wIP1) (h * d64 wIP1))| ≤ 4 := by
    rw [ee]; have := abs_sub (val h * val (d64 wIP1)) (val (h * d64 wIP1)); linarith only [this, p1, bp]
  have p2 := bm bH c2u
  have f2 : Fin64 (h * d64 wIP2) := mul_fin fh g2 (big (p2.trans (by norm_num)))
  have e2 := mul_val f2
  have b2 := rb _ (p2.trans (by norm_num))
  rw [← e2] at b2
  have p3 := bm (bL.trans (by norm_num)) c1u
  have f3 : Fin64 (l * d64 wIP1) := mul_fin fl g1 (big (p3.trans (by norm_num)))
  have e3 := mul_val f3
  have b3 := rb _ (p3.trans (by norm_num))
  rw [← e3] at b3
  have p4 := abs_add_le (val (h * d64 wIP2)) (val (l * d64 wIP1))
  have f4 := add_fin f2 f3 (big (by linarith only [p4, b2, b3, p2, p3]))
  have e4 := add_val f4
  have b4 := rb (val (h * d64 wIP2) + val (l * d64 wIP1)) (by linarith only [p4, b2, b3, p2, p3])
  rw [← e4] at b4
  have p5 := abs_add_le (val (dkP h (d64 wIP1) (h * d64 wIP1))) (val (h * d64 wIP2 + l * d64 wIP1))
  have f5 := add_fin fe f4 (big (by linarith only [p5, be, b4, p4, b2, b3, p2, p3]))
  have e5 := add_val f5
  refine ⟨fp, f5, ?_⟩
  rw [v1] at ep ee e3
  rw [v2] at e2
  exact ip_real (β := 1 / 2 ^ 1000) (H := val h) (L := val l) (C1 := qIP1) (C2 := qIP2)
    (E := val (dkP h (d64 wIP1) (h * d64 wIP1))) (M1 := val (h * d64 wIP2)) (M2 := val (l * d64 wIP1))
    (A := val (h * d64 wIP2 + l * d64 wIP1)) hS (by positivity) le_rfl h1 h2 c1 c2 ip_near
    (by rw [ep]; exact rnI _) ee (by rw [e2]; exact rnI _) (by rw [e3]; exact rnI _)
    (by rw [e4]; exact rnI _) (by rw [e5]; exact rnI _)

end Mathri.Sincpi
