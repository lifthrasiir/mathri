/-
The binary64 `lgamma`'s middle path outside the zero cells (`Mathri.Lgamma.lgMidG`) on
`-17.5 < x < 8.5`, `|x| ≥ 2^-56`, `x` not a pole: within one ulp of `log |Γ(x)|` when
`|log |Γ(x)|| ≥ 1/64` (`lgMidG_spec`, stated with the binade bound `ulp_ge_pow`: the errors,
about `2^-60 + 2^-60·|log |Π||`, fit half an ulp only through `ulp ≥ 2^-58` there).
-/
module

public import Mathri.Lgamma.F64.MidFn
public import Mathri.Log2.F64.Spec
import Mathri.Lgamma.F64.MidSlots
import Mathri.Lgamma.F64.MidReal
import Mathri.Tgamma.F64.MidSlots
import Mathri.Tgamma.F64.MidPos
import Mathri.Tgamma.F64.MidNeg
import Mathri.Tgamma.F64.MidRed
import Mathri.Tgamma.F64.Red
import Mathri.Tgamma.F64.DD
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

private theorem ltd {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    decide (a < b) = true ↔ val a < val b := by
  rw [decide_eq_true_iff]; exact lt_iff ha hb

private theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

private theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

private theorem one_spec : Fin64 (f64w Tgamma.wOne64) ∧ val (f64w Tgamma.wOne64) = 1 := by
  obtain ⟨-, -, ⟨f, v⟩, -⟩ := tg_consts
  exact ⟨f, by rw [v]; norm_num⟩

private theorem zero_spec : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  have h := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at h; exact h

/-- **Fast2Sum with the larger term first.** -/
theorem f2sS_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 59)
    (hb : |val b| ≤ 2 ^ 59) (h0 : 1 / 2 ^ 1000 ≤ |val a| ∨ 1 / 2 ^ 1000 ≤ |val b|) :
    Fin64 (f2sS a b).1 ∧ val (f2sS a b).1 = Model.roundAt fmt (val a + val b) ∧
      Fin64 (f2sS a b).2 ∧ val (f2sS a b).2 = val a + val b - val (f2sS a b).1 := by
  obtain ⟨fA, vA⟩ := absX_spec fa
  obtain ⟨fB, vB⟩ := absX_spec fb
  unfold f2sS
  by_cases hs : |val a| < |val b|
  · have hd : decide (absX a < absX b) = true := (ltd fA fB).2 (by rw [vA, vB]; exact hs)
    simp only [hd, ↓reduceIte]
    obtain ⟨f1, v1, f2, v2⟩ := tg_f2s fb fa (by linarith only [hb]) hs.le
      (by rcases h0 with h | h <;> linarith only [h, hs])
    rw [add_comm (val a) (val b)]
    exact ⟨f1, v1, f2, v2⟩
  · have hd : decide (absX a < absX b) = false := by
      rw [decide_eq_false_iff_not]; intro h
      exact hs (by rw [← vA, ← vB]; exact (lt_iff fA fB).1 h)
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    exact tg_f2s fa fb (by linarith only [ha]) (not_lt.1 hs)
      (by rcases h0 with h | h <;> linarith only [h, not_lt.1 hs])

/-- **`log a`**, `(0, 0)` at `a = 1`. -/
theorem lnS_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {a : Binary64} (fa : Fin64 a)
    (ha : 0 < val a) :
    Fin64 (lnS nf L a).1 ∧ Fin64 (lnS nf L a).2 ∧
      |val (lnS nf L a).1 + val (lnS nf L a).2 - Real.log (val a)| ≤ |Real.log (val a)| / 2 ^ 61 ∧
      |val (lnS nf L a).2| ≤ |Real.log (val a)| / 2 ^ 10 ∧
      |val (lnS nf L a).1| ≤ 2 * |Real.log (val a)| ∧
      |Real.log (val a)| / 2 ≤ |val (lnS nf L a).1| := by
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨f0, v0⟩ := zero_spec
  unfold lnS
  by_cases h1 : val a < 1
  · rw [ite_t ((ltd fa f1).2 (by rw [v1]; exact h1))]
    exact lnK_spec nf hL fa ha (ne_of_lt h1)
  rw [ite_f (fun h => h1 (by rw [← v1]; exact (ltd fa f1).1 h))]
  by_cases h2 : 1 < val a
  · rw [ite_t ((ltd f1 fa).2 (by rw [v1]; exact h2))]
    exact lnK_spec nf hL fa ha (ne_of_gt h2)
  rw [ite_f (fun h => h2 (by rw [← v1]; exact (ltd f1 fa).1 h))]
  have e : val a = 1 := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  simp only [v0, e, Real.log_one, abs_zero]
  exact ⟨f0, f0, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `|log y| ≤ 52` on `[2^-74, 2^52]`. -/
private theorem log_le52 {y : ℝ} (h1 : 1 / 2 ^ 74 ≤ y) (h2 : y ≤ 2 ^ 52) : |Real.log y| ≤ 52 := by
  have hl2 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) h1
  have a : Real.log y ≤ 52 * Real.log 2 := by
    rw [show (52 : ℝ) * Real.log 2 = Real.log (2 ^ 52) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log hy (by linarith only [h2])
  have b : -(74 * Real.log 2) ≤ Real.log y := by
    rw [show -(74 * Real.log 2) = Real.log (1 / 2 ^ 74) by
      rw [one_div, Real.log_inv, Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) h1
  rw [abs_le]; constructor <;> linarith only [a, b, hl2, hl0]

/-- `0 + 0`, `(0 - 0) + 0`. -/
private theorem f2sS_zero : Fin64 (f2sS (f64w 0) (f64w 0)).1 ∧ val (f2sS (f64w 0) (f64w 0)).1 = 0 ∧
    Fin64 (f2sS (f64w 0) (f64w 0)).2 ∧ val (f2sS (f64w 0) (f64w 0)).2 = 0 := by
  obtain ⟨f0, v0⟩ := zero_spec
  unfold f2sS
  simp only [ite_self]
  have fs : Fin64 (f64w 0 + f64w 0) := add_fin f0 f0 (by rw [v0]; norm_num)
  have vs : val (f64w 0 + f64w 0) = 0 := by
    rw [add_val fs, v0, add_zero]; exact roundAt_of_onGrid onGrid_zero
  have fd : Fin64 (f64w 0 - (f64w 0 + f64w 0)) := sub_fin f0 fs (by rw [v0, vs]; norm_num)
  have vd : val (f64w 0 - (f64w 0 + f64w 0)) = 0 := by
    rw [sub_val fd, v0, vs, sub_zero]; exact roundAt_of_onGrid onGrid_zero
  have fe : Fin64 (f64w 0 - (f64w 0 + f64w 0) + f64w 0) := add_fin fd f0 (by rw [vd, v0]; norm_num)
  refine ⟨fs, vs, fe, ?_⟩
  rw [add_val fe, vd, v0, add_zero]; exact roundAt_of_onGrid onGrid_zero

/-- **The normalized cell** `(gh, gl) = Fast2Sum(L1(t))`: `gh + gl` within `2^-60` of
`log Γ(1 + t)`, `gl` the error of `gh`; `|gh| ≥ 2^-61` unless `t = 0`. -/
theorem lgGn_spec {x : Binary64} (fx : Fin64 x) (hx0 : 1 / 2 ^ 56 ≤ |val x|) {n : ℤ}
    (hn : |val x - n| ≤ 1 / 2) (ft : Fin64 (tgTt x)) (vt : val (tgTt x) = val x - n)
    (ht : val x ≠ n → 1 / 2 ^ 56 ≤ |val x - n|) :
    ∃ g12 : ℝ, Fin64 (f2sS (lgGz (tgTt x)).1 (lgGz (tgTt x)).2).1 ∧
      Fin64 (f2sS (lgGz (tgTt x)).1 (lgGz (tgTt x)).2).2 ∧
      val (f2sS (lgGz (tgTt x)).1 (lgGz (tgTt x)).2).1 +
        val (f2sS (lgGz (tgTt x)).1 (lgGz (tgTt x)).2).2 = g12 ∧
      |g12 - Real.log (Real.Gamma (1 + (val x - n)))| ≤ 1 / 2 ^ 60 ∧
      |Real.log (Real.Gamma (1 + (val x - n)))| ≤ 6932 / 10000 ∧
      |val (f2sS (lgGz (tgTt x)).1 (lgGz (tgTt x)).2).2| ≤ u * |g12| + η ∧
      |val (f2sS (lgGz (tgTt x)).1 (lgGz (tgTt x)).2).1| ≤ 2 ∧
      (val x ≠ n → 1 / 2 ^ 61 ≤ |val (f2sS (lgGz (tgTt x)).1 (lgGz (tgTt x)).2).1|) := by
  have hu : u = 1 / 2 ^ 53 := by show (2 : ℝ) ^ (-53 : ℤ) = _; norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  obtain ⟨fT, vT⟩ := of_decodes (w := wT60) (q := 1 / 2 ^ 60) (by decide +kernel)
  push_cast at vT
  obtain ⟨fa, va⟩ := absX_spec ft
  by_cases hz : val x = n
  · have e : lgGz (tgTt x) = (f64w 0, f64w 0) := by
      unfold lgGz
      rw [ite_t ((ltd fa fT).2 (by rw [va, vT, vt, hz, sub_self, abs_zero]; norm_num))]
    rw [e]
    obtain ⟨a1, a2, a3, a4⟩ := f2sS_zero
    refine ⟨0, a1, a3, by rw [a2, a4, add_zero], ?_, ?_, ?_, ?_, fun h => absurd hz h⟩
    · rw [hz, sub_self, add_zero, Real.Gamma_one, Real.log_one]; norm_num
    · rw [hz, sub_self, add_zero, Real.Gamma_one, Real.log_one]; norm_num
    · rw [a4]; simp only [abs_zero, mul_zero, zero_add]; exact hη0
    · rw [a2]; norm_num
  have ht0 := ht hz
  have e : lgGz (tgTt x) = lgGc (tgTt x) := by
    unfold lgGz
    rw [ite_f (fun h => by
      have := (ltd fa fT).1 h; rw [va, vT, vt] at this; linarith only [this, ht0])]
  rw [e]
  -- the cell
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fx) (-56) (by
    rw [show (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 by norm_num]; exact hx0)
  obtain ⟨g1f, g2f, gerr, g2b⟩ := lgGc_spec ft (by rw [vt]; exact hn) (N := N - n * 2 ^ 108) (by
    rw [vt, hN]; push_cast
    have h2 : (2 : ℝ) ^ 108 * 2 ^ (-108 : ℤ) = 1 := by norm_num
    linear_combination (-(n : ℝ)) * h2)
  rw [vt] at gerr
  set g := lgGc (tgTt x) with hgd
  set G := Real.log (Real.Gamma (1 + (val x - n))) with hGd
  have hGl : G = lgam (1 + (val x - n)) := by
    rw [hGd]; unfold lgam
    rw [abs_of_pos (Real.Gamma_pos_of_pos (by linarith only [(abs_le.1 hn).1]))]
  obtain ⟨hGlo, hGhi⟩ := lg1_bounds (t := val x - n) (sub_ne_zero.2 hz) hn
  rw [← hGl] at hGlo hGhi
  have hl2 := Real.log_two_lt_d9
  have hG : |G| ≤ 6932 / 10000 := by linarith only [hGhi, hl2]
  have hGt : 1 / 2 ^ 59 ≤ |G| := by linarith only [hGlo, ht0]
  -- `gh + gl = g1 + g2`
  have hg12 := abs_sub_abs_le_abs_sub G (val g.1 + val g.2)
  rw [abs_sub_comm] at hg12
  have hg12' := abs_sub_abs_le_abs_sub (val g.1 + val g.2) G
  have h0g : 1 / 2 ^ 1000 ≤ |val g.1| ∨ 1 / 2 ^ 1000 ≤ |val g.2| := by
    by_contra hc; push Not at hc
    have := abs_add_le (val g.1) (val g.2)
    linarith only [this, hc.1, hc.2, hg12, hg12', gerr, hGt]
  have hg1b : |val g.1| ≤ 1 := by
    have := abs_sub (val g.1 + val g.2) (val g.2)
    rw [add_sub_cancel_right] at this
    linarith only [this, hg12, hg12', gerr, hG, g2b]
  obtain ⟨fgh, vgh, fgl, vgl⟩ := f2sS_spec g1f g2f (by linarith only [hg1b])
    (by linarith only [g2b]) h0g
  set gn := f2sS g.1 g.2 with hgn
  have hgl : |val gn.2| ≤ u * |val g.1 + val g.2| + η := by
    rw [vgl, vgh, abs_sub_comm]; exact roundAt_err _
  have hghb : 1 / 2 ^ 61 ≤ |val gn.1| := by
    have a1 := abs_sub_abs_le_abs_sub (val g.1 + val g.2) (val gn.2)
    have e : val g.1 + val g.2 - val gn.2 = val gn.1 := by rw [vgl]; ring
    rw [e] at a1
    have a2 : |val g.1 + val g.2| ≤ 1 := by linarith only [hg12, hg12', gerr, hG]
    rw [hu] at hgl
    linarith only [a1, a2, hgl, hη, hg12, hg12', gerr, hGt]
  have hgh1 : |val gn.1| ≤ 2 := by
    have := abs_sub (val g.1 + val g.2) (val gn.2)
    rw [show val g.1 + val g.2 - val gn.2 = val gn.1 by rw [vgl]; ring] at this
    rw [hu] at hgl
    linarith only [this, hgl, hη, hg12, hg12', gerr, hG]
  exact ⟨val g.1 + val g.2, fgh, fgl, by rw [vgl]; ring, gerr, hG, hgl, hgh1, fun _ => hghb⟩

/-- **The product and the split**: `(ph, pl)` within `2^-88` of `Π`, and
`log |Γ(x)| = log Γ(1 + t) ± log |Π|`. -/
theorem lgPi_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (h1 : -35 / 2 < val x)
    (h2 : val x < 17 / 2) (hpole : ∀ j : ℤ, j ≤ 0 → val x ≠ j) {n : ℤ}
    (hn : |val x - n| ≤ 1 / 2) (fr : Fin64 (tgR x)) (vr : val (tgR x) = n) (ft : Fin64 (tgTt x))
    (vt : val (tgTt x) = val x - n) (ht0 : n ≤ 0 → 1 / 2 ^ 56 ≤ |val x - n|) :
    ∃ P : ℝ, DDR (lgPi nf x).1 (lgPi nf x).2 P (1 / 2 ^ 88) (1 / 2 ^ 46) ∧ 1 / 2 ^ 73 ≤ |P| ∧
      |P| ≤ 2 ^ 51 ∧ lgam (val x) =
        Real.log (Real.Gamma (1 + (val x - n))) + (if lgPosB x then 1 else -1) * Real.log |P| := by
  obtain ⟨-, -, -, ⟨fh, vh⟩⟩ := tg_consts
  unfold lgPi
  by_cases hp : 1 ≤ n
  · have hb : lgPosB x = true := by
      unfold lgPosB; rw [decide_eq_true_iff]; refine (lt_iff fh fr).2 ?_
      rw [vh, vr]; have : (1 : ℝ) ≤ n := by exact_mod_cast hp
      push_cast; linarith only [this]
    rw [hb, ite_t rfl, ite_t rfl]
    have hp' : (1 : ℝ) ≤ n := by exact_mod_cast hp
    obtain ⟨hD, hlo, hhi⟩ := lgPi_pos nf fx (by
      rw [abs_lt]; constructor <;> linarith only [h1, h2, hp', (abs_le.1 hn).1]) hn fr vr hp
    have hP0 : 0 < ∏ k ∈ Finset.range (n - 1).toNat, (val x - (k + 1)) :=
      lt_of_lt_of_le (by norm_num) hlo
    refine ⟨_, hD, by rw [abs_of_pos hP0]; exact le_trans (by norm_num) hlo,
      by rw [abs_of_pos hP0]; exact hhi, ?_⟩
    rw [one_mul]
    exact lg_split_pos hn hP0 (gamma_pos hn hp)
  · have hn0 : n ≤ 0 := by omega
    have hb : lgPosB x = false := by
      unfold lgPosB; rw [decide_eq_false_iff_not]; intro h
      have := (lt_iff fh fr).1 h
      rw [vh, vr] at this; push_cast at this
      have : (0 : ℤ) < n := by
        have : (0 : ℝ) < n := by linarith only [this]
        exact_mod_cast this
      omega
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hD, hlo, hhi⟩ := lgPi_neg nf fx h1 hn hn0 fr vr ft vt (ht0 hn0)
    have hP0 : (val x - n) * ∏ k ∈ Finset.range (-n).toNat, (val x + k) ≠ 0 := by
      intro h; rw [h, abs_zero] at hlo; linarith only [hlo]
    refine ⟨_, hD, hlo, hhi, ?_⟩
    rw [lg_split_neg hn hP0 (gamma_neg hpole hn0)]
    ring

/-- **The middle path outside the zero cells**, for `|log |Γ(x)|| ≥ 1/64`. -/
theorem lgMidG_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (hx0 : 1 / 2 ^ 56 ≤ |val x|) (h1 : -35 / 2 < val x) (h2 : val x < 17 / 2)
    (hpole : ∀ j : ℤ, j ≤ 0 → val x ≠ j) (hlow : 1 / 64 ≤ |lgam (val x)|) :
    Fin64 (lgMidG nf L x) ∧ |val (lgMidG nf L x) - lgam (val x)| ≤ ulp (lgam (val x)) := by
  have hu : u = 1 / 2 ^ 53 := by show (2 : ℝ) ^ (-53 : ℤ) = _; norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have fin1 : ∀ v : ℝ, |v| ≤ 2 ^ 64 → |v| ≤ 2 ^ (1023 : ℤ) := fun v h =>
    h.trans (by norm_num)
  -- the reduction
  have hxb : |val x| ≤ 2 ^ 51 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨n, hn, -, -, fr, vr⟩ := tg_rint fx hxb
  obtain ⟨ft, vt⟩ := sub_rint_exact fx fr vr hn
  change Fin64 (tgR x) at fr
  change val (tgR x) = n at vr
  change Fin64 (tgTt x) at ft
  change val (tgTt x) = val x - n at vt
  have ht : val x ≠ n → 1 / 2 ^ 56 ≤ |val x - n| := fun h => t_lower fx hx0 hn h
  obtain ⟨g12, fgh, fgl, vgs, gerr, hG, hgl, hgh1, hghb⟩ := lgGn_spec fx hx0 hn ft vt ht
  set gn := f2sS (lgGz (tgTt x)).1 (lgGz (tgTt x)).2 with hgn
  have hg12' : |g12| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub g12 (Real.log (Real.Gamma (1 + (val x - n))))
    linarith only [this, gerr, hG]
  -- the product
  obtain ⟨P, hD, hPlo, hPhi, hsplit⟩ := lgPi_spec nf fx h1 h2 hpole hn fr vr ft vt
    (fun h0 => ht (hpole n h0))
  obtain ⟨hph1, hph2⟩ := ddr_h hD (by norm_num) (by norm_num)
  obtain ⟨fph, fpl, hDe, hDl⟩ := hD
  set p := lgPi nf x with hpd
  have hph0 : val p.1 ≠ 0 := by
    intro h; rw [h, abs_zero] at hph1; linarith only [hph1, hPlo]
  obtain ⟨fa, va⟩ := absX_spec fph
  have ha0 : 0 < val (absX p.1) := by rw [va]; exact abs_pos.2 hph0
  obtain ⟨flh, fll, hl, hll, hlh, hlh0⟩ := lnS_spec nf hL fa ha0
  rw [va] at hl hll hlh hlh0
  set lk := lnS nf L (absX p.1) with hlk
  have hΛ' : |Real.log (|val p.1|)| ≤ 52 :=
    log_le52 (by linarith only [hph1, hPlo]) (by linarith only [hph2, hPhi])
  -- `q = pl/ph`, `w = Ll + q`
  have hr : |val p.2 / val p.1| ≤ 1 / 2 ^ 46 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hph0)]; exact hDl
  have fq : Fin64 (p.2 / p.1) := div_fin fpl fph hph0 (fin1 _ (by linarith only [hr]))
  have vq := div_val fph fq
  have hq : |val (p.2 / p.1) - val p.2 / val p.1| ≤ u * |val p.2 / val p.1| + η := by
    rw [vq]; exact roundAt_err _
  have hqb : |val (p.2 / p.1)| ≤ 1 / 2 ^ 45 := by
    have := abs_sub_abs_le_abs_sub (val (p.2 / p.1)) (val p.2 / val p.1)
    rw [hu] at hq
    have := abs_nonneg (val p.2 / val p.1)
    linarith
  have fw : Fin64 (lk.2 + p.2 / p.1) := add_fin fll fq (fin1 _ (by
    have := abs_add_le (val lk.2) (val (p.2 / p.1)); linarith only [this, hll, hΛ', hqb]))
  have vw := add_val fw
  have hw : |val (lk.2 + p.2 / p.1) - (val lk.2 + val (p.2 / p.1))| ≤
      u * |val lk.2 + val (p.2 / p.1)| + η := by rw [vw]; exact roundAt_err _
  have hwb : |val (lk.2 + p.2 / p.1)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (p.2 / p.1 + 0) ) 0
    have a1 := abs_add_le (val lk.2) (val (p.2 / p.1))
    have a2 := abs_sub_abs_le_abs_sub (val (lk.2 + p.2 / p.1)) (val lk.2 + val (p.2 / p.1))
    rw [hu] at hw
    linarith only [a1, a2, hw, hll, hΛ', hqb, hη]
  -- the signs
  set σ : ℝ := if lgPosB x then 1 else -1 with hσd
  have hσ : |σ| = 1 := by rw [hσd]; split_ifs <;> norm_num
  have hA : Fin64 (if lgPosB x then lk.1 else -lk.1) ∧
      val (if lgPosB x then lk.1 else -lk.1) = σ * val lk.1 := by
    rw [hσd]; cases lgPosB x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨neg_fin flh, by rw [val_neg flh]; ring⟩
    · simp only [↓reduceIte]; exact ⟨flh, by ring⟩
  have hsw : Fin64 (if lgPosB x then lk.2 + p.2 / p.1 else -(lk.2 + p.2 / p.1)) ∧
      val (if lgPosB x then lk.2 + p.2 / p.1 else -(lk.2 + p.2 / p.1)) =
        σ * val (lk.2 + p.2 / p.1) := by
    rw [hσd]; cases lgPosB x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨neg_fin fw, by rw [val_neg fw]; ring⟩
    · simp only [↓reduceIte]; exact ⟨fw, by ring⟩
  set A := if lgPosB x then lk.1 else -lk.1 with hAd
  set sw := if lgPosB x then lk.2 + p.2 / p.1 else -(lk.2 + p.2 / p.1) with hswd
  obtain ⟨fA, vA⟩ := hA
  obtain ⟨fsw, vsw⟩ := hsw
  have hAb : |val A| ≤ 104 := by rw [vA, abs_mul, hσ, one_mul]; linarith only [hlh, hΛ']
  -- `S = Fast2Sum(A, gh)`
  have h0S : 1 / 2 ^ 1000 ≤ |val A| ∨ 1 / 2 ^ 1000 ≤ |val gn.1| := by
    by_cases hz : val x = n
    · -- `x` a positive integer: `G = 0`, `|log |Π|| = |log |Γ(x)|| ≥ 1/64`
      left
      have hG0 : Real.log (Real.Gamma (1 + (val x - n))) = 0 := by
        rw [hz, sub_self, add_zero, Real.Gamma_one, Real.log_one]
      have hΛ := log_dd (P := P) (ph := val p.1) (pl := val p.2)
        (by intro h; rw [h, abs_zero] at hPlo; linarith only [hPlo]) hph0 hDe hDl
        (by linarith only [hph1])
      have hP64 : 1 / 64 ≤ |Real.log (|P|)| := by
        rw [hsplit, hG0, zero_add, abs_mul] at hlow
        have : |(if lgPosB x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        rwa [this, one_mul] at hlow
      have a1 := abs_sub_abs_le_abs_sub (Real.log |P|) (Real.log (|val p.1|) + val p.2 / val p.1)
      have a2 := abs_add_le (Real.log (|val p.1|)) (val p.2 / val p.1)
      have e : Real.log |P| - (Real.log (|val p.1|) + val p.2 / val p.1) =
          Real.log |P| - Real.log (|val p.1|) - val p.2 / val p.1 := by ring
      rw [e] at a1
      rw [vA, abs_mul, hσ, one_mul]
      linarith only [a1, a2, hΛ, hP64, hr, hlh0]
    · exact Or.inr (le_trans (by norm_num) (hghb hz))
  obtain ⟨fS1, vS1, fS2, vS2⟩ := f2sS_spec fA fgh (by linarith only [hAb])
    (by linarith only [hgh1]) h0S
  set S := f2sS A gn.1 with hSd
  have hS2 : |val S.2| ≤ u * |σ * val lk.1 + val gn.1| + η := by
    rw [vS2, vS1, ← vA, abs_sub_comm]; exact roundAt_err _
  have hS2b : |val S.2| ≤ 1 := by
    have := abs_add_le (σ * val lk.1) (val gn.1)
    rw [abs_mul, hσ, one_mul] at this
    rw [hu] at hS2
    linarith only [this, hS2, hlh, hΛ', hgh1, hη]
  -- `T = gl + sw`, `U = S2 + T`
  have hglb : |val gn.2| ≤ 1 := by rw [hu] at hgl; linarith only [hgl, hg12', hη]
  have fT : Fin64 (gn.2 + sw) := add_fin fgl fsw (fin1 _ (by
    have := abs_add_le (val gn.2) (val sw)
    rw [vsw] at this ⊢; rw [abs_mul, hσ, one_mul] at this; linarith only [this, hglb, hwb]))
  have hT : |val (gn.2 + sw) - (val gn.2 + σ * val (lk.2 + p.2 / p.1))| ≤
      u * |val gn.2 + σ * val (lk.2 + p.2 / p.1)| + η := by
    rw [add_val fT, vsw]; exact roundAt_err _
  have hTb : |val (gn.2 + sw)| ≤ 3 := by
    have a1 := abs_add_le (val gn.2) (σ * val (lk.2 + p.2 / p.1))
    rw [abs_mul, hσ, one_mul] at a1
    have a2 := abs_sub_abs_le_abs_sub (val (gn.2 + sw)) (val gn.2 + σ * val (lk.2 + p.2 / p.1))
    rw [hu] at hT
    linarith only [a1, a2, hT, hglb, hwb, hη]
  have fU : Fin64 (S.2 + (gn.2 + sw)) := add_fin fS2 fT (fin1 _ (by
    have := abs_add_le (val S.2) (val (gn.2 + sw)); linarith only [this, hS2b, hTb]))
  have hU : |val (S.2 + (gn.2 + sw)) - (val S.2 + val (gn.2 + sw))| ≤
      u * |val S.2 + val (gn.2 + sw)| + η := by rw [add_val fU]; exact roundAt_err _
  have hUb : |val (S.2 + (gn.2 + sw))| ≤ 5 := by
    have a1 := abs_add_le (val S.2) (val (gn.2 + sw))
    have a2 := abs_sub_abs_le_abs_sub (val (S.2 + (gn.2 + sw))) (val S.2 + val (gn.2 + sw))
    rw [hu] at hU
    linarith only [a1, a2, hU, hS2b, hTb, hη]
  have hS1b : |val S.1| ≤ 200 := by
    have e : val S.1 = σ * val lk.1 + val gn.1 - val S.2 := by rw [vS2, ← vA]; ring
    rw [e]
    have a1 := abs_sub (σ * val lk.1 + val gn.1) (val S.2)
    have a2 := abs_add_le (σ * val lk.1) (val gn.1)
    rw [abs_mul, hσ, one_mul] at a2
    linarith only [a1, a2, hlh, hΛ', hgh1, hS2b]
  -- the result
  have hres : lgMidG nf L x = S.1 + (S.2 + (gn.2 + sw)) := rfl
  have fR : Fin64 (S.1 + (S.2 + (gn.2 + sw))) := add_fin fS1 fU (fin1 _ (by
    have := abs_add_le (val S.1) (val (S.2 + (gn.2 + sw))); linarith only [this, hS1b, hUb]))
  rw [hres]
  refine ⟨fR, ?_⟩
  rw [add_val fR]
  refine faithful ?_
  have hΛ := log_dd (P := P) (ph := val p.1) (pl := val p.2)
    (by intro h; rw [h, abs_zero] at hPlo; linarith only [hPlo]) hph0 hDe hDl (by linarith only [hph1])
  exact mid_comb σ hσ (by rw [hsplit]) hΛ hr gerr hG vgs hgl hl hll hlh hq hw
    (by rw [vS2, ← vA]; ring) hS2 hT hU hlow

end Mathri.Lgamma
