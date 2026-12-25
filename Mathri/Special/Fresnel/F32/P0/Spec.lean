/-
The binary32 Fresnel integrals keep their promise (`fresF_spec`), within an ulp in round-to-nearest:
the value before the last rounding is within half an ulp of the integral (`Mathri.F32.faithful`), or,
from `2^24` on, `±1/2` is within an ulp of it.
-/
module

public import Mathri.Special.Fresnel.F32.Kernel
import Mathri.Special.Fresnel.F32.Cert
import Mathri.Special.Fresnel.F32.Check
import Mathri.F64.Mode
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Dual
import Mathri.F32.EFT
import Mathri.F32.Decode
import Mathri.Special.Silu.F32.GateSpec
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Fresnel

open Mathri.F64 Mathri.Real Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp10m1 (hornerM)
open Mathri.Special.Erfi (pder pv_lip)
open Mathri.Erf (dq)
open Mathri.Special.Fresnel.F32.Data

set_option exponentiation.threshold 2000

private theorem le_big {r : ℝ} (h : |r| ≤ 2 ^ 60) : |r| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The last products near `0`, on reals: `y ≈ p·H`, `p ≈ P`, `H ≈ Q`, `P·Q ≈ V`. -/
private theorem small_real {P p H Q V y : ℝ} (hP : 1 / 2 ^ 500 ≤ P) (hQ : 1 / 4 ≤ Q)
    (hQ2 : Q ≤ 2) (hp : |p - P| ≤ 2 * u * P + 2 * η) (hH : |H - Q| ≤ 1 / 2 ^ 45)
    (hV : |P * Q - V| ≤ 1 / 2 ^ 43 * P) (hy : |y - p * H| ≤ 2 * u * |p * H| + 2 * η) :
    |y - V| ≤ 1 / 2 ^ 26 * V := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 500) := by norm_num [η]
  rw [hu] at hp hy
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hη' : 2 * η ≤ 1 / 2 ^ 60 * P := hη.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  clear hη hP
  have hp' : |p - P| ≤ 1 / 2 ^ 51 * P := by linarith only [hp, hη', hP0]
  have hHa : |H| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub H Q; rw [abs_of_pos (by linarith only [hQ] : 0 < Q)] at this
    linarith only [this, hH, hQ2]
  have t1 : |(p - P) * H| ≤ 1 / 2 ^ 51 * P * 3 := by
    rw [abs_mul]; exact mul_le_mul hp' hHa (abs_nonneg _) (by positivity)
  have t2 : |P * (H - Q)| ≤ P * (1 / 2 ^ 45) := by
    rw [abs_mul, abs_of_pos hP0]; exact mul_le_mul_of_nonneg_left hH hP0.le
  have t3 := abs_add_le ((p - P) * H) (P * (H - Q))
  rw [show (p - P) * H + P * (H - Q) = p * H - P * Q by ring] at t3
  have l1 := mul_le_mul_of_nonneg_left hQ hP0.le
  have l2 := mul_le_mul_of_nonneg_left hQ2 hP0.le
  have hpH : |p * H| ≤ 3 * P := by
    have := abs_sub_abs_le_abs_sub (p * H) (P * Q)
    rw [abs_of_pos (by linarith only [l1, hP0] : 0 < P * Q)] at this
    linarith only [this, t1, t2, t3, l2, hP0]
  have t4 := abs_sub_le y (p * H) V
  have t5 := abs_sub_le (p * H) (P * Q) V
  linarith only [t1, t2, t3, t4, t5, hV, hy, hpH, hη', l1, (abs_le.1 hV).2, hP0]

set_option maxHeartbeats 1000000 in
/-- **Below `3/4`**: within `2^-26` of the integral, relatively. -/
private theorem small_spec (c : Bool) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : ExecFloat.Binary.toNatBits x < w34) (h1 : F32.val x < 3 / 4) :
    Fin64 (valM .nearest Mathri.Sin.F32.CR.Gen.W (words c) c
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (valM .nearest Mathri.Sin.F32.CR.Gen.W (words c) c
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - fresnel c (F32.val x)| ≤
          1 / 2 ^ 26 * fresnel c (F32.val x) := by
  have hw := F32.bits32_lt x
  have hA : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat : Binary32) = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ExecFloat.Binary.ofNatBits_toNatBits]
  have hxm := F32.min_le_abs_val hx hp.ne'
  rw [abs_of_pos hp, show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at hxm
  obtain ⟨zf, zv⟩ := extM_spec .nearest hx
  have k1 : (BitVec.ofNat 32 w34).toNat = w34 := by decide
  unfold valM words
  dsimp only
  rw [hA, k1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ite_eq_left hlo]
  set a := F32.val x with had
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  have hs0 : 0 ≤ a * a := mul_self_nonneg a
  have hs1 : a * a ≤ 9 / 16 := by
    have := mul_self_le_mul_self hp.le h1.le; linarith only [this]
  obtain ⟨af, av⟩ := mulM_exact (m := .nearest) zf zf (le_big (by
    rw [zv, abs_of_nonneg hs0]; linarith only [hs1])) (by
      rw [zv]
      obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val hx
      rw [had, he]
      have e : (mm : ℝ) * 2 ^ ee * (mm * 2 ^ ee) = ((mm * mm : ℤ) : ℝ) * 2 ^ (ee + ee) := by
        rw [zpow_add₀ (by norm_num)]; push_cast; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [abs_mul]
      have h0 : 0 ≤ |mm| := abs_nonneg _
      have : |mm| * |mm| < 2 ^ 24 * 2 ^ 24 := by nlinarith only [hm, h0]
      omega)
  rw [zv] at av
  set z := ExecFloat.Binary.mul (extM .nearest x) (extM .nearest x) .nearest with hz
  -- `a⁴`
  have hq0 : 0 ≤ a * a * (a * a) := mul_self_nonneg _
  have hq1 : a * a * (a * a) ≤ 81 / 256 := by
    have := mul_self_le_mul_self hs0 hs1; linarith only [this]
  have hbz : |val z * val z| ≤ 2 ^ (1023 : ℤ) := le_big (by
    rw [av, abs_of_nonneg hq0]; linarith only [hq1])
  obtain ⟨qf, qv⟩ := mulM_spec .nearest af af hbz
  obtain ⟨-, qe⟩ := mulM_err (m := .nearest) af af hbz
  rw [av] at qv qe
  rw [hu, abs_of_nonneg hq0] at qe
  have hg : OnGrid (81 / 256 : ℝ) := by
    have := onGrid_of_int 81 (-8) (by norm_num) (by norm_num); convert this using 1; norm_num
  have hm := Model.roundAt_mono fmt hq1 .nearest
  rw [roundAtM_of_onGrid .nearest hg, ← qv] at hm
  set w := ExecFloat.Binary.mul z z .nearest with hwd
  have hwR : |val w| ≤ ((81 / 256 : ℚ) : ℝ) := by
    push_cast; rw [abs_le]; exact ⟨by linarith only [(abs_le.1 qe).1, hq0, hq1, hη], hm⟩
  have h4 : a ^ 4 = a * a * (a * a) := by ring
  have h4R : |a ^ 4| ≤ ((81 / 256 : ℚ) : ℝ) := by
    push_cast; rw [h4, abs_of_nonneg hq0]; exact hq1
  have ho := F32.Cert.small c
  simp only [smallProgOK, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := ho
  obtain ⟨Hf, He⟩ := horOK_spec o2 (by norm_num) (by norm_num) .nearest qf hwR
  obtain ⟨hV, hQ⟩ := smallOK_spec o1 hp.le h1.le
  have lip := pv_lip ((if c then qC else qS).map dq) hwR h4R
  have o3' := mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).2 o3) (abs_nonneg (val w - a ^ 4))
  rw [Rat.cast_one, one_mul] at o3'
  have hQ2 : pv ((if c then qC else qS).map dq) (a ^ 4) ≤ 2 := by
    have := (le_abs_self _).trans ((abs_pv_le h4R _).trans ((Rat.cast_le (K := ℝ)).2 o4))
    push_cast at this; exact this
  set H := hornerM .nearest w (if c then qC else qS) with hHd
  set Q := pv ((if c then qC else qS).map dq) (a ^ 4) with hQd
  have hH : |val H - Q| ≤ 1 / 2 ^ 45 := by
    have t := abs_sub_le (val H) (pv ((if c then qC else qS).map dq) (val w)) Q
    rw [h4] at lip o3'
    linarith only [t, He, lip, o3', qe, hq1, hη]
  have hHa : |val H| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val H) Q; rw [abs_of_pos (by linarith only [hQ] : 0 < Q)] at this
    linarith only [this, hH, hQ2]
  -- the power in front
  have hP : ∃ p : Binary64, (if c then extM .nearest x else mul64M .nearest (extM .nearest x) z) = p ∧
      Fin64 p ∧ |val p - a ^ pw c| ≤ 2 * u * a ^ pw c + 2 * η ∧ |val p| ≤ 2 := by
    have hη0 : 0 ≤ 2 * η := by norm_num [η]
    cases c
    · simp only [Bool.false_eq_true, ite_false, pw]
      have hc0 : 0 ≤ a * (a * a) := mul_nonneg hp.le hs0
      have hc1 : a * (a * a) ≤ 1 := by
        have := mul_le_mul h1.le hs1 hs0 (by norm_num); linarith only [this]
      obtain ⟨f, e⟩ := mulM_err (m := .nearest) zf af (le_big (by
        rw [zv, av, abs_of_nonneg hc0]; linarith only [hc1]))
      rw [zv, av, abs_of_nonneg hc0] at e
      refine ⟨_, rfl, f, by rw [show a ^ 3 = a * (a * a) by ring]; exact e, ?_⟩
      rw [hu] at e
      rw [abs_le]; constructor <;> linarith only [(abs_le.1 e).1, (abs_le.1 e).2, hc0, hc1, hη]
    · simp only [ite_true, pw, pow_one]
      refine ⟨_, rfl, zf, ?_, by rw [zv, abs_of_pos hp]; linarith only [h1]⟩
      rw [zv, sub_self, abs_zero, hu]; positivity
  obtain ⟨p, hpe, pf, pe, pb⟩ := hP
  rw [hpe]
  obtain ⟨yf, ye⟩ := mulM_err (m := .nearest) pf Hf (le_big (by
    rw [abs_mul]
    exact (mul_le_mul pb hHa (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  refine ⟨yf, small_real ?_ hQ hQ2 pe hH hV ye⟩
  have h5 := pow_le_pow_left₀ (by positivity) hxm (pw c)
  refine le_trans ?_ h5
  cases c <;> norm_num [pw]

private theorem half_words : rndM .nearest (f64w wH) = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
    rndM .nearest (-f64w wH) = ExecFloat.Binary.ofNatBits 0xbf000000 := by
  constructor <;> float_decide [rndM, f64w, wH]

/-- A binary64 within half an ulp of the integral rounds to within an ulp. -/
private theorem rnd_close {y : Binary64} {v : ℝ} (hy : Fin64 y) (hv : |v| ≤ 2)
    (h : |val y - v| ≤ F32.ulp v / 2) (h' : |val y - v| ≤ 1) :
    F32.Fin32 (rndM .nearest y) ∧ |F32.val (rndM .nearest y) - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v := by
  have hb : |val y| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val y) v
    refine (by linarith only [this, hv, h'] : |val y| ≤ 3).trans ?_
    norm_num
  obtain ⟨f, e⟩ := rnd_spec hy hb
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul]
  show |F32.val (rndF y) - v| ≤ _
  rw [e]
  exact F32.faithful h

set_option maxHeartbeats 1000000 in
/-- **The value for `x > 0`**, rounded with either sign. -/
private theorem pos_spec (c : Bool) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    let y := valM .nearest Mathri.Sin.F32.CR.Gen.W (words c) c
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    let v := fresnel c (F32.val x)
    (F32.Fin32 (rndM .nearest y) ∧ |F32.val (rndM .nearest y) - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v) ∧
    (F32.Fin32 (rndM .nearest (-y)) ∧
      |F32.val (rndM .nearest (-y)) - -v| ≤ 2 ^ (0 : ℤ) * F32.ulp (-v)) := by
  intro y v
  have hw31 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h
    exact absurd ((F32.val_word_sign x hx).2.1 (not_lt.1 h)) (not_le.2 hp)
  have hmod : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt hw31
  have c1 := F32.word_cmp32 hx (c := w34) (by unfold w34; norm_num)
  have c2 := F32.word_cmp32 hx (c := w8) (by unfold w8; norm_num)
  have c3 := F32.word_cmp32 hx (c := w24) (by unfold w24; norm_num)
  rw [show F32.wordAbs32 w34 = 3 / 4 by unfold F32.wordAbs32 w34; norm_num, hmod, abs_of_pos hp] at c1
  rw [show F32.wordAbs32 w8 = 8 by unfold F32.wordAbs32 w8; norm_num, hmod, abs_of_pos hp] at c2
  rw [show F32.wordAbs32 w24 = 2 ^ 24 by unfold F32.wordAbs32 w24; norm_num, hmod, abs_of_pos hp] at c3
  have ge_of : ∀ {k : ℕ} {r : ℝ}, (ExecFloat.Binary.toNatBits x = k → F32.val x = r) →
      (k < ExecFloat.Binary.toNatBits x → r < F32.val x) → k ≤ ExecFloat.Binary.toNatBits x →
        r ≤ F32.val x := by
    intro k r h1 h2 h
    rcases h.lt_or_eq with h | h
    · exact (h2 h).le
    · exact (h1 h.symm).ge
  have un : F32.ulp (-v) = F32.ulp v := by
    unfold F32.ulp Model.ulpAt
    rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]
  have fin : Fin64 y → |v| ≤ 2 → |val y - v| ≤ F32.ulp v / 2 → |val y - v| ≤ 1 → _ :=
    fun yf hv h h' => And.intro (rnd_close yf hv h h') (rnd_close (v := -v) (neg_fin yf)
      (by rwa [abs_neg]) (by
        rw [val_neg yf, un, show -val y - -v = -(val y - v) by ring, abs_neg]; exact h) (by
        rw [val_neg yf, show -val y - -v = -(val y - v) by ring, abs_neg]; exact h'))
  have p3 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
  by_cases h1 : ExecFloat.Binary.toNatBits x < w34
  · have hs := small_spec c hx hp h1 (c1.1 h1)
    obtain ⟨yf, ye⟩ := hs
    change |val y - v| ≤ 1 / 2 ^ 26 * v at ye
    have hv0 : 0 ≤ v := by
      have := (abs_nonneg _).trans ye
      by_contra h; push Not at h; linarith only [this, h]
    have hv2 : v ≤ 2 := by
      have a := (abs_le.1 (Mathri.Special.Fresnel.abs_le_self c hp.le)).2
      linarith only [a, c1.1 h1]
    have hul := F32.ulp_ge v
    rw [abs_of_nonneg hv0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hul
    exact fin yf (by rw [abs_of_nonneg hv0]; exact hv2) (by linarith only [ye, hul, hv0])
      (by linarith only [ye, hv2])
  have g1 := ge_of c1.2.1 c1.2.2 (not_lt.1 h1)
  by_cases h3 : ExecFloat.Binary.toNatBits x < w24
  · obtain ⟨yf, ye, yl, yu⟩ := mid_spec c hx (not_lt.1 h1) h3 g1 (c3.1 h3) c2.1 (ge_of c2.2.1 c2.2.2)
    change |val y - v| ≤ 1 / 2 ^ 27 at ye
    change 1 / 8 ≤ v at yl
    change v ≤ 2 at yu
    have hul := F32.ulp_ge_pow (v := v) (E := -3) (by rw [p3, abs_of_pos (by linarith only [yl])]; exact yl)
    rw [show (2 : ℝ) ^ (-3 - 23 : ℤ) = 1 / 2 ^ 26 by norm_num] at hul
    exact fin yf (by rw [abs_of_pos (by linarith only [yl])]; exact yu) (by linarith only [ye, hul]) (by linarith only [ye])
  · have g3 := ge_of c3.2.1 c3.2.2 (not_lt.1 h3)
    have hy : y = f64w wH := by
      have k1 : (BitVec.ofNat 32 w34).toNat = w34 := by decide
      have k2 : (BitVec.ofNat 32 w24).toNat = w24 := by decide
      show valM _ _ _ _ _ = _
      unfold valM
      dsimp only
      rw [k1, k2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x), ite_eq_right h1,
        ite_eq_right h3]
    have g8 : (8 : ℝ) ≤ F32.val x := le_trans (by norm_num) g3
    have hN := (near_tail F32.Cert.tail F32.Cert.chainAll g8).fresnel c
    have hb := tail_abs g8
    have ht : 1 / F32.val x ≤ 1 / 2 ^ 24 := one_div_le_one_div_of_le (by positivity) g3
    have ht0 : 0 ≤ 1 / F32.val x := by positivity
    have hh := comb_half c (F := tF (F32.val x)) (G := tG (F32.val x))
      (θ := Real.pi / 2 * F32.val x ^ 2) (r := 37 / 100 * (1 / F32.val x)) (by positivity) (by
        have a := pow_le_pow_left₀ (abs_nonneg _) hb.1 2
        have b := pow_le_pow_left₀ (abs_nonneg _) hb.2 2
        rw [sq_abs] at a b
        have d := sq_nonneg (1 / F32.val x)
        rw [mul_pow] at a b ⊢
        generalize (1 / F32.val x) ^ 2 = D at a b d ⊢
        linarith only [a, b, d])
    have hd : |v - 1 / 2| ≤ 1 / 2 ^ 25 := by
      obtain ⟨a1, a2⟩ := abs_le.1 hN
      obtain ⟨b1, b2⟩ := abs_le.1 hh
      rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, ht]
    have hv4 : 1 / 4 ≤ v := by linarith only [(abs_le.1 hd).1]
    have hul := F32.ulp_ge_pow (v := v) (E := -2) (by
      rw [abs_of_pos (by linarith only [hv4])]; norm_num; linarith only [hv4])
    rw [show (2 : ℝ) ^ (-2 - 23 : ℤ) = 1 / 2 ^ 25 by norm_num] at hul
    rw [hy]
    obtain ⟨e1, e2⟩ := half_words
    rw [e1, e2, un]
    obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
    obtain ⟨f2, v2⟩ := F32.of_decodes (w := 0xbf000000) (q := -1 / 2) (by decide +kernel)
    push_cast at v1 v2
    rw [v1, v2, zpow_zero, one_mul]
    refine ⟨⟨f1, ?_⟩, f2, ?_⟩
    · rw [abs_sub_comm]; exact hd.trans hul
    · rw [show (-1 / 2 : ℝ) - -v = v - 1 / 2 by ring]; exact hd.trans hul

set_option maxRecDepth 100000 in
/-- `±0` give `±0`, by evaluation. -/
private theorem zeros (c : Bool) :
    fresF .nearest Mathri.Sin.F32.CR.Gen.W (words c) c (ExecFloat.Binary.ofNatBits 0) =
      ExecFloat.Binary.ofNatBits 0 ∧
    fresF .nearest Mathri.Sin.F32.CR.Gen.W (words c) c (ExecFloat.Binary.ofNatBits 0x80000000) =
      ExecFloat.Binary.ofNatBits 0x80000000 := by
  have k1 : (BitVec.ofNat 32 w34).toNat = w34 := by decide
  have key : valM .nearest Mathri.Sin.F32.CR.Gen.W (words c) c 0#32 =
      mul64M .nearest (if c then extM .nearest (ExecFloat.Binary.ofNatBits 0) else
        mul64M .nearest (extM .nearest (ExecFloat.Binary.ofNatBits 0))
          (mul64M .nearest (extM .nearest (ExecFloat.Binary.ofNatBits 0))
            (extM .nearest (ExecFloat.Binary.ofNatBits 0))))
        (hornerM .nearest (mul64M .nearest (mul64M .nearest (extM .nearest (ExecFloat.Binary.ofNatBits 0))
            (extM .nearest (ExecFloat.Binary.ofNatBits 0)))
          (mul64M .nearest (extM .nearest (ExecFloat.Binary.ofNatBits 0))
            (extM .nearest (ExecFloat.Binary.ofNatBits 0)))) (if c then qC else qS)) := by
    unfold valM words
    dsimp only
    rw [k1, ite_eq_left (by decide)]
    rfl
  have e1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0 : Binary32))) =
      0#32 := by decide
  have e2 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits 0x80000000 : Binary32))) = 0x80000000#32 := by decide
  unfold fresF
  dsimp only
  have z1 : 0#32 &&& 0x7fffffff#32 = 0#32 := by decide
  have z2 : 0x80000000#32 &&& 0x7fffffff#32 = 0#32 := by decide
  have n1 : ¬ (0x7f800000#32).toNat < (0#32).toNat := by decide
  have n2 : (0#32).toNat < (0x80000000#32).toNat := by decide
  have n3 : ¬ (0x80000000#32).toNat < (0x80000000#32).toNat := by decide
  constructor
  · rw [e1, z1, key, ite_eq_right n1, ite_eq_left n2]
    cases c <;> float_decide [rndM, mul64M, add64M, extM, f64w, hornerM, qS, qC]
  · rw [e2, z2, key, ite_eq_right n1, ite_eq_right n3]
    cases c <;> float_decide [rndM, mul64M, add64M, extM, f64w, hornerM, qS, qC]

/-- **The Fresnel integrals' model** keeps the promise, within an ulp. -/
theorem fresF_spec (c : Bool) :
    FresnelSpec32 c (fresF .nearest Mathri.Sin.F32.CR.Gen.W (words c) c) 0 := by
  have hbig : valM .nearest Mathri.Sin.F32.CR.Gen.W (words c) c 0x7f800000#32 = f64w wH := by
    unfold valM
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases h0 : F32.val x = 0
    · have hz : fresF .nearest Mathri.Sin.F32.CR.Gen.W (words c) c x = x := by
        rcases Mathri.Special.Silu.zero_cases hx h0 with rfl | rfl
        · exact (zeros c).1
        · exact (zeros c).2
      rw [hz, h0, fresnel_zero, sub_self, abs_zero]
      refine ⟨hx, ?_⟩
      have := F32.ulp_ge 0
      rw [abs_zero, mul_zero] at this
      positivity
    have hw := F32.bits32_lt x
    have hax : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
      apply BitVec.eq_of_toNat_eq
      rw [F32.word_abs_toNat _ hw, F32.toNatBits_abs32, BitVec.toNat_ofNat]; omega
    have hfin := F32.fin_ax hx
    rw [F32.ax_toNat] at hfin
    have hfin' : ¬ (0x7f800000#32).toNat < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      have : (0x7f800000#32).toNat = 0x7f800000 := rfl
      omega
    obtain ⟨p1, p2⟩ := pos_spec c (F32.abs_fin hx) (by rw [F32.val_abs hx]; exact abs_pos.2 h0)
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    unfold fresF
    dsimp only
    rw [F32.word_abs_toNat _ hw, ite_eq_right hfin', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x80000000#32).toNat = 2 ^ 31 from rfl, hax]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left hs]
      rw [F32.val_abs hx, abs_of_nonneg (s1 hs)] at p1
      exact p1
    · rw [ite_eq_right hs]
      rw [F32.val_abs hx, abs_of_nonpos (s2 (not_lt.1 hs)), fresnel_neg, neg_neg] at p2
      exact p2
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    unfold fresF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), ite_eq_left (by
      have : (0x7f800000#32).toNat = 0x7f800000 := rfl
      omega)]
    decide
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.inf32) = 0x7f800000#32 := by decide
    unfold fresF
    dsimp only
    rw [e, show 0x7f800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide, hbig,
      ite_eq_right (by decide), ite_eq_left (by decide)]
    exact half_words.1
  · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits F32.ninf32) = 0xff800000#32 := by decide
    unfold fresF
    dsimp only
    rw [e, show 0xff800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide, hbig,
      ite_eq_right (by decide), ite_eq_right (by decide)]
    exact half_words.2
  · rcases Mathri.Special.Silu.zero_cases hx h0 with rfl | rfl
    · exact (zeros c).1
    · exact (zeros c).2

end Mathri.Special.Fresnel
