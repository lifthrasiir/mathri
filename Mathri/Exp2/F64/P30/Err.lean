/-
The fast path of `exp_p30`, `exp2_p30` and `exp10_p30` (`Mathri.Exp2.F64.P30.Fn`) is within `2^30` ulp
of `e^(x·L)`, `L = log b` (`p30F_spec`), with FMA or without. The polynomial takes `94·10^-9`
(`Mathri.Exp2.p30_cert`), and every rounding and the reduced argument together `2^-34`, against
`2^-23`: `madF_near` carries one crude bound through each step.
-/
module

public import Mathri.Exp2.F64.P30.Fn
public import Mathri.Exp2.F64.P30.Cert
public import Mathri.F64.EFT
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp2.F64.SchRed
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The rounding of `a·b + c`. -/
private theorem madF_err (f : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    {A B D : ℝ} (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hD : |val c| ≤ D) (h : A * B + D ≤ 2 ^ 20) :
    Fin64 (madF f a b c) ∧
      |val (madF f a b c) - (val a * val b + val c)| ≤ (A * B + D + 1) / 2 ^ 51 := by
  have hp := pm hA hB
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hP0 : 0 ≤ A * B := (abs_nonneg _).trans hp
  have big : (2 : ℝ) ^ 21 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη := η_le
  have n200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 := by norm_num
  have hs : |val a * val b + val c| ≤ A * B + D := (abs_add_le _ _).trans (add_le_add hp hD)
  cases f
  · have fm : Fin64 (a * b) := mul_fin fa fb (hp.trans (by linarith only [h, hD0, big]))
    have em := round_err (val a * val b)
    rw [← mul_val fm, u_val] at em
    have hm : |val (a * b)| ≤ A * B + (A * B + 1) / 2 ^ 52 := by
      have := abs_le_of_sub em; linarith only [this, hp, hη, n200, hP0]
    have hs' : |val (a * b) + val c| ≤ A * B + (A * B + 1) / 2 ^ 52 + D :=
      (abs_add_le _ _).trans (add_le_add hm hD)
    have fs : Fin64 (a * b + c) := add_fin fm fc (hs'.trans (by linarith only [h, hD0, big, hP0]))
    have es := round_err (val (a * b) + val c)
    rw [← add_val fs, u_val] at es
    refine ⟨fs, ?_⟩
    rw [show val (madF false a b c) - (val a * val b + val c) =
      (val (a * b + c) - (val (a * b) + val c)) + (val (a * b) - val a * val b) by unfold madF; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [es, em, hs', hp, hη, n200, hP0, hD0]
  · have fs : Fin64 (ExecFloat.Binary.fma a b c) :=
      fma_fin fa fb fc (hs.trans (by linarith only [h, big]))
    have es := round_err (val a * val b + val c)
    rw [← fma_val fs, u_val] at es
    refine ⟨fs, ?_⟩
    unfold madF
    linarith only [es, hs, hη, n200, hP0, hD0]

/-- `a·b + c` near `a0·b0 + c0`. -/
private theorem madF_near (f : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    {a0 b0 c0 A B D da db dc : ℝ} (e E : ℝ) (ha : |val a - a0| ≤ da) (hb : |val b - b0| ≤ db)
    (hc : |val c - c0| ≤ dc) (hA0 : |a0| ≤ A) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (hD : |val c| ≤ D) (h : A * B + D ≤ 2 ^ 20)
    (he : da * B + A * db + dc + (A * B + D + 1) / 2 ^ 51 ≤ e) (hE : A * B + D + (A * B + D + 1) / 2 ^ 51 ≤ E) :
    Fin64 (madF f a b c) ∧ |val (madF f a b c) - (a0 * b0 + c0)| ≤ e ∧ |val (madF f a b c)| ≤ E := by
  obtain ⟨fm, hm⟩ := madF_err f fa fb fc hA hB hD h
  refine ⟨fm, ?_, ?_⟩
  · have h1 := pm ha hB
    have h2 := pm hA0 hb
    rw [show val (madF f a b c) - (a0 * b0 + c0) = (val (madF f a b c) - (val a * val b + val c)) +
      ((val a - a0) * val b + a0 * (val b - b0)) + (val c - c0) by ring]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    have h3 := abs_add_le ((val a - a0) * val b) (a0 * (val b - b0))
    linarith only [h1, h2, h3, hm, hc, he]
  · have h1 := abs_le_of_sub hm
    have h2 := (abs_add_le (val a * val b) (val c)).trans (add_le_add (pm hA hB) hD)
    linarith only [h1, h2, hE]

/-- What the words of a program hold: `INV ≈ 1/Λ`, `Λ` and `Cᵢ ≈ bᵢ·L^i`. -/
structure P30Inst (V : P30Words) (Λ L H : ℝ) (inv l c1 c2 c3 c4 c5 : ℚ) : Prop where
  dec : (decodes V.wInv inv && decodes V.wL l && decodes V.wC1 c1 && decodes V.wC2 c2 &&
    decodes V.wC3 c3 && decodes V.wC4 c4 && decodes V.wC5 c5) = true
  bnd : |c1| ≤ 3 ∧ |c2| ≤ 3 ∧ |c3| ≤ 3 ∧ |c4| ≤ 3 ∧ |c5| ≤ 3
  Λ0 : 0 < Λ
  Λ1 : Λ ≤ 1
  prod : Λ * L = Real.log 2
  hl : |(l : ℝ) - Λ| ≤ 1 / 2 ^ 53
  hinv : |(inv : ℝ) - 1 / Λ| ≤ 1 / 2 ^ 42
  hH : H ≤ 1013
  hN : H * |(inv : ℝ)| ≤ 1013
  h1 : |(c1 : ℝ) - p30b1 * L| ≤ 1 / 2 ^ 46
  h2 : |(c2 : ℝ) - p30b2 * L ^ 2| ≤ 1 / 2 ^ 46
  h3 : |(c3 : ℝ) - p30b3 * L ^ 3| ≤ 1 / 2 ^ 46
  h4 : |(c4 : ℝ) - p30b4 * L ^ 4| ≤ 1 / 2 ^ 46
  h5 : |(c5 : ℝ) - p30b5 * L ^ 5| ≤ 1 / 2 ^ 46

/-- A coefficient, checked at both ends of an enclosure of `L`. -/
theorem p30_coef {c b lo hi : ℚ} {i : ℕ} {L : ℝ}
    (h : (decide (0 ≤ b) && decide (0 ≤ lo) && decide (|c - b * lo ^ i| ≤ 1 / 2 ^ 46) &&
      decide (|c - b * hi ^ i| ≤ 1 / 2 ^ 46)) = true) (h1 : (lo : ℝ) ≤ L) (h2 : L ≤ hi) :
    |(c : ℝ) - b * L ^ i| ≤ 1 / 2 ^ 46 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, hlo⟩, e1⟩, e2⟩ := h
  have e1' := (Rat.cast_le (K := ℝ)).2 e1
  have e2' := (Rat.cast_le (K := ℝ)).2 e2
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hlo' : (0 : ℝ) ≤ lo := by exact_mod_cast hlo
  push_cast at e1' e2'
  have p1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo' h1 i) hb'
  have p2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlo'.trans h1) h2 i) hb'
  rw [abs_le] at e1' e2' ⊢
  constructor <;> linarith only [e1'.2, e2'.1, p1, p2]

/-- The coefficients against those of `t = ζ·L`. -/
private theorem pol_near {L ζ b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 : ℝ} (hζ : |ζ| ≤ 1)
    (h1 : |c1 - b1 * L| ≤ 1 / 2 ^ 46) (h2 : |c2 - b2 * L ^ 2| ≤ 1 / 2 ^ 46)
    (h3 : |c3 - b3 * L ^ 3| ≤ 1 / 2 ^ 46) (h4 : |c4 - b4 * L ^ 4| ≤ 1 / 2 ^ 46)
    (h5 : |c5 - b5 * L ^ 5| ≤ 1 / 2 ^ 46) :
    |ζ * ζ * (ζ * ζ * (ζ * c5 + c4) + (ζ * c3 + c2)) + (ζ * c1 + 1) -
      (1 + b1 * (ζ * L) + b2 * (ζ * L) ^ 2 + b3 * (ζ * L) ^ 3 + b4 * (ζ * L) ^ 4 + b5 * (ζ * L) ^ 5)| ≤
      1 / 2 ^ 43 := by
  have p : ∀ i : ℕ, |ζ ^ i| ≤ 1 := fun i => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hζ
  have g1 := pm h1 (p 1)
  have g2 := pm h2 (p 2)
  have g3 := pm h3 (p 3)
  have g4 := pm h4 (p 4)
  have g5 := pm h5 (p 5)
  have e : ζ * ζ * (ζ * ζ * (ζ * c5 + c4) + (ζ * c3 + c2)) + (ζ * c1 + 1) -
      (1 + b1 * (ζ * L) + b2 * (ζ * L) ^ 2 + b3 * (ζ * L) ^ 3 + b4 * (ζ * L) ^ 4 + b5 * (ζ * L) ^ 5) =
      (c1 - b1 * L) * ζ ^ 1 + (c2 - b2 * L ^ 2) * ζ ^ 2 + (c3 - b3 * L ^ 3) * ζ ^ 3 +
        (c4 - b4 * L ^ 4) * ζ ^ 4 + (c5 - b5 * L ^ 5) * ζ ^ 5 := by ring
  rw [e]
  have a1 := abs_add_le ((c1 - b1 * L) * ζ ^ 1 + (c2 - b2 * L ^ 2) * ζ ^ 2 + (c3 - b3 * L ^ 3) * ζ ^ 3 +
        (c4 - b4 * L ^ 4) * ζ ^ 4) ((c5 - b5 * L ^ 5) * ζ ^ 5)
  have a2 := abs_add4 ((c1 - b1 * L) * ζ ^ 1) ((c2 - b2 * L ^ 2) * ζ ^ 2) ((c3 - b3 * L ^ 3) * ζ ^ 3)
        ((c4 - b4 * L ^ 4) * ζ ^ 4)
  linarith only [a1, a2, g1, g2, g3, g4, g5]

/-- The polynomial on a reduced argument within `2^-39` of `ζ`. -/
private theorem p30P_near (f : Bool) {V : P30Words} {Λ L H : ℝ} {inv l c1 c2 c3 c4 c5 : ℚ}
    (hI : P30Inst V Λ L H inv l c1 c2 c3 c4 c5) {z : Binary64} {ζ : ℝ} (fz : Fin64 z)
    (hz : |val z - ζ| ≤ 1 / 2 ^ 39) (hζ : |ζ| ≤ 501 / 1000) :
    Fin64 (p30P f V z) ∧ |val (p30P f V z) - p30Pol (ζ * L)| ≤ 1 / 2 ^ 34 := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩ := hdec
  obtain ⟨b1, b2, b3, b4, b5⟩ := hI.bnd
  have g : ∀ {c : ℚ}, |c| ≤ 3 → |(c : ℝ)| ≤ 3 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f0, v0⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have z0 : ∀ v : ℝ, |v - v| ≤ (0 : ℝ) := fun v => by rw [sub_self, abs_zero]
  have hza : |val z| ≤ 502 / 1000 := by
    have := abs_le_of_sub hz
    have n : (1 : ℝ) / 2 ^ 39 ≤ 1 / 1000 := by norm_num
    linarith only [this, hζ, n]
  have hζ' : |ζ| ≤ 502 / 1000 := hζ.trans (by norm_num)
  -- w = z²
  have fw : Fin64 (z * z) := mul_fin fz fz ((pm hza hza).trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
  have ew := round_err (val z * val z)
  rw [← mul_val fw, u_val] at ew
  have hη : η ≤ 1 / 2 ^ 60 := η_le.trans (by norm_num)
  have hzz := pm hza hza
  have hw : |val (z * z) - ζ * ζ| ≤ 1 / 2 ^ 38 := by
    have h1 := pm hz hza
    have h2 := pm hζ' hz
    rw [show val (z * z) - ζ * ζ = (val (z * z) - val z * val z) +
      ((val z - ζ) * val z + ζ * (val z - ζ)) by ring]
    have h3 := abs_add_le (val (z * z) - val z * val z) ((val z - ζ) * val z + ζ * (val z - ζ))
    have h4 := abs_add_le ((val z - ζ) * val z) (ζ * (val z - ζ))
    linarith only [h3, h4, ew, h1, h2, hη, hzz]
  have hwa0 : |ζ * ζ| ≤ 26 / 100 := (pm hζ' hζ').trans (by norm_num)
  have hwa : |val (z * z)| ≤ 26 / 100 := by
    have h1 := abs_le_of_sub ew
    linarith only [h1, hη, hzz]
  obtain ⟨g1, e1, a1⟩ := madF_near f fz f5 f4 (4 / 2 ^ 39) 5 hz (z0 _) (z0 _) hζ' hza (v5 ▸ g b5) (v4 ▸ g b4)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g2, e2, a2⟩ := madF_near f fz f3 f2 (4 / 2 ^ 39) 5 hz (z0 _) (z0 _) hζ' hza (v3 ▸ g b3) (v2 ▸ g b2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g3, e3, a3⟩ := madF_near f fz f1 f0 (4 / 2 ^ 39) 3 hz (z0 _) (z0 _) hζ' hza (v1 ▸ g b1)
    (show |val (d64 0x3ff0000000000000)| ≤ 1 by rw [show val (d64 0x3ff0000000000000) = _ from v0]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g4, e4, a4⟩ := madF_near f fw g1 g2 (16 / 2 ^ 39) 7 hw e1 e2 hwa0 hwa a1 a2
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g5, e5, -⟩ := madF_near f fw g4 g3 (31 / 2 ^ 39) 7 hw e4 e3 hwa0 hwa a4 a3
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨g5, ?_⟩
  rw [show val (d64 V.wC5) = _ from v5, show val (d64 V.wC4) = _ from v4, show val (d64 V.wC3) = _ from v3,
    show val (d64 V.wC2) = _ from v2, show val (d64 V.wC1) = _ from v1,
    show val (d64 0x3ff0000000000000) = _ from v0, Rat.cast_one] at e5
  have hP := pol_near (hζ.trans (by norm_num)) hI.h1 hI.h2 hI.h3 hI.h4 hI.h5
  have h := abs_add_le (val (p30P f V z) - (ζ * ζ * (ζ * ζ * (ζ * c5 + c4) + (ζ * c3 + c2)) + (ζ * c1 + 1)))
    (ζ * ζ * (ζ * ζ * (ζ * c5 + c4) + (ζ * c3 + c2)) + (ζ * c1 + 1) - p30Pol (ζ * L))
  rw [sub_add_sub_cancel] at h
  refine h.trans ((add_le_add e5 hP).trans (by norm_num))

/-- **The reduction**: `n` off the word of `s`, and `z` within `2^-39` of `x - n·Λ`. -/
private theorem p30_red (f : Bool) {V : P30Words} {Λ L H : ℝ} {inv l c1 c2 c3 c4 c5 : ℚ}
    (hI : P30Inst V Λ L H inv l c1 c2 c3 c4 c5) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ H) :
    ∃ n : ℤ, |(n : ℝ)| ≤ 1015 ∧ Fin64 (p30Z f V x) ∧ |val (p30Z f V x) - (val x - n * Λ)| ≤ 1 / 2 ^ 39 ∧
      |val x - n * Λ| ≤ Λ * (1 / 2 + 1 / 2 ^ 29) ∧
      (ExecFloat.Binary.toNatBits (p30S f V x) : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨d1, d2⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hdec
  obtain ⟨fi, vi⟩ := of_decodes d1
  obtain ⟨fl, vl⟩ := of_decodes d2
  obtain ⟨fS, vS⟩ := wSchS_spec
  have hΛ0 := hI.Λ0
  have hη : η ≤ 1 / 2 ^ 60 := η_le.trans (by norm_num)
  have hH0 : 0 ≤ H := (abs_nonneg _).trans hxa
  have hX : |val x| ≤ 1013 := hxa.trans hI.hH
  have hp : |val x * val (d64 V.wInv)| ≤ 1013 := by
    rw [show val (d64 V.wInv) = _ from vi]
    exact (pm hxa (le_refl _)).trans hI.hN
  have hq : |val x * val (d64 V.wInv) - val x / Λ| ≤ 1 / 2 ^ 31 := by
    rw [show val x * val (d64 V.wInv) - val x / Λ = val x * ((inv : ℝ) - 1 / Λ) by
      rw [show val (d64 V.wInv) = _ from vi]; ring]
    exact (pm hX hI.hinv).trans (by norm_num)
  -- the product before the shift, rounded without FMA
  obtain ⟨p, fs, hs, hpa, hpq⟩ : ∃ p : ℝ, Fin64 (p30S f V x) ∧
      val (p30S f V x) = Model.roundAt fmt (p + val (d64 wSchS)) ∧ |p| ≤ 1014 ∧
      |p - val x / Λ| ≤ 1 / 2 ^ 29 := by
    have big : ∀ p : ℝ, |p| ≤ 1014 → |p + val (d64 wSchS)| ≤ 2 ^ (1023 : ℤ) := fun p h => by
      rw [vS]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744),
        show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
      norm_num; linarith only [h]
    cases f
    · have fm : Fin64 (x * d64 V.wInv) := mul_fin hx fi (hp.trans (by
        rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
      have em := round_err (val x * val (d64 V.wInv))
      rw [← mul_val fm, u_val] at em
      have em' : |val (x * d64 V.wInv) - val x * val (d64 V.wInv)| ≤ 1 / 2 ^ 42 := by
        linarith only [em, hη, hp]
      have ha : |val (x * d64 V.wInv)| ≤ 1014 := by
        have := abs_le_of_sub em'; linarith only [this, hp]
      have fs : Fin64 (x * d64 V.wInv + d64 wSchS) := add_fin fm fS (big _ ha)
      refine ⟨_, fs, add_val fs, ha, ?_⟩
      have := abs_sub_le (val (x * d64 V.wInv)) (val x * val (d64 V.wInv)) (val x / Λ)
      linarith only [this, em', hq]
    · have fs : Fin64 (ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSchS)) :=
        fma_fin hx fi fS (big _ (hp.trans (by norm_num)))
      exact ⟨_, fs, fma_val fs, hp.trans (by norm_num), hq.trans (by norm_num)⟩
  obtain ⟨n, hn, hnp, fk, vk, hm⟩ := Mathri.Exp.stepS (b := 0) fs hs fS (by rw [vS]; norm_num)
    (by norm_num) hpa (by norm_num)
  have hn' : |(n : ℝ)| ≤ 1015 := hn.trans (by norm_num)
  have fk' : Fin64 (-(p30S f V x - d64 wSchS)) := neg_fin fk
  have vk' : val (-(p30S f V x - d64 wSchS)) = -n := by rw [val_neg fk, vk]
  have hla : |val (d64 V.wL)| ≤ 101 / 100 := by
    rw [show val (d64 V.wL) = _ from vl]
    have h := abs_le_of_sub hI.hl
    rw [abs_of_pos hΛ0] at h
    linarith only [h, hI.Λ1]
  obtain ⟨fz, ez⟩ := madF_err f fk' fl hx (A := 1015) (by rw [vk', abs_neg]; exact hn') hla hX (by norm_num)
  refine ⟨n, hn', fz, ?_, ?_, by rw [hm]; ring⟩
  · rw [vk', show val (d64 V.wL) = _ from vl] at ez
    have h1 := pm hn' hI.hl
    have h2 := abs_sub (val (p30Z f V x) - (-n * (l : ℝ) + val x)) (n * ((l : ℝ) - Λ))
    rw [show val (p30Z f V x) - (-n * (l : ℝ) + val x) - n * ((l : ℝ) - Λ) =
      val (p30Z f V x) - (val x - n * Λ) by ring] at h2
    refine h2.trans ((add_le_add ez h1).trans (by norm_num))
  · have e : val x - n * Λ = -(Λ * ((n : ℝ) - val x / Λ)) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hΛ0]
    refine mul_le_mul_of_nonneg_left ?_ hΛ0.le
    have := abs_sub_le (n : ℝ) p (val x / Λ)
    linarith only [this, hnp, hpq]

/-- The word `bits(s) <<< 52` of the exponent. -/
private theorem shl_word {w : ℕ} {n : ℤ} (h : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    BitVec.ofNat 64 w <<< 52 = BitVec.ofInt 64 (n * 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- **The fast path**: within `2^30` ulp of `e^(x·L)`. -/
theorem p30F_spec (f : Bool) {V : P30Words} {Λ L H : ℝ} {inv l c1 c2 c3 c4 c5 : ℚ}
    (hI : P30Inst V Λ L H inv l c1 c2 c3 c4 c5) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ H) :
    Fin64 (p30F f V x) ∧ |val (p30F f V x) - Real.exp (val x * L)| ≤
      2 ^ ((30 : ℕ) : ℤ) * ulp (Real.exp (val x * L)) := by
  obtain ⟨n, hn, fz, hz, hζ, hm⟩ := p30_red f hI hx hxa
  set ζ := val x - n * Λ with hζd
  have hΛ0 := hI.Λ0
  have hL2 := Real.log_two_lt_d9
  have hL1 := Real.log_two_gt_d9
  have hL0 : 0 < L := by
    have : 0 < Λ * L := by rw [hI.prod]; linarith only [hL1]
    exact pos_of_mul_pos_right this hΛ0.le
  have hζ1 : |ζ| ≤ 501 / 1000 := hζ.trans (by
    have := mul_le_mul_of_nonneg_right hI.Λ1 (by norm_num : (0 : ℝ) ≤ 1 / 2 + 1 / 2 ^ 29)
    linarith only [this])
  have ht : |ζ * L| ≤ 1733 / 5000 := by
    rw [abs_mul, abs_of_pos hL0]
    refine (mul_le_mul_of_nonneg_right hζ hL0.le).trans ?_
    rw [show Λ * (1 / 2 + 1 / 2 ^ 29) * L = Λ * L * (1 / 2 + 1 / 2 ^ 29) by ring, hI.prod]
    linarith only [hL2]
  obtain ⟨fp, hp⟩ := p30P_near f hI fz hz hζ1
  have hc := p30_cert ht
  set P := val (p30P f V (p30Z f V x))
  set G := Real.exp (ζ * L)
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have hG1 : 65 / 100 ≤ G := by
    have := Real.add_one_le_exp (ζ * L); linarith only [this, t1]
  have hG2 : G ≤ 2 := by
    have h1 := Real.abs_exp_sub_one_le (x := ζ * L) (ht.trans (by norm_num))
    have := (abs_le.1 h1).2
    linarith only [this, ht]
  have hPG : |P - G| ≤ 95 / 10 ^ 9 * G := by
    have := abs_sub_le P (p30Pol (ζ * L)) G
    linarith only [this, hp, hc, hG1]
  obtain ⟨p1, p2⟩ := abs_le.1 hPG
  have hP1 : 1 / 2 ≤ P := by linarith only [p1, hG1]
  have hP2 : P ≤ 3 := by linarith only [p2, hG2]
  have hnZ : |n| ≤ 1015 := by rw [← Int.cast_abs] at hn; exact_mod_cast hn
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  have hk0 := two_zpow_pos n
  have hy : Fin64 (p30F f V x) ∧ val (p30F f V x) = P * 2 ^ n := by
    unfold p30F
    rw [shl_word hm]
    refine scale_word fp n ?_ ?_ ?_
    · refine le_trans ?_ hP1
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (n - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 2 * 2 ^ n := by rw [zpow_sub₀ (by norm_num)]; ring
        _ ≤ P * 2 ^ n := mul_le_mul_of_nonneg_right hP1 hk0.le
    · calc P * 2 ^ n ≤ 3 * 2 ^ n := mul_le_mul_of_nonneg_right hP2 hk0.le
        _ < 2 ^ (n + 2) := by rw [zpow_add₀ (by norm_num)]; norm_num; linarith only [hk0]
        _ ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine ⟨hy.1, ?_⟩
  have hY : Real.exp (val x * L) = G * 2 ^ n := by
    have e : val x * L = ζ * L + n * Real.log 2 := by rw [hζd, ← hI.prod]; ring
    rw [e, Real.exp_add, ← Real.log_zpow, Real.exp_log hk0]
  have hu := ulp_ge (Real.exp (val x * L))
  rw [abs_of_pos (Real.exp_pos _), hY] at hu
  rw [hy.2, hY, ← sub_mul, abs_mul, abs_of_pos hk0]
  have hY0 : 0 < G * 2 ^ n := mul_pos (by linarith only [hG1]) hk0
  have h1 := mul_le_mul_of_nonneg_right hPG hk0.le
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [show (2 : ℝ) ^ ((30 : ℕ) : ℤ) = 2 ^ 30 by norm_num]
  linarith only [h1, hu, hY0]

end Mathri.Exp2
