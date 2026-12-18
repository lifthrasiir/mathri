/-
Horner's scheme on a list of binary64 coefficient words, with FMA (`Mathri.Expm1.emHor`) or
without (`emHorN`), against the polynomial of real targets `ts` (`hR`): when every word lies within
`2^-55` of its target and the targets are at most `1/3`, for `|x| ≤ 1/16` the polynomial stays
below `16/45` and the computed value within `3·2^-55` of it (`emHor_err`, `emHorN_err`).
-/
module

public import Mathri.Expm1.F64.Fn
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- One rounding, against a bound on the exact value. -/
theorem rnb {r z Z : ℝ} (h : |r - z| ≤ u * |z| + η) (hz : |z| ≤ Z) :
    |r - z| ≤ Z / 2 ^ 53 + 1 / 2 ^ 200 := by
  have h1 := weaken_η h
  have : 1 / 9007199254740992 * |z| ≤ Z / 2 ^ 53 := by
    rw [show Z / (2 : ℝ) ^ 53 = 1 / 9007199254740992 * Z by ring]
    exact mul_le_mul_of_nonneg_left hz (by norm_num)
  linarith only [h1, this]

/-- The polynomial of the targets at `x`, by Horner's scheme. -/
noncomputable def hR (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | [t] => t
  | t :: t' :: ts => t + x * hR x (t' :: ts)

/-- Every coefficient word finite, within `2^-55` of its target, and the targets at most `1/3`. -/
def CoefOK : List Nat → List ℝ → Prop
  | [], [] => True
  | c :: cs, t :: ts => (Fin64 (d64 c) ∧ |val (d64 c) - t| ≤ 1 / 2 ^ 55 ∧ |t| ≤ 1 / 3) ∧ CoefOK cs ts
  | _, _ => False

/-- **Horner's scheme with FMA.** -/
theorem emHor_err {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1 / 16) :
    ∀ (cs : List Nat) (ts : List ℝ), cs ≠ [] → CoefOK cs ts →
      Fin64 (emHor x cs) ∧ |val (emHor x cs) - hR (val x) ts| ≤ 3 / 2 ^ 55 ∧
        |hR (val x) ts| ≤ 16 / 45
  | [], _, h, _ => (h rfl).elim
  | [_], [], _, hc => hc.elim
  | [_], [_], _, hc => by
      obtain ⟨⟨f, e, b⟩, -⟩ := hc
      exact ⟨f, by simp only [emHor, hR]; linarith only [e], by simp only [hR]; linarith only [b]⟩
  | [_], _ :: _ :: _, _, hc => hc.2.elim
  | _ :: _ :: _, [], _, hc => hc.elim
  | _ :: _ :: _, [_], _, hc => hc.2.elim
  | c :: c' :: cs, t :: t' :: ts, _, hc => by
      obtain ⟨⟨fc, ec, bc⟩, hc'⟩ := hc
      obtain ⟨f1, e1, b1⟩ := emHor_err hx hx1 (c' :: cs) (t' :: ts) (by simp) hc'
      simp only [emHor, hR]
      set P := hR (val x) (t' :: ts)
      set q := val (emHor x (c' :: cs))
      have hq : |q| ≤ 16 / 45 + 3 / 2 ^ 55 := by
        have := abs_le_of_sub e1; linarith only [this, b1]
      have bc' : |val (d64 c)| ≤ 1 / 3 + 1 / 2 ^ 55 := by
        have := abs_le_of_sub ec; linarith only [this, bc]
      obtain ⟨g, e, -⟩ := rn_fma hx f1 fc hx1 hq bc' (by norm_num)
      have hxP : |val x * P| ≤ 1 / 16 * (16 / 45) := pm hx1 b1
      have hxe : |val x * (q - P)| ≤ 1 / 16 * (3 / 2 ^ 55) := pm hx1 e1
      have hxq : |val x * q| ≤ 1 / 16 * (16 / 45 + 3 / 2 ^ 55) := pm hx1 hq
      have hz : |val x * q + val (d64 c)| ≤ 16 / 45 + 1 / 2 ^ 54 := by
        refine (abs_add_le _ _).trans ?_; linarith only [hxq, bc']
      have e' := rnb e hz
      refine ⟨g, ?_, ?_⟩
      · have r : val (ExecFloat.Binary.fma x (emHor x (c' :: cs)) (d64 c)) - (t + val x * P) =
            (val (ExecFloat.Binary.fma x (emHor x (c' :: cs)) (d64 c)) - (val x * q + val (d64 c))) +
              (val (d64 c) - t) + val x * (q - P) := by ring
        rw [r]
        refine (abs_add_three _ _ _).trans ?_
        linarith only [e', ec, hxe]
      · refine (abs_add_le _ _).trans ?_
        linarith only [bc, hxP]

/-- **Horner's scheme without FMA.** -/
theorem emHorN_err {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1 / 16) :
    ∀ (cs : List Nat) (ts : List ℝ), cs ≠ [] → CoefOK cs ts →
      Fin64 (emHorN x cs) ∧ |val (emHorN x cs) - hR (val x) ts| ≤ 3 / 2 ^ 55 ∧
        |hR (val x) ts| ≤ 16 / 45
  | [], _, h, _ => (h rfl).elim
  | [_], [], _, hc => hc.elim
  | [_], [_], _, hc => by
      obtain ⟨⟨f, e, b⟩, -⟩ := hc
      exact ⟨f, by simp only [emHorN, hR]; linarith only [e], by simp only [hR]; linarith only [b]⟩
  | [_], _ :: _ :: _, _, hc => hc.2.elim
  | _ :: _ :: _, [], _, hc => hc.elim
  | _ :: _ :: _, [_], _, hc => hc.2.elim
  | c :: c' :: cs, t :: t' :: ts, _, hc => by
      obtain ⟨⟨fc, ec, bc⟩, hc'⟩ := hc
      obtain ⟨f1, e1, b1⟩ := emHorN_err hx hx1 (c' :: cs) (t' :: ts) (by simp) hc'
      simp only [emHorN, hR]
      set P := hR (val x) (t' :: ts)
      set q := val (emHorN x (c' :: cs))
      have hq : |q| ≤ 16 / 45 + 3 / 2 ^ 55 := by
        have := abs_le_of_sub e1; linarith only [this, b1]
      have bc' : |val (d64 c)| ≤ 1 / 3 + 1 / 2 ^ 55 := by
        have := abs_le_of_sub ec; linarith only [this, bc]
      obtain ⟨gm, em, -⟩ := rn_mul hx f1 hx1 hq (by norm_num)
      have hxP : |val x * P| ≤ 1 / 16 * (16 / 45) := pm hx1 b1
      have hxe : |val x * (q - P)| ≤ 1 / 16 * (3 / 2 ^ 55) := pm hx1 e1
      have hxq : |val x * q| ≤ 1 / 16 * (16 / 45 + 3 / 2 ^ 55) := pm hx1 hq
      have em' := rnb em hxq
      have hm : |val (x * emHorN x (c' :: cs))| ≤ 1 / 40 := by
        have := abs_le_of_sub em'; linarith only [this, hxq]
      obtain ⟨g, e, -⟩ := rn_add fc gm bc' hm (by norm_num)
      have hz : |val (d64 c) + val (x * emHorN x (c' :: cs))| ≤ 16 / 45 + 1 / 2 ^ 54 := by
        have r : val (d64 c) + val (x * emHorN x (c' :: cs)) =
            val (d64 c) + val x * q + (val (x * emHorN x (c' :: cs)) - val x * q) := by ring
        rw [r]
        refine (abs_add_three _ _ _).trans ?_
        linarith only [bc', hxq, em']
      have e' := rnb e hz
      refine ⟨g, ?_, ?_⟩
      · have r : val (d64 c + x * emHorN x (c' :: cs)) - (t + val x * P) =
            (val (d64 c + x * emHorN x (c' :: cs)) - (val (d64 c) + val (x * emHorN x (c' :: cs)))) +
              (val (x * emHorN x (c' :: cs)) - val x * q) + (val (d64 c) - t) + val x * (q - P) := by
          ring
        rw [r]
        refine (abs_add4 _ _ _ _).trans ?_
        linarith only [e', em', ec, hxe]
      · refine (abs_add_le _ _).trans ?_
        linarith only [bc, hxP]

/-! ## Estrin's scheme for `emCs` -/

/-- One FMA step `fma a b c` approximating `C + A * B`. -/
private theorem est_fma {a b c : Binary64} {A B C Ba Bb Bc ea eb ec : ℝ}
    (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hA : |A| ≤ Ba) (hB : |B| ≤ Bb) (hC : |C| ≤ Bc)
    (hea : |val a - A| ≤ ea) (heb : |val b - B| ≤ eb) (hec : |val c - C| ≤ ec)
    (hBa : Ba + ea ≤ 1) (hBb : Bb + eb ≤ 1) (hBc : Bc + ec ≤ 1) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (C + A * B)| ≤
        ((Ba + ea) * (Bb + eb) + (Bc + ec)) / 2 ^ 53 + 1 / 2 ^ 200 +
          ec + Ba * eb + (Bb + eb) * ea := by
  have ha : |val a| ≤ Ba + ea := by have := abs_le_of_sub hea; linarith only [this, hA]
  have hb : |val b| ≤ Bb + eb := by have := abs_le_of_sub heb; linarith only [this, hB]
  have hc : |val c| ≤ Bc + ec := by have := abs_le_of_sub hec; linarith only [this, hC]
  obtain ⟨g, e, -⟩ := rn_fma fa fb fc (ha.trans hBa) (hb.trans hBb) (hc.trans hBc) (by norm_num)
  have hab : |val a * val b| ≤ (Ba + ea) * (Bb + eb) := pm ha hb
  have hz : |val a * val b + val c| ≤ (Ba + ea) * (Bb + eb) + (Bc + ec) :=
    (abs_add_le _ _).trans (add_le_add hab hc)
  have e' := rnb e hz
  have hd : val (ExecFloat.Binary.fma a b c) - (C + A * B) =
      (val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)) + (val c - C) +
        A * (val b - B) + val b * (val a - A) := by ring
  have h1 : |A * (val b - B)| ≤ Ba * eb := pm hA heb
  have h2 : |val b * (val a - A)| ≤ (Bb + eb) * ea := pm hb hea
  refine ⟨g, ?_⟩
  rw [hd]
  have := abs_add4 (val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)) (val c - C)
    (A * (val b - B)) (val b * (val a - A))
  linarith only [this, e', hec, h1, h2]

/-- One FMA-free step `c + a * b` approximating `C + A * B`. -/
private theorem est_nofma {a b c : Binary64} {A B C Ba Bb Bc ea eb ec : ℝ}
    (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hA : |A| ≤ Ba) (hB : |B| ≤ Bb) (hC : |C| ≤ Bc)
    (hea : |val a - A| ≤ ea) (heb : |val b - B| ≤ eb) (hec : |val c - C| ≤ ec)
    (hBa : Ba + ea ≤ 1) (hBb : Bb + eb ≤ 1) (hBc : Bc + ec ≤ 1) :
    Fin64 (c + a * b) ∧
      |val (c + a * b) - (C + A * B)| ≤
        (2 * (Ba + ea) * (Bb + eb) + (Bc + ec) + 1 / 2 ^ 200) / 2 ^ 53 +
          (Ba + ea) * (Bb + eb) / 2 ^ 53 + 2 / 2 ^ 200 +
          ec + Ba * eb + (Bb + eb) * ea := by
  have ha : |val a| ≤ Ba + ea := by have := abs_le_of_sub hea; linarith only [this, hA]
  have hb : |val b| ≤ Bb + eb := by have := abs_le_of_sub heb; linarith only [this, hB]
  have hc : |val c| ≤ Bc + ec := by have := abs_le_of_sub hec; linarith only [this, hC]
  obtain ⟨gm, em, -⟩ := rn_mul fa fb (ha.trans hBa) (hb.trans hBb) (by norm_num)
  have hab : |val a * val b| ≤ (Ba + ea) * (Bb + eb) := pm ha hb
  have em' := rnb em hab
  have hm : |val (a * b)| ≤ (Ba + ea) * (Bb + eb) + (Ba + ea) * (Bb + eb) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em'; linarith only [this, hab]
  have hm1 : |val (a * b)| ≤ 2 := by
    have h0a : 0 ≤ Ba + ea := (abs_nonneg _).trans ha
    have h0b : 0 ≤ Bb + eb := (abs_nonneg _).trans hb
    have hmul : (Ba + ea) * (Bb + eb) ≤ 1 := by nlinarith only [h0a, h0b, hBa, hBb]
    linarith only [hm, hmul]
  obtain ⟨g, e, -⟩ := rn_add fc gm (hc.trans hBc) hm1 (by norm_num)
  have hz : |val c + val (a * b)| ≤ 2 * (Ba + ea) * (Bb + eb) + (Bc + ec) + 1 / 2 ^ 200 := by
    have h0a : 0 ≤ Ba + ea := (abs_nonneg _).trans ha
    have h0b : 0 ≤ Bb + eb := (abs_nonneg _).trans hb
    have hmul : 0 ≤ (Ba + ea) * (Bb + eb) := mul_nonneg h0a h0b
    refine (abs_add_le _ _).trans ?_
    linarith only [hc, hm, hmul]
  have e' := rnb e hz
  have hd : val (c + a * b) - (C + A * B) =
      (val (c + a * b) - (val c + val (a * b))) + (val (a * b) - val a * val b) +
        (val c - C) + (A * (val b - B) + val b * (val a - A)) := by ring
  have h1 : |A * (val b - B)| ≤ Ba * eb := pm hA heb
  have h2 : |val b * (val a - A)| ≤ (Bb + eb) * ea := pm hb hea
  refine ⟨g, ?_⟩
  rw [hd]
  have h4 := abs_add4 (val (c + a * b) - (val c + val (a * b))) (val (a * b) - val a * val b)
    (val c - C) (A * (val b - B) + val b * (val a - A))
  have h3 := abs_add_le (A * (val b - B)) (val b * (val a - A))
  linarith only [h4, h3, e', em', hec, h1, h2]

/-- Exact algebraic identity between Estrin's grouping and `hR X ts` for 10 terms. -/
private theorem est_alg (X t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : ℝ) :
    t0 + X * ((t1 + X * t2 + X ^ 2 * (t3 + X * t4)) +
      X ^ 4 * ((t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9))) =
      hR X [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9] := by
  simp only [hR]; ring

/-- Bounds on `|hR X ts|` for `emTs`-bounded targets. -/
private theorem hR10_bound {X t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : ℝ} (hX : |X| ≤ 1 / 16)
    (ht0 : |t0| ≤ 1 / 3) (ht1 : |t1| ≤ 1 / 12) (ht2 : |t2| ≤ 1 / 60) (ht3 : |t3| ≤ 1 / 360)
    (ht4 : |t4| ≤ 1 / 2520) (ht5 : |t5| ≤ 1 / 20160) (ht6 : |t6| ≤ 1 / 181440)
    (ht7 : |t7| ≤ 1 / 1814400) (ht8 : |t8| ≤ 1 / 19958400) (ht9 : |t9| ≤ 1 / 239500800) :
    |hR X [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]| ≤ 16 / 45 := by
  have hX2 : |X ^ 2| ≤ 1 / 256 := by rw [abs_pow]; nlinarith only [hX, abs_nonneg X]
  have hX4 : |X ^ 4| ≤ 1 / 65536 := by
    rw [abs_pow, show |X| ^ 4 = (|X| ^ 2) ^ 2 by ring]
    have : |X| ^ 2 ≤ 1 / 256 := by nlinarith only [hX, abs_nonneg X]
    nlinarith only [this, sq_nonneg |X|]
  rw [← est_alg]
  have hp12 : |t1 + X * t2| ≤ 1 / 10 := by
    have := pm hX ht2; exact (abs_add_le _ _).trans (by linarith only [ht1, this])
  have hp34 : |t3 + X * t4| ≤ 1 / 300 := by
    have := pm hX ht4; exact (abs_add_le _ _).trans (by linarith only [ht3, this])
  have hp56 : |t5 + X * t6| ≤ 1 / 18000 := by
    have := pm hX ht6; exact (abs_add_le _ _).trans (by linarith only [ht5, this])
  have hp78 : |t7 + X * t8| ≤ 1 / 1000000 := by
    have := pm hX ht8; exact (abs_add_le _ _).trans (by linarith only [ht7, this])
  have hp789 : |(t7 + X * t8) + X ^ 2 * t9| ≤ 1 / 900000 := by
    have := pm hX2 ht9; exact (abs_add_le _ _).trans (by linarith only [hp78, this])
  have hq0 : |(t1 + X * t2) + X ^ 2 * (t3 + X * t4)| ≤ 1 / 9 := by
    have := pm hX2 hp34; exact (abs_add_le _ _).trans (by linarith only [hp12, this])
  have hq1 : |(t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9)| ≤ 1 / 16000 := by
    have := pm hX2 hp789; exact (abs_add_le _ _).trans (by linarith only [hp56, this])
  have hp1 : |((t1 + X * t2) + X ^ 2 * (t3 + X * t4)) +
      X ^ 4 * ((t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9))| ≤ 1 / 8 := by
    have := pm hX4 hq1; exact (abs_add_le _ _).trans (by linarith only [hq0, this])
  have := pm hX hp1
  exact (abs_add_le _ _).trans (by linarith only [ht0, this])

/-- **Estrin's scheme with FMA on `emCs`.** -/
theorem emEst_err {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1 / 16)
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : ℝ}
    (hc : CoefOK emCs [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9])
    (ht0 : |t0| ≤ 1 / 3) (ht1 : |t1| ≤ 1 / 12) (ht2 : |t2| ≤ 1 / 60) (ht3 : |t3| ≤ 1 / 360)
    (ht4 : |t4| ≤ 1 / 2520) (ht5 : |t5| ≤ 1 / 20160) (ht6 : |t6| ≤ 1 / 181440)
    (ht7 : |t7| ≤ 1 / 1814400) (ht8 : |t8| ≤ 1 / 19958400) (ht9 : |t9| ≤ 1 / 239500800) :
    Fin64 (emEst x) ∧ |val (emEst x) - hR (val x) [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]| ≤ 3 / 2 ^ 55 ∧
      |hR (val x) [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]| ≤ 16 / 45 := by
  obtain ⟨⟨f0, e0, _⟩, ⟨f1, e1, _⟩, ⟨f2, e2, _⟩, ⟨f3, e3, _⟩, ⟨f4, e4, _⟩,
    ⟨f5, e5, _⟩, ⟨f6, e6, _⟩, ⟨f7, e7, _⟩, ⟨f8, e8, _⟩, ⟨f9, e9, _⟩, -⟩ := hc
  set X := val x
  have hX0 : |val x - X| ≤ 0 := by rw [sub_self, abs_zero]
  have hX2b : |X ^ 2| ≤ 1 / 256 := by rw [abs_pow]; nlinarith only [hx1, abs_nonneg X]
  have hX4b : |X ^ 4| ≤ 1 / 65536 := by
    rw [abs_pow, show |X| ^ 4 = (|X| ^ 2) ^ 2 by ring]
    have : |X| ^ 2 ≤ 1 / 256 := by nlinarith only [hx1, abs_nonneg X]
    nlinarith only [this, sq_nonneg |X|]
  obtain ⟨fx2, ex2, -⟩ := rn_mul hx hx hx1 hx1 (by norm_num)
  have ex2' : |val (x * x) - X ^ 2| ≤ 1 / 2 ^ 60 := by
    have := rnb ex2 (show |val x * val x| ≤ 1 / 256 by rw [← sq]; exact hX2b)
    rw [sq]; linarith only [this]
  have hx2a : |val (x * x)| ≤ 1 / 256 + 1 / 2 ^ 60 := by
    have := abs_le_of_sub ex2'; linarith only [this, hX2b]
  obtain ⟨fx4, ex4, -⟩ := rn_mul fx2 fx2 hx2a hx2a (by norm_num)
  have ex4' : |val (x * x * (x * x)) - X ^ 4| ≤ 1 / 2 ^ 66 := by
    have hm : |val (x * x) * val (x * x)| ≤ (1 / 256 + 1 / 2 ^ 60) ^ 2 := by
      rw [sq]; exact pm hx2a hx2a
    have e4r := rnb ex4 hm
    have hdiff : val (x * x * (x * x)) - X ^ 4 =
        (val (x * x * (x * x)) - val (x * x) * val (x * x)) +
          (val (x * x) - X ^ 2) * (val (x * x) + X ^ 2) := by ring
    have hsum : |val (x * x) + X ^ 2| ≤ 1 / 128 + 1 / 2 ^ 60 :=
      (abs_add_le _ _).trans (by linarith only [hx2a, hX2b])
    have hp := pm ex2' hsum
    rw [hdiff]; exact (abs_add_le _ _).trans (by linarith only [e4r, hp])
  -- Pairwise FMA steps
  obtain ⟨fp12, ep12⟩ := est_fma hx f2 f1 hx1 ht2 ht1 hX0 e2 e1 (by norm_num) (by norm_num) (by norm_num)
  have ep12' : |val (ExecFloat.Binary.fma x (d64 0x3f91111111111111) (d64 0x3fb5555555555555)) -
      (t1 + X * t2)| ≤ 15 / 10 / 2 ^ 55 := by linarith only [ep12]
  have hp12 : |t1 + X * t2| ≤ 1 / 10 := by
    have := pm hx1 ht2; exact (abs_add_le _ _).trans (by linarith only [ht1, this])
  obtain ⟨fp34, ep34⟩ := est_fma hx f4 f3 hx1 ht4 ht3 hX0 e4 e3 (by norm_num) (by norm_num) (by norm_num)
  have ep34' : |val (ExecFloat.Binary.fma x (d64 0x3f3a01a01a01a01a) (d64 0x3f66c16c16c16c17)) -
      (t3 + X * t4)| ≤ 12 / 10 / 2 ^ 55 := by linarith only [ep34]
  have hp34 : |t3 + X * t4| ≤ 1 / 300 := by
    have := pm hx1 ht4; exact (abs_add_le _ _).trans (by linarith only [ht3, this])
  obtain ⟨fp56, ep56⟩ := est_fma hx f6 f5 hx1 ht6 ht5 hX0 e6 e5 (by norm_num) (by norm_num) (by norm_num)
  have ep56' : |val (ExecFloat.Binary.fma x (d64 0x3ed71de3a556c734) (d64 0x3f0a01a01a01a01a)) -
      (t5 + X * t6)| ≤ 12 / 10 / 2 ^ 55 := by linarith only [ep56]
  have hp56 : |t5 + X * t6| ≤ 1 / 18000 := by
    have := pm hx1 ht6; exact (abs_add_le _ _).trans (by linarith only [ht5, this])
  obtain ⟨fp78, ep78⟩ := est_fma hx f8 f7 hx1 ht8 ht7 hX0 e8 e7 (by norm_num) (by norm_num) (by norm_num)
  have ep78' : |val (ExecFloat.Binary.fma x (d64 0x3e6ae64567f544e4) (d64 0x3ea27e4fb7789f5c)) -
      (t7 + X * t8)| ≤ 12 / 10 / 2 ^ 55 := by linarith only [ep78]
  have hp78 : |t7 + X * t8| ≤ 1 / 1000000 := by
    have := pm hx1 ht8; exact (abs_add_le _ _).trans (by linarith only [ht7, this])
  -- Tree steps
  obtain ⟨fp789, ep789⟩ := est_fma fx2 f9 fp78 hX2b ht9 hp78 ex2' e9 ep78' (by norm_num) (by norm_num) (by norm_num)
  have ep789' : |val (ExecFloat.Binary.fma (x * x) (d64 0x3e31eed8eff8d898)
      (ExecFloat.Binary.fma x (d64 0x3e6ae64567f544e4) (d64 0x3ea27e4fb7789f5c))) -
      ((t7 + X * t8) + X ^ 2 * t9)| ≤ 13 / 10 / 2 ^ 55 := by linarith only [ep789]
  have hp789 : |(t7 + X * t8) + X ^ 2 * t9| ≤ 1 / 900000 := by
    have := pm hX2b ht9; exact (abs_add_le _ _).trans (by linarith only [hp78, this])
  obtain ⟨fq0, eq0⟩ := est_fma fx2 fp34 fp12 hX2b hp34 hp12 ex2' ep34' ep12' (by norm_num) (by norm_num) (by norm_num)
  have eq0' : |val (ExecFloat.Binary.fma (x * x)
      (ExecFloat.Binary.fma x (d64 0x3f3a01a01a01a01a) (d64 0x3f66c16c16c16c17))
      (ExecFloat.Binary.fma x (d64 0x3f91111111111111) (d64 0x3fb5555555555555))) -
      ((t1 + X * t2) + X ^ 2 * (t3 + X * t4))| ≤ 20 / 10 / 2 ^ 55 := by linarith only [eq0]
  have hq0 : |(t1 + X * t2) + X ^ 2 * (t3 + X * t4)| ≤ 1 / 9 := by
    have := pm hX2b hp34; exact (abs_add_le _ _).trans (by linarith only [hp12, this])
  obtain ⟨fq1, eq1⟩ := est_fma fx2 fp789 fp56 hX2b hp789 hp56 ex2' ep789' ep56' (by norm_num) (by norm_num) (by norm_num)
  have eq1' : |val (ExecFloat.Binary.fma (x * x)
      (ExecFloat.Binary.fma (x * x) (d64 0x3e31eed8eff8d898)
        (ExecFloat.Binary.fma x (d64 0x3e6ae64567f544e4) (d64 0x3ea27e4fb7789f5c)))
      (ExecFloat.Binary.fma x (d64 0x3ed71de3a556c734) (d64 0x3f0a01a01a01a01a))) -
      ((t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9))| ≤ 13 / 10 / 2 ^ 55 := by linarith only [eq1]
  have hq1 : |(t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9)| ≤ 1 / 16000 := by
    have := pm hX2b hp789; exact (abs_add_le _ _).trans (by linarith only [hp56, this])
  obtain ⟨fp1, ep1⟩ := est_fma fx4 fq1 fq0 hX4b hq1 hq0 ex4' eq1' eq0' (by norm_num) (by norm_num) (by norm_num)
  have ep1' : |val (ExecFloat.Binary.fma (x * x * (x * x))
      (ExecFloat.Binary.fma (x * x)
        (ExecFloat.Binary.fma (x * x) (d64 0x3e31eed8eff8d898)
          (ExecFloat.Binary.fma x (d64 0x3e6ae64567f544e4) (d64 0x3ea27e4fb7789f5c)))
        (ExecFloat.Binary.fma x (d64 0x3ed71de3a556c734) (d64 0x3f0a01a01a01a01a)))
      (ExecFloat.Binary.fma (x * x)
        (ExecFloat.Binary.fma x (d64 0x3f3a01a01a01a01a) (d64 0x3f66c16c16c16c17))
        (ExecFloat.Binary.fma x (d64 0x3f91111111111111) (d64 0x3fb5555555555555)))) -
      (((t1 + X * t2) + X ^ 2 * (t3 + X * t4)) +
        X ^ 4 * ((t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9)))| ≤ 25 / 10 / 2 ^ 55 := by
    linarith only [ep1]
  have hp1 : |((t1 + X * t2) + X ^ 2 * (t3 + X * t4)) +
      X ^ 4 * ((t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9))| ≤ 1 / 8 := by
    have := pm hX4b hq1; exact (abs_add_le _ _).trans (by linarith only [hq0, this])
  obtain ⟨fres, eres⟩ := est_fma hx fp1 f0 hx1 hp1 ht0 hX0 ep1' e0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fres, ?_, hR10_bound hx1 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9⟩
  rw [← est_alg]
  change |val (ExecFloat.Binary.fma x _ (d64 0x3fd5555555555555)) - _| ≤ _
  linarith only [eres]

/-- **Estrin's scheme without FMA on `emCs`.** -/
theorem emEstN_err {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1 / 16)
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : ℝ}
    (hc : CoefOK emCs [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9])
    (ht0 : |t0| ≤ 1 / 3) (ht1 : |t1| ≤ 1 / 12) (ht2 : |t2| ≤ 1 / 60) (ht3 : |t3| ≤ 1 / 360)
    (ht4 : |t4| ≤ 1 / 2520) (ht5 : |t5| ≤ 1 / 20160) (ht6 : |t6| ≤ 1 / 181440)
    (ht7 : |t7| ≤ 1 / 1814400) (ht8 : |t8| ≤ 1 / 19958400) (ht9 : |t9| ≤ 1 / 239500800) :
    Fin64 (emEstN x) ∧ |val (emEstN x) - hR (val x) [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]| ≤ 3 / 2 ^ 55 ∧
      |hR (val x) [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]| ≤ 16 / 45 := by
  obtain ⟨⟨f0, e0, _⟩, ⟨f1, e1, _⟩, ⟨f2, e2, _⟩, ⟨f3, e3, _⟩, ⟨f4, e4, _⟩,
    ⟨f5, e5, _⟩, ⟨f6, e6, _⟩, ⟨f7, e7, _⟩, ⟨f8, e8, _⟩, ⟨f9, e9, _⟩, -⟩ := hc
  set X := val x
  have hX0 : |val x - X| ≤ 0 := by rw [sub_self, abs_zero]
  have hX2b : |X ^ 2| ≤ 1 / 256 := by rw [abs_pow]; nlinarith only [hx1, abs_nonneg X]
  have hX4b : |X ^ 4| ≤ 1 / 65536 := by
    rw [abs_pow, show |X| ^ 4 = (|X| ^ 2) ^ 2 by ring]
    have : |X| ^ 2 ≤ 1 / 256 := by nlinarith only [hx1, abs_nonneg X]
    nlinarith only [this, sq_nonneg |X|]
  obtain ⟨fx2, ex2, -⟩ := rn_mul hx hx hx1 hx1 (by norm_num)
  have ex2' : |val (x * x) - X ^ 2| ≤ 1 / 2 ^ 60 := by
    have := rnb ex2 (show |val x * val x| ≤ 1 / 256 by rw [← sq]; exact hX2b)
    rw [sq]; linarith only [this]
  have hx2a : |val (x * x)| ≤ 1 / 256 + 1 / 2 ^ 60 := by
    have := abs_le_of_sub ex2'; linarith only [this, hX2b]
  obtain ⟨fx4, ex4, -⟩ := rn_mul fx2 fx2 hx2a hx2a (by norm_num)
  have ex4' : |val (x * x * (x * x)) - X ^ 4| ≤ 1 / 2 ^ 66 := by
    have hm : |val (x * x) * val (x * x)| ≤ (1 / 256 + 1 / 2 ^ 60) ^ 2 := by
      rw [sq]; exact pm hx2a hx2a
    have e4r := rnb ex4 hm
    have hdiff : val (x * x * (x * x)) - X ^ 4 =
        (val (x * x * (x * x)) - val (x * x) * val (x * x)) +
          (val (x * x) - X ^ 2) * (val (x * x) + X ^ 2) := by ring
    have hsum : |val (x * x) + X ^ 2| ≤ 1 / 128 + 1 / 2 ^ 60 :=
      (abs_add_le _ _).trans (by linarith only [hx2a, hX2b])
    have hp := pm ex2' hsum
    rw [hdiff]; exact (abs_add_le _ _).trans (by linarith only [e4r, hp])
  obtain ⟨fp12, ep12⟩ := est_nofma hx f2 f1 hx1 ht2 ht1 hX0 e2 e1 (by norm_num) (by norm_num) (by norm_num)
  have ep12' : |val (d64 0x3fb5555555555555 + x * d64 0x3f91111111111111) -
      (t1 + X * t2)| ≤ 16 / 10 / 2 ^ 55 := by linarith only [ep12]
  have hp12 : |t1 + X * t2| ≤ 1 / 10 := by
    have := pm hx1 ht2; exact (abs_add_le _ _).trans (by linarith only [ht1, this])
  obtain ⟨fp34, ep34⟩ := est_nofma hx f4 f3 hx1 ht4 ht3 hX0 e4 e3 (by norm_num) (by norm_num) (by norm_num)
  have ep34' : |val (d64 0x3f66c16c16c16c17 + x * d64 0x3f3a01a01a01a01a) -
      (t3 + X * t4)| ≤ 12 / 10 / 2 ^ 55 := by linarith only [ep34]
  have hp34 : |t3 + X * t4| ≤ 1 / 300 := by
    have := pm hx1 ht4; exact (abs_add_le _ _).trans (by linarith only [ht3, this])
  obtain ⟨fp56, ep56⟩ := est_nofma hx f6 f5 hx1 ht6 ht5 hX0 e6 e5 (by norm_num) (by norm_num) (by norm_num)
  have ep56' : |val (d64 0x3f0a01a01a01a01a + x * d64 0x3ed71de3a556c734) -
      (t5 + X * t6)| ≤ 12 / 10 / 2 ^ 55 := by linarith only [ep56]
  have hp56 : |t5 + X * t6| ≤ 1 / 18000 := by
    have := pm hx1 ht6; exact (abs_add_le _ _).trans (by linarith only [ht5, this])
  obtain ⟨fp78, ep78⟩ := est_nofma hx f8 f7 hx1 ht8 ht7 hX0 e8 e7 (by norm_num) (by norm_num) (by norm_num)
  have ep78' : |val (d64 0x3ea27e4fb7789f5c + x * d64 0x3e6ae64567f544e4) -
      (t7 + X * t8)| ≤ 12 / 10 / 2 ^ 55 := by linarith only [ep78]
  have hp78 : |t7 + X * t8| ≤ 1 / 1000000 := by
    have := pm hx1 ht8; exact (abs_add_le _ _).trans (by linarith only [ht7, this])
  obtain ⟨fp789, ep789⟩ := est_nofma fx2 f9 fp78 hX2b ht9 hp78 ex2' e9 ep78' (by norm_num) (by norm_num) (by norm_num)
  have ep789' : |val ((d64 0x3ea27e4fb7789f5c + x * d64 0x3e6ae64567f544e4) +
      (x * x) * d64 0x3e31eed8eff8d898) - ((t7 + X * t8) + X ^ 2 * t9)| ≤ 13 / 10 / 2 ^ 55 := by
    linarith only [ep789]
  have hp789 : |(t7 + X * t8) + X ^ 2 * t9| ≤ 1 / 900000 := by
    have := pm hX2b ht9; exact (abs_add_le _ _).trans (by linarith only [hp78, this])
  obtain ⟨fq0, eq0⟩ := est_nofma fx2 fp34 fp12 hX2b hp34 hp12 ex2' ep34' ep12' (by norm_num) (by norm_num) (by norm_num)
  have eq0' : |val ((d64 0x3fb5555555555555 + x * d64 0x3f91111111111111) +
      (x * x) * (d64 0x3f66c16c16c16c17 + x * d64 0x3f3a01a01a01a01a)) -
      ((t1 + X * t2) + X ^ 2 * (t3 + X * t4))| ≤ 21 / 10 / 2 ^ 55 := by linarith only [eq0]
  have hq0 : |(t1 + X * t2) + X ^ 2 * (t3 + X * t4)| ≤ 1 / 9 := by
    have := pm hX2b hp34; exact (abs_add_le _ _).trans (by linarith only [hp12, this])
  obtain ⟨fq1, eq1⟩ := est_nofma fx2 fp789 fp56 hX2b hp789 hp56 ex2' ep789' ep56' (by norm_num) (by norm_num) (by norm_num)
  have eq1' : |val ((d64 0x3f0a01a01a01a01a + x * d64 0x3ed71de3a556c734) +
      (x * x) * ((d64 0x3ea27e4fb7789f5c + x * d64 0x3e6ae64567f544e4) +
        (x * x) * d64 0x3e31eed8eff8d898)) -
      ((t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9))| ≤ 13 / 10 / 2 ^ 55 := by linarith only [eq1]
  have hq1 : |(t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9)| ≤ 1 / 16000 := by
    have := pm hX2b hp789; exact (abs_add_le _ _).trans (by linarith only [hp56, this])
  obtain ⟨fp1, ep1⟩ := est_nofma fx4 fq1 fq0 hX4b hq1 hq0 ex4' eq1' eq0' (by norm_num) (by norm_num) (by norm_num)
  have ep1' : |val (((d64 0x3fb5555555555555 + x * d64 0x3f91111111111111) +
        (x * x) * (d64 0x3f66c16c16c16c17 + x * d64 0x3f3a01a01a01a01a)) +
      (x * x * (x * x)) * ((d64 0x3f0a01a01a01a01a + x * d64 0x3ed71de3a556c734) +
        (x * x) * ((d64 0x3ea27e4fb7789f5c + x * d64 0x3e6ae64567f544e4) +
          (x * x) * d64 0x3e31eed8eff8d898))) -
      (((t1 + X * t2) + X ^ 2 * (t3 + X * t4)) +
        X ^ 4 * ((t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9)))| ≤ 26 / 10 / 2 ^ 55 := by
    linarith only [ep1]
  have hp1 : |((t1 + X * t2) + X ^ 2 * (t3 + X * t4)) +
      X ^ 4 * ((t5 + X * t6) + X ^ 2 * ((t7 + X * t8) + X ^ 2 * t9))| ≤ 1 / 8 := by
    have := pm hX4b hq1; exact (abs_add_le _ _).trans (by linarith only [hq0, this])
  obtain ⟨fres, eres⟩ := est_nofma hx fp1 f0 hx1 hp1 ht0 hX0 ep1' e0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fres, ?_, hR10_bound hx1 ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9⟩
  rw [← est_alg]
  change |val (d64 0x3fd5555555555555 + x * _) - _| ≤ _
  linarith only [eres]

end Mathri.Expm1
