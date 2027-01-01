/-
The kernel of `sinmx` of every rounding mode (`Mathri.Special.Sinmx.F64.anyHL`) against `sin x - x`:
`h + l` is within `(1/2^54 - 1/2^60)·|sin x - x|` for `2^-300 ≤ |x| ≤ 2` (`anyHL_near`), so that `anyK` is
faithful in the directed modes (`anyK_spec`).
-/
module

public import Mathri.Special.Sinmx.F64.AnyMode.Ker
public import Mathri.Special.Sinmx.Spec
import Mathri.Special.Sinmx.F64.Bound
import Mathri.Special.Sinmx.Real
import Mathri.F64.MulAddM
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Sign
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Sinmx.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Sinmx.Data

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

private theorem coef {w : ℕ} {q : ℚ} (h : decodes w q = true) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := of_decodes h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  exact_mod_cast hB

/-- The roundings of `polyQ`. -/
private theorem anyQ_err (m : Mode) {z z2 : Binary64} (fz : Fin64 z) (f2 : Fin64 z2) (bz : |val z| ≤ 4001 / 1000)
    (h2 : |val z2 - val z * val z| ≤ 1 / 2 ^ 47) :
    Fin64 (anyQ m z z2) ∧ |val (anyQ m z z2) - polyQ (val z)| ≤ 1 / 2 ^ 52 * (25 / 100000) := by
  obtain ⟨f0, e0, b0⟩ := coef qQ0_ok (1985 / 10 ^ 7) (by unfold qQ0; norm_num [abs_le])
  obtain ⟨f1, e1, b1⟩ := coef qQ1_ok (28 / 10 ^ 7) (by unfold qQ1; norm_num [abs_le])
  obtain ⟨f2', e2, b2⟩ := coef qQ2_ok (3 / 10 ^ 8) (by unfold qQ2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef qQ3_ok (2 / 10 ^ 10) (by unfold qQ3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef qQ4_ok (1 / 10 ^ 12) (by unfold qQ4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef qQ5_ok (1 / 10 ^ 14) (by unfold qQ5; norm_num [abs_le])
  obtain ⟨f6, e6, b6⟩ := coef qQ6_ok (1 / 10 ^ 16) (by unfold qQ6; norm_num [abs_le])
  obtain ⟨f7, e7, b7⟩ := coef qQ7_ok (1 / 10 ^ 18) (by unfold qQ7; norm_num [abs_le])
  push_cast at b0 b1 b2 b3 b4 b5 b6 b7
  have ez : |val z - val z| ≤ 0 := by rw [sub_self, abs_zero]
  have k2 : |val z * val z| ≤ 17 := (pm bz bz).trans (by norm_num)
  have ma : ∀ a b c : Binary64, maM m true a b c = ExecFloat.Binary.fma a b c m := fun _ _ _ => rfl
  unfold anyQ
  obtain ⟨p3, q3⟩ := maME m true f3 fz f2' e3 ez e2 b3 bz b2 (by norm_num)
  have r3 := (abs_add_le _ _).trans (add_le_add (pm b3 bz) b2)
  obtain ⟨p5, q5⟩ := maME m true f5 fz f4 e5 ez e4 b5 bz b4 (by norm_num)
  have r5 := (abs_add_le _ _).trans (add_le_add (pm b5 bz) b4)
  obtain ⟨p7, q7⟩ := maME m true f7 fz f6 e7 ez e6 b7 bz b6 (by norm_num)
  have r7 := (abs_add_le _ _).trans (add_le_add (pm b7 bz) b6)
  rw [ma] at p3 q3 p5 q5 p7 q7
  replace q3 := q3.trans (show _ ≤ (1 / 2 ^ 52 * (33 / 10 ^ 9) : ℝ) by norm_num)
  replace q5 := q5.trans (show _ ≤ (1 / 2 ^ 90 : ℝ) by norm_num)
  replace q7 := q7.trans (show _ ≤ (1 / 2 ^ 100 : ℝ) by norm_num)
  replace r3 := r3.trans (show _ ≤ (31 / 10 ^ 9 : ℝ) by norm_num)
  replace r5 := r5.trans (show _ ≤ (2 / 10 ^ 12 : ℝ) by norm_num)
  replace r7 := r7.trans (show _ ≤ (2 / 10 ^ 16 : ℝ) by norm_num)
  obtain ⟨p9, q9⟩ := maME m true f2 p7 p5 h2 q7 q5 k2 r7 r5 (by norm_num)
  have r9 := (abs_add_le _ _).trans (add_le_add (pm k2 r7) r5)
  rw [ma] at p9 q9
  replace q9 := q9.trans (show _ ≤ (1 / 2 ^ 88 : ℝ) by norm_num)
  replace r9 := r9.trans (show _ ≤ (1 / 10 ^ 11 : ℝ) by norm_num)
  obtain ⟨p10, q10⟩ := maME m true f2 p9 p3 h2 q9 q3 k2 r9 r3 (by norm_num)
  have r10 := (abs_add_le _ _).trans (add_le_add (pm k2 r9) r3)
  rw [ma] at p10 q10
  replace q10 := q10.trans (show _ ≤ (1 / 2 ^ 52 * (68 / 10 ^ 9) : ℝ) by norm_num)
  replace r10 := r10.trans (show _ ≤ (32 / 10 ^ 9 : ℝ) by norm_num)
  obtain ⟨p11, q11⟩ := maME m true fz p10 f1 ez q10 e1 bz r10 b1 (by norm_num)
  have r11 := (abs_add_le _ _).trans (add_le_add (pm bz r10) b1)
  rw [ma] at p11 q11
  replace q11 := q11.trans (show _ ≤ (1 / 2 ^ 52 * (35 / 10 ^ 7) : ℝ) by norm_num)
  replace r11 := r11.trans (show _ ≤ (293 / 10 ^ 8 : ℝ) by norm_num)
  obtain ⟨p12, q12⟩ := maME m true fz p11 f0 ez q11 e0 bz r11 b0 (by norm_num)
  rw [ma] at p12 q12
  refine ⟨p12, ?_⟩
  rw [show polyQ (val z) = val z * (val z * (val z * val z * (val z * val z * ((qQ7 : ℝ) * val z + qQ6) +
    ((qQ5 : ℝ) * val z + qQ4)) + ((qQ3 : ℝ) * val z + qQ2)) + qQ1) + qQ0 by
    unfold polyQ; ring]
  exact q12.trans (by norm_num)

/-- `h + l` from `z + ze = x²`. -/
private theorem anyHLz_err (m : Mode) {x z ze : Binary64} {E : ℝ} (fx : Fin64 x) (fz : Fin64 z) (fze : Fin64 ze)
    (hx1 : 1 / 2 ^ 300 ≤ |val x|) (hx2 : |val x| ≤ 2)
    (hη : 2 * η ≤ E) (hE : E ≤ 1 / 2 ^ 1000)
    (hz : |val z - val x * val x| ≤ 1 / 2 ^ 52 * |val x * val x| + E) (hze : val ze = val x * val x - val z) :
    Fin64 (anyHLz m x z ze).1 ∧ Fin64 (anyHLz m x z ze).2 ∧
      |val (anyHLz m x z ze).1 + val (anyHLz m x z ze).2 - val x * (val x * val x * polyD (val x * val x))| ≤
        1 / 2 ^ 52 * (|val x| * (val x * val x) * (1 / 10000 + val x * val x * (45 / 10000))) ∧
      |val (anyHLz m x z ze).2| ≤ |val x| * (val x * val x) * (1 / 200) ∧
      |val (anyHLz m x z ze).1| ≤ |val x| * (val x * val x) * (3 / 10) := by
  have e0 : val x * val x = |val x| * |val x| := (abs_mul_abs_self _).symm
  have Z4 : val x * val x ≤ 4 := by
    rw [e0]; exact (mul_le_mul hx2 hx2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have Zlo : 1 / 2 ^ 600 ≤ val x * val x := by
    rw [e0]; exact le_trans (by norm_num) (mul_le_mul hx1 hx1 (by positivity) (abs_nonneg _))
  have XZlo : 1 / 2 ^ 900 ≤ |val x| * (val x * val x) :=
    le_trans (by norm_num) (mul_le_mul hx1 Zlo (by positivity) (abs_nonneg _))
  have hE1 : E ≤ 1 / 2 ^ 70 * (val x * val x) :=
    hE.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left Zlo (by positivity)))
  have hE2 : E ≤ 1 / 2 ^ 70 * (|val x| * (val x * val x)) :=
    hE.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left XZlo (by positivity)))
  have hE' : E ≤ 1 / 2 ^ 150 := hE.trans (by norm_num)
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  -- one operation
  have rnd : ∀ v : ℝ, |Model.roundAt fmt v m - v| ≤ 1 / 2 ^ 52 * |v| + E := fun v =>
    (roundAtM_err m v).trans (by rw [hu]; exact add_le_add le_rfl hη)
  have oF : ∀ {a b c : Binary64}, Fin64 a → Fin64 b → Fin64 c → |val a * val b + val c| ≤ 2 ^ 60 →
      Fin64 (ExecFloat.Binary.fma a b c m) ∧
        |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
          1 / 2 ^ 52 * |val a * val b + val c| + E := by
    intro a b c fa fb fc h
    obtain ⟨f, v⟩ := fmaM_val m fa fb fc (by linarith only [h, big])
    exact ⟨f, by rw [v]; exact rnd _⟩
  have oM : ∀ {a b : Binary64}, Fin64 a → Fin64 b → |val a * val b| ≤ 2 ^ 60 →
      Fin64 (ExecFloat.Binary.mul a b m) ∧
        |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ 1 / 2 ^ 52 * |val a * val b| + E := by
    intro a b fa fb h
    obtain ⟨f, v⟩ := mulM_spec m fa fb (by linarith only [h, big])
    exact ⟨f, by rw [v]; exact rnd _⟩
  have oA : ∀ {a b : Binary64}, Fin64 a → Fin64 b → |val a + val b| ≤ 2 ^ 60 →
      Fin64 (ExecFloat.Binary.add a b m) ∧
        |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ 1 / 2 ^ 52 * |val a + val b| + E := by
    intro a b fa fb h
    obtain ⟨f, v⟩ := addM_spec m fa fb (by linarith only [h, big])
    exact ⟨f, by rw [v]; exact rnd _⟩
  have oS : ∀ {a b : Binary64}, Fin64 a → Fin64 b → |val a - val b| ≤ 2 ^ 60 →
      Fin64 (ExecFloat.Binary.sub a b m) ∧
        |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤ 1 / 2 ^ 52 * |val a - val b| + E := by
    intro a b fa fb h
    obtain ⟨f, v⟩ := subM_spec m fa fb (by linarith only [h, big])
    exact ⟨f, by rw [v]; exact rnd _⟩
  -- the exact error of a product
  have oP : ∀ {a b : Binary64} (Ea Eb : ℤ), Fin64 a → Fin64 b → |val a * val b| ≤ 2 ^ 59 →
      (2 : ℝ) ^ Ea ≤ |val a| → (2 : ℝ) ^ Eb ≤ |val b| → -968 ≤ Ea + Eb →
      Fin64 (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) ∧
        val (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) =
          val a * val b - val (ExecFloat.Binary.mul a b m) := by
    intro a b Ea Eb fa fb h ha hb hab
    obtain ⟨f, e⟩ := oM fa fb (h.trans (by norm_num))
    have v := (mulM_spec m fa fb (by linarith only [h, big])).2
    have ev : val a * val b + val (-(ExecFloat.Binary.mul a b m)) =
        val a * val b - val (ExecFloat.Binary.mul a b m) := by rw [val_neg f]; ring
    obtain ⟨f', v'⟩ := fmaM_val m fa fb (neg_fin f) (by
      rw [ev, abs_sub_comm]
      refine e.trans ?_
      have : E ≤ 1 := hE.trans (by norm_num)
      linarith only [h, big, this])
    refine ⟨f', ?_⟩
    rw [v', ev]
    refine roundAtM_of_onGrid m ?_
    have := onGrid_neg (mul_err_onGridM m (onGrid_val fa) (onGrid_val fb) ha hb hab)
    rwa [neg_sub, ← v] at this
  -- the constants
  obtain ⟨fh, vh⟩ := of_decodes qC0h_ok
  obtain ⟨fl, vl⟩ := of_decodes qC0l_ok
  obtain ⟨f1, v1⟩ := of_decodes qC1_ok
  obtain ⟨f3, v3⟩ := of_decodes (w := 0x4008000000000000) (q := 3) (by decide +kernel)
  push_cast at v3
  have bh : |(qC0h : ℝ)| ≤ 17 / 100 := by unfold qC0h; push_cast; norm_num [abs_le]
  have bh' : (qC0h : ℝ) ≤ -(16 / 100) := by unfold qC0h; push_cast; norm_num
  have bh2 : -(17 / 100) ≤ (qC0h : ℝ) := by unfold qC0h; push_cast; norm_num
  have bl : |(qC0l : ℝ)| ≤ 1 / 2 ^ 56 := by unfold qC0l; push_cast; norm_num [abs_le]
  have b1 : |(qC1 : ℝ)| ≤ 1 / 100 := by unfold qC1; push_cast; norm_num [abs_le]
  have b10 : 0 ≤ (qC1 : ℝ) := by unfold qC1; push_cast; norm_num
  have b11 : (qC1 : ℝ) ≤ 84 / 10000 := by unfold qC1; push_cast; norm_num
  -- `z`
  have Z0 : 0 ≤ val x * val x := mul_self_nonneg _
  have hz' := abs_le.1 hz
  rw [abs_of_nonneg Z0] at hz'
  have z0 : 1 / 2 ^ 601 ≤ val z := by linarith only [hz'.1, hE1, Zlo]
  have z00 : 0 ≤ val z := le_trans (by positivity) z0
  have z4 : val z ≤ 4001 / 1000 := by linarith only [hz'.2, hE1, Z4]
  have bz : |val z| ≤ 4001 / 1000 := by rw [abs_of_nonneg z00]; exact z4
  have bze : |val ze| ≤ 1 := by
    rw [hze, abs_le]; constructor <;> linarith only [hz'.1, hz'.2, hE1, Z4]
  -- `s`, `d`
  have c1z : 0 ≤ (qC1 : ℝ) * val z ∧ (qC1 : ℝ) * val z ≤ 34 / 1000 :=
    ⟨mul_nonneg b10 z00, (mul_le_mul b11 z4 z00 (by norm_num)).trans (by norm_num)⟩
  obtain ⟨fs, es⟩ := oF f1 fz fh (by
    rw [v1, vh, abs_le]; constructor <;> linarith only [c1z.1, c1z.2, bh2, bh'])
  rw [v1, vh] at es
  have ss := abs_le.1 (es.trans (show _ ≤ (1 / 2 ^ 50 : ℝ) by
    have : |(qC1 : ℝ) * val z + qC0h| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [c1z.1, c1z.2, bh2, bh']
    linarith only [this, hE']))
  have sneg : val (anyS m z) ≤ -(12 / 100) ∧ -(18 / 100) ≤ val (anyS m z) := by
    unfold anyS; constructor <;> linarith only [ss.1, ss.2, c1z.1, c1z.2, bh2, bh']
  change Fin64 (anyS m z) at fs
  change |val (anyS m z) - _| ≤ _ at es
  have gd : OnGrid (qC0h - val (anyS m z)) := by
    have h := sterbenz (onGrid_neg (onGrid_val fs)) (onGrid_neg (onGrid_val fh))
      (by rw [vh]; linarith only [sneg.1, sneg.2, bh2, bh'])
      (by rw [vh]; linarith only [sneg.1, sneg.2, bh2, bh'])
    rw [vh] at h
    have e : -val (anyS m z) - -(qC0h : ℝ) = qC0h - val (anyS m z) := by ring
    rw [e] at h
    rw [← h]; exact onGrid_roundAt _
  obtain ⟨fd, vd⟩ := subM_exact m fh fs (by
    rw [vh]
    have : |(qC0h : ℝ) - val (anyS m z)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [sneg.1, sneg.2, bh2, bh']
    linarith only [this, big]) (by rw [vh]; exact gd)
  rw [vh] at vd
  change Fin64 (anyD m z) at fd
  change val (anyD m z) = _ at vd
  have bs : |val (anyS m z)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [sneg.1, sneg.2]
  have bd : |val (anyD m z)| ≤ 1 := by
    rw [vd, abs_le]; constructor <;> linarith only [sneg.1, sneg.2, bh2, bh']
  -- `sl`
  obtain ⟨f2, e2⟩ := oM fz fz ((pm bz bz).trans (by norm_num))
  have e2' : |val (ExecFloat.Binary.mul z z m) - val z * val z| ≤ 1 / 2 ^ 47 := by
    have := (pm bz bz).trans (show _ ≤ (17 : ℝ) by norm_num)
    linarith only [e2, this, hE']
  obtain ⟨fq, eq⟩ := anyQ_err m fz f2 bz e2'
  have hQ := polyQ_le z00 (z4.trans (by norm_num))
  have bq : |val (anyQ m z (ExecFloat.Binary.mul z z m))| ≤ 1 := by
    have := abs_le_of_sub eq; linarith only [this, hQ]
  have b2 : |val (ExecFloat.Binary.mul z z m)| ≤ 18 := by
    have := abs_le_of_sub e2'
    have h := (pm bz bz).trans (show _ ≤ (17 : ℝ) by norm_num)
    linarith only [this, h]
  obtain ⟨ft1, et1⟩ := oF f1 fz fd (by
    rw [v1]
    have := abs_add_le ((qC1 : ℝ) * val z) (val (anyD m z))
    rw [abs_of_nonneg c1z.1] at this; linarith only [this, c1z.2, bd])
  rw [v1] at et1
  have bt1 : |val (ExecFloat.Binary.fma (d64 wC1) z (anyD m z) m)| ≤ 3 := by
    have a := abs_le_of_sub et1
    have := abs_add_le ((qC1 : ℝ) * val z) (val (anyD m z))
    rw [abs_of_nonneg c1z.1] at this; linarith only [a, this, c1z.2, bd, hE']
  obtain ⟨ft, et⟩ := oA ft1 fl (by
    rw [vl]; refine (abs_add_le _ _).trans ?_; linarith only [bt1, bl])
  rw [vl] at et
  have bt : |val (ExecFloat.Binary.add (ExecFloat.Binary.fma (d64 wC1) z (anyD m z) m) (d64 wC0l) m)| ≤ 5 := by
    have a := abs_le_of_sub et
    have := abs_add_le (val (ExecFloat.Binary.fma (d64 wC1) z (anyD m z) m)) qC0l
    linarith only [a, this, bt1, bl, hE']
  obtain ⟨fsl, esl⟩ := oF f2 fq ft (by
    refine (abs_add_le _ _).trans ?_
    have := pm b2 bq; linarith only [this, bt])
  change Fin64 (anyL m z) at fsl
  change |val (anyL m z) - _| ≤ _ at esl
  obtain ⟨r1, r2, r3, r4, r5⟩ := sl_real z00 (z4.trans (by norm_num)) hE' bh bl b1 hQ eq es vd et1 et e2 esl
  -- `p`, `pe`
  have bsl : |val (anyL m z)| ≤ 1 := by
    have : val z * val z ≤ 17 := (mul_le_mul z4 z4 z00 (by norm_num)).trans (by norm_num)
    linarith only [r2, this]
  obtain ⟨fp, ep⟩ := oM fz fs ((pm bz bs).trans (by norm_num))
  have z601 : (2 : ℝ) ^ (-601 : ℤ) ≤ |val z| := by
    rw [abs_of_nonneg z00, show (2 : ℝ) ^ (-601 : ℤ) = 1 / 2 ^ 601 by norm_num]; exact z0
  have s4 : (2 : ℝ) ^ (-4 : ℤ) ≤ |val (anyS m z)| := by
    rw [abs_of_nonpos (by linarith only [sneg.1]), show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num]
    linarith only [sneg.1]
  obtain ⟨fpe, vpe⟩ := oP (-601) (-4) fz fs ((pm bz bs).trans (by norm_num)) z601 s4 (by norm_num)
  change Fin64 (anyP m z) at fp
  change |val (anyP m z) - _| ≤ _ at ep
  change Fin64 (ExecFloat.Binary.fma z (anyS m z) (-(anyP m z)) m) at fpe
  change val (ExecFloat.Binary.fma z (anyS m z) (-(anyP m z)) m) = val z * val (anyS m z) - val (anyP m z) at vpe
  have bp : |val (anyP m z)| ≤ 6 := by
    have := abs_le_of_sub ep
    have h := (pm bz bs).trans (show _ ≤ (5 : ℝ) by norm_num)
    linarith only [this, h, hE']
  have bpe : |val (ExecFloat.Binary.fma z (anyS m z) (-(anyP m z)) m)| ≤ 20 := by
    rw [vpe]
    have h := (pm bz bs).trans (show _ ≤ (5 : ℝ) by norm_num)
    exact (abs_sub _ _).trans (by linarith only [h, bp])
  -- `g`
  obtain ⟨fsd, esd⟩ := oS fs fd ((abs_sub _ _).trans (by linarith only [bs, bd]))
  have bsd : |val (ExecFloat.Binary.sub (anyS m z) (anyD m z) m)| ≤ 5 := by
    have a := abs_le_of_sub esd
    have := abs_sub (val (anyS m z)) (val (anyD m z)); linarith only [a, this, bs, bd, hE']
  have b3l : |3 * val (anyL m z) + val (ExecFloat.Binary.sub (anyS m z) (anyD m z) m)| ≤ 8 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [bsl, bsd]
  obtain ⟨fs2, es2⟩ := oF f3 fsl fsd (by rw [v3]; exact b3l.trans (by norm_num))
  rw [v3] at es2
  have bs2 : |val (ExecFloat.Binary.fma (d64 0x4008000000000000) (anyL m z)
      (ExecFloat.Binary.sub (anyS m z) (anyD m z) m) m)| ≤ 17 := by
    have := abs_le_of_sub es2; linarith only [this, b3l, hE']
  obtain ⟨fe1, ee1⟩ := oF fze fs2 fpe (by
    refine (abs_add_le _ _).trans ?_
    have := pm bze bs2; linarith only [this, bpe])
  have ee1' := ee1
  rw [vpe] at ee1
  have be1 : |val (ExecFloat.Binary.fma ze (ExecFloat.Binary.fma (d64 0x4008000000000000) (anyL m z)
      (ExecFloat.Binary.sub (anyS m z) (anyD m z) m) m)
      (ExecFloat.Binary.fma z (anyS m z) (-(anyP m z)) m) m)| ≤ 80 := by
    have a := abs_le_of_sub ee1
    have b := pm bze bs2
    rw [vpe] at bpe
    have c := abs_add_le (val ze * val (ExecFloat.Binary.fma (d64 0x4008000000000000) (anyL m z)
      (ExecFloat.Binary.sub (anyS m z) (anyD m z) m) m)) (val z * val (anyS m z) - val (anyP m z))
    linarith only [a, b, c, bpe, hE']
  obtain ⟨fg, eg⟩ := oF fz fsl fe1 (by
    refine (abs_add_le _ _).trans ?_
    have := pm bz bsl; linarith only [this, be1])
  change Fin64 (anyG m z ze) at fg
  change |val (anyG m z ze) - _| ≤ _ at eg
  have bg : |val (anyG m z ze)| ≤ 200 := by
    have a := abs_le_of_sub eg
    have b := pm bz bsl
    have c := abs_add_le (val z * val (anyL m z)) (val (ExecFloat.Binary.fma ze
      (ExecFloat.Binary.fma (d64 0x4008000000000000) (anyL m z)
      (ExecFloat.Binary.sub (anyS m z) (anyD m z) m) m)
      (ExecFloat.Binary.fma z (anyS m z) (-(anyP m z)) m) m))
    linarith only [a, b, c, be1, hE']
  -- `h`, `he`
  have bxp := (pm hx2 bp).trans (show _ ≤ (12 : ℝ) by norm_num)
  obtain ⟨fh', eh⟩ := oM fx fp (bxp.trans (by norm_num))
  have plo : (2 : ℝ) ^ (-606 : ℤ) ≤ |val (anyP m z)| := by
    have a : 1 / 2 ^ 601 * (1 / 2 ^ 4) ≤ |val z * val (anyS m z)| := by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (by positivity) (abs_nonneg _)
      · rw [abs_of_nonneg z00]; exact z0
      · rw [show (1 : ℝ) / 2 ^ 4 = 2 ^ (-4 : ℤ) by norm_num]; exact s4
    have b := abs_sub_abs_le_abs_sub (val z * val (anyS m z)) (val (anyP m z))
    rw [abs_sub_comm (val z * _)] at b
    have c : E ≤ 1 / 2 ^ 2 * (1 / 2 ^ 601 * (1 / 2 ^ 4)) := hE.trans (by norm_num)
    rw [show (2 : ℝ) ^ (-606 : ℤ) = 1 / 2 * (1 / 2 ^ 601 * (1 / 2 ^ 4)) by norm_num]
    have hT : (0 : ℝ) ≤ 1 / 2 ^ 601 * (1 / 2 ^ 4) := by positivity
    generalize (1 : ℝ) / 2 ^ 601 * (1 / 2 ^ 4) = T at a c hT ⊢
    have d := b.trans ep
    clear b ep
    generalize |val z * val (anyS m z)| = A at a d
    linarith only [a, c, d, hT]
  have x300 : (2 : ℝ) ^ (-300 : ℤ) ≤ |val x| := by
    rw [show (2 : ℝ) ^ (-300 : ℤ) = 1 / 2 ^ 300 by norm_num]; exact hx1
  obtain ⟨fhe, vhe⟩ := oP (-300) (-606) fx fp (bxp.trans (by norm_num)) x300 plo (by norm_num)
  have bh3 : |val (ExecFloat.Binary.mul x (anyP m z) m)| ≤ 25 := by
    have := abs_le_of_sub eh; linarith only [this, bxp, hE']
  obtain ⟨fl', el⟩ := oF fx fg fhe (by
    refine (abs_add_le _ _).trans ?_
    have a := pm hx2 bg
    have b := abs_sub (val x * val (anyP m z)) (val (ExecFloat.Binary.mul x (anyP m z) m))
    rw [vhe]; linarith only [a, b, bxp, bh3])
  have H := hl_real (X := val x) rfl Z4 z00 hE' hE1 hE2 bh bl b1 hz hze vd r1 r2 r3 r4 r5 ep vpe esd es2 ee1' eg
    eh vhe el
  rw [← polyD_eq] at H
  exact ⟨fh', fl', H⟩

/-- **`h + l` near `sin x - x` in any mode**, closely enough for the faithful ending. -/
theorem anyHL_near (m : Mode) {x : Binary64} (fx : Fin64 x) (hx1 : 1 / 2 ^ 300 ≤ |val x|)
    (hx2 : |val x| ≤ 2) :
    Fin64 (anyHL m x).1 ∧ Fin64 (anyHL m x).2 ∧
      |val (anyHL m x).1 + val (anyHL m x).2 - sinmxR (val x)| ≤
        (1 / 2 ^ 54 - 1 / 2 ^ 60) * |sinmxR (val x)| ∧
      |val (anyHL m x).2| ≤ |val x| * (val x * val x) * (1 / 200) ∧
      |val (anyHL m x).1| ≤ |val x| * (val x * val x) * (3 / 10) ∧
      |val x| * (val x * val x) ≤ 8 * |sinmxR (val x)| ∧ 1 / 2 ^ 900 ≤ |val x| * (val x * val x) := by
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have e0 : val x * val x = |val x| * |val x| := (abs_mul_abs_self _).symm
  have Z0 : 0 ≤ val x * val x := mul_self_nonneg _
  have Z4 : val x * val x ≤ 4 := by
    rw [e0]; exact (mul_le_mul hx2 hx2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have Zlo : 1 / 2 ^ 600 ≤ val x * val x := by
    rw [e0]; exact le_trans (by norm_num) (mul_le_mul hx1 hx1 (by positivity) (abs_nonneg _))
  have XZlo : 1 / 2 ^ 900 ≤ |val x| * (val x * val x) :=
    le_trans (by norm_num) (mul_le_mul hx1 Zlo (by positivity) (abs_nonneg _))
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have bx : |val x * val x| ≤ 2 ^ (1023 : ℤ) := by rw [abs_of_nonneg Z0]; linarith only [Z4, big]
  obtain ⟨fz, vz⟩ := mulM_spec m fx fx bx
  have ez := roundAtM_err m (val x * val x)
  rw [hu, ← vz] at ez
  have ev : val x * val x + val (-(ExecFloat.Binary.mul x x m)) =
      val x * val x - val (ExecFloat.Binary.mul x x m) := by rw [val_neg fz]; ring
  have hη1 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  obtain ⟨fe, ve⟩ := fmaM_val m fx fx (neg_fin fz) (by
    rw [ev, abs_sub_comm]
    have : 2 * η ≤ 1 := hη1.trans (by norm_num)
    rw [abs_of_nonneg Z0] at ez
    linarith only [ez, Z4, big, this])
  rw [ev] at ve
  have x300 : (2 : ℝ) ^ (-300 : ℤ) ≤ |val x| := by
    rw [show (2 : ℝ) ^ (-300 : ℤ) = 1 / 2 ^ 300 by norm_num]; exact hx1
  have g := onGrid_neg (mul_err_onGridM m (onGrid_val fx) (onGrid_val fx) x300 x300 (by norm_num))
  rw [neg_sub, ← vz] at g
  rw [roundAtM_of_onGrid m g] at ve
  obtain ⟨h1, h2, h3, h4, h5⟩ := anyHLz_err m fx fz fe hx1 hx2 le_rfl hη1 ez ve
  obtain ⟨q1, q2⟩ := polyD_sinmx Z4
  refine ⟨h1, h2, ?_, h4, h5, q2, XZlo⟩
  -- the lower bound of the result, and the sum
  have T0 := mul_nonneg (abs_nonneg (val x)) Z0
  have hlow : |val x| * (val x * val x) * (1664 / 10000 - val x * val x * (92 / 10000)) ≤ |sinmxR (val x)| := by
    have hD : polyD (val x * val x) ≤ -(1665 / 10000 - val x * val x * (92 / 10000)) := by
      have q := (abs_le.1 (polyQ_le Z0 (Z4.trans (by norm_num)))).2
      have k1 := mul_le_mul_of_nonneg_left q (mul_nonneg Z0 Z0)
      have k2 := mul_le_mul_of_nonneg_left Z4 Z0
      rw [polyD_eq]
      unfold qC0h qC0l qC1; push_cast
      linarith only [k1, k2, Z0]
    have hab : |val x| * (val x * val x) * (1665 / 10000 - val x * val x * (92 / 10000)) ≤
        |val x * (val x * val x * polyD (val x * val x))| := by
      have hn : |polyD (val x * val x)| = -polyD (val x * val x) := abs_of_nonpos (by linarith only [hD, Z4])
      have e : |val x * (val x * val x * polyD (val x * val x))| =
          |val x| * (val x * val x) * -polyD (val x * val x) := by
        rw [abs_mul (val x), abs_mul (val x * val x), abs_of_nonneg Z0, hn]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith only [hD]) T0
    have t := abs_sub_abs_le_abs_sub (val x * (val x * val x * polyD (val x * val x))) (sinmxR (val x))
    linarith only [hab, t, q1, T0]
  have t := abs_sub_le (val (anyHL m x).1 + val (anyHL m x).2)
    (val x * (val x * val x * polyD (val x * val x))) (sinmxR (val x))
  have k := mul_le_mul_of_nonneg_left (show 1 / 2 ^ 52 * (1 / 10000 + val x * val x * (45 / 10000)) +
    1 / 2 ^ 53 * (1 / 50) ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * (1664 / 10000 - val x * val x * (92 / 10000)) by
      linarith only [Z4, Z0]) T0
  have k2 := mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
  change |val (anyHL m x).1 + val (anyHL m x).2 - _| ≤ _ at h3
  linarith only [t, h3, q1, k, k2]

/-- **Faithful in the directed modes.** -/
theorem anyK_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x)
    (hx1 : 1 / 2 ^ 300 ≤ |val x|) (hx2 : |val x| ≤ 2) :
    Fin64 (anyK m x) ∧ |val (anyK m x) - sinmxR (val x)| ≤ ulp (sinmxR (val x)) := by
  obtain ⟨f1, f2, e, bl, bh, lo, xz⟩ := anyHL_near m fx hx1 hx2
  have e0 : val x * val x = |val x| * |val x| := (abs_mul_abs_self _).symm
  have Z4 : val x * val x ≤ 4 := by
    rw [e0]; exact (mul_le_mul hx2 hx2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have T8 : |val x| * (val x * val x) ≤ 8 :=
    (mul_le_mul hx2 Z4 (mul_self_nonneg _) (by norm_num)).trans (by norm_num)
  have a := abs_sub_abs_le_abs_sub (sinmxR (val x)) (val (anyHL m x).1 + val (anyHL m x).2)
  rw [abs_sub_comm] at a
  have b := abs_add_le (val (anyHL m x).1) (val (anyHL m x).2)
  have hlo : 1 / 2 ^ 905 ≤ |val (anyHL m x).1| := by
    have : (1 : ℝ) / 2 ^ 905 = 1 / 32 * (1 / 2 ^ 900) := by norm_num
    rw [this]; linarith only [a, b, e, bl, lo, xz]
  have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 905 := by norm_num
  refine fixDD_faithful hm f1 f2 (t1.trans hlo) ?_ ?_ ?_ e
  · exact (bh.trans (show _ ≤ (4 : ℝ) by linarith only [T8])).trans (by norm_num)
  · linarith only [a, b, e, bl, lo, xz]
  · refine t1.trans ?_
    have : (1 : ℝ) / 2 ^ 905 = 1 / 32 * (1 / 2 ^ 900) := by norm_num
    rw [this]; linarith only [lo, xz]

end Mathri.Special.Sinmx.F64
