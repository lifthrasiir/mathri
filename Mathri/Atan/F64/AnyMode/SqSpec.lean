/-
**`asinSqvFn` and `acosSqvFn` are faithful** in round-down, round-up and round-toward-zero, and so are the programs
that run them outside round-to-nearest (`asinSqv_alt`, `acosSqv_alt`, for `Mathri.AltMode64`).
-/
module

public import Mathri.Atan.F64.AnyMode.SqFn
public import Mathri.Atan.Spec
public import Mathri.Promise.Alt64
import Mathri.Atan.F64.AnyMode.SqReal
import Mathri.Atan.F64.AnyMode.SqKer
import Mathri.Atan.F64.P0.SqRed
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.CoreW
import Mathri.F64.ModeFixHalf

@[expose] public section

namespace Mathri.Atan

open Mathri.Sinh Mathri.Atan.F64.P0.SqData Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private abbrev Dir (m : Mode) : Prop := m = .down ∨ m = .up ∨ m = .towardZero

/-! ## The end -/

/-- `h + l` within `(2^-54 - 2^-60)·v` of `v`. -/
private theorem fix_rel {m : Mode} (hm : Dir m) {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l)
    (hl : |val l| ≤ |val h| / 8) {v : ℝ} (v0 : 1 / 2 ^ 60 ≤ v) (v1 : v ≤ 4)
    (hV : |val h + val l - v| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * v) :
    Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - v| ≤ ulp v := by
  have vp : 0 < v := lt_of_lt_of_le (by norm_num) v0
  have b := abs_le.1 hV
  have a1 : |val h + val l| ≤ 9 / 8 * |val h| := (abs_add_le _ _).trans (by linarith only [hl])
  have a2 : |val h| ≤ |val h + val l| + |val l| := by
    have := abs_sub (val h + val l) (val l); rwa [add_sub_cancel_right] at this
  have a3 : |val h + val l| = val h + val l := abs_of_nonneg (by linarith only [b.1, vp])
  rw [a3] at a1 a2
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 61 := by
    rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big : (8 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine fixDD_faithful hm fh fl (small.trans ?_) (le_trans ?_ big)
    (hl.trans (by linarith only [abs_nonneg (val h)])) ?_ (by rwa [abs_of_pos vp])
  · linarith only [a1, b.1, v0]
  · linarith only [a2, hl, b.2, v1]
  · rw [abs_of_pos vp]; exact small.trans (by linarith only [v0])

private theorem le_arcsin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ Real.arcsin t := by
  have := Real.sin_le (Real.arcsin_nonneg.2 h0)
  rwa [Real.sin_arcsin (by linarith only [h0]) h1] at this

private theorem arcsin_half : 523 / 1000 ≤ Real.arcsin (1 / 2) := by
  have hpi := Real.pi_gt_d2
  have h4 := Real.pi_lt_four
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])]
  norm_num at hpi
  linarith only [hpi]

/-! ## The reductions -/

private theorem wA_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 1 / 2) :
    Fin64 (ExecFloat.Binary.mul a a m) ∧ 0 ≤ val (ExecFloat.Binary.mul a a m) ∧
      val (ExecFloat.Binary.mul a a m) ≤ 1 / 4 ∧
      |val (ExecFloat.Binary.mul a a m) - val a * val a| ≤ 1 / 2 ^ 52 * |val a * val a| + 1 / 2 ^ 200 := by
  have n0 : 0 ≤ val a * val a := mul_self_nonneg _
  have n1 : val a * val a ≤ 1 / 4 := by nlinarith only [h0, h1]
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hb : |val a * val a| ≤ 2 ^ (1023 : ℤ) := by rw [abs_of_nonneg n0]; linarith only [n1, big]
  obtain ⟨f, v⟩ := mulM_spec m fa fa hb
  have g : OnGrid (1 / 4 : ℝ) := by
    have := onGrid_of_int 1 (-2) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  obtain ⟨r0, r1⟩ := roundAtM_between m onGrid_zero g n0 n1
  rw [← v] at r0 r1
  refine ⟨f, r0, r1, (mulM_err m fa fa hb).2.trans ?_⟩
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by unfold η; norm_num
  rw [hu]; linarith only [hη]

private theorem wB_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    Fin64 (ExecFloat.Binary.mul (ExecFloat.Binary.sub (d64 wOne64) a m) (d64 wHalf64) m) ∧
      val (ExecFloat.Binary.mul (ExecFloat.Binary.sub (d64 wOne64) a m) (d64 wHalf64) m) = (1 - val a) / 2 ∧
      1 / 2 ^ 54 ≤ (1 - val a) / 2 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fh, vh⟩ := sq_half
  -- exact in round-to-nearest, hence on the grid
  obtain ⟨f2, v2, h54⟩ := sq_wB fa h0 h1
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have g2 : OnGrid ((1 - val a) / 2) := by rw [← v2]; exact onGrid_val f2
  have g1 : OnGrid (1 - val a) := by
    have := onGrid_two_mul g2; rwa [show 2 * ((1 - val a) / 2) = 1 - val a by ring] at this
  obtain ⟨fs, vs⟩ := subM_exact m f1 fa (by
    rw [v1, abs_of_nonneg (by linarith only [h1])]; linarith only [h0, big]) (by rw [v1]; exact g1)
  rw [v1] at vs
  obtain ⟨f, v⟩ := mulM_exact m fs fh (by
    rw [vs, vh, abs_of_nonneg (by linarith only [h1])]; linarith only [h0, big]) (by
      rw [vs, vh, show (1 - val a) * (1 / 2) = (1 - val a) / 2 by ring]; exact g2)
  exact ⟨f, by rw [v, vs, vh]; ring, h54⟩

private theorem mul2_spec (m : Mode) {z c : Binary64} (fz : Fin64 z) (fc : Fin64 c) (hz : |val z| ≤ 1)
    (hc : val c = 2 ∨ val c = -2) :
    Fin64 (ExecFloat.Binary.mul z c m) ∧ val (ExecFloat.Binary.mul z c m) = val z * val c := by
  have hb : |val z * val c| ≤ 2 := by
    rw [abs_mul]; rcases hc with h | h <;> rw [h] <;> norm_num <;> linarith only [hz]
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (le_of_eq (zpow_one (2 : ℝ)).symm) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine mulM_exact m fz fc (hb.trans big) ?_
  rcases hc with h | h <;> rw [h]
  · rw [mul_comm]; exact onGrid_two_mul (onGrid_val fz)
  · rw [show val z * -2 = -(2 * val z) by ring]; exact onGrid_neg (onGrid_two_mul (onGrid_val fz))

/-! ## `asin` -/

/-- **The core of `asin`.** -/
theorem sqvAsinK_core {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {p : ℤ} (hp : 0 ≤ p) :
    AsinCoreOK (sqvAsinK m) p := by
  intro a w fa ta hw0 hw1 va
  suffices H : Fin64 (sqvAsinK m a) ∧ |val (sqvAsinK m a) - Real.arcsin (val a)| ≤ ulp (Real.arcsin (val a)) from
    ⟨H.1, pn_ulp_le hp H.2⟩
  have a0 : 1 / 2 ^ 26 ≤ val a := by
    rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) hw0
  have a1 : val a < 1 := by rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) hw1
  have hb : (bits64 a).toNat = w := by rw [sp64_bits, ta]
  have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
  have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
  have ap : 0 < val a := lt_of_lt_of_le (by norm_num) a0
  have hf := le_arcsin ap.le a1.le
  have hf4 : Real.arcsin (val a) ≤ 2 := by
    have := Real.arcsin_le_pi_div_two (val a); linarith only [this, Real.pi_lt_four]
  unfold sqvAsinK
  by_cases h : (bits64 a).toNat < (0x3fe0000000000000#64).toNat
  · simp only [h, decide_true, ↓reduceIte]
    rw [hb, hc] at h
    have hl : val a < 1 / 2 := by rw [va, ← hw]; exact sp64_lt (by omega) h
    obtain ⟨fw, w0, w1, ew⟩ := wA_spec m fa ap.le hl.le
    obtain ⟨fz, vz⟩ := sp64_zero64
    obtain ⟨fs, ft, hl, e⟩ := sqvTail_zero m fw fa fz w0 w1
      (by rw [abs_of_pos ap]; exact le_trans (by norm_num) a0) (by rw [abs_of_pos ap]; exact a1.le)
      (by rw [vz, abs_zero]; positivity)
    have hr := sqvA_core ap.le (by linarith only [‹val a < 1 / 2›]) w0 w1 ew
    rw [vz, add_zero, abs_of_pos ap] at e
    refine fix_rel hm fs ft hl (le_trans (le_trans (by norm_num) a0) hf) (hf4.trans (by norm_num)) ?_
    have b1 := abs_le.1 e
    have b2 := abs_le.1 hr
    rw [abs_le]
    constructor
    · linarith only [b1.1, b2.1, hf, ap]
    · linarith only [b1.2, b2.2, hf, ap]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hb, hc] at h
    have hl : 1 / 2 ≤ val a := by rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h)
    obtain ⟨fw, vw, h54⟩ := wB_spec m fa hl a1
    set wb := ExecFloat.Binary.mul (ExecFloat.Binary.sub (d64 wOne64) a m) (d64 wHalf64) m
    have w1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
    rw [← vw] at h54
    obtain ⟨fz, fc, z0, z1, ez, ec, bc⟩ := sqvCorr_spec m fw h54 w1
    set zh := ExecFloat.Binary.sqrt wb m
    have zp : 0 < val zh := lt_of_lt_of_le (by norm_num) z0
    obtain ⟨fk, vk⟩ := mul2_spec m fz sq_mtwo.1 (by rw [abs_of_pos zp]; linarith only [z1]) (.inr sq_mtwo.2)
    rw [sq_mtwo.2] at vk
    have w0 : 0 ≤ val wb := le_trans (by norm_num) h54
    obtain ⟨fs, ft, hl', e⟩ := sqvTail_pi2 m (cr := -(sqvCorr m wb zh)) fw fk (neg_fin fc) w0 w1
      (by rw [vk, abs_mul, abs_of_pos zp]; norm_num; linarith only [z1])
      (by rw [val_neg fc, abs_neg]; linarith only [bc, z1])
    rw [vk, val_neg fc] at e
    have hr := sqvB_core h54 w1 ec ez
    obtain ⟨-, hz1, hz27⟩ := sqv_sqrt_facts h54 w1
    have hh : Real.arcsin (val a) = Real.pi / 2 - 2 * Real.arcsin √(val wb) := by
      rw [vw]; exact sq_halve hl a1.le
    have hθ := sq_asin_le (Real.sqrt_nonneg (val wb)) hz1
    have hpi := Real.pi_gt_d2
    have f0 : 523 / 1000 ≤ Real.arcsin (val a) := by
      exact arcsin_half.trans (Real.monotone_arcsin hl)
    have hp := sp64_pi2.1
    unfold sqvTail
    set H := (sqvVals m wb (ExecFloat.Binary.mul zh (d64 wMTwo64) m) (d64 wPI2h) (d64 wPI2l)
      (-(sqvCorr m wb zh))).getD 4 (SL.word 0)
    set L := (sqvVals m wb (ExecFloat.Binary.mul zh (d64 wMTwo64) m) (d64 wPI2h) (d64 wPI2l)
      (-(sqvCorr m wb zh))).getD 0 (SL.word 0)
    have E : |val H + val L - Real.arcsin (val a)| ≤ 21 / 100 / 2 ^ 52 := by
      have b1 := abs_le.1 e
      have b2 := abs_le.1 hr
      have b3 := abs_le.1 hp
      rw [hh, abs_le]
      constructor
      · linarith only [b1.1, b2.2, b3.1, hz1]
      · linarith only [b1.2, b2.1, b3.2, hz1]
    rcases le_total (Real.arcsin (val a)) (94 / 100) with g | g
    · exact fixDD_half hm fs ft (hl'.trans (by linarith only [abs_nonneg (val H)])) f0 g
        (E.trans (by norm_num))
    · exact fix_rel hm fs ft hl' (le_trans (by norm_num) g) (hf4.trans (by norm_num)) (by linarith only [E, g])

/-! ## `acos` -/

/-- **The core of `acos`.** -/
theorem sqvAcosK_core {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {p : ℤ} (hp : 0 ≤ p) :
    AcosCoreOK (sqvAcosK m) p := by
  intro a w ux X fa ta hw0 hw1 va hX hX'
  suffices H : Fin64 (sqvAcosK m a ux) ∧ |val (sqvAcosK m a ux) - Real.arccos X| ≤ ulp (Real.arccos X) from
    ⟨H.1, pn_ulp_le hp H.2⟩
  have a0 : 1 / 2 ^ 55 ≤ val a := by
    rw [va, ← sp64_wa_ac]; exact sp64_le (by norm_num) hw0
  have a1 : val a < 1 := by rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) hw1
  have hb : (bits64 a).toNat = w := by rw [sp64_bits, ta]
  have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
  have h8 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
  have ap : 0 < val a := lt_of_lt_of_le (by norm_num) a0
  have hpi := Real.pi_gt_d2
  have hpi4 := Real.pi_lt_four
  have f4 : Real.arccos X ≤ 4 := (Real.arccos_le_pi X).trans hpi4.le
  unfold sqvAcosK
  by_cases h : (bits64 a).toNat < (0x3fe0000000000000#64).toNat
  · simp only [h, decide_true, ↓reduceIte]
    rw [hb, hc] at h
    have hl : val a < 1 / 2 := by rw [va, ← hw]; exact sp64_lt (by omega) h
    obtain ⟨fw, w0, w1, ew⟩ := wA_spec m fa ap.le hl.le
    obtain ⟨fz, vz⟩ := sp64_zero64
    have hr := abs_le.1 (sqvA_core ap.le hl.le w0 w1 ew)
    have hθ := sq_asin_le ap.le hl.le
    have hp := abs_le.1 sp64_pi2.1
    have hf := le_arcsin ap.le a1.le
    -- `ku = ∓a`, the sign of `-X`
    obtain ⟨ku, hku, fk, hk⟩ : ∃ ku : Binary64,
        (if decide (ux.toNat < (0x8000000000000000#64).toNat) = true then -a else a) = ku ∧ Fin64 ku ∧
          ((val ku = -val a ∧ X = val a) ∨ (val ku = val a ∧ X = -val a)) := by
      by_cases s : ux.toNat < (0x8000000000000000#64).toNat
      · exact ⟨-a, by simp only [s, decide_true, ↓reduceIte], neg_fin fa, .inl ⟨val_neg fa, hX (h8 ▸ s)⟩⟩
      · exact ⟨a, by simp only [s, decide_false, Bool.false_eq_true, ↓reduceIte], fa,
          .inr ⟨rfl, hX' (h8 ▸ s)⟩⟩
    rw [hku]
    obtain ⟨fs, ft, hl', e⟩ := sqvTail_pi2 m (ku := ku) fw fk fz w0 w1
      (by rcases hk with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] <;> rw [abs_le] <;> constructor <;> linarith only [ap, a1])
      (by rw [vz, abs_zero]; positivity)
    rw [vz, add_zero] at e
    have b1 := abs_le.1 e
    have hv : Real.arccos X = Real.pi / 2 - Real.arcsin X := Real.arccos_eq_pi_div_two_sub_arcsin X
    refine fix_rel hm fs ft hl' ?_ f4 ?_
    · rw [hv]
      rcases hk with ⟨-, k⟩ | ⟨-, k⟩ <;> rw [k]
      · norm_num at hpi ⊢; linarith only [hpi, hθ]
      · rw [Real.arcsin_neg]; norm_num at hpi ⊢; linarith only [hpi, hf, ap]
    · rw [hv, abs_le]
      rcases hk with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [k] at b1 <;> rw [k']
      · constructor
        · norm_num at hpi; linarith only [b1.1, hr.2, hp.1, hpi, hθ, hl]
        · norm_num at hpi; linarith only [b1.2, hr.1, hp.2, hpi, hθ, hl]
      · rw [Real.arcsin_neg]
        constructor
        · norm_num at hpi; linarith only [b1.1, hr.1, hp.1, hpi, hf, ap, hl]
        · norm_num at hpi; linarith only [b1.2, hr.2, hp.2, hpi, hf, ap, hl]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hb, hc] at h
    have hl : 1 / 2 ≤ val a := by rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h)
    obtain ⟨fw, vw, h54⟩ := wB_spec m fa hl a1
    set wb := ExecFloat.Binary.mul (ExecFloat.Binary.sub (d64 wOne64) a m) (d64 wHalf64) m
    have w1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
    rw [← vw] at h54
    obtain ⟨fz, fc, z0, z1, ez, ec, bc⟩ := sqvCorr_spec m fw h54 w1
    set zh := ExecFloat.Binary.sqrt wb m
    have zp : 0 < val zh := lt_of_lt_of_le (by norm_num) z0
    obtain ⟨fk, vk⟩ := mul2_spec m fz sq_two.1 (by rw [abs_of_pos zp]; linarith only [z1]) (.inl sq_two.2)
    rw [sq_two.2] at vk
    have w0 : 0 ≤ val wb := le_trans (by norm_num) h54
    have hr := sqvB_core h54 w1 ec ez
    obtain ⟨-, hz1, hz27⟩ := sqv_sqrt_facts h54 w1
    have hh : Real.arccos (val a) = 2 * Real.arcsin √(val wb) := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve hl a1.le, vw]; ring
    have hθ := sq_asin_le (Real.sqrt_nonneg (val wb)) hz1
    have hθ0 := le_arcsin (Real.sqrt_nonneg (val wb)) (by linarith only [hz1])
    have ez' := abs_le.1 ez
    have zp2 : 0 < val zh * 2 := by linarith only [zp]
    by_cases s : ux.toNat < (0x8000000000000000#64).toNat
    · simp only [s, decide_true, ↓reduceIte]
      rw [hX (h8 ▸ s), hh]
      obtain ⟨fs, ft, hl', e⟩ := sqvTail_zero m fw fk fc w0 w1
        (by rw [vk, abs_of_pos zp2]; linarith only [z0])
        (by rw [vk, abs_of_pos zp2]; linarith only [z1])
        (by rw [vk, abs_of_pos zp2]; linarith only [bc, zp])
      rw [vk, abs_of_pos zp2] at e
      have b1 := abs_le.1 e
      have b2 := abs_le.1 hr
      refine fix_rel hm fs ft hl' (by linarith only [hθ0, hz27]) (by linarith only [hθ]) ?_
      rw [abs_le]
      constructor
      · linarith only [b1.1, b2.1, ez'.2, hθ0, hz27]
      · linarith only [b1.2, b2.2, ez'.2, hθ0, hz27]
    · simp only [s, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hv : Real.arccos X = Real.pi - 2 * Real.arcsin √(val wb) := by
        rw [hX' (h8 ▸ s), Real.arccos_neg, hh]
      obtain ⟨fs, ft, hl', e⟩ := sqvTail_pi m fw (neg_fin fk) (neg_fin fc) w0 w1
        (by rw [val_neg fk, vk, abs_neg, abs_of_pos zp2]; linarith only [z1])
        (by rw [val_neg fc, abs_neg]; linarith only [bc, z1])
      rw [val_neg fk, vk, val_neg fc] at e
      have b1 := abs_le.1 e
      have b2 := abs_le.1 hr
      have hp := abs_le.1 sp64_pi.1
      refine fix_rel hm fs ft hl' ?_ f4 ?_
      · rw [hv]; norm_num at hpi ⊢; linarith only [hpi, hθ]
      · rw [hv, abs_le]
        norm_num at hpi
        constructor
        · linarith only [b1.1, b2.2, hp.1, hpi, hθ, hz1]
        · linarith only [b1.2, b2.1, hp.2, hpi, hθ, hz1]

/-! ## The programs compute the models -/

section
variable (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}

theorem sqvTailB_evalM (w ku ch cl cr : Binary64) :
    sqvTailB.evalM m pool (.cons cr (.cons cl (.cons ch (.cons ku (.cons w .nil))))) =
      sqvTail m w ku ch cl cr := by
  unfold sqvTailB sqvTail
  let τ : Env (SL.Ctx [] 5) := .cons cr (.cons cl (.cons ch (.cons ku (.cons w .nil))))
  simp only [Exp.evalM]
  refine (SL.compile_evalM (Γ := []) m pool sqvOps 5 _ τ).trans ?_
  simp only [Exp.evalM]
  have e : SL.vals _ (SL.runEnvM m sqvOps 5 τ) = sqvVals m w ku ch cl cr := by
    rw [SL.vals_runEnvM]; rfl
  have e1 : (SL.varIR (Γ := []) (SL.after sqvOps 5) 4).evalM m pool (SL.runEnvM m sqvOps 5 τ) =
      (sqvVals m w ku ch cl cr).getD 4 (SL.word 0) := by
    rw [SL.varIR_evalM, e]
  have e2 := SL.varIR_evalM (Γ := []) m pool (SL.after sqvOps 5 + 1) 1
    (.cons ((sqvVals m w ku ch cl cr).getD 4 (SL.word 0)) (SL.runEnvM m sqvOps 5 τ))
  rw [e1]
  refine (congrArg (fun t => fixDDIR.evalM m pool (.cons t (.cons ((sqvVals m w ku ch cl cr).getD 4 (SL.word 0))
    (SL.runEnvM m sqvOps 5 τ)))) (e2.trans ?_)).trans (fixDDIR_evalM m pool _ _ _)
  change (_ :: SL.vals _ (SL.runEnvM m sqvOps 5 τ)).getD 1 (SL.word 0) = _
  rw [e, List.getD_cons_succ]

/-- A call of five arguments, for any program `K`, so that the tail need not be unfolded. -/
private theorem call5_evalM (K : Exp [.f64, .f64, .f64, .f64, .f64] .f64) (name : String) (ns : List String)
    (w ku ch cl cr : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ns) name .hot K
      (.tcons w (.tcons ku (.tcons ch (.tcons cl (.tcons cr .tnil)))))).evalM m pool ρ =
      K.evalM m pool (.cons (cr.evalM m pool ρ) (.cons (cl.evalM m pool ρ) (.cons (ch.evalM m pool ρ)
        (.cons (ku.evalM m pool ρ) (.cons (w.evalM m pool ρ) .nil))))) := rfl

theorem sqvTailIR_evalM (w ku ch cl cr : Exp Γ .f64) (ρ : Env Γ) :
    (sqvTailIR w ku ch cl cr).evalM m pool ρ = sqvTail m (w.evalM m pool ρ) (ku.evalM m pool ρ)
      (ch.evalM m pool ρ) (cl.evalM m pool ρ) (cr.evalM m pool ρ) :=
  (call5_evalM m pool sqvTailB _ _ w ku ch cl cr ρ).trans (sqvTailB_evalM m pool _ _ _ _ _)

theorem sqvCorrIR_evalM (w zh : Exp Γ .f64) (ρ : Env Γ) :
    (sqvCorrIR w zh).evalM m pool ρ = sqvCorr m (w.evalM m pool ρ) (zh.evalM m pool ρ) := rfl

set_option maxRecDepth 20000 in
theorem sqvAsinKIR_evalM (a : Binary64) (ρ : Env Γ) :
    (sqvAsinKIR (Γ := Γ)).evalM m pool (.cons a ρ) = sqvAsinK m a := by
  simp only [sqvAsinKIR, sqvAsinK, Exp.evalM, Env.get, sqvTailIR_evalM, sqvCorrIR_evalM]

set_option maxRecDepth 20000 in
theorem sqvAcosKIR_evalM (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (sqvAcosKIR (Γ := Γ)).evalM m pool (.cons a (.cons ux ρ)) = sqvAcosK m a ux := by
  simp only [sqvAcosKIR, sqvAcosK, Exp.evalM, Env.get, sqvTailIR_evalM, sqvCorrIR_evalM]

end

theorem asinSqvFn_runM (name : String) (m : Mode) (x : Binary64) :
    (asinSqvFn name).runM m x = asinGF (sqvAsinK m) x := by
  unfold asinSqvFn Fn1D.runM asinGF a64SgnIR
  simp only [Exp.evalM, Env.get, sqvAsinKIR_evalM, decide_eq_true_eq]
  by_cases h : (absW x).toNat < 0x3e50000000000000
  · have h1 : (absW x).toNat < wOne64 := h.trans (by decide)
    rw [ite_eq_left h1, ite_eq_left h]
    exact ite_eq_left h
  · have h' : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e50000000000000#64).toNat := h
    rw [ite_eq_right h, ite_eq_right h']
    rfl

/-- `acos` in the mode `m`. -/
theorem acosSqvFn_runM (name : String) (m : Mode) (x : Binary64) :
    (acosSqvFn name).runM m x =
      if (absW x).toNat < 0x3e50000000000000 then
        fixDD m (d64 wPI2h) (ExecFloat.Binary.sub (d64 wPI2l) x m)
      else acosGF (sqvAcosK m) x := by
  unfold acosSqvFn Fn1D.runM acosGF
  simp only [Exp.evalM, Env.get, sqvAcosKIR_evalM, fixDDIR_evalM, decide_eq_true_eq]
  by_cases h : (absW x).toNat < 0x3e50000000000000
  · rw [ite_eq_left h]
    exact ite_eq_left h
  · have h3 : ¬ (absW x).toNat < 0x3c80000000000000 := fun t => h (t.trans (by decide))
    have h' : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e50000000000000#64).toNat := h
    rw [ite_eq_right h, ite_eq_right h3, ite_eq_right h']
    rfl

/-! ## The functions -/

/-- **`asin`** in the directed modes. -/
theorem asinSqv_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {p : ℤ}
    (hp : 0 ≤ p) : AsinSpec64 ((asinSqvFn name).runM m) p := by
  rw [show (asinSqvFn name).runM m = asinGF (sqvAsinK m) from funext (asinSqvFn_runM name m)]
  exact asinGF_spec hp (sqvAsinK_core hm hp)

private theorem acos_small {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (fx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 26) :
    Fin64 (fixDD m (d64 wPI2h) (ExecFloat.Binary.sub (d64 wPI2l) x m)) ∧
      |val (fixDD m (d64 wPI2h) (ExecFloat.Binary.sub (d64 wPI2l) x m)) - Real.arccos (val x)| ≤
        ulp (Real.arccos (val x)) := by
  obtain ⟨fh, vh⟩ := sp64_PI2h
  obtain ⟨fl, vl⟩ := sp64_PI2l
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hX := abs_le.1 h
  have b0 : |val (d64 wPI2l) - val x| ≤ 1 / 2 ^ 25 := by
    rw [vl, abs_le]; constructor <;> norm_num at hX ⊢ <;> linarith only [hX.1, hX.2]
  obtain ⟨fs, es⟩ := subM_err m fl fx (b0.trans (le_trans (by norm_num) big))
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by unfold η; norm_num
  rw [hu] at es
  have es' : |val (ExecFloat.Binary.sub (d64 wPI2l) x m) - (val (d64 wPI2l) - val x)| ≤ 1 / 2 ^ 76 :=
    es.trans ((add_le_add (mul_le_mul_of_nonneg_left b0 (by norm_num)) hη).trans (by norm_num))
  set l := ExecFloat.Binary.sub (d64 wPI2l) x m
  have t := sp64_asin_tiny h
  have t2 := sp64_asin_small (h.trans (by norm_num))
  have hpi := Real.pi_gt_d2
  have hpi4 := Real.pi_lt_four
  norm_num at hpi
  have t3 := abs_le.1 t2
  have t4 : |Real.arcsin (val x)| ≤ 1 / 2 ^ 24 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith only [t3.1, t3.2, hX.1, hX.2, h]
  have t5 := abs_le.1 (t.trans (div_le_div_of_nonneg_right t4 (by norm_num)))
  have p := abs_le.1 sp64_pi2.1
  have q := abs_le.1 es'
  have k := abs_le.1 t4
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  refine fix_rel hm fh fs ?_ (by linarith only [hpi, k.2]) (by linarith only [hpi4, k.1]) ?_
  · have := abs_le_of_sub es'
    rw [vh, abs_of_pos (by norm_num : (0 : ℝ) < 884279719003555 / 2 ^ 49)]
    refine (this.trans (add_le_add b0 le_rfl)).trans (by norm_num)
  · rw [abs_le]
    constructor
    · linarith only [p.1, q.1, t5.1, t5.2, hpi, k.1, k.2]
    · linarith only [p.2, q.2, t5.1, t5.2, hpi, k.1, k.2]

/-- **`acos`** in the directed modes. -/
theorem acosSqv_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {p : ℤ}
    (hp : 0 ≤ p) : AcosSpec64 ((acosSqvFn name).runM m) p := by
  obtain ⟨h1, h2⟩ := acosGF_spec hp (sqvAcosK_core hm hp)
  refine ⟨fun x fx hx => ?_, fun x hx => ?_⟩ <;> rw [acosSqvFn_runM] <;> split_ifs with h
  · have b := sp64_abs_le_of fx (c := 0x3e50000000000000) (by norm_num) (by rwa [sp64_absW] at h)
    rw [sp64_wa_as, max_eq_left (by norm_num)] at b
    obtain ⟨a, c⟩ := acos_small hm fx b
    exact ⟨a, pn_ulp_le hp c⟩
  · exact h1 x fx hx
  · refine absurd (sp64_dom (x := x) ?_) hx
    rw [sp64_absW] at h; unfold wOne64; omega
  · exact h2 x hx

/-! ## The programs that run them outside round-to-nearest -/

theorem asinSqv_alt {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AsinSpec64 f.run p) (name : String) (b : BitVec 64)
    (m : Mode) (hm : m.InC) : AsinSpec64 (f.runAlt64 (asinSqvFn name) b m) p := by
  by_cases h : m = .nearest
  · have e : f.runAlt64 (asinSqvFn name) b m = f.run := funext fun x => ite_eq_right fun t => t.1 h
    rw [e]; exact hf
  · obtain ⟨g1, g2, g3⟩ := asinSqv_spec name (hm.resolve_left h) hp
    obtain ⟨f1, f2, f3⟩ := hf
    refine ⟨fun x fx hx => ?_, fun x hx => ?_, fun x fx hx => ?_⟩ <;> unfold Fn1D.runAlt64 <;> split_ifs
    exacts [g1 x fx hx, f1 x fx hx, g2 x hx, f2 x hx, g3 x fx hx, f3 x fx hx]

theorem acosSqv_alt {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AcosSpec64 f.run p) (name : String) (b : BitVec 64)
    (m : Mode) (hm : m.InC) : AcosSpec64 (f.runAlt64 (acosSqvFn name) b m) p := by
  by_cases h : m = .nearest
  · have e : f.runAlt64 (acosSqvFn name) b m = f.run := funext fun x => ite_eq_right fun t => t.1 h
    rw [e]; exact hf
  · obtain ⟨g1, g2⟩ := acosSqv_spec name (hm.resolve_left h) hp
    obtain ⟨f1, f2⟩ := hf
    refine ⟨fun x fx hx => ?_, fun x hx => ?_⟩ <;> unfold Fn1D.runAlt64 <;> split_ifs
    exacts [g1 x fx hx, f1 x fx hx, g2 x hx, f2 x hx]

end Mathri.Atan
