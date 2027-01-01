/-
**The two-stage binary64 `asin`, `acos`, `asinpi`, `acospi` round right** (`asinRkF_main`,
`acosRkF_main`), on words that fit `κ = 1` or `1/π` (`RkInst`), wherever the program `rest` does. The
kernel's error is `1.395·2^-61·κ·|M|` (`rkKer_spec`), relative to the result:

* `asin` below `1/2`: `|M| = a ≤ arcsin a`; from `1/2` up `|M| ≤ 1` and `arcsin a ≥ π/6`;
* `acos` from `1/2` up: `|M| = 2z ≤ 2·arcsin z = arccos a`; below `1/2`, `|M| ≤ 1/2` and
  `arccos x ≥ π/3`, and below `-1/2`, `|M| ≤ 1` and `arccos x ≥ 2π/3`.
-/
module

public import Mathri.Atan.F64.CR.RowInst
import Mathri.Atan.F64.CR.RowKerF
import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The constants of the tests -/

private theorem crA {s L : Binary64} {f : ℝ} (h : ZNear (14 / 10 / 2 ^ 61) s L f)
    (hacc : bits64 (ztT s L (d64 wCrA)) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f := by
  have hd := of_decodes (w := wCrA) (q := 1 + 91 / 2 ^ 13) (by decide +kernel)
  have vc : val (d64 wCrA) = 1 + 91 / 2 ^ 13 := by rw [hd.2]; push_cast; ring
  exact zt_near h (by norm_num) (by norm_num) hd.1 (by rw [vc]; norm_num) (by rw [vc]; norm_num)
    (by rw [vc]; norm_num) hacc

private theorem crB {s L : Binary64} {f : ℝ} (h : ZNear (268 / 100 / 2 ^ 61) s L f)
    (hacc : bits64 (ztT s L (d64 wCrB)) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f := by
  have hd := of_decodes (w := wCrB) (q := 1 + 176 / 2 ^ 13) (by decide +kernel)
  have vc : val (d64 wCrB) = 1 + 176 / 2 ^ 13 := by rw [hd.2]; push_cast; ring
  exact zt_near h (by norm_num) (by norm_num) hd.1 (by rw [vc]; norm_num) (by rw [vc]; norm_num)
    (by rw [vc]; norm_num) hacc

private theorem crC {s L : Binary64} {f : ℝ} (h : ZNear (67 / 100 / 2 ^ 61) s L f)
    (hacc : bits64 (ztT s L (d64 wCrC)) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f := by
  have hd := of_decodes (w := wCrC) (q := 1 + 44 / 2 ^ 13) (by decide +kernel)
  have vc : val (d64 wCrC) = 1 + 44 / 2 ^ 13 := by rw [hd.2]; push_cast; ring
  exact zt_near h (by norm_num) (by norm_num) hd.1 (by rw [vc]; norm_num) (by rw [vc]; norm_num)
    (by rw [vc]; norm_num) hacc

/-! ## The functions on real numbers -/

private theorem asin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six]
  exact Real.arcsin_sin (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])

private theorem le_asin {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : z ≤ Real.arcsin z := by
  have h2 := Real.arcsin_nonneg.2 h0
  have := Real.sin_le h2
  rwa [Real.sin_arcsin (by linarith only [h0]) h1] at this

private theorem asin_le_half {z : ℝ} (h : z ≤ 1 / 2) : Real.arcsin z ≤ Real.pi / 6 := by
  rw [← asin_half]; exact Real.monotone_arcsin h

/-- `z = √((1 - a)/2)`, from `1/2` up. -/
private theorem hi_z {a : ℝ} (h0 : 1 / 2 ≤ a) (h1 : a < 1) :
    0 < √((1 - a) / 2) ∧ √((1 - a) / 2) ≤ 1 / 2 ∧
      √((1 - a) / 2) * √((1 - a) / 2) = (1 - a) * (1 / 2) ∧
      √(2 * (1 - a)) = 2 * √((1 - a) / 2) := by
  have hp : 0 < (1 - a) / 2 := by linarith only [h1]
  refine ⟨Real.sqrt_pos.2 hp, sq_sqrt_le hp.le (by linarith only [h0]), ?_, ?_⟩
  · rw [Real.mul_self_sqrt hp.le]; ring
  · rw [show 2 * (1 - a) = 2 ^ 2 * ((1 - a) / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]

/-- An error relative to `κ·|M|` as one relative to `f ≥ r·κ·|M|`. -/
private theorem near {s L : Binary64} {κ M ω f r eps : ℝ} (fs : Fin64 s) (fL : Fin64 L)
    (hE : |val s + val L - f| ≤ κ * |M| * (1395 / 1000 / 2 ^ 61) + ω / 2 ^ 88 + 1 / 2 ^ 180)
    (hL : |val L| ≤ κ * |M| / 2 ^ 9 + ω / 2 ^ 46 + 1 / 2 ^ 180) (hf : 0 < f) (hf1 : f ≤ 2 ^ 12)
    (hr : κ * |M| ≤ r * f) (hr2 : r ≤ 39 / 20) (hω : ω ≤ 8 * f) (hf0 : 1 / 2 ^ 60 ≤ f)
    (he : r * (1395 / 1000 / 2 ^ 61) + 1 / 2 ^ 80 ≤ eps) : ZNear eps s L f := by
  have hfa : |f| = f := abs_of_pos hf
  have h1 := mul_le_mul_of_nonneg_right he hf.le
  have h2 := mul_le_mul_of_nonneg_right hr2 hf.le
  refine ⟨fs, fL, ?_, ?_, ?_, ?_⟩ <;> rw [hfa]
  · linarith only [hE, h1, hr, hω, hf0]
  · linarith only [hL, hr, h2, hω, hf0]
  · exact le_trans (by norm_num) hf0
  · exact hf1

theorem rk_range {lo n : ℕ} {x : Binary64} (hlo : lo < 2 ^ 63) (hn : lo + n = 0x3ff0000000000000)
    (h : (absW x - BitVec.ofNat 64 lo).toNat < n) :
    lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
  rw [BitVec.toNat_sub, sp64_absW, BitVec.toNat_ofNat] at h
  omega

private theorem lo_iff {a : Binary64} (fa : Fin64 a) : rkLo a = true ↔ val a < 1 / 2 := by
  unfold rkLo
  rw [decide_eq_true_iff, lt_iff fa sq_half.1, sq_half.2]

/-! ## The arms -/

section
variable {W : RkW} {κ : ℝ} (hI : RkInst W κ)
include hI

private theorem ch_ge : κ * (Real.pi / 2) - 1 / 2 ^ 49 ≤ val (d64 W.wCh) ∧ val (d64 W.wCh) ≤ 2 := by
  have h1 := abs_le.1 hI.hC
  have h2 := abs_le.1 hI.hCl
  have h3 := mul_le_mul_of_nonneg_right hI.κ1 (show 0 ≤ Real.pi / 2 by positivity)
  constructor
  · linarith only [h1.1, h2.2]
  · linarith only [h1.2, h2.1, h3, Real.pi_lt_d2]

private theorem dh_ge : κ * Real.pi - 1 / 2 ^ 49 ≤ val (d64 W.wDh) ∧ val (d64 W.wDh) ≤ 4 := by
  have h1 := abs_le.1 hI.hD
  have h2 := abs_le.1 hI.hDl
  have h3 := mul_le_mul_of_nonneg_right hI.κ1 Real.pi_pos.le
  constructor
  · linarith only [h1.1, h2.2]
  · linarith only [h1.2, h2.1, h3, Real.pi_lt_d2]

/-- Below `1/2`, on `m = ±a`. -/
theorem lo_ker {a m C Cl : Binary64} {Cs ω : ℝ} (fa : Fin64 a) (h0 : 0 < val a)
    (h1 : val a < 1 / 2) (fm : Fin64 m) (hma : |val m| = val a) (fC : Fin64 C) (fCl : Fin64 Cl)
    (hC1 : val C ≤ 4) (hC : |val C + val Cl - Cs| ≤ ω / 2 ^ 90) (hCl : |val Cl| ≤ ω / 2 ^ 50)
    (hω : (ω = 0 ∧ val C = 0) ∨ (ω = 1 ∧ 5 / 4 * κ * |val m| + 1 / 2 ^ 50 ≤ val C ∧ 1 / 4 ≤ val C)) :
    Fin64 (rkKer W.T a a m (d64 wZero64) C Cl).1 ∧ Fin64 (rkKer W.T a a m (d64 wZero64) C Cl).2 ∧
      |val (rkKer W.T a a m (d64 wZero64) C Cl).1 + val (rkKer W.T a a m (d64 wZero64) C Cl).2 -
        (Cs + val m * (κ * (Real.arcsin (val a) / val a)))| ≤
        κ * |val m| * (1395 / 1000 / 2 ^ 61) + ω / 2 ^ 88 + 1 / 2 ^ 180 ∧
      |val (rkKer W.T a a m (d64 wZero64) C Cl).2| ≤
        κ * |val m| / 2 ^ 9 + ω / 2 ^ 46 + 1 / 2 ^ 180 := by
  obtain ⟨fz, vz⟩ := sp64_zero64
  exact rkKer_spec hI fa fa fm fz fC fCl h0 h1.le rfl (by rw [hma]; linarith only [h1])
    (by rw [vz, add_zero, sub_self, abs_zero]; positivity) (by rw [vz, abs_zero]; positivity)
    (Or.inl vz) hC1 hC hCl hω

/-- From `1/2` up, on `M = ±2z`. -/
theorem hi_ker {a m ml C Cl : Binary64} {σ Cs ω : ℝ} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a)
    (h1 : val a < 1) (hσ : σ = 1 ∨ σ = -1) (fm : Fin64 m) (fml : Fin64 ml)
    (hm : val m = σ * val (rkM a)) (hml : val ml = σ * val (rkMl a)) (fC : Fin64 C)
    (fCl : Fin64 Cl) (hC1 : val C ≤ 4) (hC : |val C + val Cl - Cs| ≤ ω / 2 ^ 90)
    (hCl : |val Cl| ≤ ω / 2 ^ 50)
    (hω : (ω = 0 ∧ val C = 0) ∨ (ω = 1 ∧ 5 / 4 * κ + 1 / 2 ^ 50 ≤ val C ∧ 1 / 4 ≤ val C)) :
    Fin64 (rkKer W.T (d64 wOne64 - a) (d64 wHalf64) m ml C Cl).1 ∧
      Fin64 (rkKer W.T (d64 wOne64 - a) (d64 wHalf64) m ml C Cl).2 ∧
      |val (rkKer W.T (d64 wOne64 - a) (d64 wHalf64) m ml C Cl).1 +
        val (rkKer W.T (d64 wOne64 - a) (d64 wHalf64) m ml C Cl).2 -
        (Cs + σ * (κ * (2 * Real.arcsin √((1 - val a) / 2))))| ≤
        κ * |2 * √((1 - val a) / 2)| * (1395 / 1000 / 2 ^ 61) + ω / 2 ^ 88 + 1 / 2 ^ 180 ∧
      |val (rkKer W.T (d64 wOne64 - a) (d64 wHalf64) m ml C Cl).2| ≤
        κ * |2 * √((1 - val a) / 2)| / 2 ^ 9 + ω / 2 ^ 46 + 1 / 2 ^ 180 := by
  obtain ⟨z0, z1, zz, z2⟩ := hi_z h0 h1
  obtain ⟨g1, g2, -, g4, g5⟩ := rr_sqrt fa h0 h1
  rw [z2] at g4 g5
  set z := √((1 - val a) / 2)
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fh, vh⟩ := sq_half
  obtain ⟨fs, es⟩ := sub_sterb f1 fa (by rw [v1]; linarith only [h0]) (by rw [v1]; linarith only [h1])
    (by rw [v1]; norm_num)
  rw [v1] at es
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have h2z : |2 * z| = 2 * z := abs_of_pos (by linarith only [z0])
  have hMa : |σ * (2 * z)| = |2 * z| := by rw [abs_mul, hσa, one_mul]
  have key := rkKer_spec hI fs fh fm fml fC fCl z0 z1 (M := σ * (2 * z)) (Cs := Cs) (ω := ω)
    (by rw [es, vh, zz]) (by rw [hMa, h2z]; linarith only [z1])
    (by
      rw [hm, hml, hMa, h2z, show σ * val (rkM a) + σ * val (rkMl a) - σ * (2 * z) =
        σ * (val (rkM a) + val (rkMl a) - 2 * z) by ring, abs_mul, hσa, one_mul]
      exact g4)
    (by rw [hml, hMa, h2z, abs_mul, hσa, one_mul]; exact g5)
    (Or.inr fun zj j fz vz hd => by
      rw [es, vh] at hd ⊢
      exact (rr_tB fa h0 h1 fz vz hd).2)
    hC1 hC hCl (hω.imp id fun h => ⟨h.1, by
      rw [hMa, h2z]
      have : κ * (2 * z) ≤ κ * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [z1]) (by linarith only [hI.κ0])
      linarith only [this, h.2.1], h.2.2⟩)
  rw [hMa, show σ * (2 * z) * (κ * (Real.arcsin z / z)) = σ * (κ * (2 * Real.arcsin z)) by
    field_simp] at key
  exact key

/-- **`asin` on `a = |x|`.** -/
private theorem asinK_lo {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 40 ≤ val a)
    (h1 : val a < 1 / 2) :
    ZNear (14 / 10 / 2 ^ 61) (asinRkK W a).1 (asinRkK W a).2 (κ * Real.arcsin (val a)) := by
  have hlo : rkLo a = true := decide_eq_true ((lt_iff fa sq_half.1).2 (by rw [sq_half.2]; exact h1))
  have hp : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨fz, vz⟩ := sp64_zero64
  unfold asinRkK
  simp only [hlo, ↓reduceIte]
  obtain ⟨k1, k2, k3, k4⟩ := lo_ker hI (ω := 0) (Cs := 0) fa hp h1 fa (abs_of_pos hp) fz fz
    (by rw [vz]; norm_num) (by rw [vz]; norm_num) (by rw [vz]; norm_num) (Or.inl ⟨rfl, vz⟩)
  rw [show (0 : ℝ) + val a * (κ * (Real.arcsin (val a) / val a)) = κ * Real.arcsin (val a) by
    field_simp; ring] at k3
  have hκ0 := hI.κ0
  have ha := le_asin hp.le (by linarith only [h1])
  have hm : κ * |val a| ≤ κ * Real.arcsin (val a) := by
    rw [abs_of_pos hp]; exact mul_le_mul_of_nonneg_left ha (by linarith only [hκ0])
  have hf0 : 3 / 10 * (1 / 2 ^ 40) ≤ κ * Real.arcsin (val a) :=
    mul_le_mul hκ0 (h0.trans ha) (by positivity) (by linarith only [hκ0])
  have hf1 : κ * Real.arcsin (val a) ≤ 1 * 1 :=
    mul_le_mul hI.κ1 ((asin_le_half h1.le).trans (by linarith only [Real.pi_lt_d2]))
      (hp.le.trans ha) (by norm_num)
  exact near (r := 1) k1 k2 k3 k4 (by linarith only [hf0]) (by linarith only [hf1])
    (by linarith only [hm]) (by norm_num) (by linarith only [hf0]) (by linarith only [hf0])
    (by norm_num)

private theorem asinK_hi {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    ZNear (268 / 100 / 2 ^ 61) (asinRkK W a).1 (asinRkK W a).2 (κ * Real.arcsin (val a)) := by
  have hlo : rkLo a = false :=
    decide_eq_false fun h => absurd ((lt_iff fa sq_half.1).1 h) (by rw [sq_half.2]; linarith only [h0])
  obtain ⟨g1, g2, -, -, -⟩ := rr_sqrt fa h0 h1
  have hκ0 := hI.κ0
  obtain ⟨c0, c1⟩ := ch_ge hI
  have hpi := Real.pi_gt_d2
  have hκp : κ * (157 / 100) ≤ κ * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hpi]) (by linarith only [hκ0])
  unfold asinRkK
  simp only [hlo, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨k1, k2, k3, k4⟩ := hi_ker hI (σ := -1) (ω := 1) (Cs := κ * (Real.pi / 2)) fa h0 h1
    (Or.inr rfl) (neg_fin g1) (neg_fin g2) (by rw [val_neg g1]; ring) (by rw [val_neg g2]; ring)
    hI.ch hI.cl (by linarith only [c1]) hI.hC hI.hCl
    (Or.inr ⟨rfl, by linarith only [c0, hκp, hκ0], by linarith only [c0, hκp, hκ0]⟩)
  rw [show κ * (Real.pi / 2) + -1 * (κ * (2 * Real.arcsin √((1 - val a) / 2))) =
    κ * Real.arcsin (val a) by rw [sq_halve h0 h1.le]; ring] at k3
  obtain ⟨z0, z1, -, -⟩ := hi_z h0 h1
  have ha : Real.pi / 6 ≤ Real.arcsin (val a) := by
    rw [← asin_half]; exact Real.monotone_arcsin h0
  have hf0 : κ * (5233 / 10000) ≤ κ * Real.arcsin (val a) :=
    mul_le_mul_of_nonneg_left (by linarith only [ha, hpi]) (by linarith only [hκ0])
  have hf1 : κ * Real.arcsin (val a) ≤ 1 * 2 :=
    mul_le_mul hI.κ1 ((Real.arcsin_le_pi_div_two _).trans (by linarith only [Real.pi_lt_d2]))
      (by linarith only [ha, hpi]) (by norm_num)
  have hm : κ * |2 * √((1 - val a) / 2)| ≤ κ * 1 := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hκ0])
    rw [abs_of_pos (by linarith only [z0])]; linarith only [z1]
  exact near (r := 10000 / 5233) k1 k2 k3 k4 (by linarith only [hf0, hκ0])
    (by linarith only [hf1]) (by linarith only [hm, hf0]) (by norm_num)
    (by linarith only [hf0, hκ0]) (by linarith only [hf0, hκ0]) (by norm_num)

/-- **`acos` below `1/2`.** -/
private theorem acosK_lo {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (hax : |val x| = val a)
    (h0 : 0 < val a) (h1 : val a < 1 / 2) :
    ZNear (67 / 100 / 2 ^ 61) (acosRkK W a x).1 (acosRkK W a x).2 (κ * Real.arccos (val x)) := by
  have hlo : rkLo a = true := decide_eq_true ((lt_iff fa sq_half.1).2 (by rw [sq_half.2]; exact h1))
  have hκ0 := hI.κ0
  obtain ⟨c0, c1⟩ := ch_ge hI
  have hpi := Real.pi_gt_d2
  have hκp : κ * (157 / 100) ≤ κ * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hpi]) (by linarith only [hκ0])
  have hma : |val (-x)| = val a := by rw [val_neg fx, abs_neg, hax]
  have hκa : κ * val a ≤ κ * (1 / 2) := mul_le_mul_of_nonneg_left h1.le (by linarith only [hκ0])
  unfold acosRkK
  simp only [hlo, ↓reduceIte]
  obtain ⟨k1, k2, k3, k4⟩ := lo_ker hI (ω := 1) (Cs := κ * (Real.pi / 2)) fa h0 h1 (neg_fin fx) hma
    hI.ch hI.cl (by linarith only [c1]) hI.hC hI.hCl
    (Or.inr ⟨rfl, by rw [hma]; linarith only [c0, hκp, hκ0, hκa], by linarith only [c0, hκp, hκ0]⟩)
  have hodd : val x * Real.arcsin (val a) = val a * Real.arcsin (val x) := by
    rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← hax, h]
    · rw [← hax, h, Real.arcsin_neg]; ring
  rw [show κ * (Real.pi / 2) + val (-x) * (κ * (Real.arcsin (val a) / val a)) =
    κ * Real.arccos (val x) by
      rw [val_neg fx, Real.arccos_eq_pi_div_two_sub_arcsin, show -val x *
        (κ * (Real.arcsin (val a) / val a)) = -(κ * (val x * Real.arcsin (val a)) / val a) by ring,
        hodd]
      field_simp
      ring] at k3
  rw [hma] at k3 k4
  have hx := abs_le.1 (hax.le.trans h1.le)
  have h6 := asin_le_half hx.2
  have h7 : -(Real.pi / 6) ≤ Real.arcsin (val x) := by
    have := asin_le_half (z := -val x) (by linarith only [hx.1])
    rw [Real.arcsin_neg] at this; linarith only [this]
  have hac : Real.pi / 3 ≤ Real.arccos (val x) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith only [h6]
  have hac1 : Real.arccos (val x) ≤ 4 := (Real.arccos_le_pi _).trans (by linarith only [Real.pi_lt_d2])
  have hf0 : κ * (10466 / 10000) ≤ κ * Real.arccos (val x) :=
    mul_le_mul_of_nonneg_left (by linarith only [hac, hpi]) (by linarith only [hκ0])
  have hf1 : κ * Real.arccos (val x) ≤ 1 * 4 :=
    mul_le_mul hI.κ1 hac1 (Real.arccos_nonneg _) (by norm_num)
  exact near (M := val a) (r := 5000 / 10466) k1 k2 (by rw [abs_of_pos h0]; exact k3)
    (by rw [abs_of_pos h0]; exact k4) (by linarith only [hf0, hκ0]) (by linarith only [hf1])
    (by rw [abs_of_pos h0]; linarith only [hκa, hf0]) (by norm_num) (by linarith only [hf0, hκ0])
    (by linarith only [hf0, hκ0]) (by norm_num)

/-- **`acos` from `1/2` up.** -/
private theorem acosK_pos {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (hx : val x = val a)
    (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    ZNear (14 / 10 / 2 ^ 61) (acosRkK W a x).1 (acosRkK W a x).2 (κ * Real.arccos (val x)) := by
  obtain ⟨fz, vz⟩ := sp64_zero64
  have hlo : rkLo a = false :=
    decide_eq_false fun h => absurd ((lt_iff fa sq_half.1).1 h) (by rw [sq_half.2]; linarith only [h0])
  have hneg : decide (x < d64 wZero64) = false :=
    decide_eq_false fun h => absurd ((lt_iff fx fz).1 h) (by rw [vz, hx]; linarith only [h0])
  obtain ⟨g1, g2, -, -, -⟩ := rr_sqrt fa h0 h1
  have hκ0 := hI.κ0
  unfold acosRkK
  simp only [hlo, hneg, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨k1, k2, k3, k4⟩ := hi_ker hI (σ := 1) (ω := 0) (Cs := 0) fa h0 h1 (Or.inl rfl) g1 g2
    (one_mul _).symm (one_mul _).symm fz fz (by rw [vz]; norm_num) (by rw [vz]; norm_num)
    (by rw [vz]; norm_num) (Or.inl ⟨rfl, vz⟩)
  have hac : Real.arccos (val x) = 2 * Real.arcsin √((1 - val a) / 2) := by
    rw [hx, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h0 h1.le]; ring
  rw [zero_add, one_mul, ← hac] at k3
  obtain ⟨z0, z1, zz, -⟩ := hi_z h0 h1
  obtain ⟨-, -, h54⟩ := sq_wB fa h0 h1
  have hzl : 1 / 2 ^ 27 ≤ √((1 - val a) / 2) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) h54)
  set z := √((1 - val a) / 2)
  have ha := le_asin z0.le (by linarith only [z1])
  have hm : κ * |2 * z| ≤ κ * Real.arccos (val x) := by
    rw [hac, abs_of_pos (by linarith only [z0])]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha]) (by linarith only [hκ0])
  have hf0 : 3 / 10 * (1 / 2 ^ 26) ≤ κ * Real.arccos (val x) :=
    mul_le_mul hκ0 (by rw [hac]; linarith only [ha, hzl]) (by positivity) (by linarith only [hκ0])
  have hf1 : κ * Real.arccos (val x) ≤ 1 * 4 :=
    mul_le_mul hI.κ1 ((Real.arccos_le_pi _).trans (by linarith only [Real.pi_lt_d2]))
      (Real.arccos_nonneg _) (by norm_num)
  exact near (r := 1) k1 k2 k3 k4 (by linarith only [hf0]) (by linarith only [hf1])
    (by linarith only [hm]) (by norm_num) (by linarith only [hf0]) (by linarith only [hf0])
    (by norm_num)

/-- **`acos` below `-1/2`.** -/
private theorem acosK_neg {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (hx : val x = -val a)
    (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    ZNear (67 / 100 / 2 ^ 61) (acosRkK W a x).1 (acosRkK W a x).2 (κ * Real.arccos (val x)) := by
  obtain ⟨fz, vz⟩ := sp64_zero64
  have hlo : rkLo a = false :=
    decide_eq_false fun h => absurd ((lt_iff fa sq_half.1).1 h) (by rw [sq_half.2]; linarith only [h0])
  have hneg : decide (x < d64 wZero64) = true :=
    decide_eq_true ((lt_iff fx fz).2 (by rw [vz, hx]; linarith only [h0]))
  obtain ⟨g1, g2, -, -, -⟩ := rr_sqrt fa h0 h1
  have hκ0 := hI.κ0
  obtain ⟨c0, c1⟩ := dh_ge hI
  have hpi := Real.pi_gt_d2
  have hκp : κ * (314 / 100) ≤ κ * Real.pi :=
    mul_le_mul_of_nonneg_left (by linarith only [hpi]) (by linarith only [hκ0])
  unfold acosRkK
  simp only [hlo, hneg, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨k1, k2, k3, k4⟩ := hi_ker hI (σ := -1) (ω := 1) (Cs := κ * Real.pi) fa h0 h1
    (Or.inr rfl) (neg_fin g1) (neg_fin g2) (by rw [val_neg g1]; ring) (by rw [val_neg g2]; ring)
    hI.dh hI.dl c1 hI.hD hI.hDl
    (Or.inr ⟨rfl, by linarith only [c0, hκp, hκ0], by linarith only [c0, hκp, hκ0]⟩)
  obtain ⟨z0, z1, -, -⟩ := hi_z h0 h1
  have hac : Real.arccos (val x) = Real.pi - 2 * Real.arcsin √((1 - val a) / 2) := by
    rw [hx, Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h0 h1.le]; ring
  rw [show κ * Real.pi + -1 * (κ * (2 * Real.arcsin √((1 - val a) / 2))) =
    κ * Real.arccos (val x) by rw [hac]; ring] at k3
  have h6 := asin_le_half z1
  have hf0 : κ * (20933 / 10000) ≤ κ * Real.arccos (val x) :=
    mul_le_mul_of_nonneg_left (by rw [hac]; linarith only [h6, hpi]) (by linarith only [hκ0])
  have hf1 : κ * Real.arccos (val x) ≤ 1 * 4 :=
    mul_le_mul hI.κ1 ((Real.arccos_le_pi _).trans (by linarith only [Real.pi_lt_d2]))
      (Real.arccos_nonneg _) (by norm_num)
  have hm : κ * |2 * √((1 - val a) / 2)| ≤ κ * 1 := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hκ0])
    rw [abs_of_pos (by linarith only [z0])]; linarith only [z1]
  exact near (r := 10000 / 20933) k1 k2 k3 k4 (by linarith only [hf0, hκ0])
    (by linarith only [hf1]) (by linarith only [hm, hf0]) (by norm_num)
    (by linarith only [hf0, hκ0]) (by linarith only [hf0, hκ0]) (by norm_num)

/-! ## The programs -/

/-- The kernel of `asin`, whatever the side of `1/2`. -/
theorem asinRkK_near {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a < 1) :
    ZNear (268 / 100 / 2 ^ 61) (asinRkK W a).1 (asinRkK W a).2 (κ * Real.arcsin (val a)) := by
  rcases lt_or_ge (val a) (1 / 2) with h | h
  · obtain ⟨k1, k2, k3, k4⟩ := asinK_lo hI fa (le_trans (by norm_num) h0) h
    exact ⟨k1, k2, k3.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), k4⟩
  · exact asinK_hi hI fa h h1

/-- The kernel of `acos`, whatever the side of `±1/2`. -/
theorem acosRkK_near {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (hax : |val x| = val a)
    (h0 : 0 < val a) (h1 : val a < 1) :
    ZNear (14 / 10 / 2 ^ 61) (acosRkK W a x).1 (acosRkK W a x).2 (κ * Real.arccos (val x)) := by
  have w : ∀ {s L : Binary64} {f : ℝ}, ZNear (67 / 100 / 2 ^ 61) s L f → ZNear (14 / 10 / 2 ^ 61) s L f :=
    fun ⟨k1, k2, k3, k4⟩ =>
      ⟨k1, k2, k3.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), k4⟩
  rcases lt_or_ge (val a) (1 / 2) with h | h
  · exact w (acosK_lo hI fa fx hax h0 h)
  · rcases abs_cases (val x) with ⟨e, -⟩ | ⟨e, -⟩
    · exact acosK_pos hI fa fx (by rw [← e]; exact hax) h h1
    · exact w (acosK_neg hI fa fx (by rw [← hax, e]; ring) h h1)

/-- **What the first stage of `asin` returns** where its test passes, for `2^-40 ≤ |x| < 1`. -/
theorem asinRk_arm {x : Binary64} (hx : Fin64 x) (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h0 : 1 / 2 ^ 40 ≤ |val x|) (h1 : |val x| < 1)
    (ht : bits64 (ztT (asinRkK W (d64 (absW x).toNat)).1 (asinRkK W (d64 (absW x).toNat)).2
        (if rkLo (d64 (absW x).toNat) = true then d64 wCrA else d64 wCrB)) =
      bits64 (ztY (asinRkK W (d64 (absW x).toNat)).1 (asinRkK W (d64 (absW x).toNat)).2)) :
    Fin64 (a64Sgn (ztY (asinRkK W (d64 (absW x).toNat)).1 (asinRkK W (d64 (absW x).toNat)).2) x) ∧
      val (a64Sgn (ztY (asinRkK W (d64 (absW x).toNat)).1 (asinRkK W (d64 (absW x).toNat)).2) x) =
        Model.roundAt fmt (κ * Real.arcsin (val x)) := by
  obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
  rw [hxa, ← va] at h0 h1
  generalize d64 (absW x).toNat = a at *
  have hodd : ∀ t, κ * Real.arcsin (-t) = -(κ * Real.arcsin t) := fun t => by
    rw [Real.arcsin_neg]; ring
  rcases lt_or_ge (val a) (1 / 2) with hh | hh
  · rw [ite_eq_left ((lo_iff fa).2 hh)] at ht
    obtain ⟨fy, vy⟩ := crA (asinK_lo hI fa h0 hh) ht
    rw [va] at vy
    exact fk_odd_cr (g := fun t => κ * Real.arcsin t) hodd hx hn fy vy
  · rw [ite_eq_right fun h' => absurd ((lo_iff fa).1 h') (not_lt.2 hh)] at ht
    obtain ⟨fy, vy⟩ := crB (asinK_hi hI fa hh h1) ht
    rw [va] at vy
    exact fk_odd_cr (g := fun t => κ * Real.arcsin t) hodd hx hn fy vy

/-- **The two-stage `asin`** rounds right where `rest` does. -/
theorem asinRkF_main {rest : Binary64 → Binary64} {x : Binary64} (hx : Fin64 x)
    (hr : Fin64 (rest x) ∧ val (rest x) = Model.roundAt fmt (κ * Real.arcsin (val x))) :
    Fin64 (asinRkF W rest x) ∧
      val (asinRkF W rest x) = Model.roundAt fmt (κ * Real.arcsin (val x)) := by
  unfold asinRkF
  by_cases h : (absW x - 0x3e50000000000000#64).toNat < 0x01a0000000000000
  · rw [ite_eq_left h]
    obtain ⟨hlo, hhi⟩ := rk_range (lo := 0x3e50000000000000) (n := 0x01a0000000000000)
      (by norm_num) (by norm_num) h
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, va, hxa⟩ := sp64_abs hx hn
    have ha0 : 1 / 2 ^ 26 ≤ |val x| := by
      rw [hxa, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)
    have ha1 : |val x| < 1 := by rw [hxa, ← sp64_wa_one]; exact sp64_lt hn hhi
    exact iteInduction (motive := fun y => Fin64 y ∧ val y = Model.roundAt fmt (κ * Real.arcsin (val x)))
      (fun ht => asinRk_arm hI hx hn (le_trans (by norm_num) ha0) ha1 ht) fun _ => hr
  · rw [ite_eq_right h]; exact hr

/-- **The two-stage `acos`** rounds right where `rest` does. -/
theorem acosRkF_main {rest : Binary64 → Binary64} {x : Binary64} (hx : Fin64 x)
    (hr : Fin64 (rest x) ∧ val (rest x) = Model.roundAt fmt (κ * Real.arccos (val x))) :
    Fin64 (acosRkF W rest x) ∧
      val (acosRkF W rest x) = Model.roundAt fmt (κ * Real.arccos (val x)) := by
  unfold acosRkF
  by_cases h : (absW x - 0x3c80000000000000#64).toNat < 0x0370000000000000
  · rw [ite_eq_left h]
    obtain ⟨hlo, hhi⟩ := rk_range (lo := 0x3c80000000000000) (n := 0x0370000000000000)
      (by norm_num) (by norm_num) h
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
    rw [← va] at hxa
    have ha0 : 0 < val (d64 (absW x).toNat) := by rw [va]; exact wordAbs_pos _
    have ha1 : val (d64 (absW x).toNat) < 1 := by rw [va, ← sp64_wa_one]; exact sp64_lt hn hhi
    dsimp only
    generalize d64 (absW x).toNat = a at *
    rcases lt_or_ge (val a) (1 / 2) with hh | hh
    · have hl : rkLo x = true := (lo_iff hx).2 (by
        have := le_abs_self (val x); linarith only [this, hxa, hh])
      have hk := acosK_lo hI fa hx hxa ha0 hh
      rw [ite_eq_left hl]
      split_ifs with ht
      · exact crC hk ht
      · exact hr
    · rcases abs_cases (val x) with ⟨e, -⟩ | ⟨e, -⟩
      · have ex : val x = val a := by rw [← e]; exact hxa
        have hl : ¬ rkLo x = true := fun h' =>
          absurd ((lo_iff hx).1 h') (by rw [ex]; exact not_lt.2 hh)
        have hk := acosK_pos hI fa hx ex hh ha1
        rw [ite_eq_right hl]
        split_ifs with ht
        · exact crA hk ht
        · exact hr
      · have ex : val x = -val a := by rw [← hxa, e]; ring
        have hl : rkLo x = true := (lo_iff hx).2 (by rw [ex]; linarith only [hh])
        have hk := acosK_neg hI fa hx ex hh ha1
        rw [ite_eq_left hl]
        split_ifs with ht
        · exact crC hk ht
        · exact hr
  · rw [ite_eq_right h]; exact hr

end

/-- Outside the range, `rest`. -/
theorem asinRkF_out {W : RkW} {rest : Binary64 → Binary64} {x : Binary64}
    (h : ¬ (0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000)) : asinRkF W rest x = rest x :=
  ite_eq_right_of_eq_false _ _ (eq_false fun h' => h
    (rk_range (lo := 0x3e50000000000000) (n := 0x01a0000000000000) (by norm_num) (by norm_num) h'))

theorem acosRkF_out {W : RkW} {rest : Binary64 → Binary64} {x : Binary64}
    (h : ¬ (0x3c80000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000)) : acosRkF W rest x = rest x :=
  ite_eq_right_of_eq_false _ _ (eq_false fun h' => h
    (rk_range (lo := 0x3c80000000000000) (n := 0x0370000000000000) (by norm_num) (by norm_num) h'))

end Mathri.Atan
