/-
**The specification of the binary64 `asin` and `acos` without FMA in every rounding mode**: `anfAsinHL_spec`
and `anfAcosHL_spec`, double-doubles within `11·2^-66` of the functions; the faithful endings on every
finite input, and the rounded ones.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Gap
public import Mathri.Atan.Spec
public import Mathri.Atan.F64.AnyMode.NoFma.ArcFn
public import Mathri.Atan.F64.AnyMode.NoFma.Spec
public import Mathri.Atan.F64.AnyMode.ArcSpec
import Mathri.Atan.F64.AnyMode.NoFma.ArcRed
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.PnShell
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Below `1` the word is below that of `1`. -/
private theorem anf_hi {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) : alt64Cond wArHi x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wArHi.toNat = 1023 * 2 ^ 52 from rfl]
  by_contra hc
  have := (le_abs_of_word hx (T := 1023) (by norm_num) (by omega)).1
  rw [show ((1023 : ℕ) : ℤ) - 1023 = 0 by norm_num, zpow_zero] at this
  exact absurd h1 (not_lt.2 this)

/-- On `[2^-27, 1)` the clamped `|x|` is `|x|`. -/
theorem anfArcA_eq {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|) (h1 : |val x| < 1) :
    anfArcA x = d64 (absW x).toNat := by
  have lo : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat := fun c =>
    absurd ((am_lo_cond hx).1 c) (not_lt.2 h0)
  have hi : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat := anf_hi hx h1
  unfold anfArcA anfArcClamp
  rw [ite_eq_right lo, ite_eq_left hi]

private theorem ar_big : (64 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
  rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem ar_zero : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
  have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- What the reduction gives for `|x|`: `T = arctan Q` and how it stands to the arcs. -/
private theorem anf_red (m : Mode) {a : Binary64} (fa : Fin64 a) (a0 : 1 / 2 ^ 27 ≤ val a)
    (a1 : val a < 1) :
    ∃ T : ℝ, Fin64 (anfArK m a).1 ∧ Fin64 (anfArK m a).2 ∧
      |val (anfArK m a).1 + val (anfArK m a).2 - T| ≤ T * (33 / 32) / 2 ^ 63 ∧
      |val (anfArK m a).2| ≤ T * (33 / 32) / 2 ^ 16 ∧ |val (anfArK m a).1| ≤ 1 ∧
      |val (anfArK m a).2| ≤ 1 / 2 ^ 16 ∧ 1 / 2 ^ 33 ≤ T ∧
      ((bits64 a).toNat < wArMid → arcsin (val a) = T ∧ arccos (val a) = π / 2 - T ∧
        T ≤ π / 4) ∧
      (¬ (bits64 a).toNat < wArMid → arcsin (val a) = π / 2 - T ∧ arccos (val a) = T ∧
        T ≤ 82 / 100) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨f1, f2, e, el, lo, c1, c2⟩ := anfArK_spec m fa a0 a1
  obtain ⟨T, hT⟩ : ∃ T, T = arctan (arQuot a) := ⟨_, rfl⟩
  rw [← hT] at e el lo
  have sq : val a ^ 2 = val a * val a := sq _
  have small : (bits64 a).toNat < wArMid → T ≤ π / 4 := fun h => by
    have := arctan_strictMono.monotone (c1 h).2
    rw [arctan_one] at this
    rw [hT]; exact this
  have large : ¬ (bits64 a).toNat < wArMid → T ≤ 82 / 100 := fun h => by
    have mono := arctan_strictMono.monotone (c2 h).2
    have d := Mathri.Real.abs_arctan_sub_le (a := 105 / 100) (b := 1) (by norm_num)
    rw [arctan_one] at d
    have d' := (abs_le.1 (d.trans (show |(105 / 100 : ℝ) - 1| / (1 + 105 / 100 * 1) ≤ 25 / 1000 by
      rw [abs_of_nonneg] <;> norm_num))).2
    rw [hT]; linarith only [mono, d', pi_lt_d4]
  have T1 : T ≤ 82 / 100 := by
    by_cases h : (bits64 a).toNat < wArMid
    · exact (small h).trans (by linarith only [pi_lt_d4])
    · exact large h
  have bl : |val (anfArK m a).2| ≤ 1 / 2 ^ 16 := el.trans (by linarith only [T1])
  have bh : |val (anfArK m a).1| ≤ 1 := by
    have h1 := abs_le.1 e
    have h2 := abs_le.1 bl
    have T0 : 0 ≤ T := le_trans (by positivity) lo
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, T1, T0]
  refine ⟨T, f1, f2, e, el, bh, bl, lo, fun h => ?_, fun h => ?_⟩
  · have eQ : arQuot a = val a / √(1 - val a ^ 2) := by
      unfold arQuot; rw [ite_eq_left h, sq]
    have s : arcsin (val a) = T := by
      rw [hT, eQ]; exact Mathri.Real.arcsin_eq_atan_div ap.le a1
    exact ⟨s, by rw [arccos_eq_pi_div_two_sub_arcsin, s], small h⟩
  · have eQ : arQuot a = √(1 - val a ^ 2) / val a := by
      unfold arQuot; rw [ite_eq_right h, sq]
    have s : arccos (val a) = T := by
      rw [hT, eQ]; exact Mathri.Real.arccos_eq_atan_div ap
    refine ⟨?_, s, large h⟩
    rw [← s, arccos_eq_pi_div_two_sub_arcsin]; ring

/-- The word of `|x|`, for `2^-27 ≤ |x|`. -/
private theorem ar_abs {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ Fin64 (d64 (absW x).toNat) ∧
      val (d64 (absW x).toNat) = |val x| := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h2 := abs_val_lt_of_word (x := x) (by omega)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 27 := by norm_num
    exact absurd (h2.trans h3) (not_lt.2 h0)
  obtain ⟨fa, -, va, vx⟩ := sp64_abs hx hn
  exact ⟨hn, fa, by rw [va, vx]⟩

private theorem ar_sgn {x r : Binary64} (hr : Fin64 r) :
    Fin64 (a64Sgn r x) ∧
      val (a64Sgn r x) = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) * val r := by
  rw [sp64_sgn]
  split_ifs
  · exact ⟨hr, (one_mul _).symm⟩
  · exact ⟨neg_fin hr, by rw [val_neg hr, neg_one_mul]⟩

/-- `x ≤ arcsin x` on `[0, 1]`. -/
private theorem ar_le_arcsin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ arcsin t := by
  have s : sin (arcsin t) = t := sin_arcsin (by linarith only [h0]) h1
  have := sin_le (arcsin_nonneg.2 h0)
  rwa [s] at this

/-- **`(h, l)` of `arcsin`**, within `11·2^-66`, in every rounding mode. -/
theorem anfAsinHL_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| < 1) :
    Fin64 (anfAsinHL m x).1 ∧ Fin64 (anfAsinHL m x).2 ∧
      |val (anfAsinHL m x).1 + val (anfAsinHL m x).2 - arcsin (val x)| ≤
        11 / 2 ^ 66 * |arcsin (val x)| ∧
      |val (anfAsinHL m x).2| ≤ |arcsin (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 40 ≤ |arcsin (val x)| := by
  obtain ⟨hn, fa, va⟩ := ar_abs hx h0
  have vx := sp64_val_sign hx hn
  rw [← (sp64_abs hx hn).2.2.2] at vx
  unfold anfAsinHL
  dsimp only
  rw [anfArcA_eq hx h0 h1]
  generalize d64 (absW x).toNat = a at *
  rw [← va] at h0 h1 vx
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨T, f1, f2, e, el, bh, bl, T0, small, large⟩ := anf_red m fa h0 h1
  -- the arc of `|x|`
  obtain ⟨c, hc⟩ : ∃ c, c = (if (bits64 a).toNat < wArMid then
      arComb m (d64 wZero64) (d64 wZero64) (anfArK m a).1 (anfArK m a).2
    else arComb m (d64 wPI2h) (d64 wPI2l) (-(anfArK m a).1) (-(anfArK m a).2)) := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨R, hR⟩ : ∃ R, R = arcsin (val a) := ⟨_, rfl⟩
  have Rlo : 1 / 2 ^ 27 ≤ R := by rw [hR]; exact h0.trans (ar_le_arcsin ap.le h1.le)
  have Rp : 0 < R := lt_of_lt_of_le (by positivity) Rlo
  have main : Fin64 c.1 ∧ Fin64 c.2 ∧ |val c.1 + val c.2 - R| ≤ 11 / 2 ^ 66 * R ∧
      |val c.2| ≤ R / 2 ^ 14 := by
    by_cases h : (bits64 a).toNat < wArMid
    · rw [ite_eq_left h] at hc
      obtain ⟨g1, g2, v1, v2⟩ := ar_comb0 m f1 f2 (bh.trans (by norm_num))
        (bl.trans (by norm_num))
      have ST : R = T := by rw [hR]; exact (small h).1
      rw [hc]
      refine ⟨g1, g2, ?_, ?_⟩
      · rw [v1, v2, ST]
        exact e.trans (by linarith only [T0])
      · rw [v2, ST]
        exact el.trans (by linarith only [T0])
    · rw [ite_eq_right h] at hc
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ar_pi2
      have nh := neg_fin f1
      have nl := neg_fin f2
      obtain ⟨g1, g2, g3, g4⟩ := ar_comb m p1 p2 nh nl p3 p4 p5 (by rwa [val_neg f1, abs_neg])
        (by rwa [val_neg f2, abs_neg])
      rw [val_neg f1, val_neg f2] at g3
      obtain ⟨s, -, T1⟩ := large h
      rw [← hR] at s
      have R75 : 75 / 100 ≤ R := by linarith only [s, T1, pi_gt_d4]
      have TR : T ≤ R * (1094 / 1000) := by linarith only [R75, T1, s, pi_gt_d4]
      rw [hc]
      refine ⟨g1, g2, ?_, g4.trans (by linarith only [R75])⟩
      have a1 := abs_le.1 g3
      have a2 := abs_le.1 e
      have a3 := abs_le.1 p6
      rw [abs_le]
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, s, TR, R75]
  obtain ⟨g1, g2, g3, g4⟩ := main
  obtain ⟨s1, v1⟩ := ar_sgn (x := x) g1
  obtain ⟨s2, v2⟩ := ar_sgn (x := x) g2
  refine ⟨s1, s2, ?_⟩
  rw [v1, v2]
  obtain ⟨σ, hσ, hv⟩ : ∃ σ : ℝ,
      (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (1 : ℝ) else -1) = σ ∧
      val x = σ * val a := ⟨_, rfl, vx⟩
  rw [hσ]
  have σ1 : σ = 1 ∨ σ = -1 := by rw [← hσ]; split_ifs <;> simp
  have aR : arcsin (val x) = σ * R := by
    rw [hv, hR]
    rcases σ1 with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, arcsin_neg]
  have aσ : |σ| = 1 := by rcases σ1 with rfl | rfl <;> simp
  rw [aR, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_mul, aσ, one_mul, one_mul, one_mul,
    abs_of_pos Rp]
  exact ⟨g3, g4, le_trans (by norm_num) Rlo⟩

/-- `|arcsin t - t| ≤ 2|t|³` below `2^-27`. -/
private theorem ar_tiny_arcsin {t : ℝ} (h : |t| < 1 / 2 ^ 27) :
    |t - arcsin t| ≤ |t| / 2 ^ 53 ∧ |t| ≤ |arcsin t| := by
  have key : ∀ y : ℝ, 0 ≤ y → y < 1 / 2 ^ 27 → y ≤ arcsin y ∧ arcsin y - y ≤ y / 2 ^ 53 := by
    intro y y0 y1
    have y2 : y ≤ 1 := y1.le.trans (by norm_num)
    have le := ar_le_arcsin y0 y2
    refine ⟨le, ?_⟩
    obtain ⟨s, hs⟩ : ∃ s, s = arcsin y := ⟨_, rfl⟩
    have sy : sin s = y := by rw [hs]; exact sin_arcsin (by linarith only [y0]) y2
    rw [← hs] at le ⊢
    have s0 : 0 ≤ s := by rw [hs]; exact arcsin_nonneg.2 y0
    have s1 : s ≤ 1 / 2 ^ 26 := by
      have m : y ≤ sin (1 / 2 ^ 26) := by
        have := Real.sin_ge_sub_cube (x := 1 / 2 ^ 26) (by positivity)
        exact y1.le.trans (le_trans (by norm_num) this)
      rw [hs]
      refine (arcsin_le_iff_le_sin ⟨by linarith only [y0], y2⟩ ⟨?_, ?_⟩).2 m
      · have := pi_pos
        linarith only [this, show (0 : ℝ) ≤ 1 / 2 ^ 26 by positivity]
      · have := pi_gt_three
        linarith only [this, show (1 : ℝ) / 2 ^ 26 ≤ 1 by norm_num]
    have c := Real.sin_ge_sub_cube s0
    rw [sy] at c
    have s2 : s * s ≤ 1 / 2 ^ 26 * (1 / 2 ^ 26) := mul_le_mul s1 s1 s0 (by positivity)
    have s3 : s ^ 3 ≤ 1 / 2 ^ 52 * s := by
      calc s ^ 3 = s * s * s := by ring
        _ ≤ 1 / 2 ^ 26 * (1 / 2 ^ 26) * s := mul_le_mul_of_nonneg_right s2 s0
        _ = _ := by ring
    linarith only [c, s3, s0]
  rcases le_total 0 t with t0 | t0
  · rw [abs_of_nonneg t0] at h ⊢
    obtain ⟨k1, k2⟩ := key t t0 h
    rw [abs_of_nonneg (t0.trans k1), abs_sub_comm, abs_of_nonneg (by linarith only [k1])]
    exact ⟨k2, k1⟩
  · rw [abs_of_nonpos t0] at h ⊢
    obtain ⟨k1, k2⟩ := key (-t) (by linarith only [t0]) h
    rw [arcsin_neg] at k1 k2
    rw [abs_of_nonpos (by linarith only [k1, t0] : arcsin t ≤ 0),
      abs_of_nonneg (by linarith only [k1] : 0 ≤ t - arcsin t)]
    exact ⟨by linarith only [k2], k1⟩

/-- **`(h, l)` of `arccos`**, within `11·2^-66`, in every rounding mode. -/
theorem anfAcosHL_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    Fin64 (anfAcosHL m x).1 ∧ Fin64 (anfAcosHL m x).2 ∧
      |val (anfAcosHL m x).1 + val (anfAcosHL m x).2 - arccos (val x)| ≤
        11 / 2 ^ 66 * |arccos (val x)| ∧
      |val (anfAcosHL m x).2| ≤ |arccos (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 40 ≤ |arccos (val x)| := by
  have big := ar_big
  have acos0 : 0 ≤ arccos (val x) := arccos_nonneg _
  rw [abs_of_nonneg acos0]
  unfold anfAcosHL
  dsimp only
  have htiny : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat ↔
      |val x| < 1 / 2 ^ 27 :=
    ⟨(am_lo_cond hx).1, fun h => by
      by_contra hc
      exact absurd ((am_lo_cond hx).2 hc) (not_le.2 h)⟩
  by_cases ht : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · rw [ite_eq_left ht]
    have hb := htiny.1 ht
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ar_pi2
    obtain ⟨k1, k2⟩ := ar_tiny_arcsin hb
    have bx : |val x| ≤ 1 := h1.le
    have d1 : |val (d64 wPI2l) - val x| ≤ 1 / 2 ^ 27 + 1 / 2 ^ 50 :=
      (abs_sub _ _).trans (by linarith only [p5, hb])
    obtain ⟨fl, el'⟩ := subM_err m p2 hx (d1.trans (le_trans (by norm_num) big))
    have el := am_weaken el'
    have el2 : |val (ExecFloat.Binary.sub (d64 wPI2l) x m) - (val (d64 wPI2l) - val x)| ≤
        1 / 2 ^ 78 := by linarith only [el, d1]
    have bl : |val (ExecFloat.Binary.sub (d64 wPI2l) x m)| ≤ 1 / 2 ^ 26 := by
      have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.sub (d64 wPI2l) x m))
        (val (d64 wPI2l) - val x)
      linarith only [this, el2, d1]
    have e : arccos (val x) = π / 2 - arcsin (val x) := arccos_eq_pi_div_two_sub_arcsin _
    have as1 : |arcsin (val x)| ≤ 1 / 2 ^ 26 := by
      have := abs_sub_abs_le_abs_sub (arcsin (val x)) (val x)
      rw [abs_sub_comm] at this
      linarith only [this, k1, hb]
    have R1 : 3 / 2 ≤ arccos (val x) := by
      have := (abs_le.1 as1).2
      linarith only [e, this, pi_gt_d4]
    refine ⟨p1, fl, ?_, bl.trans (by linarith only [R1]), le_trans (by norm_num) R1⟩
    have a1 := abs_le.1 el2
    have a2 := abs_le.1 p6
    have a3 := abs_le.1 (show |val x - arcsin (val x)| ≤ 1 / 2 ^ 80 by
      exact k1.trans (by linarith only [hb]))
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, e, R1]
  · rw [ite_eq_right ht]
    have h0 : 1 / 2 ^ 27 ≤ |val x| := not_lt.1 fun h => ht (htiny.2 h)
    rw [anfArcA_eq hx h0 h1]
    obtain ⟨hn, fa, va⟩ := ar_abs hx h0
    have vx := sp64_val_sign hx hn
    rw [← (sp64_abs hx hn).2.2.2] at vx
    generalize d64 (absW x).toNat = a at *
    rw [← va] at h0 h1 vx
    have ap : 0 < val a := lt_of_lt_of_le (by positivity) h0
    obtain ⟨T, f1, f2, e, el, bh, bl, T0, small, large⟩ := anf_red m fa h0 h1
    have T0' : 0 ≤ T := le_trans (by positivity) T0
    have nh := neg_fin f1
    have nl := neg_fin f2
    have bnh : |val (-(anfArK m a).1)| ≤ 1 := by rwa [val_neg f1, abs_neg]
    have bnl : |val (-(anfArK m a).2)| ≤ 1 / 2 ^ 16 := by rwa [val_neg f2, abs_neg]
    -- a combination with `π/2` or `π`, for an arc from `7/10`
    have comb : ∀ (Ch Cl H L : Binary64) (C R σ : ℝ), Fin64 Ch → Fin64 Cl → Fin64 H → Fin64 L →
        3 / 2 ≤ val Ch → val Ch ≤ 4 → |val Cl| ≤ 1 / 2 ^ 50 →
        |val Ch + val Cl - C| ≤ 1 / 2 ^ 90 → |val H| ≤ 1 → |val L| ≤ 1 / 2 ^ 16 →
        (σ = 1 ∨ σ = -1) → val H = σ * val (anfArK m a).1 → val L = σ * val (anfArK m a).2 →
        R = C + σ * T → 7 / 10 ≤ R → T ≤ R →
        Fin64 (arComb m Ch Cl H L).1 ∧ Fin64 (arComb m Ch Cl H L).2 ∧
          |val (arComb m Ch Cl H L).1 + val (arComb m Ch Cl H L).2 - R| ≤ 11 / 2 ^ 66 * R ∧
          |val (arComb m Ch Cl H L).2| ≤ R / 2 ^ 14 ∧ 1 / 2 ^ 40 ≤ R := by
      intro Ch Cl H L C R σ fC fD fH fL c0 c1 cl cs hH hL hσ vH vL eR R7 TR
      obtain ⟨g1, g2, g3, g4⟩ := ar_comb m fC fD fH fL c0 c1 cl hH hL
      refine ⟨g1, g2, ?_, g4.trans (by linarith only [R7]), le_trans (by norm_num) R7⟩
      have k : |val H + val L - σ * T| ≤ T * (33 / 32) / 2 ^ 63 := by
        rw [vH, vL, ← mul_add, ← mul_sub, abs_mul,
          show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
        exact e
      have a1 := abs_le.1 g3
      have a2 := abs_le.1 k
      have a3 := abs_le.1 cs
      rw [abs_le]
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, eR, TR, R7]
    -- an arctangent itself
    have zero : ∀ R : ℝ, R = T →
        Fin64 (arComb m (d64 wZero64) (d64 wZero64) (anfArK m a).1 (anfArK m a).2).1 ∧
          Fin64 (arComb m (d64 wZero64) (d64 wZero64) (anfArK m a).1 (anfArK m a).2).2 ∧
          |val (arComb m (d64 wZero64) (d64 wZero64) (anfArK m a).1 (anfArK m a).2).1 +
            val (arComb m (d64 wZero64) (d64 wZero64) (anfArK m a).1 (anfArK m a).2).2 - R| ≤
              11 / 2 ^ 66 * R ∧
          |val (arComb m (d64 wZero64) (d64 wZero64) (anfArK m a).1 (anfArK m a).2).2| ≤ R / 2 ^ 14 ∧
          1 / 2 ^ 40 ≤ R := by
      intro R eR
      obtain ⟨g1, g2, v1, v2⟩ := ar_comb0 m f1 f2 (bh.trans (by norm_num))
        (bl.trans (by norm_num))
      rw [v1, v2, eR]
      exact ⟨g1, g2, e.trans (by linarith only [T0']), el.trans (by linarith only [T0']),
        le_trans (by norm_num) T0⟩
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ar_pi2
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ar_pi
    have pos : (bits64 x).toNat < (0x8000000000000000#64).toNat ↔
        ExecFloat.Binary.toNatBits x < 2 ^ 63 := by rw [sp64_bits]; rfl
    by_cases hs : (bits64 x).toNat < (0x8000000000000000#64).toNat
    · rw [ite_eq_left hs]
      rw [ite_eq_left (pos.1 hs), one_mul] at vx
      rw [vx]
      by_cases h : (bits64 a).toNat < wArMid
      · rw [ite_eq_left h]
        obtain ⟨-, c, T1⟩ := small h
        exact comb _ _ _ _ (π / 2) _ (-1) p1 p2 nh nl p3 p4 p5 p6 bnh bnl (.inr rfl)
          (by rw [val_neg f1, neg_one_mul]) (by rw [val_neg f2, neg_one_mul])
          (by rw [c]; ring) (by linarith only [c, T1, pi_gt_d4])
          (by linarith only [c, T1, pi_gt_d4])
      · rw [ite_eq_right h]
        exact zero _ (large h).2.1
    · rw [ite_eq_right hs]
      rw [ite_eq_right (mt pos.2 hs), neg_one_mul] at vx
      rw [vx, arccos_neg]
      by_cases h : (bits64 a).toNat < wArMid
      · rw [ite_eq_left h]
        obtain ⟨-, c, T1⟩ := small h
        exact comb _ _ _ _ (π / 2) _ 1 p1 p2 f1 f2 p3 p4 p5 p6 bh bl (.inl rfl)
          (one_mul _).symm (one_mul _).symm (by rw [c]; ring)
          (by linarith only [c, T1, T0', pi_gt_d4]) (by linarith only [c, T1, pi_gt_d4])
      · rw [ite_eq_right h]
        obtain ⟨-, c, T1⟩ := large h
        exact comb _ _ _ _ π _ (-1) q1 q2 nh nl q3 q4 q5 q6 bnh bnl (.inr rfl)
          (by rw [val_neg f1, neg_one_mul]) (by rw [val_neg f2, neg_one_mul])
          (by rw [c]; ring) (by linarith only [c, T1, pi_gt_d4])
          (by linarith only [c, T1, pi_gt_d4])

/-- The faithful ending on a double-double of an arc. -/
private theorem ar_fix {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l : Binary64}
    {v : ℝ} (fh : Fin64 h) (fl : Fin64 l) (e : |val h + val l - v| ≤ 11 / 2 ^ 66 * |v|)
    (el : |val l| ≤ |v| / 2 ^ 14) (v0 : 1 / 2 ^ 40 ≤ |v|) (v1 : |v| ≤ 4) :
    Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - v| ≤ ulp v := by
  have t1 := abs_sub_abs_le_abs_sub v (val h + val l)
  have t2 := abs_sub_abs_le_abs_sub (val h + val l) v
  have t3 := abs_add_le (val h) (val l)
  have t4 := abs_sub_abs_le_abs_sub (val h) (-val l)
  rw [abs_sub_comm] at t1
  rw [abs_neg, sub_neg_eq_add] at t4
  have hlo : |v| / 2 ≤ |val h| := by linarith only [t1, t3, e, el, v0]
  have hhi : |val h| ≤ |v| * 2 := by linarith only [t2, t4, e, el, v0]
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 41 := by norm_num
  have big : (8 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact fixDD_faithful hm fh fl (small.trans (by linarith only [hlo, v0]))
    ((hhi.trans (by linarith only [v1])).trans big) (by linarith only [el, hlo, v0])
    (small.trans (le_trans (by norm_num) v0))
    (e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))

private theorem ar_arcsin_le (t : ℝ) : |arcsin t| ≤ 4 := by
  have h1 := arcsin_le_pi_div_two t
  have h2 := neg_pi_div_two_le_arcsin t
  rw [abs_le]
  constructor <;> linarith only [h1, h2, pi_lt_d2]

private theorem ar_arccos_le (t : ℝ) : |arccos t| ≤ 4 := by
  rw [abs_of_nonneg (arccos_nonneg _)]
  exact (arccos_le_pi _).trans (by linarith only [pi_lt_d2])

/-- The double-double of an arc, as `Mathri.F64.zivDDN` takes it. -/
theorem anf_dd {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (e : |val h + val l - v| ≤ 11 / 2 ^ 66 * |v|) (el : |val l| ≤ |v| / 2 ^ 14)
    (v0 : 1 / 2 ^ 40 ≤ |v|) (v1 : |v| ≤ 4) :
    NearDD (ExecFloat.Binary.ofNatBits wAmE) h l v (1 / 2 ^ 62) (11 / 2 ^ 66) := by
  obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wAmE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAmE : Binary64) = 1 / 2 ^ 62 := by
    have := of_decodes (w := wAmE) (q := 1 / 2 ^ 62) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  exact ⟨fh, fl, fE, vE, by norm_num, by norm_num, by norm_num, e,
    el.trans (by linarith only [abs_nonneg v]), le_trans (by norm_num) v0, v1.trans (by norm_num)⟩


/-- `x < arcsin x` for `x` in `(0, 1)`. -/
private theorem anf_lt_arcsin {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : t < arcsin t := by
  have p : t ≤ π / 2 := h1.le.trans (by linarith only [pi_gt_three])
  have s := sin_lt h0
  have s0 : -1 ≤ sin t := neg_one_le_sin t
  have := strictMonoOn_arcsin ⟨s0, sin_le_one t⟩ ⟨by linarith only [h0], h1.le⟩ s
  rwa [arcsin_sin (by linarith only [h0, pi_pos]) p] at this

/-- `arcsin t` is within `t/2^54` of `t` below `2^-27`. -/
private theorem anf_arcsin_near {t : ℝ} (h : |t| < 1 / 2 ^ 27) : |arcsin t - t| ≤ |t| / 2 ^ 54 := by
  have key : ∀ y : ℝ, 0 < y → y < 1 / 2 ^ 27 → |arcsin y - y| ≤ y / 2 ^ 54 := by
    intro y y0 y1
    have y2 : y < 1 := y1.trans (by norm_num)
    have u1 : y * y ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := mul_le_mul y1.le y1.le y0.le (by norm_num)
    have u0 := mul_nonneg y0.le y0.le
    have u2 : y * y ≤ 1 / 4 := u1.trans (by norm_num)
    have s : 1 - 3 / 4 * (y * y) ≤ √(1 - y ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : y * y * (y * y) ≤ 1 / 4 * (y * y) := mul_le_mul_of_nonneg_right u2 u0
      have e : (1 - 3 / 4 * (y * y)) ^ 2 = 1 - 3 / 2 * (y * y) + 9 / 16 * (y * y * (y * y)) := by ring
      have e' : y ^ 2 = y * y := sq y
      rw [e, e']
      linarith only [this, u0]
    have sp : 0 < √(1 - y ^ 2) := lt_of_lt_of_le (by linarith only [u2]) s
    have up : arcsin y ≤ y * (1 + y * y) := by
      rw [Mathri.Real.arcsin_eq_atan_div y0.le y2]
      refine (arctan_le_self (div_nonneg y0.le sp.le)).trans ?_
      rw [div_le_iff₀ sp]
      have p : 0 ≤ y * (1 + y * y) := mul_nonneg y0.le (by linarith only [u0])
      refine le_trans ?_ (mul_le_mul_of_nonneg_left s p)
      have w : 1 ≤ (1 + y * y) * (1 - 3 / 4 * (y * y)) := by
        have : y * y * (y * y) ≤ 1 / 4 * (y * y) := mul_le_mul_of_nonneg_right u2 u0
        have e : (1 + y * y) * (1 - 3 / 4 * (y * y)) =
            1 + 1 / 4 * (y * y) - 3 / 4 * (y * y * (y * y)) := by ring
        rw [e]
        linarith only [this, u0]
      have := mul_le_mul_of_nonneg_left w y0.le
      rw [mul_one, ← mul_assoc] at this
      exact this
    have lo := anf_lt_arcsin y0 y2
    rw [abs_of_pos (by linarith only [lo])]
    have c : y * (y * y) ≤ y * (1 / 2 ^ 54) :=
      mul_le_mul_of_nonneg_left (u1.trans (by norm_num)) y0.le
    have e : y * (1 + y * y) = y + y * (y * y) := by ring
    linarith only [up, c, e]
  rcases lt_trichotomy t 0 with n | rfl | p
  · rw [abs_of_neg n] at h ⊢
    have := key (-t) (neg_pos.2 n) h
    rwa [arcsin_neg, show -arcsin t - -t = -(arcsin t - t) by ring, abs_neg] at this
  · simp
  · rw [abs_of_pos p] at h ⊢
    exact key t p h

/-- **`asin` rounded in a directed mode**, or NaN, for `2^-1020 ≤ |x| < 1`. -/
theorem anfAsinCR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hl : ¬ alt64Cond wAnfLo x) (hc : alt64Cond wArHi x) :
    anfAsinCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (arcsin (val x)) (anfAsinCR m x) := by
  obtain ⟨hx, hhi⟩ := ar_hi_cond hc
  have h1020 : 2 ^ (-1020 : ℤ) ≤ |val x| := by
    unfold alt64Cond at hl
    rw [word64_abs_toNat, show wAnfLo.toNat = 3 * 2 ^ 52 from rfl] at hl
    have w := word_cmp hx (c := 3 * 2 ^ 52) (by norm_num)
    have ew : wordAbs (3 * 2 ^ 52) = 2 ^ (-1020 : ℤ) := by unfold wordAbs; norm_num
    rcases (not_lt.1 hl).lt_or_eq with h' | h'
    · rw [← ew]; exact (w.2.2 h').le
    · rw [← ew]; exact (w.2.1 h'.symm).ge
  by_cases h : alt64Cond wAmLo x
  · have small := (am_lo_cond hx).1 h
    have e : anfAsinCR m x = subStepM m true x := by unfold alt64Cond at h; exact ite_eq_left h
    rw [e]
    have x0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos (-1020)).trans_le h1020)
    refine .inr (subStepM_isRound hm hx h1020 ?_ ?_ ?_)
    · exact small.le.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num)))
    · simp only [ite_true]
      rcases lt_or_gt_of_ne x0 with n | p
      · have a : |val x| < 1 := hhi
        rw [abs_of_neg n] at a
        have := anf_lt_arcsin (neg_pos.2 n) a
        rw [arcsin_neg] at this
        exact mul_pos_of_neg_of_neg (by linarith only [this]) n
      · have a : |val x| < 1 := hhi
        rw [abs_of_pos p] at a
        exact mul_pos (by linarith only [anf_lt_arcsin p a]) p
    · exact anf_arcsin_near small
  · have hlo := (am_lo_cond hx).2 h
    have e : anfAsinCR m x =
        zivDDN m (ExecFloat.Binary.ofNatBits wAmE) (anfAsinHL m x).1 (anfAsinHL m x).2 := by
      unfold alt64Cond at h; exact ite_eq_right h
    rw [e]
    obtain ⟨f1, f2, er, el, v0⟩ := anfAsinHL_spec m hx hlo hhi
    exact zivDDN_spec m (anf_dd f1 f2 er el v0 (ar_arcsin_le _))

/-- The word of `2^-55` on `|x|`. -/
private theorem anf_small55 {x : Binary64} (hx : Fin64 x)
    (s : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat) :
    |val x| < 1 / 2 ^ 55 := by
  rw [word64_abs_toNat, show (0x3c80000000000000#64).toNat = 968 * 2 ^ 52 from rfl] at s
  have h := abs_lt_of_word hx (T := 968) (by norm_num) (by omega)
  exact h.trans_le (le_of_eq (by norm_num))

/-- **`acos` below `2^-55`** in a directed mode. -/
theorem anf_acos_tiny {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (small : |val x| < 1 / 2 ^ 55) :
    Fin64 (anfAcosTiny m x) ∧ IsRound m (arccos (val x)) (anfAcosTiny m x) ∧
      |val (anfAcosTiny m x) - arccos (val x)| ≤ ulp (arccos (val x)) := by
  obtain ⟨fh, vh⟩ := sp64_PI2h
  obtain ⟨fl, vl⟩ := sp64_PI2l
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (le_of_eq (zpow_one (2 : ℝ)).symm) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have X := abs_lt.1 small
  have q1 : (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 100 < 4967757600021511 / 2 ^ 106 := by norm_num
  have q2 : (4967757600021511 : ℝ) / 2 ^ 106 + 1 / 2 ^ 55 + 1 / 2 ^ 80 < 1 / 2 ^ 52 := by norm_num
  have d : |val (d64 wPI2l) - val x| ≤ 1 / 2 ^ 52 := by
    rw [vl, abs_le]
    constructor <;> linarith only [X.1, X.2, q1, q2]
  obtain ⟨fs, vs⟩ := subM_spec m fl hx (d.trans (le_trans (by norm_num) big))
  have es := roundAtM_err m (val (d64 wPI2l) - val x)
  rw [← vs] at es
  have u1 : 2 * u ≤ 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have e2 : 2 * η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  have es' := es.trans (add_le_add (mul_le_mul u1 d (abs_nonneg _) (by positivity)) e2)
  have q3 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 52) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 101 := by norm_num
  have S := abs_le.1 (es'.trans q3)
  set s := ExecFloat.Binary.sub (d64 wPI2l) x m
  have q4 : (0 : ℝ) < 1 / 2 ^ 100 - 1 / 2 ^ 101 := by norm_num
  have q5 : (1 : ℝ) / 2 ^ 101 ≤ 1 / 2 ^ 80 := by norm_num
  have S1 : 0 < val s := by linarith only [S.1, vl, X.2, q1, q4]
  have S2 : val s < 1 / 2 ^ 52 := by linarith only [S.2, vl, X.1, q2, q5]
  have r : |val (d64 wPI2h) + val s| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ big
    have q : (884279719003555 : ℝ) / 2 ^ 49 + 1 / 2 ^ 52 ≤ 2 := by norm_num
    have p : (0 : ℝ) ≤ 884279719003555 / 2 ^ 49 := by positivity
    rw [vh, abs_le]
    constructor <;> linarith only [S1, S2, q, p]
  obtain ⟨fy, vy⟩ := addM_spec m fh fs r
  have P := abs_le.1 sp64_pi2.1
  have A := abs_le.1 (anf_arcsin_near (show |val x| < 1 / 2 ^ 27 from
    small.trans_le (by norm_num)))
  have ax : |val x| / 2 ^ 54 ≤ 1 / 2 ^ 101 :=
    (div_le_div_of_nonneg_right small.le (by positivity)).trans (by norm_num)
  have V : arccos (val x) = π / 2 - arcsin (val x) := arccos_eq_pi_div_two_sub_arcsin _
  have k0 : ((7074237752028440 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) = val (d64 wPI2h) := by
    rw [vh]; norm_num
  have k1 : (((7074237752028440 : ℤ) : ℝ) + 1) * 2 ^ (-52 : ℤ) = val (d64 wPI2h) + 1 / 2 ^ 52 := by
    rw [vh]; norm_num
  have q6 : (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 101 + 1 / 2 ^ 90 < 4967757600021511 / 2 ^ 106 := by norm_num
  have q7 : (4967757600021511 : ℝ) / 2 ^ 106 + 1 / 2 ^ 55 + 1 / 2 ^ 101 + 1 / 2 ^ 90 <
      1 / 2 ^ 52 := by norm_num
  have v1 : val (d64 wPI2h) < arccos (val x) := by
    rw [V]; linarith only [P.1, P.2, A.1, A.2, ax, X.1, X.2, vl, q6]
  have v2 : arccos (val x) < val (d64 wPI2h) + 1 / 2 ^ 52 := by
    rw [V]; linarith only [P.1, P.2, A.1, A.2, ax, X.1, X.2, vl, q7]
  have H : (1 : ℝ) / 4 ≤ val (d64 wPI2h) ∧ val (d64 wPI2h) + 1 / 2 ^ 52 ≤ 2 := by
    rw [vh]; constructor <;> norm_num
  have g := gap_isRound (y := anfAcosTiny m x) hm fy vy 7074237752028440 (-52) (by norm_num)
    (v := arccos (val x)) (by rw [k0]; exact v1) (by rw [k1]; exact v2)
    (by rw [k0]; exact lt_add_of_pos_right _ S1) (by rw [k1]; exact add_lt_add_right S2 _)
    (le_trans H.1 v1.le) (v2.le.trans H.2)
  exact ⟨fy, g.1, g.2⟩

/-- **`acos` rounded in a directed mode**, or NaN, for `|x| < 1`. -/
theorem anfAcosCR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hc : alt64Cond wArHi x) :
    anfAcosCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (arccos (val x)) (anfAcosCR m x) := by
  obtain ⟨hx, hhi⟩ := ar_hi_cond hc
  by_cases s : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat
  · have e : anfAcosCR m x = anfAcosTiny m x := by unfold anfAcosCR; exact ite_eq_left s
    rw [e]
    exact .inr (anf_acos_tiny hm hx (anf_small55 hx s)).2.1
  have e : anfAcosCR m x =
      zivDDN m (ExecFloat.Binary.ofNatBits wAmE) (anfAcosHL m x).1 (anfAcosHL m x).2 := by
    unfold anfAcosCR; exact ite_eq_right s
  rw [e]
  obtain ⟨f1, f2, er, el, v0⟩ := anfAcosHL_spec m hx hhi
  exact zivDDN_spec m (anf_dd f1 f2 er el v0 (ar_arccos_le _))

/-- The word of `1` on `|x| = 1`, and above it beyond. -/
private theorem anf_cases {x : Binary64} (hx : Fin64 x) (h1 : |val x| ≤ 1) :
    ((bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat ∧ |val x| < 1) ∨
      (¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat ∧
        (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat ∧ |val x| = 1) := by
  by_cases h : |val x| < 1
  · exact .inl ⟨anf_hi hx h, h⟩
  have e : |val x| = 1 := le_antisymm h1 (not_lt.1 h)
  refine .inr ⟨fun c => h (ar_hi_cond c).2, ?_, e⟩
  rw [word64_abs_toNat, show (0x3ff0000000000001#64).toNat = 1023 * 2 ^ 52 + 1 from rfl]
  by_contra hc
  have w := (word_cmp hx (c := 1023 * 2 ^ 52) (by norm_num)).2.2 (by omega)
  have ew : wordAbs (1023 * 2 ^ 52) = 1 := by unfold wordAbs; norm_num
  rw [ew, e] at w
  exact lt_irrefl _ w

/-- Beyond `1` the word is beyond that of `1`. -/
private theorem anf_beyond {x : Binary64} (_hx : Fin64 x) (h1 : ¬ |val x| ≤ 1) :
    ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat ∧
      ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat := by
  refine ⟨fun c => h1 (ar_hi_cond c).2.le, fun c => h1 ?_⟩
  rw [word64_abs_toNat] at c
  exact (sp64_dom (x := x) (by unfold wOne64; exact c)).2

/-- **`asin` in a directed mode**, within an ulp, on `[-1, 1]`. -/
theorem anfAsinF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h1 : |val x| ≤ 1) :
    Fin64 (anfAsinF m x) ∧ |val (anfAsinF m x) - arcsin (val x)| ≤ ulp (arcsin (val x)) ∧
      (val x = 0 → anfAsinF m x = x) := by
  rcases anf_cases hx h1 with ⟨h, hlt⟩ | ⟨h, h', he⟩
  · have e : anfAsinF m x =
        if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then x
        else guardDD m (anfAsinHL m x).1 (anfAsinHL m x).2 := by
      unfold anfAsinF; exact ite_eq_left h
    rw [e]
    split_ifs with t
    · have hb := (am_lo_cond hx).1 t
      obtain ⟨k1, k2⟩ := ar_tiny_arcsin hb
      refine ⟨hx, le_trans ?_ (ulp_ge _), fun _ => rfl⟩
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
      linarith only [k1, k2]
    · have hlo := (am_lo_cond hx).2 t
      obtain ⟨f1, f2, er, el, v0⟩ := anfAsinHL_spec m hx hlo hlt
      have r := guardDD_faithful (m := m) (v := arcsin (val x)) f1 f2 er el
        (le_trans (by norm_num) v0) (ar_arcsin_le _) (ar_fix hm f1 f2 er el v0 (ar_arcsin_le _))
      refine ⟨r.1, r.2, fun h0 => ?_⟩
      rw [h0, abs_zero] at hlo; norm_num at hlo
  · have e : anfAsinF m x = fixDD m (a64Sgn (d64 wPI2h) x) (a64Sgn (d64 wPI2l) x) := by
      unfold anfAsinF; dsimp only; rw [ite_eq_right h, ite_eq_left h']
    rw [e]
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ar_pi2
    obtain ⟨s1, v1⟩ := ar_sgn (x := x) p1
    obtain ⟨s2, v2⟩ := ar_sgn (x := x) p2
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      exact (ar_abs hx (by rw [he]; norm_num)).1
    have vx := sp64_val_sign hx hn
    rw [← (sp64_abs hx hn).2.2.2, he] at vx
    obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ,
        (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (1 : ℝ) else -1) = σ ∧ (σ = 1 ∨ σ = -1) :=
      ⟨_, rfl, by split_ifs <;> simp⟩
    rw [hσ] at v1 v2 vx
    have ev : arcsin (val x) = σ * (π / 2) := by
      rw [vx]
      rcases hs with rfl | rfl
      · rw [mul_one, one_mul, arcsin_one]
      · rw [mul_one, arcsin_neg_one, neg_one_mul]
    have σ1 : |σ| = 1 := by rcases hs with rfl | rfl <;> simp
    have A : |arcsin (val x)| = π / 2 := by
      rw [ev, abs_mul, σ1, one_mul, abs_of_pos (by linarith only [pi_pos])]
    have er : |val (a64Sgn (d64 wPI2h) x) + val (a64Sgn (d64 wPI2l) x) - arcsin (val x)| ≤
        11 / 2 ^ 66 * |arcsin (val x)| := by
      rw [v1, v2, A, ev, ← mul_add, ← mul_sub, abs_mul, σ1, one_mul]
      exact p6.trans (by linarith only [pi_gt_three])
    have el : |val (a64Sgn (d64 wPI2l) x)| ≤ |arcsin (val x)| / 2 ^ 14 := by
      rw [v2, abs_mul, σ1, one_mul, A]
      exact p5.trans (by linarith only [pi_gt_three])
    have r := ar_fix hm s1 s2 er el (by rw [A]; linarith only [pi_gt_three]) (ar_arcsin_le _)
    refine ⟨r.1, r.2, fun h0 => ?_⟩
    rw [h0, abs_zero] at he; norm_num at he

/-- **`acos` in a directed mode**, within an ulp, on `[-1, 1]`. -/
theorem anfAcosF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h1 : |val x| ≤ 1) :
    Fin64 (anfAcosF m x) ∧ |val (anfAcosF m x) - arccos (val x)| ≤ ulp (arccos (val x)) := by
  by_cases s : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat
  · have e : anfAcosF m x = anfAcosTiny m x := by unfold anfAcosF; exact ite_eq_left s
    rw [e]
    have g := anf_acos_tiny hm hx (anf_small55 hx s)
    exact ⟨g.1, g.2.2⟩
  rcases anf_cases hx h1 with ⟨h, hlt⟩ | ⟨h, h', he⟩
  · have e : anfAcosF m x = guardDD m (anfAcosHL m x).1 (anfAcosHL m x).2 := by
      unfold anfAcosF; dsimp only; rw [ite_eq_right s, ite_eq_left h]
    rw [e]
    obtain ⟨f1, f2, er, el, v0⟩ := anfAcosHL_spec m hx hlt
    exact guardDD_faithful (m := m) (v := arccos (val x)) f1 f2 er el
      (le_trans (by norm_num) v0) (ar_arccos_le _) (ar_fix hm f1 f2 er el v0 (ar_arccos_le _))
  · have e : anfAcosF m x = if (bits64 x).toNat < (0x8000000000000000#64).toNat then d64 wZero64
        else fixDD m (d64 wPIh) (d64 wPIl) := by
      unfold anfAcosF; dsimp only; rw [ite_eq_right s, ite_eq_right h, ite_eq_left h']
    rw [e]
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := (ar_abs hx (by rw [he]; norm_num)).1
    have vx := sp64_val_sign hx hn
    rw [← (sp64_abs hx hn).2.2.2, he, mul_one] at vx
    have pos : (bits64 x).toNat < (0x8000000000000000#64).toNat ↔
        ExecFloat.Binary.toNatBits x < 2 ^ 63 := by rw [sp64_bits]; rfl
    split_ifs with s
    · rw [ite_eq_left (pos.1 s)] at vx
      obtain ⟨fz, vz⟩ : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
        have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
        exact ⟨this.1, by rw [this.2]; norm_num⟩
      refine ⟨fz, ?_⟩
      rw [vz, vx, arccos_one, sub_zero, abs_zero]
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0)
    · rw [ite_eq_right (mt pos.2 s)] at vx
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ar_pi
      have ev : arccos (val x) = π := by rw [vx, arccos_neg_one]
      have A : |arccos (val x)| = π := by rw [ev, abs_of_pos pi_pos]
      exact ar_fix hm q1 q2
        (by rw [A, ev]; exact q6.trans (by linarith only [pi_gt_three]))
        (by rw [A]; exact q5.trans (by linarith only [pi_gt_three]))
        (by rw [A]; linarith only [pi_gt_three]) (ar_arccos_le _)

/-- A program of `asin` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `anfAsinFn` on every
finite input (`Mathri.AltMode64`). -/
theorem asin_alt64_nf_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AsinSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) : AsinSpec64 (f.runAlt64 (anfAsinFn name) wAnfInf m) p := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key : ∀ x, f.runAlt64 (anfAsinFn name) wAnfInf m x = f.run x ∨
      (Fin64 x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 (anfAsinFn name) wAnfInf m x = anfAsinF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨anf_inf_cond.1 h.2, hm.resolve_left h.1, anfAsinFn_runM ..⟩
    · exact .inl rfl
  refine ⟨fun x hx hx1 => ?_, ⟨fun x hx => ?_, fun x hx h0 => ?_⟩⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hx1
    · obtain ⟨g1, g2, -⟩ := anfAsinF_spec hd hx hx1
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rcases key x with h | ⟨fx, -, h⟩ <;> rw [h]
    · exact h2 x hx
    · obtain ⟨b1, b2⟩ := anf_beyond fx (fun c => hx ⟨fx, c⟩)
      have e : anfAsinF m x = d64 wNaN64 := by
        unfold anfAsinF; dsimp only; rw [ite_eq_right b1, ite_eq_right b2]
      rw [e]; exact sp64_isNaN_nan
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h3 x hx h0
    · exact (anfAsinF_spec hd hx (by rw [h0, abs_zero]; norm_num)).2.2 h0

/-- A program of `acos` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `anfAcosFn` on every
finite input (`Mathri.AltMode64`). -/
theorem acos_alt64_nf_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AcosSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) : AcosSpec64 (f.runAlt64 (anfAcosFn name) wAnfInf m) p := by
  obtain ⟨h1, h2⟩ := hf
  have key : ∀ x, f.runAlt64 (anfAcosFn name) wAnfInf m x = f.run x ∨
      (Fin64 x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 (anfAcosFn name) wAnfInf m x = anfAcosF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨anf_inf_cond.1 h.2, hm.resolve_left h.1, anfAcosFn_runM ..⟩
    · exact .inl rfl
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hx1
    · obtain ⟨g1, g2⟩ := anfAcosF_spec hd hx hx1
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rcases key x with h | ⟨fx, -, h⟩ <;> rw [h]
    · exact h2 x hx
    · obtain ⟨b1, b2⟩ := anf_beyond fx (fun c => hx ⟨fx, c⟩)
      have e : anfAcosF m x = d64 wNaN64 := by
        have b0 : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat :=
          fun c => b1 (c.trans (by decide))
        unfold anfAcosF; dsimp only; rw [ite_eq_right b0, ite_eq_right b1, ite_eq_right b2]
      rw [e]; exact sp64_isNaN_nan

end Mathri.Atan
