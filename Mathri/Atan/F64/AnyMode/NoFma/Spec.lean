/-
**The specification of the FMA-free binary64 `atan` in every rounding mode**: `anfHL_spec`, a double-double
within `2^-63 + 2^-79` of `arctan x` from `2^-27` on; `anfF` within an ulp of it, and `anfCR` rounded in the
mode or NaN.
-/
module

public import Mathri.Atan.Spec
public import Mathri.Atan.F64.AnyMode.NoFma.Fn
public import Mathri.Atan.F64.AnyMode.Spec
public import Mathri.Promise.Alt64
import Mathri.Atan.F64.AnyMode.NoFma.KernelSpec
import Mathri.Atan.F64.AnyMode.NoFma.Far
import Mathri.Atan.F64.AnyMode.KernelErr
import Mathri.Atan.F64.SpecWord
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Class
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem am_zero : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
  have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- A double-double times a sign. -/
private theorem am_sgn {x r : Binary64} (hr : Fin64 r) :
    Fin64 (a64Sgn r x) ∧
      val (a64Sgn r x) = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) * val r := by
  rw [sp64_sgn]
  split_ifs
  · exact ⟨hr, (one_mul _).symm⟩
  · exact ⟨neg_fin hr, by rw [val_neg hr, neg_one_mul]⟩

/-- `|x - arctan x| ≤ |arctan x|/2^53` below `2^-27`. -/
private theorem am_tiny {z : ℝ} (hz : |z| < 1 / 2 ^ 27) :
    |z - arctan z| ≤ 2 ^ (-53 : ℤ) * |arctan z| := by
  have h := am_series (z := z) (hz.le.trans (by norm_num))
  have zz : |z * z| ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := am_mul hz.le hz.le
  have z3 : |z * (z * z)| ≤ |z| * (1 / 2 ^ 27 * (1 / 2 ^ 27)) := am_mul le_rfl zz
  have zP : |amPe (z * z)| ≤ 35 / 100 := by
    have z1 : |z * z| ≤ 1 := zz.trans (by norm_num)
    have a := abs_le.1 zz
    have b : |(z * z) * (z * z)| ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := (am_mul zz z1).trans (by norm_num)
    have c : |(z * z) * (z * z) * (z * z)| ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) :=
      (am_mul b z1).trans (by norm_num)
    have b' := abs_le.1 b
    have c' := abs_le.1 c
    have e : amPe (z * z) = -1 / 3 + (z * z) * (1 / 5) + (z * z) * (z * z) * (-1 / 7) +
        (z * z) * (z * z) * (z * z) * (1 / 9) := by unfold amPe; ring
    rw [e, abs_le]
    constructor <;> linarith only [a.1, a.2, b'.1, b'.2, c'.1, c'.2]
  have p : |z * (z * z) * amPe (z * z)| ≤ |z| * (1 / 2 ^ 27 * (1 / 2 ^ 27)) * (35 / 100) :=
    am_mul z3 zP
  have q : |z| * (z * z) ≤ |z| * (1 / 2 ^ 27 * (1 / 2 ^ 27)) :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) zz) (abs_nonneg _)
  have k : |z - arctan z| ≤ |z| / 2 ^ 55 := by
    have s := abs_sub_le z (z + z * (z * z) * amPe (z * z)) (arctan z)
    rw [show z - (z + z * (z * z) * amPe (z * z)) = -(z * (z * z) * amPe (z * z)) by ring,
      abs_neg, abs_sub_comm (z + _)] at s
    linarith only [s, h, p, q, abs_nonneg z]
  have l := abs_sub_abs_le_abs_sub z (arctan z)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  linarith only [k, l, abs_nonneg z]

/-- `|arctan x| ≥ 2^-29` from `2^-27`. -/
private theorem am_low {z : ℝ} (h : 1 / 2 ^ 27 ≤ |z|) : 1 / 2 ^ 28 ≤ |arctan z| := by
  have e : |arctan z| = arctan |z| := by
    rcases le_total 0 z with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (arctan_nonneg.2 h0)]
    · rw [abs_of_nonpos h0, arctan_neg, abs_of_nonpos]
      rw [← arctan_zero]; exact arctan_strictMono.monotone h0
  rw [e]
  refine le_trans ?_ (arctan_strictMono.monotone h)
  refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by positivity))
  norm_num

private theorem am_arctan_le2 (z : ℝ) : |arctan z| ≤ 2 := by
  have h1 := arctan_lt_pi_div_two z
  have h2 := neg_pi_div_two_lt_arctan z
  rw [abs_le]
  constructor <;> linarith only [h1, h2, pi_lt_d2]

/-- The sizes the two endings need. -/
private theorem am_end {x : Binary64} {h l : ℝ} (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (e : |h + l - arctan (val x)| ≤ |arctan (val x)| / 2 ^ 63)
    (el : |l| ≤ |arctan (val x)| / 2 ^ 16) :
    1 / 2 ^ 29 ≤ |h| ∧ |h| ≤ 3 ∧ |l| ≤ |h| / 4 := by
  have A0 := am_low h0
  have A1 := am_arctan_le2 (val x)
  have t1 := abs_sub_abs_le_abs_sub (arctan (val x)) (h + l)
  have t2 := abs_sub_abs_le_abs_sub (h + l) (arctan (val x))
  have t3 := abs_add_le h l
  have t4 := abs_sub_abs_le_abs_sub h (-l)
  rw [abs_sub_comm] at t1
  rw [abs_neg, sub_neg_eq_add] at t4
  have t5 := abs_sub_abs_le_abs_sub (h + l) l
  rw [add_sub_cancel_right] at t5
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [A0, A1, t1, t2, t3, t4, t5, e, el]


/-- **The pair on a point** `a` in `[2^-27, 2^80]`. -/
private theorem anf_point (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a)
    (h1 : val a ≤ 2 ^ 80) {r : Binary64 × Binary64}
    (hr : r = if (bits64 a).toNat < wX255 then anfK m a (d64 wZero64) else anfFar m a) :
    Fin64 r.1 ∧ Fin64 r.2 ∧ |val r.1 + val r.2 - arctan (val a)| ≤ arctan (val a) / 2 ^ 63 ∧
      |val r.2| ≤ arctan (val a) / 2 ^ 16 := by
  have ha : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hbit : 2 ^ 52 ≤ (bits64 a).toNat ∧ val a = wordAbs (bits64 a).toNat :=
    am_word fa (le_trans (by norm_num) h0)
  have w255 : wordAbs wX255 = 255 := by unfold wordAbs wX255; norm_num
  subst hr
  split_ifs with hb
  · have ha255 : val a < 255 := by
      rw [hbit.2, ← w255]; exact wordAbs_lt hbit.1 hb
    obtain ⟨z0, z1⟩ := am_zero
    obtain ⟨f1, f2, e, el⟩ := anfK_spec m fa z0 (le_trans (by norm_num) h0) ha255
      (by rw [z1, abs_zero]; positivity)
    rw [z1, add_zero] at e el
    exact ⟨f1, f2, e, el⟩
  · have ha255 : 255 ≤ val a := by
      rw [hbit.2, ← w255]; exact sp64_le (by unfold wX255; norm_num) (not_lt.1 hb)
    obtain ⟨f1, f2, e, el⟩ := anf_far m fa ha255 h1
    have A1 : 1 / 2 ≤ arctan (val a) := by
      have : arctan 1 ≤ arctan (val a) := arctan_strictMono.monotone (by linarith only [ha255])
      rw [arctan_one] at this
      linarith only [this, pi_gt_d2]
    exact ⟨f1, f2, e.trans (by linarith only [A1]), el.trans (by linarith only [A1])⟩

/-- Above `2^80` the arctangent is that of `2^80` within `2^-80`. -/
private theorem anf_high {z : ℝ} (hz : 2 ^ 80 ≤ z) : |arctan (2 ^ 80) - arctan z| ≤ 1 / 2 ^ 80 := by
  have p : (0 : ℝ) < 2 ^ 80 := by positivity
  have zp : 0 < z := p.trans_le hz
  have h1 := arctan_inv_of_pos p
  have h2 := arctan_inv_of_pos zp
  have a0 : 0 ≤ arctan z⁻¹ := arctan_nonneg.2 (inv_pos.2 zp).le
  have a1 : arctan z⁻¹ ≤ arctan (2 ^ 80 : ℝ)⁻¹ :=
    arctan_strictMono.monotone (by rw [inv_le_inv₀ zp p]; exact hz)
  have a2 : arctan (2 ^ 80 : ℝ)⁻¹ ≤ (2 ^ 80 : ℝ)⁻¹ := arctan_le_self (inv_pos.2 p).le
  have e : (2 ^ 80 : ℝ)⁻¹ = 1 / 2 ^ 80 := by rw [one_div]
  rw [abs_le]
  constructor <;> linarith only [h1, h2, a0, a1, a2, e]

/-- **`(h, l)` for `|x|`** from `2^-27` on. -/
private theorem anf_pos (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 (anfPos m x).1 ∧ Fin64 (anfPos m x).2 ∧
      |val (anfPos m x).1 + val (anfPos m x).2 - arctan (|val x|)| ≤
        arctan (|val x|) * (1 / 2 ^ 63 + 1 / 2 ^ 79) ∧
      |val (anfPos m x).2| ≤ arctan |val x| / 2 ^ 15 := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h2 := abs_val_lt_of_word (x := x) (by omega)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 27 := by norm_num
    exact absurd (h2.trans h3) (not_lt.2 h0)
  obtain ⟨fa, ta, va, vx⟩ := sp64_abs hx hn
  rw [← vx] at va
  have A0 : 0 ≤ arctan |val x| := arctan_nonneg.2 (abs_nonneg _)
  have aw : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have lo : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat := fun c =>
    absurd ((am_lo_cond hx).1 c) (not_lt.2 h0)
  have w80 : wordAbs 0x44f0000000000000 = 2 ^ 80 := by unfold wordAbs; norm_num
  have ea : (bits64 x &&& 0x7fffffffffffffff#64).toNat = (absW x).toNat := rfl
  unfold anfPos anfClamp
  rw [ite_eq_right lo]
  by_cases hi : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x44f0000000000000#64).toNat
  · rw [ite_eq_left hi]
    have h80 : |val x| ≤ 2 ^ 80 := by
      rw [vx, ← w80]
      exact (wordAbs_lt hn (by rw [aw] at hi; exact hi)).le
    rw [ea]
    dsimp only
    generalize d64 (absW x).toNat = a at *
    obtain ⟨f1, f2, e, el⟩ := anf_point m fa (va ▸ h0) (va ▸ h80) rfl
    rw [va] at e el
    exact ⟨f1, f2, e.trans (by linarith only [A0]), el.trans (by linarith only [A0])⟩
  · rw [ite_eq_right hi]
    have h80 : 2 ^ 80 ≤ |val x| := by
      rw [vx, ← w80]
      refine sp64_le (by norm_num) ?_
      rw [aw] at hi; exact not_lt.1 hi
    obtain ⟨g1, g2⟩ : Fin64 (d64 (0x44f0000000000000#64).toNat) ∧
        val (d64 (0x44f0000000000000#64).toNat) = 2 ^ 80 := by
      have := of_decodes (w := 0x44f0000000000000) (q := 2 ^ 80) (by decide +kernel)
      exact ⟨this.1, by rw [show (0x44f0000000000000#64).toNat = 0x44f0000000000000 from rfl, this.2]
                        push_cast; rfl⟩
    dsimp only
    generalize d64 (0x44f0000000000000#64).toNat = a at *
    obtain ⟨f1, f2, e, el⟩ := anf_point m g1 (by rw [g2]; norm_num) g2.le rfl
    rw [g2] at e el
    have d := anf_high h80
    have B1 : 1 / 2 ≤ arctan (2 ^ 80 : ℝ) := by
      have : arctan 1 ≤ arctan (2 ^ 80 : ℝ) := arctan_strictMono.monotone (by norm_num)
      rw [arctan_one] at this
      linarith only [this, pi_gt_d2]
    have B2 := abs_le.1 d
    have C1 : 1 / 2 ≤ arctan |val x| := B1.trans (arctan_strictMono.monotone h80)
    have C2 : arctan (2 ^ 80 : ℝ) ≤ arctan |val x| := arctan_strictMono.monotone h80
    have k1 : arctan (2 ^ 80 : ℝ) / 2 ^ 63 ≤ arctan |val x| / 2 ^ 63 :=
      div_le_div_of_nonneg_right C2 (by norm_num)
    have k2 : (1 : ℝ) / 2 ^ 80 ≤ arctan |val x| / 2 ^ 79 := by
      rw [show (1 : ℝ) / 2 ^ 80 = 1 / 2 / 2 ^ 79 by norm_num]
      exact div_le_div_of_nonneg_right C1 (by norm_num)
    refine ⟨f1, f2, ?_, el.trans ((div_le_div_of_nonneg_right C2 (by norm_num)).trans
      (div_le_div_of_nonneg_left A0 (by norm_num) (by norm_num)))⟩
    have t := abs_sub_le (val (if (bits64 a).toNat < wX255 then anfK m a (d64 wZero64)
      else anfFar m a).1 + val (if (bits64 a).toNat < wX255 then anfK m a (d64 wZero64)
      else anfFar m a).2) (arctan (2 ^ 80)) (arctan |val x|)
    rw [mul_add, mul_one_div, mul_one_div]
    exact t.trans (add_le_add (e.trans k1) (d.trans k2))

/-- **`(h, l)`**, within `2^-63 + 2^-79` of `arctan x`, in every rounding mode. -/
theorem anfHL_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 (anfHL m x).1 ∧ Fin64 (anfHL m x).2 ∧
      |val (anfHL m x).1 + val (anfHL m x).2 - arctan (val x)| ≤
        (1 / 2 ^ 63 + 1 / 2 ^ 79) * |arctan (val x)| ∧
      |val (anfHL m x).2| ≤ |arctan (val x)| / 2 ^ 15 := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h2 := abs_val_lt_of_word (x := x) (by omega)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 27 := by norm_num
    exact absurd (h2.trans h3) (not_lt.2 h0)
  obtain ⟨f1, f2, e, el⟩ := anf_pos m hx h0
  have vx := sp64_val_sign hx hn
  rw [← (sp64_abs hx hn).2.2.2] at vx
  obtain ⟨s1, v1⟩ := am_sgn (x := x) f1
  obtain ⟨s2, v2⟩ := am_sgn (x := x) f2
  refine ⟨s1, s2, ?_⟩
  unfold anfHL
  dsimp only
  rw [v1, v2]
  have A0 : 0 ≤ arctan |val x| := arctan_nonneg.2 (abs_nonneg _)
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → val x = σ * |val x| →
      |σ * val (anfPos m x).1 + σ * val (anfPos m x).2 - arctan (val x)| ≤
          (1 / 2 ^ 63 + 1 / 2 ^ 79) * |arctan (val x)| ∧
        |σ * val (anfPos m x).2| ≤ |arctan (val x)| / 2 ^ 15 := by
    intro σ hσ hv
    have A : arctan (val x) = σ * arctan |val x| := by
      conv_lhs => rw [hv]
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul]
      · rw [neg_one_mul, neg_one_mul, arctan_neg]
    have σ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [A, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_mul, σ1, one_mul, one_mul, one_mul,
      abs_of_nonneg A0, mul_comm (1 / 2 ^ 63 + 1 / 2 ^ 79 : ℝ)]
    exact ⟨e, el⟩
  refine key _ ?_ vx
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

/-- The double-double of `arctan x`, as `Mathri.F64.endsDD` and `zivDDN` take it. -/
theorem anf_near (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAmE) (anfHL m x).1 (anfHL m x).2 (arctan (val x))
      (1 / 2 ^ 62) (1 / 2 ^ 63 + 1 / 2 ^ 79) := by
  obtain ⟨fh, fl, e, el⟩ := anfHL_spec m hx h0
  have A0 := am_low h0
  obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wAmE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAmE : Binary64) = 1 / 2 ^ 62 := by
    have := of_decodes (w := wAmE) (q := 1 / 2 ^ 62) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  refine ⟨fh, fl, fE, vE, by norm_num, by norm_num, by norm_num, e,
    el.trans (by linarith only [abs_nonneg (arctan (val x))]), le_trans (by norm_num) A0,
    (am_arctan_le2 _).trans (by norm_num)⟩

/-- **`atan` in a directed mode**, within an ulp, on every finite input. -/
theorem anfF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) :
    Fin64 (anfF m x) ∧ |val (anfF m x) - arctan (val x)| ≤ ulp (arctan (val x)) ∧
      (val x = 0 → anfF m x = x) := by
  by_cases h : alt64Cond wAmLo x
  · have e : anfF m x = x := by unfold alt64Cond at h; exact ite_eq_left h
    rw [e]
    exact ⟨hx, (am_tiny ((am_lo_cond hx).1 h)).trans (ulp_ge _), fun _ => rfl⟩
  · have hlo := (am_lo_cond hx).2 h
    have e : anfF m x = guardDD m (anfHL m x).1 (anfHL m x).2 := by
      unfold alt64Cond at h; exact ite_eq_right h
    rw [e]
    have n := anf_near m hx hlo
    obtain ⟨fh, fl, er, el⟩ := anfHL_spec m hx hlo
    have r := guardDD_faithful (m := m) (v := arctan (val x)) fh fl
      (er.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
      (el.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)))
      (le_trans (by norm_num) (am_low hlo)) ((am_arctan_le2 _).trans (by norm_num))
      (n.faithful (m := m) (by norm_num) hm)
    refine ⟨r.1, r.2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

/-- `2^-1020`, from where `anfCR` is certified. -/
def wAnfLo : BitVec 64 := 0x0030000000000000#64

/-- The end of the finite doubles. -/
def wAnfInf : BitVec 64 := 0x7ff0000000000000#64

theorem anf_inf_cond {x : Binary64} : alt64Cond wAnfInf x ↔ Fin64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wAnfInf.toNat = 2047 * 2 ^ 52 from rfl]
  refine Iff.trans ?_ (fin_iff_word64 x).symm
  have := toNatBits_lt64 x
  omega

/-- Below `2^-27` the arctangent is strictly inside `x`, by less than `|x|/2^54`. -/
private theorem anf_step {z : ℝ} (hz : |z| < 1 / 2 ^ 27) (h0 : z ≠ 0) :
    0 < (arctan z - z) * (-z) ∧ |arctan z - z| ≤ |z| / 2 ^ 54 := by
  have key : ∀ t : ℝ, 0 < t → t < 1 → arctan t < t := by
    intro t t0 t1
    have p : t < π / 2 := t1.trans (by linarith only [pi_gt_three])
    have := arctan_strictMono (lt_tan t0 p)
    rwa [arctan_tan (by linarith only [t0, pi_pos]) p] at this
  have hz1 : |z| < 1 := hz.trans (by norm_num)
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne h0 with h | h
    · have k := key (-z) (neg_pos.2 h) (by rw [abs_of_neg h] at hz1; exact hz1)
      rw [arctan_neg] at k
      exact mul_pos (by linarith only [k]) (neg_pos.2 h)
    · have k := key z h (by rw [abs_of_pos h] at hz1; exact hz1)
      exact mul_pos_of_neg_of_neg (by linarith only [k]) (neg_lt_zero.2 h)
  · have t := am_tiny hz
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_sub_comm] at t
    have a : |arctan z| ≤ |z| := by
      rcases lt_or_gt_of_ne h0 with h | h
      · have k := key (-z) (neg_pos.2 h) (by rw [abs_of_neg h] at hz1; exact hz1)
        rw [arctan_neg] at k
        have s : arctan z ≤ 0 := by
          rw [← arctan_zero]; exact arctan_strictMono.monotone h.le
        rw [abs_of_nonpos s, abs_of_neg h]; exact k.le
      · have k := key z h (by rw [abs_of_pos h] at hz1; exact hz1)
        rw [abs_of_nonneg (arctan_nonneg.2 h.le), abs_of_pos h]; exact k.le
    have u := t.trans (mul_le_mul_of_nonneg_left a (by norm_num))
    have h54 : |arctan z - z| ≤ |z| / 2 ^ 55 := by
      have s := am_series (z := z) (hz.le.trans (by norm_num))
      have zz : |z * z| ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := am_mul hz.le hz.le
      have zP : |amPe (z * z)| ≤ 35 / 100 := by
        have z1 : |z * z| ≤ 1 := zz.trans (by norm_num)
        have a := abs_le.1 zz
        have b : |(z * z) * (z * z)| ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) :=
          (am_mul zz z1).trans (by norm_num)
        have c : |(z * z) * (z * z) * (z * z)| ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) :=
          (am_mul b z1).trans (by norm_num)
        have b' := abs_le.1 b
        have c' := abs_le.1 c
        have e : amPe (z * z) = -1 / 3 + (z * z) * (1 / 5) + (z * z) * (z * z) * (-1 / 7) +
            (z * z) * (z * z) * (z * z) * (1 / 9) := by unfold amPe; ring
        rw [e, abs_le]
        constructor <;> linarith only [a.1, a.2, b'.1, b'.2, c'.1, c'.2]
      have z3 : |z * (z * z)| ≤ |z| * (1 / 2 ^ 27 * (1 / 2 ^ 27)) := am_mul le_rfl zz
      have p : |z * (z * z) * amPe (z * z)| ≤ |z| * (1 / 2 ^ 27 * (1 / 2 ^ 27)) * (35 / 100) :=
        am_mul z3 zP
      have q : |z| * (z * z) ≤ |z| * (1 / 2 ^ 27 * (1 / 2 ^ 27)) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) zz) (abs_nonneg _)
      have s' := abs_sub_le (arctan z) (z + z * (z * z) * amPe (z * z)) z
      rw [show z + z * (z * z) * amPe (z * z) - z = z * (z * z) * amPe (z * z) by ring] at s'
      linarith only [s', s, p, q, abs_nonneg z]
    exact h54.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num))

/-- **`atan` rounded in a directed mode**, or NaN, from `2^-1020` on. -/
theorem anfCR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hl : ¬ alt64Cond wAnfLo x) :
    anfCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (arctan (val x)) (anfCR m x) := by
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
    have e : anfCR m x = subStepM m false x := by unfold alt64Cond at h; exact ite_eq_left h
    rw [e]
    have x0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos (-1020)).trans_le h1020)
    obtain ⟨side, close⟩ := anf_step small x0
    refine .inr (subStepM_isRound hm hx h1020 ?_ ?_ close)
    · exact small.le.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num)))
    · exact side
  · have hlo := (am_lo_cond hx).2 h
    have e : anfCR m x =
        zivDDN m (ExecFloat.Binary.ofNatBits wAmE) (anfHL m x).1 (anfHL m x).2 := by
      unfold alt64Cond at h; exact ite_eq_right h
    rw [e]
    exact zivDDN_spec m (anf_near m hx hlo)

/-- A program of `atan` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `anfFn` on every
finite input (`Mathri.AltMode64`). -/
theorem atan_alt64_nf_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AtanSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) : AtanSpec64 (f.runAlt64 (anfFn name) wAnfInf m) p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have key : ∀ x, f.runAlt64 (anfFn name) wAnfInf m x = f.run x ∨
      (Fin64 x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 (anfFn name) wAnfInf m x = anfF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨anf_inf_cond.1 h.2, hm.resolve_left h.1, anfFn_runM ..⟩
    · exact .inl rfl
  have out : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 (anfFn name) wAnfInf m x = f.run x :=
    fun x hn => (key x).resolve_right fun h => hn h.1
  refine ⟨fun x hx => ?_, ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨g1, g2, -⟩ := anfF_spec hd hx
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rw [out x (nan_not_fin hx)]
    exact h2 x hx
  · rw [out _ (by unfold Fin64; decide +kernel)]; exact h3
  · rw [out _ (by unfold Fin64; decide +kernel)]; exact h4
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h5 x hx h0
    · exact (anfF_spec hd hx).2.2 h0

end Mathri.Atan
