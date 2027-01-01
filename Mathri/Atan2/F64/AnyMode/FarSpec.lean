/-
The far quotients of the every-mode `atan2` and `atan2pi` (`Mathri.Atan2.F64.AnyMode.farM`): what their words say
(`farM_cases`), and that a quotient at most `2^-54` in a directed mode is within an ulp of its arctangent, however small
(`div_atan_faithful`).
-/
module

public import Mathri.Atan2.F64.AnyMode.RowFn
public import Mathri.Real.Atan2
import Mathri.Atan2.F64.CR.TinyRound
import Mathri.Atan2.F64.IN.TinyGrid
import Mathri.Atan2.F64.Word
import Mathri.Atan2.F64.Far
import Mathri.Atan.F64.SpecWord
import Mathri.Real.Atan
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.NudgeOut
import all Mathri.Atan2.F64.Flat

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq (round_floor_point round_ceil_point round_trunc_point truncRound round)
open FloatLib.Numerics
open Mathri.Real (atan2R)
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **A small quotient is faithful for its arctangent** in a directed mode: no binary64 lies between the two. -/
theorem div_atan_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a b : Binary64}
    (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a) (hb : 0 < val b) (h54 : val a / val b ≤ 1 / 2 ^ 54) :
    Fin64 (ExecFloat.Binary.div a b m) ∧
      |val (ExecFloat.Binary.div a b m) - Real.arctan (val a / val b)| ≤
        ulp (Real.arctan (val a / val b)) := by
  have hQ0 : 0 < val a / val b := div_pos ha hb
  obtain ⟨hv1, hv2⟩ := atan_tiny109 hQ0 h54
  obtain ⟨fq, vq⟩ := divM_spec m fa fb hb.ne' (by
    rw [abs_of_pos hQ0]
    exact (h54.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1)).trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  refine ⟨fq, ?_⟩
  rw [vq]
  have gap : ∀ g, OnGrid g → g < val a / val b → g < val a / val b - val a / val b / 2 ^ 109 := by
    intro g hg hz
    by_contra hc; push Not at hc
    exact tinyIn_grid_gap (onGrid_val fa) (onGrid_val fb) hb rfl hQ0 hg hc hz
  have hvg := ulp_ge (Real.arctan (val a / val b))
  generalize val a / val b = Q at *
  have v0 : 0 < Real.arctan Q := Real.arctan_pos.2 hQ0
  generalize Real.arctan Q = v at *
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos v0] at hvg
  have near : Q - v ≤ ulp v := by
    have : Q / 2 ^ 109 ≤ 1 / 2 ^ 53 * (Q - Q / 2 ^ 109) := by linarith only [hQ0]
    have := mul_le_mul_of_nonneg_left hv2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    linarith only [this, hv1, hv2, hvg, hQ0, v0]
  have dn : |Model.roundAt fmt Q .down - v| ≤ ulp v := by
    have p := (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) Q).2.1
    change Model.roundAt fmt Q .down ≤ Q at p
    have q := Model.roundAt_mono fmt hv1.le .down
    have r := (abs_le.1 (roundAtM_ulp .down v)).1
    rw [abs_le]; constructor <;> linarith only [p, q, r, near]
  rcases hm with rfl | rfl | rfl
  · exact dn
  · have p := (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).2.1
    change v ≤ Model.roundAt fmt v .up at p
    have r := (abs_le.1 (roundAtM_ulp .up v)).2
    have p2 := (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) Q).2.1
    change Q ≤ Model.roundAt fmt Q .up at p2
    have up : Q ≤ Model.roundAt fmt v .up := by
      by_contra hc
      have := gap _ (onGrid_roundAtM .up v) (not_le.1 hc)
      linarith only [this, p, hv2]
    have q := (roundAtM_between .up (onGrid_zero) (onGrid_roundAtM .up v) hQ0.le up).2
    rw [abs_le]; constructor <;> linarith only [p2, q, r, hv1]
  · have e : Model.roundAt fmt Q .towardZero = Model.roundAt fmt Q .down := by
      have h1 := ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) Q).1 hQ0.le)
      have h2 := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) Q
      rw [show Model.roundAt fmt Q .towardZero =
        round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound Q from rfl]
      exact le_antisymm (h2.2.2 _ h1.1 h1.2.1) (h1.2.2 _ h2.1 h2.2.1)
    rw [e]; exact dn

private theorem farMT_spec {lo hi : BitVec 64} (h1 : hi.toNat < 2 ^ 63)
    (h : (farMT lo hi).toNat < (0x8000000000000000#64).toNat) :
    1 ≤ lo.toNat ∧ 56 * 2 ^ 52 ≤ hi.toNat ∧ hi.toNat < 2047 * 2 ^ 52 := by
  obtain ⟨h3, k3⟩ := clear_or h
  obtain ⟨k1, k2⟩ := clear_or h3
  clear h h3
  refine ⟨?_, ?_, ?_⟩
  · clear k2 k3; bv_omega
  · clear k1 k3; bv_omega
  · clear k1 k2; bv_omega

private theorem flatT_not {lo hi : BitVec 64} (h1 : hi.toNat < 2 ^ 63) (h0 : lo.toNat ≤ hi.toNat)
    (a : 56 * 2 ^ 52 ≤ hi.toNat) (b : hi.toNat < 2047 * 2 ^ 52)
    (h : ¬ (flatT lo hi).toNat < (0x8000000000000000#64).toNat) : lo.toNat + 55 * 2 ^ 52 < hi.toNat := by
  by_contra hc
  refine h ?_
  have or3 : ∀ {u v w : BitVec 64}, u.toNat < 2 ^ 63 → v.toNat < 2 ^ 63 → w.toNat < 2 ^ 63 →
      ((u ||| v) ||| w).toNat < 2 ^ 63 := by
    intro u v w hu hv hw
    rw [BitVec.toNat_or, BitVec.toNat_or]
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hu hv) hw
  unfold flatT
  change _ < 2 ^ 63
  refine or3 ?_ ?_ ?_
  · clear hc; bv_omega
  · clear hc; bv_omega
  · bv_omega

/-- **Where `farM` decides** outside the frame's test: finite nonzero operands, the smaller magnitude at most
`2^-54` of the larger. -/
theorem farM_cases {y x : Binary64}
    (hn : ¬ (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat)
    (h : (farMT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat) :
    Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ 2 ^ (-1000 : ℤ) ≤ max |val y| |val x| ∧
      Fin64 (d64 (absW y).toNat) ∧ Fin64 (d64 (absW x).toNat) ∧
      val (d64 (absW y).toNat) = |val y| ∧ val (d64 (absW x).toNat) = |val x| ∧
      ((absW x).toNat < (absW y).toNat → |val x| / |val y| ≤ 1 / 2 ^ 54) ∧
      (¬ (absW x).toNat < (absW y).toNat → |val y| / |val x| ≤ 1 / 2 ^ 54) := by
  have hm : (flatHi y x).toNat < 2 ^ 63 := by unfold flatHi; split_ifs <;> exact absW_lt _
  obtain ⟨h1, h2, h3⟩ := farMT_spec hm h
  have h4 := flatT_not hm (flatLo_le y x) h2 h3 hn
  clear hn h
  have wy := toNatBits_lt64 y
  have wx := toNatBits_lt64 x
  have key : ∀ u v : Binary64, 1 ≤ (absW u).toNat → (absW u).toNat + 55 * 2 ^ 52 < (absW v).toNat →
      56 * 2 ^ 52 ≤ (absW v).toNat → (absW v).toNat < 2047 * 2 ^ 52 →
      Fin64 u ∧ Fin64 v ∧ val u ≠ 0 ∧ val v ≠ 0 ∧ 2 ^ (-1000 : ℤ) ≤ |val v| ∧ |val u| / |val v| ≤ 1 / 2 ^ 54 := by
    intro u v a1 a2 a3 a4
    rw [sp64_absW] at a1 a2
    rw [sp64_absW] at a2 a3 a4
    have hu := toNatBits_lt64 u
    have hv := toNatBits_lt64 v
    have fu : Fin64 u := (fin_iff_word64 u).2 (by omega)
    have fv : Fin64 v := (fin_iff_word64 v).2 (by omega)
    obtain ⟨-, -, nu, -⟩ := val_word_sign u fu
    obtain ⟨-, -, nv, -⟩ := val_word_sign v fv
    have bu := abs_lt_of_word fu (T := ExecFloat.Binary.toNatBits u % 2 ^ 63 / 2 ^ 52 + 1) (by omega) (by omega)
    have bv := (wordAbs_bounds (ExecFloat.Binary.toNatBits v % 2 ^ 63)).1
    have ev := (w64_abs fv).2.2
    rw [w64_val_normal (by omega) (by omega)] at ev
    rw [ev] at bv
    have pv : 0 < |val v| := (two_zpow_pos _).trans_le bv
    refine ⟨fu, fv, nu (by omega), nv (by omega), le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) bv, ?_⟩
    rw [div_le_iff₀ pv, show (1 : ℝ) / 2 ^ 54 = 2 ^ (-54 : ℤ) by norm_num]
    refine bu.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left bv (two_zpow_pos _).le))
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  have ab : ∀ u : Binary64, Fin64 u → Fin64 (d64 (absW u).toNat) ∧ val (d64 (absW u).toNat) = |val u| := by
    intro u fu; rw [sp64_absW]; exact ⟨(w64_abs fu).1, (w64_abs fu).2.2⟩
  unfold flatLo flatHi at *
  by_cases hc : (absW x).toNat < (absW y).toNat
  · simp only [hc, ite_true] at h1 h2 h3 h4
    obtain ⟨fx, fy, x0, y0, b, r⟩ := key x y h1 h4 h2 h3
    exact ⟨fy, fx, y0, x0, b.trans (le_max_left _ _), (ab y fy).1, (ab x fx).1, (ab y fy).2, (ab x fx).2,
      fun _ => r, fun h => absurd hc h⟩
  · simp only [hc, ite_false] at h1 h2 h3 h4
    obtain ⟨fy, fx, y0, x0, b, r⟩ := key y x h1 h4 h2 h3
    exact ⟨fy, fx, y0, x0, b.trans (le_max_right _ _), (ab y fy).1, (ab x fx).1, (ab y fy).2, (ab x fx).2,
      fun h => absurd h hc, fun _ => r⟩

/-- The sign of `y` on a magnitude within an ulp of `|F|`, `F` of the sign of `y`. -/
theorem sgn_faithful {y r : Binary64} {M : ℝ} (fy : Fin64 y) (y0 : val y ≠ 0) (fr : Fin64 r)
    (h : |val r - M| ≤ ulp M) : Fin64 (a64Sgn r y) ∧
      |val (a64Sgn r y) - (if 0 < val y then 1 else -1) * M| ≤ ulp ((if 0 < val y then 1 else -1) * M) := by
  obtain ⟨s1, s2, -, -⟩ := val_word_sign y fy
  rw [sp64_sgn]
  by_cases hs : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · rw [ite_eq_left hs, ite_eq_left (lt_of_le_of_ne (s1 hs) y0.symm), one_mul]
    exact ⟨fr, h⟩
  · rw [ite_eq_right hs, ite_eq_right (not_lt.2 (s2 (not_lt.1 hs))), neg_one_mul, ulp_neg, val_neg fr,
      show -val r - -M = -(val r - M) by ring, abs_neg]
    exact ⟨neg_fin fr, h⟩

/-- **The far quotients of `atan2`** in a directed mode: NaN, or within an ulp. -/
theorem farM_atan2 {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {y x : Binary64}
    (hn : ¬ (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat) :
    ExecFloat.Binary.isNaN (farM wPI2h wPIh (fun a b => ExecFloat.Binary.div a b m) y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
        Fin64 (farM wPI2h wPIh (fun a b => ExecFloat.Binary.div a b m) y x) ∧
        |val (farM wPI2h wPIh (fun a b => ExecFloat.Binary.div a b m) y x) - atan2R (val y) (val x)| ≤
          ulp (atan2R (val y) (val x))) := by
  unfold farM
  by_cases h : (farMT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat
  swap
  · rw [ite_eq_right h]; exact .inl (by decide +kernel)
  rw [ite_eq_left h]
  right
  obtain ⟨fy, fx, y0, x0, -, fa, fb, va, vb, rs, rn⟩ := farM_cases hn h
  refine ⟨fy, fx, y0, x0, ?_⟩
  rw [Mathri.Real.atan2R_abs y0 x0]
  have py : 0 < |val y| := abs_pos.2 y0
  have px : 0 < |val x| := abs_pos.2 x0
  have small : ∀ {q : ℝ}, 0 < q → q ≤ 1 / 2 ^ 54 → 0 ≤ Real.arctan q ∧ Real.arctan q ≤ 1 / 2 ^ 54 := fun h0 h1 =>
    ⟨Real.arctan_nonneg.2 h0.le, (Real.arctan_le_self h0.le).trans h1⟩
  have hp := abs_le.1 sp64_pi2.1
  rw [sp64_PI2l.2] at hp
  have hp2 := abs_le.1 sp64_pi.1
  rw [sp64_PIl.2] at hp2
  have big : ∀ {v : ℝ}, 1 ≤ v → 1 / 2 ^ 53 * v ≤ ulp v := fun {v} hv => by
    have := ulp_ge v
    rwa [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos (by linarith only [hv])] at this
  have p3 := Real.pi_gt_three
  refine sgn_faithful fy y0 ?_ ?_
  · split_ifs
    · exact sp64_PI2h.1
    · refine (div_atan_faithful hm fa fb (by rw [va]; exact py) (by rw [vb]; exact px) ?_).1
      rw [va, vb]; exact rn ‹_›
    · exact sp64_PIh.1
  have hx : (bits64 x).toNat < (0x8000000000000000#64).toNat ↔ 0 < val x := by
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x fx
    rw [sp64_bits]
    change _ < 2 ^ 63 ↔ _
    exact ⟨fun h => lt_of_le_of_ne (s1 h) x0.symm, fun h => by
      by_contra hc; have := s2 (not_lt.1 hc); linarith only [this, h]⟩
  simp only [hx]
  split_ifs with c1 c2 c2
  · obtain ⟨t0, t1⟩ := small (div_pos px py) (rs c1)
    have e : Real.arctan (|val y| / |val x|) = Real.pi / 2 - Real.arctan (|val x| / |val y|) := by
      rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos py px), one_div_div]
    rw [e]
    have b := big (v := Real.pi / 2 - Real.arctan (|val x| / |val y|)) (by linarith only [t1, p3])
    rw [abs_le]; constructor <;> linarith only [b, hp.1, hp.2, t0, t1, p3]
  · obtain ⟨t0, t1⟩ := small (div_pos px py) (rs c1)
    have e : Real.pi - Real.arctan (|val y| / |val x|) = Real.pi / 2 + Real.arctan (|val x| / |val y|) := by
      rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos py px), one_div_div]; ring
    rw [e]
    have b := big (v := Real.pi / 2 + Real.arctan (|val x| / |val y|)) (by linarith only [t0, p3])
    rw [abs_le]; constructor <;> linarith only [b, hp.1, hp.2, t0, t1, p3]
  · have := (div_atan_faithful hm fa fb (by rw [va]; exact py) (by rw [vb]; exact px) (by
      rw [va, vb]; exact rn c1)).2
    rwa [va, vb] at this
  · obtain ⟨t0, t1⟩ := small (div_pos py px) (rn c1)
    have b := big (v := Real.pi - Real.arctan (|val y| / |val x|)) (by linarith only [t1, p3])
    rw [abs_le]; constructor <;> linarith only [b, hp2.1, hp2.2, t0, t1, p3]

end Mathri.Atan2.F64.AnyMode
