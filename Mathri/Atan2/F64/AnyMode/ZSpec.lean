/-
**The binary64 `atan2` rounded in a directed mode** on the rows of `mathri_atan2_cr`, `Mathri.Atan2.F64.AnyMode.zmCRFn`: NaN,
or the rounded value, on finite operands (`zmCR_spec`).
-/
module

public import Mathri.Atan2.F64.AnyMode.ZFn
public import Mathri.Real.Atan2
public import Mathri.F64.Directed
import Mathri.Atan2.F64.AnyMode.ZKer
import Mathri.Atan2.F64.AnyMode.FarSpec
import Mathri.Atan2.F64.AnyMode.Spec
import Mathri.Atan2.Row.Shell64M
import Mathri.Atan.F64.SpecWord
import Mathri.F64.ScaledStep
import Mathri.F64.Sign
import Mathri.F64.ModeOut
import Mathri.Real.Atan
import Mathlib.Analysis.Real.Pi.Bounds
import all Mathri.Atan2.F64.CR.ZEnd
import all Mathri.Atan2.F64.CR.ZInst

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real (atan2R)
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The frame -/

private theorem zmBodyIR_evalM (W : Z2W) (C : A64CRWords) (m : Mode) (pool : Nat → Binary32)
    (hb la g j d k₀ hi lo ax ay ux uy : BitVec 64) (inv : Bool) (x y : Binary64) :
    (z2BodyIR W (zmKIR C)).evalM m pool (.cons hb (.cons la (.cons g (.cons j (.cons d (.cons k₀ (.cons hi
      (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil))))))))))))))) =
      ((z2Body W (zmK C m) ux uy la hb j g).1, (z2Body W (zmK C m) ux uy la hb j g).2, ()) := by
  unfold z2BodyIR
  simp only [Exp.evalM, Env.get, zmKIR_evalM]
  rfl

private theorem zmNearIR_evalM (W : Z2W) (C : A64CRWords) (m : Mode) (pool : Nat → Binary32) {τ : Ty}
    (sel : Exp (.f64 :: .f64 :: Z2Rest) τ)
    (k₀ hi lo ax ay ux uy : BitVec 64) (inv : Bool) (x y : Binary64) :
    ∃ ρ : Env Z2Rest, (z2NearIR W (zmKIR C) sel).evalM m pool (.cons k₀ (.cons hi (.cons lo (.cons inv (.cons ax
        (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil)))))))))) =
      sel.evalM m pool (.cons (z2Body W (zmK C m) ux uy (lo - k₀) (hi - k₀) (z2Idx lo hi) ((ax - ay) >>> 63)).2
        (.cons (z2Body W (zmK C m) ux uy (lo - k₀) (hi - k₀) (z2Idx lo hi) ((ax - ay) >>> 63)).1 ρ)) := by
  refine ⟨.cons (hi - k₀) (.cons (lo - k₀) (.cons ((ax - ay) >>> 63) (.cons (z2Idx lo hi)
    (.cons (z2LW hi - z2LW lo) (.cons k₀ (.cons hi (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy
      (.cons x (.cons y .nil)))))))))))))), ?_⟩
  have hE := zmBodyIR_evalM W C m pool (hi - k₀) (lo - k₀) ((ax - ay) >>> 63) (z2Idx lo hi) (z2LW hi - z2LW lo)
    k₀ hi lo ax ay ux uy inv x y
  exact congrArg (fun v => sel.evalM m pool (Env.pushT (ts := [.f64, .f64]) v _)) hE

/-- The frame: `rest`, or `sel` on the kernel's `s` and `L`, close to the result. -/
private theorem zmNear_cases (m : Mode) (pool : Nat → Binary32) (sel : Exp (.f64 :: .f64 :: Z2Rest) .f64)
    (rest : Exp Flat .f64) (y x : Binary64) :
    (¬ (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat ∧
      (flatIR (z2NearIR CR.ZInst.W (zmKIR Mathri.Atan.F64.XData.W) sel) rest).evalM m pool (.cons x (.cons y .nil)) =
        rest.evalM m pool (flatEnv y x)) ∨
      (Fin64 y ∧ Fin64 x ∧ ∃ (s L : Binary64) (ρ : Env Z2Rest), Fin64 s ∧ Fin64 L ∧
        |val s + val L - atan2R (val y) (val x)| ≤ 0.0011 / 2 ^ 52 * |atan2R (val y) (val x)| ∧
        |val L| ≤ 1 / 4000 * |atan2R (val y) (val x)| ∧ 1 / 2 ^ 63 ≤ |atan2R (val y) (val x)| ∧
        |atan2R (val y) (val x)| ≤ 4 ∧
        (flatIR (z2NearIR CR.ZInst.W (zmKIR Mathri.Atan.F64.XData.W) sel) rest).evalM m pool (.cons x (.cons y .nil)) =
          sel.evalM m pool (.cons L (.cons s ρ))) := by
  rw [flatIR_evalM]
  split_ifs with h
  swap
  · exact .inl ⟨h, rfl⟩
  obtain ⟨bl, bh⟩ := hi_range h
  obtain ⟨fy, fx, y0, x0, y', x', fy', fx', y0', x0', eA, wy, wx, sy, sx, l1, l2, l3, l4, l5, l6, l7⟩ := flat_near h
  obtain ⟨ρ, e⟩ := zmNearIR_evalM CR.ZInst.W Mathri.Atan.F64.XData.W m pool sel (flatK (flatHi y x)) (flatHi y x)
    (flatLo y x) (absW x) (absW y) (bits64 x) (bits64 y) (decide ((absW x).toNat < (absW y).toNat)) x y
  have elo : flatLo y' x' = flatLo y x - flatK (flatHi y x) := by
    unfold flatLo; simp only [l5]; split_ifs <;> assumption
  have ehi : flatHi y' x' = flatHi y x - flatK (flatHi y x) := by
    conv_lhs => unfold flatHi
    simp only [l5]
    generalize hk : flatK (flatHi y x) = k₀ at wx wy ⊢
    unfold flatHi; split_ifs <;> assumption
  have hlt : ∀ a b : Binary64, (flatLo a b).toNat < 2 ^ 63 ∧ (flatHi a b).toNat < 2 ^ 63 := fun a b => by
    unfold flatLo flatHi; split_ifs <;> exact ⟨absW_lt _, absW_lt _⟩
  have hj : z2Idx (flatLo y' x') (flatHi y' x') = z2Idx (flatLo y x) (flatHi y x) := by
    have h1 := hlt y' x'
    rw [elo, ehi] at h1 ⊢
    exact z2Idx_scale (hlt y x).1 (hlt y x).2 h1.1 h1.2 (flatK_mod _)
  have hg : absW x' - absW y' = absW x - absW y := by rw [wx, wy]; clear * -; bv_omega
  have hin : z2In y' x' := by
    refine ⟨?_, ?_, ?_⟩
    · clear * - l3 l4; bv_omega
    · clear * - l1 l2; bv_omega
    · unfold flatHi flatLo; split_ifs <;> assumption
  obtain ⟨σ, Cs, t, hh, l, c, cl, as, bs, a, b, hA, hE⟩ := z2_arg CR.ZInst.inst fy' fx' y0' x0' hin
  have eb : b = d64 (flatHi y x - flatK (flatHi y x)).toNat := by
    have := hE fun _ _ _ _ _ _ _ _ b => (b, b)
    unfold z2SL z2Body at this
    rw [← ehi]; exact (congrArg Prod.fst this).symm
  rw [one_mul, eA] at hA
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := zmK_near CR.ZInst.coef m hA (by rw [eb]; exact bl) (by rw [eb]; exact bh)
  refine .inr ⟨fy, fx, _, _, ρ, r1, r2, r3, r4, r5, r6, e.trans ?_⟩
  rw [← hE (zmK Mathri.Atan.F64.XData.W m)]
  unfold z2SL
  rw [z2Body_congr CR.ZInst.W _ _ _ _ _ sx sy, hj, elo, ehi, hg]

/-! ## The far quotients -/

private theorem step_far {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {c y : Binary64} {M : ℝ}
    (fy : Fin64 y) (y0 : val y ≠ 0) (fc : Fin64 c) (h1 : 1 ≤ val c) (h4 : val c ≤ 4) (h : val c < M)
    (h' : M - val c < val c / 2 ^ 53) :
    IsRound m ((if 0 < val y then 1 else -1) * M) (ExecFloat.Binary.fma (a64Sgn c y) (d64 wZmT) (a64Sgn c y) m) := by
  obtain ⟨ft, vt⟩ : Fin64 (d64 wZmT) ∧ val (d64 wZmT) = 1 / 2 ^ 60 := by
    have := of_decodes (w := wZmT) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
  have lo : (2 : ℝ) ^ (-1020 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hi : (4 : ℝ) ≤ 2 ^ (900 : ℤ) :=
    le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (2 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have c0 : 0 < val c := by linarith only [h1]
  have p : 0 < (M - val c) * (val c * (1 / 2 ^ 60)) := mul_pos (by linarith only [h]) (by positivity)
  obtain ⟨s1, s2, -, -⟩ := val_word_sign y fy
  rw [sp64_sgn]
  by_cases hs : ExecFloat.Binary.toNatBits y < 2 ^ 63
  · rw [ite_eq_left hs, ite_eq_left (lt_of_le_of_ne (s1 hs) y0.symm), one_mul]
    refine fmaStep_isRound_lt hm fc ft ?_ ?_ ?_ ?_ ?_
    · rw [abs_of_pos c0]; exact lo.trans h1
    · rw [abs_of_pos c0]; exact h4.trans hi
    · rw [vt, abs_of_pos (by positivity)]; norm_num
    · rw [vt]; exact p
    · rw [abs_of_pos (by linarith only [h]), abs_of_pos c0]; exact h'
  · rw [ite_eq_right hs, ite_eq_right (not_lt.2 (s2 (not_lt.1 hs))), neg_one_mul]
    refine fmaStep_isRound_lt hm (neg_fin fc) ft ?_ ?_ ?_ ?_ ?_
    · rw [val_neg fc, abs_neg, abs_of_pos c0]; exact lo.trans h1
    · rw [val_neg fc, abs_neg, abs_of_pos c0]; exact h4.trans hi
    · rw [vt, abs_of_pos (by positivity)]; norm_num
    · rw [val_neg fc, vt]; linarith only [p]
    · rw [val_neg fc, show -M - -val c = -(M - val c) by ring, abs_neg, abs_neg, abs_of_pos (by linarith only [h]), abs_of_pos c0]
      exact h'

private theorem farC_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {y x : Binary64}
    (hn : ¬ (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat)
    (hc : (farCT y x).toNat < (0x8000000000000000#64).toNat) :
    Fin64 y ∧ Fin64 x ∧ IsRound m (atan2R (val y) (val x)) (farCV m y x) := by
  obtain ⟨h, h2⟩ := clear_or hc
  obtain ⟨fy, fx, y0, x0, -, -, -, -, -, rs, rn⟩ := farM_cases hn h
  refine ⟨fy, fx, ?_⟩
  have hneed : ¬ ((bits64 x).toNat < (0x8000000000000000#64).toNat ∧ ¬ (absW x).toNat < (absW y).toNat) := by
    rw [← far_need _ _ _ (absW_lt x) (absW_lt y)]
    intro h3
    generalize bits64 x ||| (absW x - absW y) = w at *
    have e : (w ^^^ 0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 - w.toNat := by
      rw [show w ^^^ 0xffffffffffffffff#64 = ~~~w by rw [← BitVec.xor_allOnes]; rfl, BitVec.toNat_not]
    rw [e] at h2
    rw [show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl] at h2 h3
    omega
  have py : 0 < |val y| := abs_pos.2 y0
  have px : 0 < |val x| := abs_pos.2 x0
  have small : ∀ {q : ℝ}, 0 < q → q ≤ 1 / 2 ^ 54 → 0 ≤ Real.arctan q ∧ Real.arctan q ≤ 1 / 2 ^ 54 := fun h0 h1 =>
    ⟨Real.arctan_nonneg.2 h0.le, (Real.arctan_le_self h0.le).trans h1⟩
  have hp := abs_le.1 sp64_pi2.1
  rw [sp64_PI2l.2] at hp
  have hp2 := abs_le.1 sp64_pi.1
  rw [sp64_PIl.2] at hp2
  have v1 := sp64_PI2h.2
  have v2 := sp64_PIh.2
  have hx : (bits64 x).toNat < (0x8000000000000000#64).toNat ↔ 0 < val x := by
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x fx
    rw [sp64_bits]
    change _ < 2 ^ 63 ↔ _
    exact ⟨fun h => lt_of_le_of_ne (s1 h) x0.symm, fun h => by
      by_contra hc; have := s2 (not_lt.1 hc); linarith only [this, h]⟩
  rw [hx] at hneed
  rw [Mathri.Real.atan2R_abs y0 x0]
  unfold farCV
  dsimp only
  by_cases c1 : (absW x).toNat < (absW y).toNat
  · rw [ite_eq_left c1]
    obtain ⟨t0, t1⟩ := small (div_pos px py) (rs c1)
    have e : Real.arctan (|val y| / |val x|) = Real.pi / 2 - Real.arctan (|val x| / |val y|) := by
      rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos py px), one_div_div]
    rw [e]
    have b1 : 1 ≤ val (d64 wPI2h) := by rw [v1]; norm_num
    have b2 : val (d64 wPI2h) ≤ 4 := by rw [v1]; norm_num
    have b3 : (1.5 : ℝ) ≤ val (d64 wPI2h) := by rw [v1]; norm_num
    clear v1 v2 hp2
    refine step_far hm fy y0 sp64_PI2h.1 b1 b2 ?_ ?_ <;> split_ifs <;> linarith only [hp.1, hp.2, t0, t1, b3]
  · rw [ite_eq_right c1]
    have c2 : ¬ 0 < val x := fun h => hneed ⟨h, c1⟩
    rw [ite_eq_right c2]
    obtain ⟨t0, t1⟩ := small (div_pos py px) (rn c1)
    have b1 : 1 ≤ val (d64 wPIh) := by rw [v2]; norm_num
    have b2 : val (d64 wPIh) ≤ 4 := by rw [v2]; norm_num
    have b3 : (3 : ℝ) ≤ val (d64 wPIh) := by rw [v2]; norm_num
    clear v1 v2 hp
    refine step_far hm fy y0 sp64_PIh.1 b1 b2 ?_ ?_ <;> linarith only [hp2.1, hp2.2, t0, t1, b3]

/-! ## The program -/

/-- **`atan2` rounded in a directed mode**: NaN, or the rounded value. -/
theorem zmCR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (y x : Binary64) :
    ExecFloat.Binary.isNaN (zmCRFn.runM m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ IsRound m (atan2R (val y) (val x)) (zmCRFn.runM m y x)) := by
  unfold zmCRFn Fn2D.runM
  rcases zmNear_cases m (fun w => ExecFloat.Binary.ofNatBits w) (zivDDIR wZmE) farCIR y x with
    ⟨hn, e⟩ | ⟨fy, fx, s, L, ρ, fs, fL, hE, hL, h0, h1, e⟩
  · rw [e, farCIR_evalM]
    split_ifs with hc
    · exact .inr (farC_spec hm hn hc)
    · rw [aoCRFn_runM]; exact aoCR_spec m y x
  · rw [e, zivDDIR_evalM]
    obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wZmE : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits wZmE : Binary64) = 3 / 2 ^ 63 := by
      have := of_decodes (w := wZmE) (q := 3 / 2 ^ 63) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
    have b0 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 63 := by
      rw [show (1 : ℝ) / 2 ^ 63 = 2 ^ (-63 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have b1 : (4 : ℝ) ≤ 2 ^ (900 : ℤ) :=
      le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (2 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rcases zivDD_spec m fs fL fE vE (by norm_num) (by positivity : (0 : ℝ) ≤ 0.0011 / 2 ^ 52) (by norm_num) hE hL
      (b0.trans h0) (h1.trans b1) with h | h
    · left; rw [h]; decide +kernel
    · exact .inr ⟨fy, fx, h⟩

end Mathri.Atan2.F64.AnyMode
