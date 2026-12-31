/-
Directed rounding of atanpi and asinpi on tiny inputs. A clear product gives
a strict truncation. One signed minimum subnormal moves it into the open
cell. An inconclusive product leaves the existing interval fallback in charge.
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.WordTiny
public import Mathri.Atanpi.F64.AnyMode.Spec
import Mathri.F64.Next
import Mathri.F64.Word
import Mathri.F64.Directed
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.WordTiny

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Floats.Formats.Flocq FloatLib.Numerics _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

/-- Magnitudes on the domain where the high product is used. -/
private theorem mag {G : ℝ → ℝ} (hg : TnReal G) {x : Binary64} (hd : tnDom x) :
    1 / 2 ^ 1021 < G |val x| ∧ G |val x| ≤ 1 ∧ val x = atpSignValue x * |val x| := by
  have fx := (tnDom_in hd).1
  have sub : ((absW x) - 0x0050000000000000#64).toNat < 0x3da0000000000000 := hd
  rw [BitVec.toNat_sub, sp64_absW, show (0x0050000000000000#64).toNat = 22517998136852480 by rfl] at sub
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have h0 := (le_abs_of_word fx (T := 5) (by norm_num) (by omega)).1
  have h1 := abs_lt_of_word fx (T := 991) (by norm_num) (by omega)
  norm_num at h0 h1
  have a := hg |val x| (by rw [abs_abs]; norm_num; exact h1.le)
  rw [abs_abs, abs_le] at a
  have pl : (1 : ℝ) / 4 ≤ 1 / π := one_div_le_one_div_of_le pi_pos pi_lt_four.le
  have ph : (1 : ℝ) / π ≤ 1 := (div_le_one pi_pos).2 (by linarith only [pi_gt_three])
  have l := mul_le_mul_of_nonneg_left pl (abs_nonneg (val x))
  have u := mul_le_mul_of_nonneg_left ph (abs_nonneg (val x))
  have step : |val x| / 8 < G |val x| := by
    have xp : 0 < |val x| := lt_of_lt_of_le (by positivity) h0
    linarith only [xp, a.1, l]
  refine ⟨lt_of_le_of_lt ?_ step, ?_, ?_⟩
  · linarith only [h0]
  · linarith only [h1, a.2, u]
  · rw [(sp64_abs fx hn).2.2.2]
    exact sp64_val_sign fx hn

theorem add_spec {G : ℝ → ℝ} (hg : TnReal G) (odd : ∀ t, G (-t) = -G t)
    {m : Mode} (hm : IvDir m) {x c : Binary64} (hd : tnDom x) (h : TruncOK c (G (val x))) :
    IsRound m (G (val x)) (ExecFloat.Binary.add c (atpEta x) m) := by
  obtain ⟨lo, hi, vx⟩ := mag hg hd
  have pos : 0 < G |val x| := lt_trans (by positivity) lo
  have s : atpSignValue x = 1 ∨ atpSignValue x = -1 := by unfold atpSignValue; split <;> simp
  have sg : G (val x) = atpSignValue x * G |val x| := by
    conv => lhs; rw [vx]
    rcases s with e | e <;> rw [e] <;> simp only [one_mul, neg_one_mul, odd]
  have sign := h.2.1
  rw [sg] at sign
  have vc : val c = atpSignValue x * |val c| := by
    rcases s with e | e
    · rw [e, one_mul] at sign ⊢
      rw [abs_of_pos (pos_of_mul_pos_left sign pos.le)]
    · rw [e, neg_one_mul] at sign ⊢
      have hc : val c < 0 := by
        by_contra! bad
        exact (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos bad (neg_nonpos.mpr pos.le))) sign
      rw [abs_of_neg hc, neg_neg]
  have gv : |G (val x)| = G |val x| := by
    rw [sg, abs_mul, abs_of_pos pos]
    rcases s with e | e <;> rw [e] <;> norm_num
  have cv := h.2.2.1
  rw [gv] at cv
  have up : ∀ g, OnGrid g → |val c| < g → G |val x| < g := by
    intro g gg cg
    by_contra! w
    have gp := lt_of_le_of_lt (abs_nonneg _) cg
    obtain ⟨z, fz, vz⟩ := exists_of_grid gg (by
      rw [abs_of_pos gp, maxR, posMax_eq]
      exact w.trans (hi.trans (by norm_num)))
    have t := h.2.2.2.1 z fz (by rw [vz, abs_of_pos gp]; exact cg)
    rw [gv, vz, abs_of_pos gp] at t
    exact (not_lt_of_ge w) t
  have c1 : 1 / 2 ^ 1021 ≤ |val c| := by
    by_contra! bad
    exact (not_lt_of_ge lo.le) (up _ (onGrid_pow 1021 (by decide)) bad)
  refine atp_round_cell hm h.1 vc sg (abs_nonneg _) cv hi up c1 ?_
  intro g gg cg
  have cG : OnGrid |val c| := by
    rcases le_total 0 (val c) with p | p
    · rw [abs_of_nonneg p]; exact onGrid_val h.1
    · rw [abs_of_nonpos p]; exact onGrid_neg (onGrid_val h.1)
  have H := next_ge cG (E := -1021) (by rw [show (2 : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 by norm_num]; exact c1) gg cg
  norm_num at H ⊢
  exact H

/-- A failed test returns the same NaN sentinel as the double-double test. -/
noncomputable def directed (m : Mode) (x : Binary64) : Binary64 :=
  let w := bits64 x
  if (if (absW x).toNat < 0x0050000000000000 then false else apart (top w)) then
    ExecFloat.Binary.add (answer w (top w)) (atpEta x) m
  else d64 0x7ff8000000000000

theorem directed_spec {G : ℝ → ℝ} (hg : TnReal G) (odd : ∀ t, G (-t) = -G t)
    {m : Mode} (hm : IvDir m) {x : Binary64} (ht : (absW x).toNat < 0x3df0000000000000) :
    directed m x = d64 0x7ff8000000000000 ∨ IsRound m (G (val x)) (directed m x) := by
  unfold directed
  dsimp only
  by_cases h : (absW x).toNat < 0x0050000000000000
  · rw [ite_eq_left h, ite_eq_right (by decide)]
    exact .inl rfl
  rw [ite_eq_right h]
  split_ifs with test
  · right
    have hd : tnDom x := by
      change ((absW x) - 0x0050000000000000#64).toNat < 0x3da0000000000000
      rw [BitVec.toNat_sub, show (0x0050000000000000#64).toNat = 22517998136852480 by rfl]
      omega
    exact add_spec hg odd hm hd (strict hg odd hd (apart_clear _ test))
  · exact .inl rfl

/-- A high product, a remainder test, and an addition in the caller's mode. -/
def directedIR : Exp [.f64] .f64 :=
  .let_ "w" (.bits64 (v# 0)) <|
  .let_ "m" (.or (.shl (v# 0) 11) (.word 0x8000000000000000#64)) <|
  .let_ "p" (.umulhi (v# 0) (.word 0xa2f9836e4e44152a#64)) <|
    let h := Exp.ult (.and (.isub (v# 0) (.word 1#64)) (.word 1023#64)) (.word 1022#64)
    let low := Exp.ult (.and (v# 2) (.word 0x7fffffffffffffff#64)) (.word 0x0050000000000000#64)
    let ans := Exp.let_ "b" (.isub (.and (v# 2) (.word 0xfff0000000000000#64))
      (.word 0x0030000000000000#64)) <|
      Exp.ofBits64 (.iadd (v# 0) (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.shr (v# 1) 10) (.iadd (.shr (v# 1) 11) (.word 0x0010000000000000#64))))
    .ite (.expect (.ite low (.bconst false) h) true)
      (.add64 ans (atpEtaIR (v# 3))) (.ofBits64 (.word 0x7ff8000000000000#64))

theorem directedIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    directedIR.evalM m pool (.cons x .nil) = directed m x := by
  simp only [directedIR, Exp.evalM, Env.get, atpEtaIR, directed, answer, apart, decide_eq_true_eq]
  rfl

end Mathri.Atanpi.F64.AnyMode.WordTiny
