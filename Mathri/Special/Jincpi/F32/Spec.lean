/-
The binary32 `jincpi` (`jFn`) keeps its promise at one ulp, with FMA and without: the binary64 value that is rounded is within
`3/2·2^-26` relatively.
-/
module

public import Mathri.Special.Jincpi.Spec
public import Mathri.Special.Jincpi.F32.Row
public import Mathri.Special.Jincpi.F32.Far
public import Mathri.Special.BesselJ.Spec
import Mathri.Special.Jincpi.Real
import Mathri.Special.F32.RndFar
import Mathri.F64.Cvt
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Jincpi.F32

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.BesselI.F32 Mathri.Special.BesselJ Mathri.Special.BesselJ.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the data have to give. -/
structure Good (D : Dt) : Prop where
  rows : RowsOK D.T
  far : FarsOK D.W

/-- The product with `q`, `w = 1/X`. -/
theorem mul_q (m : Mode) {v q : Binary64} {J w : ℝ} (fv : Fin64 v) (fq : Fin64 q) (w0 : 0 < w) (w1 : w ≤ 2 ^ 30)
    (hv : |val v - J| ≤ 147 / 100 / 2 ^ 26 * |J| + 1 / 2 ^ 189) (hJ : |2 * J * w| ≤ 2) (hq : |val q - 2 * w| ≤ w * (21 / 4 / 2 ^ 53)) :
    Fin64 (mul64M m v q) ∧ |val (mul64M m v q) - 2 * J * w| ≤ 148 / 100 / 2 ^ 26 * |2 * J * w| + 1 / 2 ^ 157 := by
  have e : |2 * J * w| = 2 * (|J| * w) := by rw [abs_mul, abs_mul, abs_two, abs_of_pos w0]; ring
  rw [e] at hJ ⊢
  have j0 := mul_nonneg (abs_nonneg J) w0.le
  have qb : |val q| ≤ w * (2 + 1 / 2 ^ 50) := by
    have := abs_le_of_sub hq
    rw [abs_of_pos (by positivity : 0 < 2 * w)] at this
    linarith only [this, w0]
  have d1 : |(val v - J) * val q| ≤ (147 / 100 / 2 ^ 26 * |J| + 1 / 2 ^ 189) * (w * (2 + 1 / 2 ^ 50)) := by
    rw [abs_mul]; exact mul_le_mul hv qb (abs_nonneg _) (by positivity)
  have d2 : |J * (val q - 2 * w)| ≤ |J| * (w * (21 / 4 / 2 ^ 53)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have d : |val v * val q - 2 * J * w| ≤ (147 / 100 / 2 ^ 26 + 1 / 2 ^ 49) * (2 * (|J| * w)) + 1 / 2 ^ 158 + 1 / 2 ^ 200 := by
    rw [show val v * val q - 2 * J * w = (val v - J) * val q + J * (val q - 2 * w) by ring]
    refine (abs_add_le _ _).trans ((add_le_add d1 d2).trans ?_)
    have s : (147 / 100 / 2 ^ 26 * |J| + 1 / 2 ^ 189) * (w * (2 + 1 / 2 ^ 50)) + |J| * (w * (21 / 4 / 2 ^ 53)) =
      (147 / 100 / 2 ^ 26 * (2 + 1 / 2 ^ 50) + 21 / 4 / 2 ^ 53) * (|J| * w) + w * (1 / 2 ^ 189 * (2 + 1 / 2 ^ 50)) := by ring
    rw [s]
    have w2 := mul_le_mul_of_nonneg_right w1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 189 * (2 + 1 / 2 ^ 50))
    norm_num at w2 ⊢; linarith only [w2, j0]
  have b : |val v * val q| ≤ 3 := by
    have := abs_le_of_sub d
    rw [e] at this
    norm_num at this ⊢; linarith only [this, hJ]
  obtain ⟨f, vv⟩ := mulM_spec m fv fq (b.trans (by norm_num))
  refine ⟨f, ?_⟩
  have r := rnM_err m (val v * val q)
  rw [← vv] at r
  have b2 := abs_le_of_sub d
  rw [e] at b2
  have t := abs_sub_le (val (mul64M m v q)) (val v * val q) (2 * J * w)
  norm_num at r b2 d t ⊢; linarith only [r, b2, d, t, j0]

private theorem w30 : F32.wordAbs32 (0x30800000#32).toNat = 1 / 2 ^ 30 := by
  rw [show (0x30800000#32).toNat = 0x30800000 from rfl]; unfold F32.wordAbs32; norm_num
private theorem w7 : F32.wordAbs32 (0x40f80000#32).toNat = 31 / 4 := by
  rw [show (0x40f80000#32).toNat = 0x40f80000 from rfl]; unfold F32.wordAbs32; norm_num

/-- A comparison of words. -/
private theorem cmp {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → |F32.val x| < F32.wordAbs32 c) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → F32.wordAbs32 c ≤ |F32.val x|) := by
  have h := F32.word_cmp32 hx hc
  refine ⟨h.1, fun h' => ?_⟩
  rcases (not_lt.1 h').eq_or_lt with e | e
  · exact (h.2.1 e.symm).ge
  · exact (h.2.2 e).le

/-- `aM`: the number of `a`. -/
theorem aM_ok (m : Mode) {x : Binary32} (hx : F32.Fin32 x) : ∃ y : Binary32, F32.Fin32 y ∧
    Fin64 (aM m (F32.wordOf x &&& 0x7fffffff#32)) ∧ val (aM m (F32.wordOf x &&& 0x7fffffff#32)) = |F32.val y| ∧ 1 / 2 ^ 30 ≤ |F32.val y| ∧
    (|F32.val y| = |F32.val x| ∨ |F32.val x| < 1 / 2 ^ 30 ∧ |F32.val y| = 1 / 2 ^ 30) := by
  have hc := cmp hx (c := (0x30800000#32).toNat) (by decide +kernel)
  rw [w30] at hc
  unfold aM
  rw [F32.ax_toNat]
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x30800000#32).toNat
  · rw [ite_eq_left h]
    have fy : F32.Fin32 (ExecFloat.Binary.ofNatBits (0x30800000#32).toNat : Binary32) := by decide +kernel
    have vy : |F32.val (ExecFloat.Binary.ofNatBits (0x30800000#32).toNat : Binary32)| = 1 / 2 ^ 30 := by
      have := (F32.word_cmp32 fy (c := (0x30800000#32).toNat) (by decide +kernel)).2.1 (by decide +kernel)
      rw [this, w30]
    have py : 0 ≤ F32.val (ExecFloat.Binary.ofNatBits (0x30800000#32).toNat : Binary32) :=
      (F32.val_word_sign _ fy).1 (by decide +kernel)
    obtain ⟨f, v⟩ := extM_spec m fy
    exact ⟨_, fy, f, by rw [v, abs_of_nonneg py], vy.ge, .inr ⟨hc.1 h, vy⟩⟩
  · rw [ite_eq_right h, abs_word]
    obtain ⟨f, v⟩ := extM_spec m (F32.abs_fin hx)
    exact ⟨x, hx, f, by rw [v, F32.val_abs hx], hc.2 h, .inl rfl⟩

theorem valJM_ok (m : Mode) (fma : Bool) {D : Dt} (hD : Good D) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    {ix : Binary64 → BitVec 32}
    (hix : ∀ s : Binary64, Fin64 s → 0 ≤ val s → val s < 49 / 2 - 1 / 2 ^ 10 → ∃ i < 25, (ix s).toNat = 13 * i ∧
      (i : ℝ) - 1 / 2 - 1 / 2 ^ 41 ≤ val s ∧ val s ≤ i + 1 / 2 + 1 / 2 ^ 41) :
    Fin64 (valJM m fma D ix (F32.wordOf x &&& 0x7fffffff#32)) ∧
      |val (valJM m fma D ix (F32.wordOf x &&& 0x7fffffff#32)) - jincpiR (F32.val x)| ≤
        3 / 2 / 2 ^ 26 * |jincpiR (F32.val x)| + 1 / 2 ^ 152 := by
  obtain ⟨y, hy, fa, va, l, hyx⟩ := aM_ok m hx
  have hc := cmp hx (c := (0x40f80000#32).toNat) (by decide +kernel)
  rw [w7] at hc
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have hu : |F32.val y| ≤ 2 ^ 128 := by
    have := F32.abs_val_lt y hy
    rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) from rfl, zpow_natCast] at this; exact this.le
  have a0 : 0 < |F32.val y| := lt_of_lt_of_le (by positivity) l
  have X0 : 0 < Real.pi * |F32.val y| := by positivity
  have w1 : 1 / (Real.pi * |F32.val y|) ≤ 2 ^ 30 := by
    rw [div_le_iff₀ X0]
    have := mul_le_mul p3.le l (by norm_num) Real.pi_pos.le
    norm_num at this ⊢; linarith only [this]
  obtain ⟨fq, eq⟩ := q_ok m fa (X := Real.pi * |F32.val y|) (by rw [va]) (by rw [va]; exact le_trans (by norm_num) l) (by rw [va]; exact hu)
  have F2 := jinc_le X0
  -- the factor `J_1`
  have key : Fin64 (valJM m fma D ix (F32.wordOf x &&& 0x7fffffff#32)) ∧
      |val (valJM m fma D ix (F32.wordOf x &&& 0x7fffffff#32)) - 2 * jR 1 (Real.pi * |F32.val y|) * (1 / (Real.pi * |F32.val y|))| ≤
        148 / 100 / 2 ^ 26 * |2 * jR 1 (Real.pi * |F32.val y|) * (1 / (Real.pi * |F32.val y|))| + 1 / 2 ^ 157 := by
    unfold valJM
    dsimp only
    rw [F32.ax_toNat]
    by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x40f80000#32).toNat
    · rw [ite_eq_left h]
      have hy7 : |F32.val y| < 31 / 4 := by
        rcases hyx with e | ⟨-, e⟩
        · rw [e]; exact hc.1 h
        · rw [e]; norm_num
      obtain ⟨f, k⟩ := rowJ_ok m fma hD.rows hy fa va (by rw [va]; exact l) (by rw [va]; exact hy7) hix
      rw [va] at k
      exact mul_q m f fq (by positivity) w1 k F2 eq
    · rw [ite_eq_right h]
      have h7 := hc.2 h
      have e : |F32.val y| = |F32.val x| := by
        rcases hyx with e | ⟨e, -⟩
        · exact e
        · norm_num at e; linarith only [e, h7]
      rw [e] at eq w1 F2 X0 ⊢
      obtain ⟨f, k, -⟩ := farJ_ok m fma hD.far hx rfl h7 fq eq
      exact mul_q m f fq (by positivity) w1 (k.trans (le_add_of_nonneg_right (by positivity))) F2 eq
  refine ⟨key.1, ?_⟩
  have k := key.2
  rcases hyx with e | ⟨e1, e2⟩
  · rw [e, ← jincpiR_abs h0] at k
    have := abs_nonneg (jincpiR (F32.val x))
    refine k.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) this) (by norm_num))
  · have x0 := abs_pos.2 h0
    have small : ∀ t : ℝ, t ≤ 1 / 2 ^ 30 → Real.pi * t ≤ 1 / 2 ^ 28 := fun t ht => by
      have := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
      norm_num at this ⊢; linarith only [this, p4]
    have n1 := jinc_one X0 (small _ e2.le)
    have n2 := jinc_one (X := Real.pi * |F32.val x|) (by positivity) (small _ e1.le)
    rw [← jincpiR_abs h0] at n2
    generalize 2 * jR 1 (Real.pi * |F32.val y|) * (1 / (Real.pi * |F32.val y|)) = F at *
    generalize jincpiR (F32.val x) = F' at *
    generalize val (valJM m fma D ix (F32.wordOf x &&& 0x7fffffff#32)) = V at *
    have t1 := abs_sub_le V F F'
    have t2 := abs_sub_le F 1 F'
    rw [abs_sub_comm 1 F'] at t2
    have t3 := abs_sub_abs_le_abs_sub F F'
    have t4 := abs_sub_abs_le_abs_sub 1 F'
    rw [abs_one, abs_sub_comm 1 F'] at t4
    norm_num at *; linarith only [k, n1, n2, t1, t2, t3, t4]

theorem valJ_ok (fma : Bool) {D : Dt} (hD : Good D) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    Fin64 (valJ fma D (F32.wordOf x &&& 0x7fffffff#32)) ∧
      |val (valJ fma D (F32.wordOf x &&& 0x7fffffff#32)) - jincpiR (F32.val x)| ≤
        3 / 2 / 2 ^ 26 * |jincpiR (F32.val x)| + 1 / 2 ^ 152 :=
  valJM_ok .nearest fma hD hx h0 fun s fs s0 s1 => by
    obtain ⟨i, hi, e, l, u⟩ := ixJ_spec fs s0 (s1.trans (by norm_num))
    have : (0 : ℝ) ≤ 1 / 2 ^ 41 := by positivity
    exact ⟨i, hi, e, by linarith only [l, this], by linarith only [u, this]⟩

theorem jF_near (fma : Bool) {D : Dt} (hD : Good D) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.Fin32 (jF fma D x) ∧ |F32.val (jF fma D x) - jincpiR (F32.val x)| ≤ F32.ulp (jincpiR (F32.val x)) := by
  obtain ⟨f, k⟩ := valJ_ok fma hD hx h0
  unfold jF
  dsimp only
  rw [ite_eq_left (F32.fin_ax hx)]
  refine rnd_far f ?_ k
  rw [jincpiR_abs h0]
  exact jinc_le (by have := abs_pos.2 h0; positivity)

theorem word_eq {x : Binary32} {w : ℕ} (h : ExecFloat.Binary.toNatBits x = w) : x = ExecFloat.Binary.ofNatBits w := by
  rw [← h]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm

theorem jF_ends (fma : Bool) {D : Dt} (h0 : jF fma D F32.zero32 = one32) (h0' : jF fma D nzero32 = one32) : JincpiEnds32 (jF fma D) := by
  refine ⟨fun x hx hz => ?_, ?_, ?_, fun x hx => ?_⟩
  · have hw := F32.bits32_lt x
    have h := F32.word_zero hx hz
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e
    · rw [word_eq e]; exact h0
    · rw [word_eq e]; exact h0'
  · unfold jF; dsimp only; rw [ite_eq_right (by decide +kernel)]; decide +kernel
  · unfold jF; dsimp only; rw [ite_eq_right (by decide +kernel)]; decide +kernel
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl, F32.ax_toNat] at h
    have e := F32.word_abs_toNat _ (F32.bits32_lt x)
    unfold jF
    dsimp only
    rw [ite_eq_right (by rw [e, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega), ite_eq_right (fun h' => by
      have := congrArg BitVec.toNat h'
      rw [e, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
    decide

/-- At `0`. -/
theorem one_near : F32.Fin32 one32 ∧ |F32.val one32 - jincpiR 0| ≤ F32.ulp (jincpiR 0) := by
  have v1 : F32.val one32 = 1 := by
    have f : F32.Fin32 one32 := by decide +kernel
    have a := (F32.word_cmp32 f (c := 0x3f800000) (by decide +kernel)).2.1 (by decide +kernel)
    rw [abs_of_nonneg ((F32.val_word_sign _ f).1 (by decide +kernel))] at a
    rw [a]; unfold F32.wordAbs32; norm_num
  rw [show jincpiR 0 = 1 by unfold jincpiR; rw [ite_eq_left rfl], v1, sub_self, abs_zero]
  exact ⟨by decide +kernel, le_trans (by positivity) (F32.ulp_ge _)⟩

theorem j_spec (fma : Bool) {D : Dt} (hD : Good D) (h0 : jF fma D F32.zero32 = one32) (h0' : jF fma D nzero32 = one32)
    (name : String) : JincpiSpec32 (jFn fma D name).run 0 := by
  rw [show (jFn fma D name).run = jF fma D from funext (jFn_run fma D name)]
  refine ⟨fun x hx => ?_, jF_ends fma h0 h0'⟩
  rw [zpow_zero, one_mul]
  by_cases hz : F32.val x = 0
  · rw [(jF_ends fma h0 h0').1 x hx hz, hz]; exact one_near
  · exact jF_near fma hD hx hz

end Mathri.Special.Jincpi.F32
