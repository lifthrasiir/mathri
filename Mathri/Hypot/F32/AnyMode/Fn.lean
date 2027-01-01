/-
A binary32 `hypot` of every rounding mode, as a MathriIR program and its correctness: `x² + y²` in
binary64, where the squares are exact, its square root there, rounded to binary32. Each rounding is
monotone, so the result lies between the norm rounded down and up: faithful, in every mode
(`anF_spec`); in the directed modes the three roundings go the same way and the result is the norm
correctly rounded (`anF_cr`). It is NaN, undecided, if an argument is not finite or the root is the largest
binary32 or more.
-/
module

public import Mathri.Hypot.Spec
public import Mathri.Promise.Try
public import Mathri.F64.Mode
import Mathri.F32.RoundUlp
import Mathri.F32.CellIn
import Mathri.F64.ModeSqrt
import Mathri.Hypot.F32.Words
import Mathri.F32.Class
import Mathri.F32.Word
public import Mathri.F32.Special

@[expose] public section

namespace Mathri.Hypot.F32.AnyMode

open Mathri.IR Mathri.Hypot Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The root in binary64. -/
noncomputable def rootM (m : IR.Mode) (x y : Binary32) : Binary64 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.add
    (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
    (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) m

/-- The model. -/
noncomputable def anF (m : IR.Mode) (x y : Binary32) : Binary32 :=
  if (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) + 0x800000#32) |||
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32) + 0x800000#32)).toNat <
      (0x80000000#32).toNat then
    if rootM m x y < ExecFloat.Binary.ofNatBits 0x47efffffe0000000 then F64.rndM m (rootM m x y)
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The program. -/
def anFn : Fn2 := ⟨"mathri_hypotf_p1_any",
  .note (.rem "Both finite (one test): the squares are exact in binary64. NaN, undecided, from the largest float on.") <|
    .ite (.expect (.ult (.or (.iadd (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x800000#32))
        (.iadd (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x800000#32))) (.word 0x80000000#32)) true)
      (.let_ "h" (.sqrt64 (.add64 (.mul64 (.ext (v# 1)) (.ext (v# 1))) (.mul64 (.ext (v# 0)) (.ext (v# 0)))))
        (.ite (.expect (.lt64 (v# 0) (.f64 0x47efffffe0000000)) true) (.rnd (v# 0))
          (.ofBits (.word 0x7fc00000#32))))
      (.ofBits (.word 0x7fc00000#32))⟩

/-- The same program as the fast path of `mathri_hypotf_cr`'s directed modes. -/
def anCRFn : Fn2 := ⟨"mathri_hypotf_cr_any", anFn.body⟩

theorem anFn_runM (m : IR.Mode) (x y : Binary32) : anFn.runM m x y = anF m x y := by
  unfold anFn Fn2.runM anF rootM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- One test for two finite arguments. -/
private theorem fin_of_test {x y : Binary32}
    (h : (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) + 0x800000#32) |||
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32) + 0x800000#32)).toNat <
      (0x80000000#32).toNat) : Fin32 x ∧ Fin32 y := by
  rw [BitVec.toNat_or] at h
  have h1 := Nat.left_le_or.trans_lt h
  have h2 := Nat.right_le_or.trans_lt h
  have key : ∀ z : Binary32, ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) &&& 0x7fffffff#32) +
      0x800000#32).toNat < (0x80000000#32).toNat → Fin32 z := fun z hz => by
    change (F32.wAbs z + 0x800000#32).toNat < 2 ^ 31 at hz
    refine (F32.fin_iff_wAbs z).2 ?_
    have b : (F32.wAbs z).toNat < 2 ^ 31 := by
      change (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) &&& 0x7fffffff#32).toNat < _
      rw [F32.word_abs_toNat _ (F32.bits32_lt z)]; exact Nat.mod_lt _ (by norm_num)
    rw [BitVec.toNat_add, show (0x800000#32).toNat = 0x800000 from rfl] at hz
    omega
  exact ⟨key x h1, key y h2⟩

/-! ## Correctness -/

/-- `b` is on the side of `a` to which `m` rounds. -/
private def Toward (m : IR.Mode) (a b : ℝ) : Prop :=
  (m = .down ∨ m = .towardZero → b ≤ a) ∧ (m = .up → a ≤ b)

private theorem toward_round (m : IR.Mode) (f : FloatFormat) {z : ℝ} (hz : 0 ≤ z)
    (h1 : ∀ z : ℝ, Model.roundAt f z .down ≤ z) (h2 : ∀ z : ℝ, z ≤ Model.roundAt f z .up)
    (h3 : ∀ z : ℝ, 0 ≤ z → Model.roundAt f z .towardZero ≤ z) :
    Toward m z (Model.roundAt f z m) := by
  refine ⟨?_, fun h => h ▸ h2 z⟩
  rintro (rfl | rfl)
  · exact h1 z
  · exact h3 z hz

private theorem toward64 (m : IR.Mode) {z : ℝ} (hz : 0 ≤ z) : Toward m z (Model.roundAt F64.fmt z
    m) :=
  toward_round m F64.fmt hz
    (fun z => by rw [Model.roundAt_eq_round]; exact (round_floor_point z).2.1)
    (fun z => by rw [Model.roundAt_eq_round]; exact (round_ceil_point z).2.1)
    (fun z hz => by
      rw [Model.roundAt_of_nonneg F64.fmt (by decide) (by decide) hz, Model.roundAt_eq_round]
      exact (round_floor_point z).2.1)

private theorem toward32 (m : IR.Mode) {z : ℝ} (hz : 0 ≤ z) : Toward m z (Model.roundAt F32.fmt z
    m) :=
  toward_round m F32.fmt hz
    (fun z => by rw [Model.roundAt_eq_round]; exact (round_floor_point z).2.1)
    (fun z => by rw [Model.roundAt_eq_round]; exact (round_ceil_point z).2.1)
    (fun z hz => by
      rw [Model.roundAt_of_nonneg F32.fmt (by decide) (by decide) hz, Model.roundAt_eq_round]
      exact (round_floor_point z).2.1)

/-- The square of a finite binary32 is a binary64. -/
private theorem onGrid_sq {x : Binary32} (hx : Fin32 x) : F64.OnGrid (val x * val x) := by
  obtain ⟨n, e, h, hn, he⟩ := F32.onGrid_val hx
  have hn2 : |n * n| < 2 ^ 53 := by
    rw [abs_mul]
    have := mul_lt_mul'' hn hn (abs_nonneg _) (abs_nonneg _)
    exact this.trans (by norm_num)
  have := F64.onGrid_of_int (n * n) (e + e) hn2 (by omega)
  have eq : ((n * n : ℤ) : ℝ) * 2 ^ (e + e) = val x * val x := by
    rw [h, zpow_add₀ (by norm_num)]; push_cast; ring
  rwa [eq] at this

/-- **Between the roundings of the norm**, in every mode: `g` on the same side of the result as of
`√(x² + y²)`, for a binary32 `g ≥ 0`. -/
private theorem side (m : IR.Mode) {x y : Binary32} (hx : Fin32 x) (hy : Fin32 y)
    (hT : F64.val (rootM m x y) ≤ (Model.posMaxFinite F32.fmt).toReal) :
    Fin32 (F64.rndM m (rootM m x y)) ∧
      Toward m (norm (val x) (val y)) (val (F64.rndM m (rootM m x y))) ∧
      ∀ g : ℝ, F32.OnGrid g → 0 ≤ g →
        (g ≤ norm (val x) (val y) → g ≤ val (F64.rndM m (rootM m x y))) ∧
        (norm (val x) (val y) ≤ g → val (F64.rndM m (rootM m x y)) ≤ g) := by
  obtain ⟨fx, vx⟩ := F64.extM_spec m hx
  obtain ⟨fy, vy⟩ := F64.extM_spec m hy
  have big : (2 : ℝ) ^ 600 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b128 : ∀ {z : Binary32}, Fin32 z → |val z| ≤ 2 ^ 128 := fun h => by
    refine (F32.abs_val_le_max h).trans ?_
    rw [F32.maxR, F32.posMax_eq]; norm_num
  have msq : ∀ {z : Binary32} {a : Binary64}, Fin32 z → |val z| ≤ 2 ^ 128 → F64.Fin64 a →
      F64.val a = val z → F64.Fin64 (ExecFloat.Binary.mul a a m) ∧
        F64.val (ExecFloat.Binary.mul a a m) = val z * val z ∧ val z * val z ≤ 2 ^ 256 := by
    intro z a fz bz fa va
    have h : |val z * val z| ≤ 2 ^ 256 := by
      rw [abs_mul, show (2 : ℝ) ^ 256 = 2 ^ 128 * 2 ^ 128 by rw [← pow_add]]
      exact mul_le_mul bz bz (abs_nonneg _) (by positivity)
    obtain ⟨f, v⟩ := F64.mulM_spec m fa fa (by
      rw [va]; exact h.trans (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) big))
    rw [va, F64.roundAtM_of_onGrid m (onGrid_sq fz)] at v
    exact ⟨f, v, (le_abs_self _).trans h⟩
  obtain ⟨fp, vp, bp⟩ := msq hx (b128 hx) fx vx
  obtain ⟨fq, vq, bq⟩ := msq hy (b128 hy) fy vy
  have p0 := mul_self_nonneg (val x)
  have q0 := mul_self_nonneg (val y)
  have hS : val x * val x + val y * val y ≤ 2 ^ 257 := by
    rw [show (2 : ℝ) ^ 257 = 2 ^ 256 + 2 ^ 256 by rw [pow_succ]; ring]
    exact add_le_add bp bq
  obtain ⟨fs, vs⟩ := F64.addM_spec m fp fq (by
    rw [vp, vq, abs_of_nonneg (add_nonneg p0 q0)]
    exact hS.trans (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) big))
  rw [vp, vq] at vs
  have s0 : 0 ≤ F64.val (ExecFloat.Binary.add (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
      (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) := by
    have := Model.roundAt_mono F64.fmt (add_nonneg p0 q0) m
    rwa [Model.roundAt_zero F64.fmt m, ← vs] at this
  obtain ⟨fr, vr⟩ := F64.sqrtM_spec m fs s0
  have r0 : 0 ≤ F64.val (rootM m x y) := by
    have := Model.roundAt_mono F64.fmt (Real.sqrt_nonneg (F64.val (ExecFloat.Binary.add
      (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
      (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m))) m
    rwa [Model.roundAt_zero F64.fmt m, ← vr] at this
  have b32 : |F64.val (rootM m x y)| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [abs_of_nonneg r0]; exact hT
  change F64.Fin64 (rootM m x y) at fr
  change F64.val (rootM m x y) = _ at vr
  obtain ⟨ff, vf⟩ := F32.rndM_roundAt m fr b32
  have eN : norm (val x) (val y) = Real.sqrt (val x * val x + val y * val y) := by
    unfold norm; rw [sq, sq]
  have S0 := add_nonneg p0 q0
  have chain : Toward m (norm (val x) (val y)) (val (F64.rndM m (rootM m x y))) := by
    have a := toward64 m S0
    rw [← vs] at a
    have b := toward64 m (Real.sqrt_nonneg (F64.val (ExecFloat.Binary.add
      (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
      (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m)))
    rw [← vr] at b
    have c := toward32 m r0
    rw [← vf] at c
    rw [eN]
    exact ⟨fun h => (c.1 h).trans ((b.1 h).trans (Real.sqrt_le_sqrt (a.1 h))),
      fun h => (Real.sqrt_le_sqrt (a.2 h)).trans ((b.2 h).trans (c.2 h))⟩
  refine ⟨ff, chain, fun g gg g0' => ?_⟩
  have g64 : F64.OnGrid g := by
    obtain ⟨n, e, h, hn, he⟩ := gg
    exact ⟨n, e, h, hn.trans (by norm_num), by omega⟩
  have g2 : F64.OnGrid (g * g) := by
    obtain ⟨n, e, h, hn, he⟩ := gg
    have hn2 : |n * n| < 2 ^ 53 := by
      rw [abs_mul]
      exact (mul_lt_mul'' hn hn (abs_nonneg _) (abs_nonneg _)).trans (by norm_num)
    have := F64.onGrid_of_int (n * n) (e + e) hn2 (by omega)
    have eq : ((n * n : ℤ) : ℝ) * 2 ^ (e + e) = g * g := by
      rw [h, zpow_add₀ (by norm_num)]; push_cast; ring
    rwa [eq] at this
  have fix : Model.roundAt F32.fmt g m = g :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff g).2 gg) m
  rw [vf, eN]
  constructor
  · intro h
    have h1 : g * g ≤ val x * val x + val y * val y := by
      have := mul_le_mul h h g0' (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt S0] at this
    have h2 := Model.roundAt_mono F64.fmt h1 m
    rw [F64.roundAtM_of_onGrid m g2, ← vs] at h2
    have h3 := Model.roundAt_mono F64.fmt (Real.sqrt_le_sqrt h2) m
    rw [Real.sqrt_mul_self g0', F64.roundAtM_of_onGrid m g64, ← vr] at h3
    have h4 := Model.roundAt_mono F32.fmt h3 m
    rwa [fix] at h4
  · intro h
    have h1 : val x * val x + val y * val y ≤ g * g := by
      have := mul_le_mul h h (Real.sqrt_nonneg _) g0'
      rwa [Real.mul_self_sqrt S0] at this
    have h2 := Model.roundAt_mono F64.fmt h1 m
    rw [F64.roundAtM_of_onGrid m g2, ← vs] at h2
    have h3 := Model.roundAt_mono F64.fmt (Real.sqrt_le_sqrt h2) m
    rw [Real.sqrt_mul_self g0', F64.roundAtM_of_onGrid m g64, ← vr] at h3
    have h4 := Model.roundAt_mono F32.fmt h3 m
    rwa [fix] at h4

/-- The root of finite arguments is finite. -/
private theorem rootM_fin (m : IR.Mode) {x y : Binary32} (hx : Fin32 x) (hy : Fin32 y) :
    F64.Fin64 (rootM m x y) := by
  have sq : ∀ {z : Binary32}, Fin32 z → F64.Fin64 (ExecFloat.Binary.mul (F64.extM m z) (F64.extM m z) m) ∧
      0 ≤ F64.val (ExecFloat.Binary.mul (F64.extM m z) (F64.extM m z) m) ∧
      F64.val (ExecFloat.Binary.mul (F64.extM m z) (F64.extM m z) m) ≤ 2 ^ 256 := by
    intro z fz
    obtain ⟨f, v⟩ := F64.extM_spec m fz
    have b : |val z| ≤ 2 ^ 128 := by
      refine (F32.abs_val_le_max fz).trans ?_
      rw [F32.maxR, F32.posMax_eq]; norm_num
    have h : |val z * val z| ≤ 2 ^ 256 := by
      rw [abs_mul, show (2 : ℝ) ^ 256 = 2 ^ 128 * 2 ^ 128 by rw [← pow_add]]
      exact mul_le_mul b b (abs_nonneg _) (by positivity)
    obtain ⟨g, w⟩ := F64.mulM_spec m f f (by
      rw [v]; refine h.trans ?_
      rw [show (2 : ℝ) ^ 256 = 2 ^ (256 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [v, F64.roundAtM_of_onGrid m (onGrid_sq fz)] at w
    exact ⟨g, by rw [w]; exact mul_self_nonneg _, by rw [w]; exact (le_abs_self _).trans h⟩
  obtain ⟨fp, p0, p1⟩ := sq hx
  obtain ⟨fq, q0, q1⟩ := sq hy
  obtain ⟨fs, vs⟩ := F64.addM_spec m fp fq (by
    rw [abs_of_nonneg (add_nonneg p0 q0)]
    refine (add_le_add p1 q1).trans ?_
    rw [show (2 : ℝ) ^ 256 + 2 ^ 256 = 2 ^ (257 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have s0 := Model.roundAt_mono F64.fmt (add_nonneg p0 q0) m
  rw [Model.roundAt_zero F64.fmt m, ← vs] at s0
  exact (F64.sqrtM_spec m fs s0).1

/-- The cases of `anF`: NaN, or the root of finite arguments below the largest binary32, rounded. -/
private theorem anF_cases (m : IR.Mode) (x y : Binary32) :
    ExecFloat.Binary.isNaN (anF m x y) = true ∨
      Fin32 x ∧ Fin32 y ∧ anF m x y = F64.rndM m (rootM m x y) ∧
        F64.val (rootM m x y) ≤ (Model.posMaxFinite F32.fmt).toReal := by
  have nan : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) =
      true := by
    decide +kernel
  unfold anF
  split_ifs with a b
  · obtain ⟨fx, fy⟩ := fin_of_test a
    have fh : F64.Fin64 (rootM m x y) := rootM_fin m fx fy
    obtain ⟨fT, vT⟩ := F64.of_decodes (w := 0x47efffffe0000000) (q := 340282346638528859811704183484516925440)
      (by decide +kernel)
    rw [F64.lt_iff fh fT, vT] at b
    refine .inr ⟨fx, fy, rfl, b.le.trans (le_of_eq ?_)⟩
    rw [F32.posMax_eq]; norm_num
  · exact .inl nan
  · exact .inl nan

private theorem zero_root (m : IR.Mode) {x y : Binary32} (fx : Fin32 x) (fy : Fin32 y) (x0 : val x = 0)
    (y0 : val y = 0) : F64.rndM m (rootM m x y) = F32.zero32 := by
  have z : ∀ {z : Binary32}, Fin32 z → val z = 0 →
      z = ExecFloat.Binary.ofNatBits 0 ∨ z = ExecFloat.Binary.ofNatBits 0x80000000 := by
    intro z fz vz
    have h0 := F32.word_zero fz vz
    have hw := F32.bits32_lt z
    have : ExecFloat.Binary.toNatBits z = 0 ∨ ExecFloat.Binary.toNatBits z = 0x80000000 := by omega
    exact this.imp (fun e => by rw [← e, ExecFloat.Binary.ofNatBits_toNatBits])
      fun e => by rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
  rcases z fx x0 with rfl | rfl <;> rcases z fy y0 with rfl | rfl <;> cases m <;> decide +kernel

/-- The norm of two values that are not both zero. -/
private theorem norm_pos {a b : ℝ} (h : ¬ (a = 0 ∧ b = 0)) : 0 < norm a b := by
  refine Real.sqrt_pos.2 ?_
  by_cases a0 : a = 0
  · have b0 : b ≠ 0 := fun b0 => h ⟨a0, b0⟩
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (abs_pos.2 b0) 2 |>.trans_eq (sq_abs b))
  · exact add_pos_of_pos_of_nonneg (pow_pos (abs_pos.2 a0) 2 |>.trans_eq (sq_abs a)) (sq_nonneg _)

/-- **`anF`**: NaN, or `+0` for two zeros, or faithful on finite inputs, in every mode. -/
theorem anF_spec (m : IR.Mode) (x y : Binary32) :
    ExecFloat.Binary.isNaN (anF m x y) = true ∨
      (Fin32 x ∧ Fin32 y ∧ val x = 0 ∧ val y = 0 ∧ anF m x y = F32.zero32) ∨
      Fin32 x ∧ Fin32 y ∧ 0 < norm (val x) (val y) ∧ Fin32 (anF m x y) ∧
        |val (anF m x y) - norm (val x) (val y)| ≤ ulp (norm (val x) (val y)) := by
  rcases anF_cases m x y with h | ⟨fx, fy, e, hT⟩
  · exact .inl h
  right
  by_cases z : val x = 0 ∧ val y = 0
  · exact .inl ⟨fx, fy, z.1, z.2, e.trans (zero_root m fx fy z.1 z.2)⟩
  right
  obtain ⟨fr, -, key⟩ := side m fx fy hT
  have N0 := norm_pos z
  rw [e]
  set N := norm (val x) (val y) with hN
  -- the norm rounded down and up
  have grid : ∀ mo : Model.IEEERoundingMode, F32.OnGrid (Model.roundAt F32.fmt N mo) := fun mo =>
    (F32.onGrid_iff _).1 (Model.genericFormat_roundAt F32.fmt N mo)
  have g1 : F32.OnGrid (0 : ℝ) := ⟨0, 0, by simp, by norm_num, by norm_num⟩
  have rng : ∀ mo : Model.IEEERoundingMode, 0 ≤ Model.roundAt F32.fmt N mo := by
    intro mo
    have l := Model.roundAt_mono F32.fmt N0.le mo
    rwa [Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 g1) mo] at l
  have dn : Model.roundAt F32.fmt N .down ≤ N :=
    (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) N).2.1
  have up : N ≤ Model.roundAt F32.fmt N .up :=
    (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) N).2.1
  have lo := (key _ (grid .down) (rng .down)).1 dn
  have hi := (key _ (grid .up) (rng .up)).2 up
  have e1 := (abs_le.1 (F32.roundAt_err_ulp .down N)).1
  have e2 := (abs_le.1 (F32.roundAt_err_ulp .up N)).2
  refine ⟨fx, fy, N0, fr, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith only [lo, e1]
  · linarith only [hi, e2]

/-- **The directed modes**: NaN, or the norm correctly rounded. -/
theorem anF_cr {m : IR.Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary32) :
    ExecFloat.Binary.isNaN (anF m x y) = true ∨
      (Fin32 x ∧ Fin32 y) ∧ F32.IsRound m (norm (val x) (val y)) (anF m x y) := by
  rcases anF_cases m x y with h | ⟨fx, fy, e, hT⟩
  · exact .inl h
  refine .inr ⟨⟨fx, fy⟩, ?_⟩
  by_cases z : val x = 0 ∧ val y = 0
  · rw [e, zero_root m fx fy z.1 z.2, z.1, z.2, show norm 0 0 = 0 by simp [norm]]
    unfold F32.IsRound
    rw [Model.roundAt_zero F32.fmt m, abs_zero, ite_eq_left (by rw [maxR, F32.posMax_eq]; norm_num)]
    refine ⟨by decide +kernel, ?_, fun _ => ⟨fun h => absurd h (by decide +kernel), fun h => absurd h (lt_irrefl _)⟩⟩
    exact (F32.zero_of_magword (by decide +kernel)).2
  obtain ⟨fr, dir, key⟩ := side m fx fy hT
  have N0 := norm_pos z
  rw [← e] at fr dir key
  set N := norm (val x) (val y) with hN
  have N0' : 0 ≤ N := N0.le
  have fix : ∀ g : ℝ, F32.OnGrid g → Model.roundAt F32.fmt g m = g :=
    fun g gg => Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff g).2 gg) m
  have grid : F32.OnGrid (Model.roundAt F32.fmt N m) :=
    (F32.onGrid_iff _).1 (Model.genericFormat_roundAt F32.fmt N m)
  have g1 : F32.OnGrid (0 : ℝ) := ⟨0, 0, by simp, by norm_num, by norm_num⟩
  have l := Model.roundAt_mono F32.fmt N0' m
  rw [fix 0 g1] at l
  have gk := key _ grid l
  have t := toward32 m N0'
  have mono : ∀ {a b : ℝ}, a ≤ b → Model.roundAt F32.fmt a m ≤ Model.roundAt F32.fmt b m :=
    fun h => Model.roundAt_mono F32.fmt h m
  have own : Model.roundAt F32.fmt (val (anF m x y)) m = val (anF m x y) :=
    fix _ (F32.onGrid_val fr)
  have ev : val (anF m x y) = Model.roundAt F32.fmt N m := by
    have down : (m = .down ∨ m = .towardZero) → val (anF m x y) = Model.roundAt F32.fmt N m := by
      intro h
      have h1 := mono (dir.1 h)
      rw [own] at h1
      exact le_antisymm h1 (gk.1 (t.1 h))
    rcases hm with h | h | h
    · exact down (.inl h)
    · have h1 := mono (dir.2 h)
      rw [own] at h1
      exact le_antisymm (gk.2 (t.2 h)) h1
    · exact down (.inr h)
  have pos : 0 < Model.roundAt F32.fmt N m := by
    have ge : ∀ z : Binary32, Fin32 z → |val z| ≤ N → val z ≠ 0 → 0 < Model.roundAt F32.fmt N m :=
        by
      intro z fz h h0
      have g : F32.OnGrid |val z| := by
        obtain ⟨k, e, h, hk, he⟩ := F32.onGrid_val fz
        have ev : |val z| = ((|k| : ℤ) : ℝ) * 2 ^ e := by
          rw [h, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
          push_cast; rfl
        exact ⟨|k|, e, ev,
          by rwa [abs_abs], he⟩
      have := mono h
      rw [fix _ g] at this
      exact (abs_pos.2 h0).trans_le this
    have nx : |val x| ≤ N := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
    have ny : |val y| ≤ N := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
    by_cases x0 : val x = 0
    · refine ge y fy ny fun y0 => ?_
      rw [hN, x0, y0] at N0
      simp [norm] at N0
    · exact ge x fx nx x0
  have le : |Model.roundAt F32.fmt N m| ≤ maxR := by
    rw [← ev]; exact F32.abs_val_le_max fr
  unfold F32.IsRound
  rw [ite_eq_left le]
  exact ⟨fr, ev, fun h => absurd h pos.ne'⟩

end Mathri.Hypot.F32.AnyMode
