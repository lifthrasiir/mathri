/-
A binary32 `hypot` of every rounding mode, as a MathriIR program and its correctness: `x² + y²` in
binary64, where the squares are exact, its square root there, rounded to binary32. Each rounding is
monotone, so the result lies between the norm rounded down and up: faithful, in every mode
(`anF_spec`); in the directed modes the three roundings go the same way and the result is the norm
correctly rounded (`anF_cr`). It is NaN, undecided, if `|x|` or `|y|` is `2^127` or more, or both
are zero.
-/
module

public import Mathri.Hypot.Spec
public import Mathri.Promise.Try
public import Mathri.F64.Mode
import Mathri.F32.RoundUlp
import Mathri.F32.CellIn
import Mathri.F64.ModeSqrt
import Mathri.Hypot.F32.Words

@[expose] public section

namespace Mathri.Hypot.F32.AnyMode

open Mathri.IR Mathri.Hypot Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The root of the sum of the squares, on `[y, x]`. -/
def bodyIR {Γ : List Ty} (x y : Exp Γ .f32) : Exp Γ .f32 :=
  .note (.rem "The squares are exact in binary64.") <|
    .rnd (.sqrt64 (.add64 (.mul64 (.ext x) (.ext x)) (.mul64 (.ext y) (.ext y))))

/-- The model. -/
noncomputable def anF (m : IR.Mode) (x y : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f000000#32).toNat then
    if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32).toNat <
        (0x7f000000#32).toNat then
      if (0#32).toNat < ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) |||
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32)).toNat then
        F64.rndM m (ExecFloat.Binary.sqrt (ExecFloat.Binary.add
          (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
          (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) m)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The program. -/
def anFn : Fn2 := ⟨"mathri_hypotf_p1_any",
  .note (.rem "Decide when the larger absolute word is in [1, 0x7f000000).") <|
    .let_ "wx" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ "wy" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
    (.ite (.expect (.ult (.isub (.ite (.ult (v# 1) (v# 0)) (v# 0) (v# 1)) (.word 1#32))
        (.word 0x7effffff#32)) true)
      (bodyIR (v# 3) (v# 2))
      (.ofBits (.word 0x7fc00000#32))))⟩

/-- The same program as the fast path of `mathri_hypotf_cr`'s directed modes. -/
def anCRFn : Fn2 := ⟨"mathri_hypotf_cr_any", anFn.body⟩

/-- One unsigned test of the larger magnitude excludes the pair of zeros by wraparound.
It also rules out either word reaching 2^127. -/
private theorem inRange (a b : BitVec 32) :
    ((if a.toNat < b.toNat then b else a) - 1#32).toNat < (0x7effffff#32).toNat ↔
      a.toNat < (0x7f000000#32).toNat ∧ b.toNat < (0x7f000000#32).toNat ∧
      (0#32).toNat < (a ||| b).toNat := by
  rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl,
    show (0x7effffff#32).toNat = 0x7effffff from rfl,
    show (0x7f000000#32).toNat = 0x7f000000 from rfl,
    show (0#32).toNat = 0 from rfl, BitVec.toNat_or, Nat.pos_iff_ne_zero, ne_eq, Nat.or_eq_zero_iff]
  split_ifs <;> omega

theorem anFn_runM (m : IR.Mode) (x y : Binary32) : anFn.runM m x y = anF m x y := by
  unfold anFn Fn2.runM anF bodyIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, inRange]
  split_ifs <;> first | rfl | tauto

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
    (bx : |val x| ≤ 2 ^ 127) (by' : |val y| ≤ 2 ^ 127) :
    Fin32 (F64.rndM m (ExecFloat.Binary.sqrt (ExecFloat.Binary.add
          (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
          (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) m)) ∧
      Toward m (norm (val x) (val y)) (val (F64.rndM m (ExecFloat.Binary.sqrt (ExecFloat.Binary.add
          (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
          (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) m))) ∧
      ∀ g : ℝ, F32.OnGrid g → 0 ≤ g → g ≤ 2 ^ 127 * 2 →
        (g ≤ norm (val x) (val y) → g ≤ val (F64.rndM m (ExecFloat.Binary.sqrt (ExecFloat.Binary.add
          (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
          (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) m))) ∧
        (norm (val x) (val y) ≤ g → val (F64.rndM m (ExecFloat.Binary.sqrt (ExecFloat.Binary.add
          (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
          (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) m)) ≤ g) := by
  obtain ⟨fx, vx⟩ := F64.extM_spec m hx
  obtain ⟨fy, vy⟩ := F64.extM_spec m hy
  have big : (2 : ℝ) ^ 600 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have msq : ∀ {z : Binary32} {a : Binary64}, Fin32 z → |val z| ≤ 2 ^ 127 → F64.Fin64 a →
      F64.val a = val z → F64.Fin64 (ExecFloat.Binary.mul a a m) ∧
        F64.val (ExecFloat.Binary.mul a a m) = val z * val z ∧ val z * val z ≤ 2 ^ 254 := by
    intro z a fz bz fa va
    have h : |val z * val z| ≤ 2 ^ 254 := by
      rw [abs_mul, show (2 : ℝ) ^ 254 = 2 ^ 127 * 2 ^ 127 by rw [← pow_add]]
      exact mul_le_mul bz bz (abs_nonneg _) (by positivity)
    obtain ⟨f, v⟩ := F64.mulM_spec m fa fa (by
      rw [va]; exact h.trans (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) big))
    rw [va, F64.roundAtM_of_onGrid m (onGrid_sq fz)] at v
    exact ⟨f, v, (le_abs_self _).trans h⟩
  obtain ⟨fp, vp, bp⟩ := msq hx bx fx vx
  obtain ⟨fq, vq, bq⟩ := msq hy by' fy vy
  have p0 := mul_self_nonneg (val x)
  have q0 := mul_self_nonneg (val y)
  have hS : val x * val x + val y * val y ≤ 2 ^ 255 := by
    rw [show (2 : ℝ) ^ 255 = 2 ^ 254 + 2 ^ 254 by rw [pow_succ]; ring]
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
  have g256 : F64.OnGrid ((2 : ℝ) ^ (128 : ℤ)) := by
    simpa using F64.onGrid_of_int 1 128 (by norm_num) (by norm_num)
  have g0 : F64.OnGrid (0 : ℝ) := F64.onGrid_zero
  have hr : Real.sqrt (F64.val (ExecFloat.Binary.add (ExecFloat.Binary.mul (F64.extM m x) (F64.extM
      m x) m)
      (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m)) ≤ 2 ^ (128 : ℤ) := by
    have g : F64.OnGrid ((2 : ℝ) ^ (256 : ℤ)) := by
      simpa using F64.onGrid_of_int 1 256 (by norm_num) (by norm_num)
    have h := (F64.roundAtM_between m g0 g (add_nonneg p0 q0) (hS.trans (by
      rw [show (2 : ℝ) ^ (256 : ℤ) = 2 ^ 256 from zpow_natCast 2 256]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)))).2
    rw [← vs] at h
    refine (Real.sqrt_le_left (by positivity)).2 (h.trans (le_of_eq ?_))
    rw [sq, ← zpow_add₀ (by norm_num)]; norm_num
  have br := F64.roundAtM_between m g0 g256 (Real.sqrt_nonneg _) hr
  rw [← vr] at br
  have b32 : |F64.val (ExecFloat.Binary.sqrt (ExecFloat.Binary.add
      (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
      (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) m)| ≤
      (Model.posMaxFinite F32.fmt).toReal := by
    have hmax : (2 : ℝ) ^ (127 : ℤ) * 2 - 2 ^ (104 : ℤ) ≤ (Model.posMaxFinite F32.fmt).toReal := by
      rw [F32.posMax_eq]; norm_num
    rw [abs_of_nonneg br.1]
    refine le_trans ?_ hmax
    -- the root is at most `√2·2^127`
    have g : F64.OnGrid (3 * (2 : ℝ) ^ (126 : ℤ)) := by
      simpa using F64.onGrid_of_int 3 126 (by norm_num) (by norm_num)
    have hr2 : Real.sqrt (F64.val (ExecFloat.Binary.add
        (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
        (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m)) ≤ 3 * 2 ^ (126 : ℤ) := by
      have g2 : F64.OnGrid ((2 : ℝ) ^ (255 : ℤ)) := by
        simpa using F64.onGrid_of_int 1 255 (by norm_num) (by norm_num)
      have h := (F64.roundAtM_between m g0 g2 (add_nonneg p0 q0) (hS.trans (by
        rw [show (2 : ℝ) ^ (255 : ℤ) = 2 ^ 255 from zpow_natCast 2 255]))).2
      rw [← vs] at h
      exact (Real.sqrt_le_left (by positivity)).2 (h.trans (by norm_num))
    have h := (F64.roundAtM_between m g0 g (Real.sqrt_nonneg _) hr2).2
    rw [← vr] at h
    exact h.trans (by norm_num)
  obtain ⟨ff, vf⟩ := F32.rndM_roundAt m fr b32
  have eN : norm (val x) (val y) = Real.sqrt (val x * val x + val y * val y) := by
    unfold norm; rw [sq, sq]
  have S0 := add_nonneg p0 q0
  have chain : Toward m (norm (val x) (val y)) (val (F64.rndM m (ExecFloat.Binary.sqrt
      (ExecFloat.Binary.add (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
        (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) m))) := by
    have a := toward64 m S0
    rw [← vs] at a
    have b := toward64 m (Real.sqrt_nonneg (F64.val (ExecFloat.Binary.add
      (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
      (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m)))
    rw [← vr] at b
    have c := toward32 m br.1
    rw [← vf] at c
    rw [eN]
    exact ⟨fun h => (c.1 h).trans ((b.1 h).trans (Real.sqrt_le_sqrt (a.1 h))),
      fun h => (Real.sqrt_le_sqrt (a.2 h)).trans ((b.2 h).trans (c.2 h))⟩
  refine ⟨ff, chain, fun g gg g0' gb => ?_⟩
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

private theorem word_bound {x : Binary32}
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x7f000000#32).toNat) :
    Fin32 x ∧ |val x| ≤ 2 ^ 127 := by
  change (F32.wAbs x).toNat < 0x7f000000 at h
  have f : Fin32 x := (F32.fin_iff_wAbs x).2 (by omega)
  refine ⟨f, ?_⟩
  rw [F32.abs_val_wAbs f]
  refine (F32.wordVal_le h.le).trans (le_of_eq ?_)
  unfold F32.wordVal wordAbs32
  norm_num

/-- **`anF`**: NaN, or faithful on finite inputs, in every mode. -/
theorem anF_spec (m : IR.Mode) (x y : Binary32) :
    ExecFloat.Binary.isNaN (anF m x y) = true ∨
      Fin32 x ∧ Fin32 y ∧ 0 < norm (val x) (val y) ∧ Fin32 (anF m x y) ∧
        |val (anF m x y) - norm (val x) (val y)| ≤ ulp (norm (val x) (val y)) := by
  have nan : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) =
      true := by
    decide +kernel
  unfold anF
  split_ifs with a b c
  rotate_left
  · exact .inl nan
  · exact .inl nan
  · exact .inl nan
  obtain ⟨fx, bx⟩ := word_bound a
  obtain ⟨fy, by'⟩ := word_bound b
  obtain ⟨fr, -, key⟩ := side m fx fy bx by'
  set N := norm (val x) (val y) with hN
  have N0' : 0 ≤ N := Real.sqrt_nonneg _
  have N0 : 0 < N := by
    refine N0'.lt_of_ne fun h => ?_
    have h' : val x ^ 2 + val y ^ 2 = 0 :=
      (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))).1 h.symm
    have x0 : val x = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith only [h', sq_nonneg (val y)]) (sq_nonneg _))
    have y0 : val y = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith only [h', sq_nonneg (val x)]) (sq_nonneg _))
    have z : ∀ z : Binary32, Fin32 z → val z = 0 →
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) &&& 0x7fffffff#32) = 0#32 := by
      intro z fz vz
      change F32.wAbs z = 0#32
      apply BitVec.eq_of_toNat_eq
      have h1 := F32.abs_val_wAbs fz
      rw [vz, abs_zero] at h1
      by_contra hc
      have := F32.wordVal_lt (Nat.pos_of_ne_zero hc)
      rw [← h1, show F32.wordVal 0 = 0 by unfold F32.wordVal; norm_num] at this
      exact lt_irrefl _ this
    rw [z x fx x0, z y fy y0] at c
    exact absurd c (by decide)
  have Nb : N ≤ 2 ^ 127 * 3 / 2 := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg _) bx 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) by' 2
    rw [sq_abs] at h1 h2
    refine (add_le_add h1 h2).trans ?_
    norm_num
  -- the norm rounded down and up
  have grid : ∀ mo : Model.IEEERoundingMode, F32.OnGrid (Model.roundAt F32.fmt N mo) := fun mo =>
    (F32.onGrid_iff _).1 (Model.genericFormat_roundAt F32.fmt N mo)
  have g1 : F32.OnGrid (0 : ℝ) := ⟨0, 0, by simp, by norm_num, by norm_num⟩
  have g2 : F32.OnGrid ((2 : ℝ) ^ (128 : ℤ)) := ⟨1, 128, by norm_num, by norm_num, by norm_num⟩
  have fix : ∀ (g : ℝ), F32.OnGrid g → ∀ mo : Model.IEEERoundingMode, Model.roundAt F32.fmt g mo =
      g :=
    fun g gg mo => Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff g).2 gg) mo
  have rng : ∀ mo : Model.IEEERoundingMode,
      0 ≤ Model.roundAt F32.fmt N mo ∧ Model.roundAt F32.fmt N mo ≤ 2 ^ 127 * 2 := by
    intro mo
    have l := Model.roundAt_mono F32.fmt N0' mo
    have u := Model.roundAt_mono F32.fmt (Nb.trans (by norm_num : (2 : ℝ) ^ 127 * 3 / 2 ≤ 2 ^ (128
        : ℤ))) mo
    rw [fix 0 g1] at l
    rw [fix _ g2] at u
    exact ⟨l, u.trans (by norm_num)⟩
  have dn : Model.roundAt F32.fmt N .down ≤ N :=
    (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) N).2.1
  have up : N ≤ Model.roundAt F32.fmt N .up :=
    (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) N).2.1
  have lo := (key _ (grid .down) (rng .down).1 (rng .down).2).1 dn
  have hi := (key _ (grid .up) (rng .up).1 (rng .up).2).2 up
  have e1 := (abs_le.1 (F32.roundAt_err_ulp .down N)).1
  have e2 := (abs_le.1 (F32.roundAt_err_ulp .up N)).2
  refine .inr ⟨fx, fy, N0, fr, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith only [lo, e1]
  · linarith only [hi, e2]

/-- **The directed modes**: NaN, or the norm correctly rounded. -/
theorem anF_cr {m : IR.Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary32) :
    ExecFloat.Binary.isNaN (anF m x y) = true ∨
      (Fin32 x ∧ Fin32 y) ∧ F32.IsRound m (norm (val x) (val y)) (anF m x y) := by
  rcases anF_spec m x y with h | ⟨fx, fy, N0, fr, -⟩
  · exact .inl h
  by_cases hn : ExecFloat.Binary.isNaN (anF m x y) = true
  · exact .inl hn
  refine .inr ⟨⟨fx, fy⟩, ?_⟩
  have words : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x7f000000#32).toNat ∧
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32).toNat <
        (0x7f000000#32).toNat ∧
      (0#32).toNat < ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) |||
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32)).toNat := by
    have nan : ExecFloat.Binary.isNaN
        (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by
      decide +kernel
    unfold anF at hn
    split_ifs at hn with a b c
    · exact ⟨a, b, c⟩
    all_goals exact absurd nan hn
  obtain ⟨a, b, c⟩ := words
  have e : anF m x y = F64.rndM m (ExecFloat.Binary.sqrt (ExecFloat.Binary.add
      (ExecFloat.Binary.mul (F64.extM m x) (F64.extM m x) m)
      (ExecFloat.Binary.mul (F64.extM m y) (F64.extM m y) m) m) m) := by
    unfold anF; rw [ite_eq_left a, ite_eq_left b, ite_eq_left c]
  obtain ⟨-, bx⟩ := word_bound a
  obtain ⟨-, by'⟩ := word_bound b
  obtain ⟨-, dir, key⟩ := side m fx fy bx by'
  rw [← e] at dir key
  set N := norm (val x) (val y) with hN
  have N0' : 0 ≤ N := N0.le
  have Nb : N ≤ 3 * 2 ^ 126 := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg _) bx 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) by' 2
    rw [sq_abs] at h1 h2
    refine (add_le_add h1 h2).trans ?_
    norm_num
  have fix : ∀ g : ℝ, F32.OnGrid g → Model.roundAt F32.fmt g m = g :=
    fun g gg => Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff g).2 gg) m
  have grid : F32.OnGrid (Model.roundAt F32.fmt N m) :=
    (F32.onGrid_iff _).1 (Model.genericFormat_roundAt F32.fmt N m)
  have g1 : F32.OnGrid (0 : ℝ) := ⟨0, 0, by simp, by norm_num, by norm_num⟩
  have g3 : F32.OnGrid ((3 : ℝ) * 2 ^ (126 : ℤ)) := ⟨3, 126, by norm_num, by norm_num, by norm_num⟩
  have l := Model.roundAt_mono F32.fmt N0' m
  have u := Model.roundAt_mono F32.fmt
    (Nb.trans_eq (by norm_num : (3 : ℝ) * 2 ^ 126 = 3 * 2 ^ (126 : ℤ))) m
  rw [fix 0 g1] at l
  rw [fix _ g3] at u
  have gk := key _ grid l (u.trans (by norm_num))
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
    rw [abs_of_pos pos]
    exact u.trans (by rw [maxR, F32.posMax_eq]; norm_num)
  unfold F32.IsRound
  rw [ite_eq_left le]
  exact ⟨fr, ev, fun h => absurd h pos.ne'⟩

end Mathri.Hypot.F32.AnyMode
