/-
Interval programs for `Mathri.TryIn`: the ends of a binary64 kernel, cut from its word, or NaN where another program has
to take the argument, in every rounding mode and with no axiom:

    ux = bits(x)
    if lo ≤ |x| < hi:  y = K(x); the two binary32 around y if it is not within T of its last places of one, else NaN
    else els(x)

`K` is within `ε` of the function, relatively, in the caller's mode, `ε·2^53 < T`. `T/2^28` is the share of the
inputs with NaN for the test, which then pay for a change of the rounding mode: with `T = 2^12` a kernel within `2^-42`
is enough, and one input in `2^16` pays.
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.F32.TruncFast
public import Mathri.Promise.TryIn
import Mathri.IR.RenameMode
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.FastM FloatLib.Floats

/-- NaN for both ends. -/
def nanEnds : Binary32 × Binary32 := (ExecFloat.Binary.ofNatBits 0x7fc00000, ExecFloat.Binary.ofNatBits 0x7fc00000)

theorem nanEnds_nan : ExecFloat.Binary.isNaN nanEnds.1 = true := by decide +kernel

/-- `nanEnds` as a program. -/
def nanEndsIR {Γ : List Ty} : Exp Γ (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.word 0x7fc00000#32)) (.tcons (.ofBits (.word 0x7fc00000#32)) .tnil)

theorem nanEndsIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) :
    (nanEndsIR : Exp Γ _).evalM m pool ρ = (nanEnds.1, nanEnds.2, ()) := rfl

/-- What a program for `Mathri.TryIn` returns at `x`: NaN, or strict ends of `f x` for a finite `x` with `D x`. -/
def NaNOr (D : ℝ → Prop) (f : ℝ → ℝ) (x : Binary32) (p : Binary32 × Binary32) : Prop :=
  ExecFloat.Binary.isNaN p.1 = true ∨ (Fin32 x ∧ D (val x) ∧ EnclX p.1 p.2 (f (val x)))

theorem nanOr_nan (D : ℝ → Prop) (f : ℝ → ℝ) (x : Binary32) : NaNOr D f x nanEnds := Or.inl nanEnds_nan

/-! ## The program -/

/-- One kernel on `R`, `els` outside; the context `[ux, x]`. In the lanes of a vector outside `R` the kernel takes `R.lo`
(`Mathri.F32.truncBranchIR`). -/
def cutTryIR (R : Range) (T : BitVec 32) (ker : Exp [.u32, .f32] .f64) (els : Exp [.u32, .f32] (.tup [.f32, .f32])) :
    Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
      (.word (BitVec.ofNat 32 (R.hi - R.lo)))) true)
    (.let_ "y" (.let_ "xs" (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
        (.word (BitVec.ofNat 32 (R.hi - R.lo)))) (v# 1) (.f32 R.lo)) (ker.rename maskRen))
      (truncIR T (v# 0) nanEndsIR)) els

/-- The program. -/
def cutFn (R : Range) (T : BitVec 32) (ker : Exp [.u32, .f32] .f64) (els : Exp [.u32, .f32] (.tup [.f32, .f32]))
    (name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (cutTryIR R T ker els)⟩

/-- Its model. -/
def cutF (R : Range) (T : BitVec 32) (K : Binary32 → Binary64) (els : Binary32 → Binary32 × Binary32) (x : Binary32) :
    Binary32 × Binary32 :=
  if R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then truncF T (K x) nanEnds else els x

/-- One branch is its model. -/
theorem cutTryIR_evalM (m : Mode) (R : Range) (T : BitVec 32) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    {els : Exp [.u32, .f32] (.tup [.f32, .f32])} {elsF : Binary32 → Binary32 × Binary32} (x : Binary32)
    (hels : els.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = ((elsF x).1, (elsF x).2, ())) :
    (cutTryIR R T ker els).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        ((cutF R T K elsF x).1, (cutF R T K elsF x).2, ()) := by
  have hr : ∀ (y : Binary32) (ux : BitVec 32), (ker.rename maskRen).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ux (.cons x .nil))) = K y := fun y ux => by
    rw [Exp.rename_evalM m _ ker maskRen (.cons ux (.cons y .nil)) _ (by
      intro t v
      rcases v with _ | (_ | v)
      · rfl
      · rfl
      · exact nomatch v), hK]
  unfold cutTryIR cutF Range.mag
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hr, hels]
  split_ifs
  · exact truncIR_evalM m _ T rfl fun _ => nanEndsIR_evalM m _ _
  · rfl

/-- **The program is its model.** -/
theorem cutFn_runM (m : Mode) (R : Range) (T : BitVec 32) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    {els : Exp [.u32, .f32] (.tup [.f32, .f32])} {elsF : Binary32 → Binary32 × Binary32} (name : String) (x : Binary32)
    (hels : els.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = ((elsF x).1, (elsF x).2, ())) :
    (cutFn R T ker els name).runM m x = cutF R T K elsF x := by
  have h := cutTryIR_evalM m R T hK x hels
  exact Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h)

/-! ## The proof -/

/-- The ends of a kernel value within `ε·|Y|` of `Y`, where the test passes. -/
private theorem cut_enclX {T : BitVec 32} (T0 : 0 < T.toNat) (hT : T.toNat < 2 ^ 27) {y : Binary64} {Y ε : ℝ}
    (z : Binary32 × Binary32) (fy : F64.Fin64 y) (hy1 : (2 : ℝ) ^ (-120 : ℤ) ≤ |Y|) (hy2 : |Y| ≤ 2 ^ (127 : ℤ))
    (ε0 : 0 ≤ ε) (hε : ε * 2 ^ 53 * (1 + 1 / 2 ^ 10) ≤ T.toNat) (hε1 : ε ≤ 1 / 2 ^ 11)
    (hV : |F64.val y - Y| ≤ ε * |Y|)
    (hc : truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) = true) :
    EnclX (truncF T y z).1 (truncF T y z).2 Y := by
  have e1 := abs_sub_abs_le_abs_sub Y (F64.val y)
  have e2 := abs_sub_abs_le_abs_sub (F64.val y) Y
  rw [abs_sub_comm] at e1
  have p1 : (2 : ℝ) ^ (-120 : ℤ) = 32 * 2 ^ (-125 : ℤ) := by
    rw [show (-120 : ℤ) = -125 + 5 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have q1 : (0 : ℝ) < 2 ^ (-125 : ℤ) := zpow_pos (by norm_num) _
  rw [p1] at hy1
  have hY := abs_nonneg Y
  have s1 := mul_le_mul_of_nonneg_right hε1 hY
  have h3 : |Y| ≤ (1 + 1 / 2 ^ 10) * |F64.val y| := by linarith only [e1, hV, s1, hY]
  have s2 := mul_le_mul_of_nonneg_left h3 ε0
  refine trunc_enclX_ok T0 hT z (ε := ε * (1 + 1 / 2 ^ 10)) fy ?_ ?_ (by positivity) ?_ ?_ (hV.trans ?_) hc
  · linarith only [e1, hV, s1, hy1, hY, q1]
  · linarith only [e2, hV, s1, hy2, hY]
  · linarith only [hε]
  · linarith only [hε1, ε0]
  · linarith only [s2]

/-- **The branch of a kernel is right or NaN**, if `els` is. -/
theorem cutF_spec {R : Range} (hR : R.ok) {T : BitVec 32} (T0 : 0 < T.toNat) (hT : T.toNat < 2 ^ 27)
    {K : Binary32 → Binary64} {els : Binary32 → Binary32 × Binary32} {D : ℝ → Prop} {f : ℝ → ℝ} {ε : ℝ}
    (ε0 : 0 ≤ ε) (hε : ε * 2 ^ 53 * (1 + 1 / 2 ^ 10) ≤ T.toNat) (hε1 : ε ≤ 1 / 2 ^ 11)
    (hels : ∀ x, NaNOr D f x (els x))
    (hK : ∀ x : Binary32, Fin32 x → R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi → wordAbs32 R.lo ≤ |val x| → |val x| < wordAbs32 R.hi →
      D (val x) ∧ (2 : ℝ) ^ (-120 : ℤ) ≤ |f (val x)| ∧ |f (val x)| ≤ 2 ^ (127 : ℤ) ∧
        F64.Fin64 (K x) ∧ |F64.val (K x) - f (val x)| ≤ ε * |f (val x)|)
    (x : Binary32) : NaNOr D f x (cutF R T K els x) := by
  have hw := bits32_lt x
  unfold cutF
  split_ifs with h
  · obtain ⟨r1, r2, r3⟩ := hR
    unfold Range.mag at h
    rw [BitVec.toNat_sub, word_abs_toNat _ hw] at h
    simp only [BitVec.toNat_ofNat] at h
    have a : R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
    have b : ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi := by omega
    have hx : Fin32 x := fin_of_magword (b.trans_le r3)
    obtain ⟨-, c2, c3⟩ := word_cmp32 hx r1
    obtain ⟨d, y1, y2, fy, e⟩ := hK x hx a b (by
      rcases a.eq_or_lt with h | h
      · exact (c2 h.symm).ge
      · exact (c3 h).le) ((word_cmp32 hx (r1.trans r2.le)).1 b)
    by_cases hc : truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (K x))) = true
    · exact Or.inr ⟨hx, d, cut_enclX T0 hT _ fy y1 y2 ε0 hε hε1 e hc⟩
    · refine Or.inl ?_
      unfold truncF
      dsimp only
      rw [ite_eq_right hc]
      exact nanEnds_nan
  · exact hels x

end Mathri.F32
