/-
Interval programs of two fast paths on binary64 kernels, whose ends are cut from the word of the kernel's
value (`Mathri.F32.TruncEnds`), in every rounding mode:

    ux = bits(x)
    if lo₁ ≤ |x| < hi₁:       y = K₁(x)
    else if lo₂ ≤ |x| < hi₂:  y = K₂(x)
    else slow(x)
    the two binary32 around y if it is not within 64 of its last places of one, else slow(x)

The kernels are those of the programs `Mathri.FastM.fast2Fn`, with a relative error below
`15·2^-52`: one input in `2^22` runs `slow` for the test.
-/
module

public import Mathri.Promise.Far
public import Mathri.Exp2.F32.CR.FastM
public import Mathri.F32.TruncEnds
public import Mathri.IR.Cold
public import Mathri.IR.ModeIn
public import Mathri.IR.Rename
import Mathri.IR.RenameMode
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.FastM FloatLib.Floats

/-- The ends of the kernel value `y` for the relative error `15·2^-52`. -/
theorem truncFast_enclX {y : Binary64} {Y : ℝ} {z : Binary32 × Binary32} (fy : F64.Fin64 y)
    (hy1 : (2 : ℝ) ^ (-120 : ℤ) ≤ |Y|) (hy2 : |Y| ≤ 2 ^ (127 : ℤ))
    (hV : |F64.val y - Y| ≤ 15 / 2 ^ 52 * |Y|) (hz : EnclX z.1 z.2 Y) :
    EnclX (truncF 64#32 y z).1 (truncF 64#32 y z).2 Y := by
  have e1 := abs_sub_abs_le_abs_sub Y (F64.val y)
  have e2 := abs_sub_abs_le_abs_sub (F64.val y) Y
  rw [abs_sub_comm] at e1
  have p1 : (2 : ℝ) ^ (-120 : ℤ) = 32 * 2 ^ (-125 : ℤ) := by
    rw [show (-120 : ℤ) = -125 + 5 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have q1 : (0 : ℝ) < 2 ^ (-125 : ℤ) := zpow_pos (by norm_num) _
  rw [p1] at hy1
  have hY := abs_nonneg Y
  refine trunc_enclX (by decide) (by decide) (ε := 151 / 10 / 2 ^ 52) fy ?_ ?_ (by norm_num) ?_ (by norm_num)
    (hV.trans ?_) hz
  · linarith only [e1, hV, hy1, hY, q1]
  · linarith only [e2, hV, hy2, hY]
  · rw [show (64#32).toNat = 64 from rfl]; norm_num
  · linarith only [e1, hV, hY]

/-! ## The program -/

/-- A kernel's `x` read from variable 0 of `[x', ux, x]`. -/
def maskRen : Ren [.u32, .f32] [.f32, .u32, .f32]
  | _, .zero => .succ .zero
  | _, .succ .zero => .zero
  | _, .succ (.succ v) => .succ (.succ (.succ v))

/-- One fast path, `els` outside its range; the context `[ux, x]`. The kernel takes `lo` in the lanes of
a vector outside the range, so that it does not convert their subnormal numbers, for which x86 needs
microcode; in scalar code the choice disappears. -/
def truncBranchIR (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1I) (slowName : String)
    (els : Exp [.u32, .f32] (.tup [.f32, .f32])) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
      (.word (BitVec.ofNat 32 (R.hi - R.lo)))) true)
    (.let_ "y" (.let_ "xs" (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
        (.word (BitVec.ofNat 32 (R.hi - R.lo)))) (v# 1) (.f32 R.lo)) (ker.rename maskRen))
      (truncIR 64#32 (v# 0) (slow.cold slowName (v# 3)))) els

/-- The program. -/
def truncFast2Fn (R : Range) (ker : Exp [.u32, .f32] .f64) (R' : Range) (ker' : Exp [.u32, .f32] .f64)
    (slow : Fn1I) (slowName name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (truncBranchIR R ker slow slowName
    (truncBranchIR R' ker' slow slowName (slow.far slowName (v# 1))))⟩

/-- The model of one fast path. -/
def truncBranchF (R : Range) (K : Binary32 → Binary64) (slow els : Binary32 → Binary32 × Binary32)
    (x : Binary32) : Binary32 × Binary32 :=
  if R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then
    truncF 64#32 (K x) (slow x)
  else els x

private theorem truncBranchIR_evalM (m : Mode) (R : Range) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1I) (slowName : String) {els : Exp [.u32, .f32] (.tup [.f32, .f32])}
    {elsF : Binary32 → Binary32 × Binary32} (x : Binary32)
    (hels : els.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        ((elsF x).1, (elsF x).2, ())) :
    (truncBranchIR R ker slow slowName els).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        ((truncBranchF R K (slow.runM m) elsF x).1, (truncBranchF R K (slow.runM m) elsF x).2, ()) := by
  have hr : ∀ (y : Binary32) (ux : BitVec 32), (ker.rename maskRen).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ux (.cons x .nil))) = K y := fun y ux => by
    rw [Exp.rename_evalM m _ ker maskRen (.cons ux (.cons y .nil)) _ (by
      intro t v
      rcases v with _ | (_ | v)
      · rfl
      · rfl
      · exact nomatch v), hK]
  unfold truncBranchIR truncBranchF Range.mag
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hr, hels]
  split_ifs
  · exact truncIR_evalM m _ _ rfl fun _ => rfl
  · rfl

theorem truncFast2Fn_runM (m : Mode) {R R' : Range} {ker ker' : Exp [.u32, .f32] .f64} {K K' : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hK' : ∀ ux x, ker'.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K' x)
    (slow : Fn1I) (slowName name : String) (x : Binary32) :
    (truncFast2Fn R ker R' ker' slow slowName name).runM m x =
      truncBranchF R K (slow.runM m) (truncBranchF R' K' (slow.runM m) (slow.runM m)) x := by
  have h := truncBranchIR_evalM m R hK slow slowName x (truncBranchIR_evalM m R' hK' slow slowName x
    (els := slow.far slowName (v# 1)) (elsF := slow.runM m) rfl)
  exact Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h)

/-! ## The proof -/

/-- One branch keeps a property that `slow` and `els` have. -/
theorem truncBranchF_spec {R : Range} (hR : R.ok) {K : Binary32 → Binary64}
    {slow els : Binary32 → Binary32 × Binary32} {P : Binary32 → Binary32 × Binary32 → Prop}
    (hels : ∀ x, P x (els x))
    (hfast : ∀ x : Binary32, Fin32 x → R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi →
      wordAbs32 R.lo ≤ |val x| → |val x| < wordAbs32 R.hi → P x (truncF 64#32 (K x) (slow x)))
    (x : Binary32) : P x (truncBranchF R K slow els x) := by
  have hw := bits32_lt x
  unfold truncBranchF
  split_ifs with h
  · obtain ⟨r1, r2, r3⟩ := hR
    unfold Range.mag at h
    rw [BitVec.toNat_sub, word_abs_toNat _ hw] at h
    simp only [BitVec.toNat_ofNat] at h
    have a : R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
    have b : ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi := by omega
    have hx : Fin32 x := fin_of_magword (b.trans_le r3)
    refine hfast x hx a b ?_ ((word_cmp32 hx (r1.trans r2.le)).1 b)
    obtain ⟨-, c2, c3⟩ := word_cmp32 hx r1
    rcases a.eq_or_lt with h | h
    · exact (c2 h.symm).ge
    · exact (c3 h).le
  · exact hels x

/-- Outside its range a branch is `els`. -/
theorem truncBranchF_off {R : Range} (hR : R.ok) (K : Binary32 → Binary64)
    (slow els : Binary32 → Binary32 × Binary32) {x : Binary32}
    (hx : ¬ (R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi)) : truncBranchF R K slow els x = els x := by
  have hw := bits32_lt x
  unfold truncBranchF
  refine ite_eq_right fun h => hx ?_
  obtain ⟨r1, r2, r3⟩ := hR
  unfold Range.mag at h
  rw [BitVec.toNat_sub, word_abs_toNat _ hw] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

/-- A NaN runs `els`. -/
theorem truncBranchF_nan {R : Range} (hR : R.ok) (K : Binary32 → Binary64)
    (slow els : Binary32 → Binary32 × Binary32) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : truncBranchF R K slow els x = els x :=
  truncBranchF_off hR K slow els fun h => nan_not_fin hx (fin_of_magword (h.2.trans_le hR.2.2))

end Mathri.F32
