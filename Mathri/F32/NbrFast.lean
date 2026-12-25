/-
Interval programs of two fast paths on binary64 kernels, with the binary32 neighbour test
(`Mathri.F32.NbrIR`), in round-to-nearest:

    ux = bits(x)
    if lo₁ ≤ |x| < hi₁:       y = K₁(x)
    else if lo₂ ≤ |x| < hi₂:  y = K₂(x)
    else slow(x)
    [rnd(y - w), rnd(y + w)] if they are adjacent in one binade, else slow(x)

The kernels are those of the programs `Mathri.FastM.fast2Fn`, with a relative error below
`15·2^-52`, `2^-22` of half a binary32 unit: hardly any input runs `slow` for the test.
-/
module

public import Mathri.Promise.Far
public import Mathri.Exp2.F32.CR.FastM
public import Mathri.F32.NbrIR
public import Mathri.IR.Cold
public import Mathri.IR.IntervalN
public import Mathri.IR.Rename
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.FastM FloatLib.Floats

/-- `24·2^52 + 17·2^26`. -/
def wNbr32 : BitVec 64 := 0x0180000044000000#64

/-- The ends of the kernel value `y` for the relative error `15·2^-52`. -/
theorem nbrFast_enclX {y : Binary64} {Y : ℝ} (fy : F64.Fin64 y)
    (hy1 : (2 : ℝ) ^ (-120 : ℤ) ≤ |Y|) (hy2 : |Y| ≤ 2 ^ (127 : ℤ))
    (hV : |F64.val y - Y| ≤ 15 / 2 ^ 52 * |Y|)
    (h : nbrOK32 (nbrF32 wNbr32 y).1 (nbrF32 wNbr32 y).2) :
    EnclX (nbrF32 wNbr32 y).1 (nbrF32 wNbr32 y).2 Y := by
  have e1 := abs_sub_abs_le_abs_sub Y (F64.val y)
  have e2 := abs_sub_abs_le_abs_sub (F64.val y) Y
  rw [abs_sub_comm] at e1
  have p1 : (2 : ℝ) ^ (-120 : ℤ) = 32 * 2 ^ (-125 : ℤ) := by
    rw [show (-120 : ℤ) = -125 + 5 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have p2 : (2 : ℝ) ^ (127 : ℤ) = 2 * 2 ^ (126 : ℤ) := by
    rw [show (127 : ℤ) = 126 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have q1 : (0 : ℝ) < 2 ^ (-125 : ℤ) := zpow_pos (by norm_num) _
  have q2 : (0 : ℝ) < 2 ^ (126 : ℤ) := zpow_pos (by norm_num) _
  rw [p1] at hy1
  rw [p2] at hy2
  have hY := abs_nonneg Y
  refine nbr_enclX32 (D := 17 * 2 ^ 26) (ε := 151 / 10 / 2 ^ 52) (by decide) (by norm_num) (by norm_num) fy
    ?_ ?_ (hV.trans ?_) (by norm_num) h
  · linarith only [e1, hV, hy1, hY, q1]
  · linarith only [e2, hV, hy2, hY, q2]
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
def nbrBranchIR (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1I) (slowName : String)
    (els : Exp [.u32, .f32] (.tup [.f32, .f32])) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
      (.word (BitVec.ofNat 32 (R.hi - R.lo)))) true)
    (.let_ "y" (.let_ "xs" (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
        (.word (BitVec.ofNat 32 (R.hi - R.lo)))) (v# 1) (.f32 R.lo)) (ker.rename maskRen))
      (nbrF32IR wNbr32 .zero (slow.cold slowName (v# 5)))) els

/-- The program. -/
def nbrFast2Fn (R : Range) (ker : Exp [.u32, .f32] .f64) (R' : Range) (ker' : Exp [.u32, .f32] .f64)
    (slow : Fn1I) (slowName name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (nbrBranchIR R ker slow slowName
    (nbrBranchIR R' ker' slow slowName (slow.far slowName (v# 1))))⟩

/-- The model of one fast path. -/
def nbrBranchF (R : Range) (K : Binary32 → Binary64) (slow els : Binary32 → Binary32 × Binary32)
    (x : Binary32) : Binary32 × Binary32 :=
  if R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then
    nbrSel32 (nbrF32 wNbr32 (K x)) (slow x)
  else els x

private theorem nbrBranchIR_eval (R : Range) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1I) (slowName : String) {els : Exp [.u32, .f32] (.tup [.f32, .f32])}
    {elsF : Binary32 → Binary32 × Binary32} (x : Binary32)
    (hels : els.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        ((elsF x).1, (elsF x).2, ())) :
    (nbrBranchIR R ker slow slowName els).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        ((nbrBranchF R K slow.run elsF x).1, (nbrBranchF R K slow.run elsF x).2, ()) := by
  unfold nbrBranchIR nbrBranchF Range.mag
  have hr : ∀ (y : Binary32) (ux : BitVec 32), (ker.rename maskRen).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ux (.cons x .nil))) = K y := fun y ux => by
    rw [Exp.rename_evalP _ ker maskRen (.cons ux (.cons y .nil)) _ (by
      intro t v
      rcases v with _ | (_ | v)
      · rfl
      · rfl
      · exact nomatch v), hK]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hr, hels]
  split_ifs
  · rw [nbrF32IR_eval (z := slow.run x) wNbr32 _ _ (fun a b c => rfl)]
    rfl
  · rfl

theorem nbrFast2Fn_run {R R' : Range} {ker ker' : Exp [.u32, .f32] .f64} {K K' : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hK' : ∀ ux x, ker'.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K' x)
    (slow : Fn1I) (slowName name : String) (x : Binary32) :
    (nbrFast2Fn R ker R' ker' slow slowName name).run x =
      nbrBranchF R K slow.run (nbrBranchF R' K' slow.run slow.run) x := by
  have h := nbrBranchIR_eval R hK slow slowName x (nbrBranchIR_eval R' hK' slow slowName x
    (els := slow.far slowName (v# 1)) (elsF := slow.run) rfl)
  exact Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h)

/-! ## The proof -/

/-- One branch keeps a property that `slow` and `els` have. -/
theorem nbrBranchF_spec {R : Range} (hR : R.ok) {K : Binary32 → Binary64}
    {slow els : Binary32 → Binary32 × Binary32} {P : Binary32 → Binary32 × Binary32 → Prop}
    (hels : ∀ x, P x (els x))
    (hfast : ∀ x : Binary32, Fin32 x → R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi →
      wordAbs32 R.lo ≤ |val x| → |val x| < wordAbs32 R.hi → P x (nbrSel32 (nbrF32 wNbr32 (K x)) (slow x)))
    (x : Binary32) : P x (nbrBranchF R K slow els x) := by
  have hw := bits32_lt x
  unfold nbrBranchF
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
theorem nbrBranchF_off {R : Range} (hR : R.ok) (K : Binary32 → Binary64)
    (slow els : Binary32 → Binary32 × Binary32) {x : Binary32}
    (hx : ¬ (R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi)) : nbrBranchF R K slow els x = els x := by
  have hw := bits32_lt x
  unfold nbrBranchF
  refine ite_eq_right fun h => hx ?_
  obtain ⟨r1, r2, r3⟩ := hR
  unfold Range.mag at h
  rw [BitVec.toNat_sub, word_abs_toNat _ hw] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

/-- A NaN runs `els`. -/
theorem nbrBranchF_nan {R : Range} (hR : R.ok) (K : Binary32 → Binary64)
    (slow els : Binary32 → Binary32 × Binary32) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : nbrBranchF R K slow els x = els x :=
  nbrBranchF_off hR K slow els fun h => nan_not_fin hx (fin_of_magword (h.2.trans_le hR.2.2))

end Mathri.F32
