/-
`mathri_cathetusf_in` in the caller's rounding mode, for `Mathri.TryIn`. With `a = |x|`, `b = |y|` in
binary64, for `|y| < |x|`, `2^-112 ≤ |x| < 2^127`:

    k = √((a − b)·(a + b));  the two binary32 around k, unless k is within 64 of its last places of one

Where that test fails, and for the other arguments (`axisIR`, on the words): below `2^-12·|x|` a leg `y`
leaves the ends next to `|x|`; `|x| = |y|` gives zeros; else NaN, and the program of round-to-nearest
takes the arguments. One program, without FMA, for both builds.
-/
module

public import Mathri.Promise.TryIn
public import Mathri.Special.Cathetus.Promise
public import Mathri.Special.F32.RootTry
public import Mathri.Special.F32.CutTry
public import Mathri.F64.Mode
import Mathri.IR.ModeIn
import Mathri.F32.Class
import Mathri.F32.CellWords
import Mathri.F32.EndsX
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Special.Cathetus.F32.IN.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (zero32 truncF truncIR nanEnds nanEndsIR EnclX)
open Mathri.Special.RootTry

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The ends on the words `[wy, wx]` of `|y|`, `|x|` alone. -/
def axisIR : Exp [.u32, .u32] (.tup [.f32, .f32]) :=
  .note (.rem "A leg below 2^-12 |x|: h is |x|, or just below it. |x| = |y|: h = 0. Else NaN.") <|
  .ite (.ult (v# 1) (.word 0x7f800000#32))
    (.ite (.ult (.iadd (v# 0) (.word 0x067fffff#32)) (v# 1))
      (.tcons (.ofBits (.ite (.eq (v# 0) (.word 0#32)) (v# 1) (.isub (v# 1) (.word 1#32))))
        (.tcons (.ofBits (v# 1)) .tnil))
      (.ite (.eq (v# 1) (v# 0))
        (.tcons (.ofBits (.word 0#32)) (.tcons (.ofBits (.word 0#32)) .tnil))
        nanEndsIR))
    nanEndsIR

/-- The call of `axisIR` on the words at `i` and `j`. -/
def axisCall {Γ : List Ty} (wx wy : Exp Γ .u32) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.u32, .u32]) (params := ["wx", "wy"]) "cathetusf_in_axis" .dontCare axisIR
    (.tcons wx (.tcons wy .tnil))

/-- `|y| < |x|` and `2^-112 ≤ |x| < 2^127`, by one test, on `[wy, wx, …]`. -/
def okIR {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .bool :=
  .ult (.or (.or (.isub (.isub (v# 1) (v# 0)) (.word 1#32)) (.isub (v# 1) (.word 0x07800000#32)))
    (.isub (.word 0x7effffff#32) (v# 1))) (.word 0x80000000#32)

/-- The kernel and the test of its word, on `[ok, wy, wx, y, x]`. -/
def hitIR : Exp [.bool, .u32, .u32, .f32, .f32] (.tup [.f32, .f32]) :=
  -- the masks keep the other lanes of a vector free of flags
  .let_ "X" (.ext (.ofBits (.ite (v# 0) (v# 2) (.word 0x3f800000#32))))
    (.let_ "Y" (.ext (.ofBits (.ite (v# 1) (v# 2) (.word 0#32))))
      (.note (.rem "h = sqrt((X - Y)(X + Y)), within 5*2^-53 of the root, relatively.") <|
       truncIR 64#32 (.sqrt64 (.mul64 (.sub64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))))
        (axisCall (v# 5) (v# 4))))

/-- The program. -/
def inBody : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  -- [y, x]; wx: [wx, y, x]
  .note (.rem "wx, wy: the bits of |x|, |y|.") <|
  .let_ "wx" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  -- [wy, wx, y, x]
  (.let_ "wy" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  -- [ok, wy, wx, y, x]
  (.let_ "ok" okIR
    (.ite (.expect (v# 0) true)
      hitIR
      (axisCall (v# 2) (v# 1)))))

/-- The program. -/
def inFn : Fn2I := ⟨"mathri_cathetusf_in", inBody⟩

/-! ## The model -/

/-- The value of `axisIR`. -/
noncomputable def axisF (wx wy : BitVec 32) : Binary32 × Binary32 :=
  if wx.ult 0x7f800000#32 then
    if (wy + 0x067fffff#32).ult wx then
      (ExecFloat.Binary.ofNatBits (if wy = 0#32 then wx else wx - 1#32).toNat,
        ExecFloat.Binary.ofNatBits wx.toNat)
    else if wx = wy then (zero32, zero32) else nanEnds
  else nanEnds

/-- The test of `okIR`. -/
noncomputable def okW (wx wy : BitVec 32) : Bool :=
  (((wx - wy - 1#32) ||| (wx - 0x07800000#32)) ||| (0x7effffff#32 - wx)).ult 0x80000000#32

/-- The kernel. -/
noncomputable def kerM (m : Mode) (a b : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (ExecFloat.Binary.sub a b m) (ExecFloat.Binary.add a b m) m) m

/-- The magnitude in binary64 of the word `w`. -/
noncomputable def x64 (m : Mode) (w : BitVec 32) : Binary64 := extM m (ExecFloat.Binary.ofNatBits w.toNat)

/-- The word of `|x|`. -/
noncomputable def aw (x : Binary32) : BitVec 32 :=
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32

/-- The model of the program. -/
noncomputable def inM (m : Mode) (x y : Binary32) : Binary32 × Binary32 :=
  if okW (aw x) (aw y) then truncF 64#32 (kerM m (x64 m (aw x)) (x64 m (aw y))) (axisF (aw x) (aw y))
  else axisF (aw x) (aw y)

private theorem axisIR_evalM (m : Mode) (pool : Nat → Binary32) (wx wy : BitVec 32) :
    axisIR.evalM m pool (.cons wy (.cons wx .nil)) = ((axisF wx wy).1, (axisF wx wy).2, ()) := by
  unfold axisIR axisF
  simp only [Exp.evalM, Env.get, BitVec.ult_eq_decide, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem axisCall_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a b : Exp Γ .u32)
    (ρ : Env Γ) : (axisCall a b).evalM m pool ρ =
      ((axisF (a.evalM m pool ρ) (b.evalM m pool ρ)).1,
          (axisF (a.evalM m pool ρ) (b.evalM m pool ρ)).2, ()) :=
  axisIR_evalM m pool _ _

private theorem hitIR_evalM (m : Mode) (pool : Nat → Binary32) (wx wy : BitVec 32) (x y : Binary32) :
    hitIR.evalM m pool (.cons true (.cons wy (.cons wx (.cons y (.cons x .nil))))) =
      ((truncF 64#32 (kerM m (x64 m wx) (x64 m wy)) (axisF wx wy)).1,
        (truncF 64#32 (kerM m (x64 m wx) (x64 m wy)) (axisF wx wy)).2, ()) := by
  simp only [hitIR, Exp.evalM, Env.get, ite_true]
  exact Mathri.F32.truncIR_evalM m pool _ rfl fun _ => axisCall_evalM m pool _ _ _

private theorem body_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary32) :
    inBody.evalM m pool (.cons y (.cons x .nil)) = ((inM m x y).1, (inM m x y).2, ()) := by
  have e : ∀ (wx wy : BitVec 32) (ρ : Env [.f32, .f32]),
      (okIR : Exp (.u32 :: .u32 :: [.f32, .f32]) .bool).evalM m pool (.cons wy (.cons wx ρ)) = okW wx wy :=
    fun _ _ _ => rfl
  simp only [inBody, Exp.evalM, Env.get, e]
  unfold inM aw
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = wx
  generalize BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32 = wy
  by_cases h : okW wx wy = true
  · rw [ite_eq_left h, ite_eq_left h, h]
    exact hitIR_evalM m pool wx wy x y
  · rw [ite_eq_right h, ite_eq_right h]
    exact axisCall_evalM m pool _ _ _

theorem inFn_runM (m : Mode) (x y : Binary32) : inFn.runM m x y = inM m x y := by
  have e : inFn.body = inBody := rfl
  unfold Fn2I.runM
  rw [e, body_evalM]

/-! ## The proof -/

/-- What the program returns where it is not NaN. -/
def Right (x y : Binary32) (p : Binary32 × Binary32) : Prop :=
  F32.Fin32 x ∧ F32.Fin32 y ∧
    ((|F32.val y| < |F32.val x| ∧ EnclX p.1 p.2 (cath (F32.val x) (F32.val y))) ∨
      (|F32.val x| = |F32.val y| ∧ p = (zero32, zero32)))

private theorem aw_toNat (x : Binary32) : (aw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  F32.word_abs_toNat _ (F32.bits32_lt x)

private theorem axis_spec (x y : Binary32) :
    ExecFloat.Binary.isNaN (axisF (aw x) (aw y)).1 = true ∨ Right x y (axisF (aw x) (aw y)) := by
  unfold axisF
  by_cases h1 : (aw x).ult 0x7f800000#32 = true
  swap
  · rw [ite_eq_right h1]; exact Or.inl F32.nanEnds_nan
  rw [ite_eq_left h1]
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, aw_toNat, show (0x7f800000#32).toNat =
      0x7f800000 from rfl] at h1
  obtain ⟨fx, vx⟩ := abs_word h1
  by_cases h2 : (aw y + 0x067fffff#32).ult (aw x) = true
  swap
  · rw [ite_eq_right h2]
    by_cases h4 : aw x = aw y
    swap
    · rw [ite_eq_right h4]; exact Or.inl F32.nanEnds_nan
    rw [ite_eq_left h4]
    have e : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits y % 2 ^ 31 := by
      rw [← aw_toNat, ← aw_toNat, h4]
    obtain ⟨fy, vy⟩ := abs_word (x := y) (e ▸ h1)
    exact Or.inr ⟨fx, fy, Or.inr ⟨by rw [vx, vy, e], rfl⟩⟩
  rw [ite_eq_left h2]
  right
  have wy31 := Nat.mod_lt (ExecFloat.Binary.toNatBits y) (show 2 ^ 31 > 0 by norm_num)
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_add, aw_toNat, aw_toNat,
    show (0x067fffff#32).toNat = 0x067fffff from rfl] at h2
  have g : ExecFloat.Binary.toNatBits y % 2 ^ 31 + 13 * 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    omega
  obtain ⟨fy, vy⟩ := abs_word (x := y) (by omega)
  have G := gap g
  have X0 : 0 < |F32.val x| := by
    rw [vx]
    have := F32.wordVal_lt (a := 0) (c := ExecFloat.Binary.toNatBits x % 2 ^ 31) (by omega)
    simpa only [show F32.wordVal 0 = 0 by norm_num [F32.wordVal]] using this
  have yx : |F32.val y| < |F32.val x| := by
    rw [vy]; rw [vx] at X0 ⊢; exact G.trans_le (div_le_self X0.le (by norm_num))
  refine ⟨fx, fy, Or.inl ⟨yx, ?_⟩⟩
  by_cases h3 : aw y = 0#32
  · rw [ite_eq_left h3]
    have e : cath (F32.val x) (F32.val y) = |F32.val x| := by
      have y0 : ExecFloat.Binary.toNatBits y % 2 ^ 31 = 0 := by rw [← aw_toNat, h3]; rfl
      have : F32.val y = 0 := by
        rw [← abs_eq_zero, vy, y0]; norm_num [F32.wordVal]
      rw [cath, this, zero_pow (by norm_num), sub_zero, Real.sqrt_sq_eq_abs]
    have f : F32.Fin32 (ExecFloat.Binary.ofNatBits (aw x).toNat) :=
        F32.fin_of_word (by rw [aw_toNat]; exact h1)
    have v : F32.val (ExecFloat.Binary.ofNatBits (aw x).toNat : Binary32) = |F32.val x| := by
      have t := F32.toNatBits_ofNatBits32 (aw x).toNat (by rw [aw_toNat]; omega)
      rw [F32.val_eq_wordVal f (by rw [t, aw_toNat]; omega), t, aw_toNat, vx]
    rw [e, ← v]
    exact F32.enclX_self f
  · rw [ite_eq_right h3]
    have y0 : ExecFloat.Binary.toNatBits y % 2 ^ 31 ≠ 0 := fun c => h3 (BitVec.eq_of_toNat_eq (by
      rw [aw_toNat, c]; rfl))
    have Y0 : 0 < |F32.val y| := by
      rw [vy]
      have := F32.wordVal_lt (a := 0) (c := ExecFloat.Binary.toNatBits y % 2 ^ 31) (by omega)
      simpa only [show F32.wordVal 0 = 0 by norm_num [F32.wordVal]] using this
    set W := ExecFloat.Binary.toNatBits x % 2 ^ 31 - 1 with hW
    have W1 : W + 1 = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
    have e1 : (aw x - 1#32).toNat = W := by
      rw [BitVec.toNat_sub, aw_toNat, show (1#32).toNat = 1 from rfl]; omega
    have P := pred_gap (a := ExecFloat.Binary.toNatBits x % 2 ^ 31) (by omega)
    rw [← hW, ← vx] at P
    have P0 : 0 ≤ F32.wordVal W := by
      have := F32.wordVal_le (a := 0) (c := W) (by omega)
      simpa only [show F32.wordVal 0 = 0 by norm_num [F32.wordVal]] using this
    have lo : F32.wordVal W < cath (F32.val x) (F32.val y) := by
      rw [cath, ← sq_abs (F32.val x), ← sq_abs (F32.val y)]
      refine Real.lt_sqrt_of_sq_lt ?_
      have s1 := pow_le_pow_left₀ P0 P 2
      have G' : |F32.val y| < |F32.val x| / 4096 := by rw [vx, vy]; exact G
      have s2 : |F32.val y| ^ 2 < (|F32.val x| / 4096) ^ 2 := pow_lt_pow_left₀ G' Y0.le (by norm_num)
      have s3 := pow_pos X0 2
      have e : (|F32.val x| - |F32.val x| / 2 ^ 24) ^ 2 = |F32.val x| ^ 2 * (1 - 1 / 2 ^ 24) ^ 2 := by ring
      rw [e] at s1
      rw [div_pow] at s2
      linarith only [s1, s2, s3]
    have hi : cath (F32.val x) (F32.val y) < F32.wordVal (W + 1) := by
      rw [W1, ← vx, cath, Real.sqrt_lt' X0, sq_abs]
      have := pow_pos Y0 2
      rw [sq_abs] at this
      linarith only [this]
    have q := F32.enclX_words (W := W) (by omega) lo hi false
    simp only [Bool.false_eq_true, ite_false] at q
    rw [e1, aw_toNat, ← W1]
    exact q

private theorem or_lt (a b : BitVec 32) (h : (a ||| b).toNat < 2 ^ 31) :
    a.toNat < 2 ^ 31 ∧ b.toNat < 2 ^ 31 := by
  rw [BitVec.toNat_or] at h
  exact ⟨lt_of_le_of_lt Nat.left_le_or h, lt_of_le_of_lt Nat.right_le_or h⟩

private theorem below {a b : BitVec 32} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31)
    (h : (a - b).toNat < 2 ^ 31) : b.toNat ≤ a.toNat := by
  rw [BitVec.toNat_sub] at h
  omega

private theorem ok_words (a b : BitVec 32) (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31)
    (h : okW a b = true) : b.toNat < a.toNat ∧ 0x07800000 ≤ a.toNat ∧ a.toNat < 0x7f000000 := by
  unfold okW at h
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, show (0x80000000#32).toNat = 2 ^ 31 from rfl] at h
  obtain ⟨h, h3⟩ := or_lt _ _ h
  obtain ⟨h1, h2⟩ := or_lt _ _ h
  have l := below ha (show (0x07800000#32).toNat < 2 ^ 31 by decide) h2
  have r := below (show (0x7effffff#32).toNat < 2 ^ 31 by decide) ha h3
  rw [show (0x07800000#32).toNat = 0x07800000 from rfl] at l
  rw [show (0x7effffff#32).toNat = 0x7effffff from rfl] at r
  refine ⟨?_, l, by omega⟩
  have n : a.toNat ≠ b.toNat := fun e => by
    rw [BitVec.eq_of_toNat_eq e, BitVec.sub_self] at h1
    exact absurd h1 (by decide)
  by_contra c
  rw [BitVec.toNat_sub, BitVec.toNat_sub, show (1#32).toNat = 1 from rfl] at h1
  omega

private theorem ker_spec (m : Mode) {x y : Binary32} (h : okW (aw x) (aw y) = true)
    (z : Binary32 × Binary32) :
    truncF 64#32 (kerM m (x64 m (aw x)) (x64 m (aw y))) z = z ∨
      Right x y (truncF 64#32 (kerM m (x64 m (aw x)) (x64 m (aw y))) z) := by
  have hx31 := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 2 ^ 31 > 0 by norm_num)
  have hy31 := Nat.mod_lt (ExecFloat.Binary.toNatBits y) (show 2 ^ 31 > 0 by norm_num)
  have c := ok_words (aw x) (aw y) (by rw [aw_toNat]; exact hx31) (by rw [aw_toNat]; exact hy31) h
  rw [aw_toNat, aw_toNat] at c
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨fx, vx⟩ := abs_word (x := x) (by omega)
  obtain ⟨fy, vy⟩ := abs_word (x := y) (by omega)
  have ext : ∀ v : Binary32, ExecFloat.Binary.toNatBits v % 2 ^ 31 < 0x7f800000 →
      Fin64 (x64 m (aw v)) ∧ val (x64 m (aw v)) = F32.wordVal (ExecFloat.Binary.toNatBits v % 2 ^ 31) := by
    intro v hv
    have f : F32.Fin32 (ExecFloat.Binary.ofNatBits (aw v).toNat) :=
        F32.fin_of_word (by rw [aw_toNat]; exact hv)
    have t := F32.toNatBits_ofNatBits32 (aw v).toNat (by rw [aw_toNat]; omega)
    obtain ⟨g, e⟩ := extM_spec m f
    exact ⟨g, e.trans (by rw [F32.val_eq_wordVal f (by rw [t, aw_toNat]; omega), t, aw_toNat])⟩
  obtain ⟨fa, va⟩ := ext x (by omega)
  obtain ⟨fb, vb⟩ := ext y (by omega)
  rw [← vx] at va
  rw [← vy] at vb
  have A0 : (1 : ℝ) / 2 ^ 112 ≤ |F32.val x| := by
    have t := F32.wordVal_le c2
    rw [← vx, show F32.wordVal 0x07800000 = 1 / 2 ^ 112 by
      norm_num [F32.wordVal, F32.wordAbs32]] at t
    exact t
  have A1 : |F32.val x| ≤ 2 ^ 127 := by
    have t := F32.wordVal_le c3.le
    rw [← vx, show F32.wordVal 0x7f000000 = 2 ^ 127 by norm_num [F32.wordVal, F32.wordAbs32]] at t
    exact t
  have B0 : 0 ≤ |F32.val y| := abs_nonneg _
  have AB : |F32.val x| / 2 ^ 24 ≤ |F32.val x| - |F32.val y| := by
    have P := pred_gap (a := ExecFloat.Binary.toNatBits x % 2 ^ 31) (by omega)
    have M := F32.wordVal_le (show ExecFloat.Binary.toNatBits y % 2 ^ 31 ≤
      ExecFloat.Binary.toNatBits x % 2 ^ 31 - 1 by omega)
    rw [← vx] at P
    rw [← vy] at M
    exact le_sub_comm.1 (M.trans P)
  have yx : |F32.val y| < |F32.val x| := by linarith only [AB, A0]
  set A := |F32.val x| with hA
  set B := |F32.val y| with hB
  have Ap : 0 < A := lt_of_lt_of_le (by positivity) A0
  have d0 : (1 : ℝ) / 2 ^ 136 ≤ A - B := by
    have : (1 : ℝ) / 2 ^ 136 = (1 / 2 ^ 112) / 2 ^ 24 := by norm_num
    linarith only [this, A0, AB]
  have s0 : (1 : ℝ) / 2 ^ 136 ≤ A + B := by linarith only [d0, B0]
  have big : ∀ t : ℝ, (1 : ℝ) / 2 ^ 136 ≤ t → t = 0 ∨ 1 / 2 ^ 1000 ≤ t := fun t h => by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 136 := by norm_num
    exact Or.inr (this.trans h)
  have top : (2 : ℝ) ^ 300 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have le300 : ∀ t : ℝ, 0 ≤ t → t ≤ 2 ^ 300 → |t| ≤ 2 ^ (1023 : ℤ) := fun t h0 h1 => by
    rw [abs_of_nonneg h0]; exact h1.trans top
  have p129 : (2 : ℝ) ^ 127 + 2 ^ 127 ≤ 2 ^ 129 := by norm_num
  obtain ⟨fd, vd⟩ := subM_spec m fa fb (by
    rw [va, vb]
    refine le300 _ (by linarith only [yx]) ?_
    have : (2 : ℝ) ^ 127 ≤ 2 ^ 300 := by norm_num
    linarith only [A1, B0, this])
  obtain ⟨fs, vs⟩ := addM_spec m fa fb (by
    rw [va, vb]
    refine le300 _ (by linarith only [Ap, B0]) ?_
    have : (2 : ℝ) ^ 129 ≤ 2 ^ 300 := by norm_num
    linarith only [A1, yx, p129, this])
  rw [va, vb] at vd vs
  have rd := round_bounds m (big _ d0)
  have rs := round_bounds m (big _ s0)
  rw [← vd] at rd
  rw [← vs] at rs
  set d := val (ExecFloat.Binary.sub (x64 m (aw x)) (x64 m (aw y)) m) with hd
  set s := val (ExecFloat.Binary.add (x64 m (aw x)) (x64 m (aw y)) m) with hs
  have dl : (1 : ℝ) / 2 ^ 137 ≤ d := by
    have : (1 : ℝ) / 2 ^ 137 ≤ (1 - 1 / 2 ^ 52) * (1 / 2 ^ 136) := by norm_num
    exact this.trans ((mul_le_mul_of_nonneg_left d0 (by norm_num)).trans rd.1)
  have sl : (1 : ℝ) / 2 ^ 137 ≤ s := by
    have : (1 : ℝ) / 2 ^ 137 ≤ (1 - 1 / 2 ^ 52) * (1 / 2 ^ 136) := by norm_num
    exact this.trans ((mul_le_mul_of_nonneg_left s0 (by norm_num)).trans rs.1)
  have d00 : 0 ≤ d := le_trans (by positivity) dl
  have s00 : 0 ≤ s := le_trans (by positivity) sl
  have du : d ≤ 2 ^ 130 := by
    have : (1 + 1 / 2 ^ 52) * (2 : ℝ) ^ 127 ≤ 2 ^ 130 := by norm_num
    refine rd.2.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) this)
    linarith only [A1, B0]
  have su : s ≤ 2 ^ 130 := by
    have : (1 + 1 / 2 ^ 52) * (2 : ℝ) ^ 129 ≤ 2 ^ 130 := by norm_num
    refine rs.2.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) this)
    linarith only [A1, yx, p129]
  have ds0 : (1 : ℝ) / 2 ^ 137 * (1 / 2 ^ 137) ≤ d * s := mul_le_mul dl sl (by positivity) d00
  obtain ⟨fp, vp⟩ := mulM_spec m fd fs (by
    rw [← hd, ← hs]
    refine le300 _ (mul_nonneg d00 s00) ?_
    have : (2 : ℝ) ^ 130 * 2 ^ 130 ≤ 2 ^ 300 := by norm_num
    exact (mul_le_mul du su s00 (by positivity)).trans this)
  rw [← hd, ← hs] at vp
  have rp := round_bounds m (z := d * s) (Or.inr (by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 137 * (1 / 2 ^ 137) := by norm_num
    exact this.trans ds0))
  rw [← vp] at rp
  set S := A ^ 2 - B ^ 2 with hS
  have eS : (A - B) * (A + B) = S := by rw [hS]; ring
  have S0 : (1 / 2 ^ 124) ^ 2 ≤ S := by
    have h1 : A / 2 ^ 24 * A ≤ (A - B) * (A + B) :=
      mul_le_mul AB (by linarith only [B0]) Ap.le (le_trans (by positivity) d0)
    have h2 : (1 : ℝ) / 2 ^ 112 * (1 / 2 ^ 112) ≤ A * A := mul_le_mul A0 A0 (by positivity) Ap.le
    have : (1 / 2 ^ 124 : ℝ) ^ 2 = (1 / 2 ^ 112 * (1 / 2 ^ 112)) / 2 ^ 24 := by norm_num
    rw [← eS, this]
    refine le_trans ?_ h1
    rw [show A / 2 ^ 24 * A = A * A / 2 ^ 24 by ring]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have S1 : S ≤ (29 / 10 * 2 ^ 126) ^ 2 := by
    have h1 := pow_le_pow_left₀ Ap.le A1 2
    have h2 := sq_nonneg B
    have : ((2 : ℝ) ^ 127) ^ 2 ≤ (29 / 10 * 2 ^ 126) ^ 2 := by norm_num
    rw [hS]; linarith only [h1, h2, this]
  have Sp : 0 ≤ S := le_trans (by positivity) S0
  have hp : |val (ExecFloat.Binary.mul (ExecFloat.Binary.sub (x64 m (aw x)) (x64 m (aw y)) m)
      (ExecFloat.Binary.add (x64 m (aw x)) (x64 m (aw y)) m) m) - S| ≤ 8 * u * S := by
    have dp : 0 ≤ A - B := le_trans (by positivity) d0
    have sp : 0 ≤ A + B := le_trans (by positivity) s0
    have lo : (1 - 1 / 2 ^ 52) * (A - B) * ((1 - 1 / 2 ^ 52) * (A + B)) ≤ d * s :=
      mul_le_mul rd.1 rs.1 (mul_nonneg (by norm_num) sp) d00
    have hi : d * s ≤ (1 + 1 / 2 ^ 52) * (A - B) * ((1 + 1 / 2 ^ 52) * (A + B)) :=
      mul_le_mul rd.2 rs.2 s00 (mul_nonneg (by norm_num) dp)
    rw [show ∀ c : ℝ, c * (A - B) * (c * (A + B)) = c ^ 2 * S from fun c => by rw [← eS]; ring] at lo hi
    have l2 := mul_le_mul_of_nonneg_left lo (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 52 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by norm_num)
    have k1 : 1 - 8 / 2 ^ 53 ≤ (1 - 1 / 2 ^ 52 : ℝ) * (1 - 1 / 2 ^ 52) ^ 2 := by norm_num
    have k2 : (1 + 1 / 2 ^ 52 : ℝ) * (1 + 1 / 2 ^ 52) ^ 2 ≤ 1 + 8 / 2 ^ 53 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right k1 Sp
    have m2 := mul_le_mul_of_nonneg_right k2 Sp
    rw [show u = 1 / 2 ^ 53 by norm_num [u], abs_le]
    constructor <;> linarith only [l2, h2, m1, m2, rp.1, rp.2]
  refine (root_ends m fp S0 S1 hp z).imp_right fun e => ⟨fx, fy, Or.inl ⟨yx, ?_⟩⟩
  have : cath (F32.val x) (F32.val y) = Real.sqrt S := by rw [cath, hS, hA, hB, sq_abs, sq_abs]
  rw [this]
  exact e

/-- **Right or NaN**, in every mode. -/
theorem in_spec (m : Mode) (x y : Binary32) :
    ExecFloat.Binary.isNaN (inM m x y).1 = true ∨ Right x y (inM m x y) := by
  unfold inM
  split_ifs with h
  · rcases ker_spec m h (axisF (aw x) (aw y)) with e | e
    · rw [e]; exact axis_spec x y
    · exact Or.inr e
  · exact axis_spec x y

/-- The special inputs, for a program that is `e` or right. -/
private theorem ends_of {e g : Binary32 → Binary32 → Binary32} (he : Ends32 e)
    (h : ∀ x y, g x y = e x y ∨ (F32.Fin32 x ∧ F32.Fin32 y ∧
      (|F32.val y| < |F32.val x| ∨ (|F32.val x| = |F32.val y| ∧ g x y = zero32)))) : Ends32 g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  have inf : ∀ z : Binary32, Mathri.Hypot.IsInf32 z → ¬F32.Fin32 z := by
    rintro z (rfl | rfl) f
    · exact absurd f (by unfold F32.Fin32; decide +kernel)
    · exact absurd f (by unfold F32.Fin32; decide +kernel)
  have nan : ∀ z : Binary32, ExecFloat.Binary.isNaN z = true → ¬F32.Fin32 z := fun z hz f =>
    Bool.false_ne_true ((Mathri.F32.not_nan_of_fin f).symm.trans hz)
  refine ⟨fun x y a b => ?_, fun x y a => ?_, fun x y a => ?_, fun x y a b c => ?_,
    fun x y a b c => ?_⟩
  · rcases h x y with e | ⟨fx, -⟩
    · rw [e]; exact h1 x y a b
    · exact (inf x a fx).elim
  · rcases h x y with e | ⟨-, fy, -⟩
    · rw [e]; exact h2 x y a
    · exact (inf y a fy).elim
  · rcases h x y with e | ⟨fx, fy, -⟩
    · rw [e]; exact h3 x y a
    · exact (a.elim (fun n => nan x n fx) fun n => nan y n fy).elim
  · rcases h x y with e | ⟨-, -, d | ⟨d, -⟩⟩
    · rw [e]; exact h4 x y a b c
    · exact absurd c (not_lt.2 d.le)
    · exact absurd c (not_lt.2 d.ge)
  · rcases h x y with e | ⟨-, -, d | ⟨-, d⟩⟩
    · rw [e]; exact h5 x y a b c
    · exact absurd c d.ne'
    · exact d

/-- The `TryIn` of `mathri_cathetusf_in`, without FMA. -/
def cathetusfTryIn : TryIn where
  F := cathetusfIn
  onRun := Spec32In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn2I.runM_nearest f
    change Spec32In f.run ↔ Spec32In (f.runM .nearest)
    rw [e]
  fn := inFn
  anyMode m f hf := by
    change Spec32In (fun x y =>
      if ExecFloat.Binary.isNaN (inFn.runM m x y).1 then f x y else inFn.runM m x y)
    simp only [inFn_runM]
    obtain ⟨h1, h2, h3⟩ := hf
    have key : ∀ x y : Binary32,
        (if ExecFloat.Binary.isNaN (inM m x y).1 then f x y else inM m x y) = f x y ∨
          ((if ExecFloat.Binary.isNaN (inM m x y).1 then f x y else inM m x y) = inM m x y ∧
            Right x y (inM m x y)) := by
      intro x y
      split_ifs with n
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, (in_spec m x y).resolve_left n⟩
    refine ⟨fun x y fx fy le => ?_, ends_of h2 fun x y => ?_, ends_of h3 fun x y => ?_⟩
    · rcases key x y with e | ⟨e, -, -, ⟨-, c⟩ | ⟨c, z⟩⟩
      · simp only [e]; exact h1 x y fx fy le
      · simp only [e]; exact c
      · have ez := e.trans z
        simp only [congrArg Prod.fst ez, congrArg Prod.snd ez]
        have v : cath (F32.val x) (F32.val y) = 0 := by
          rw [cath, ← sq_abs (F32.val x), c, sq_abs, sub_self, Real.sqrt_zero]
        have f0 : F32.Fin32 zero32 ∧ F32.val zero32 = 0 := by
          have f : F32.Fin32 zero32 := F32.fin_of_word (by norm_num)
          have t := F32.toNatBits_ofNatBits32 0 (by norm_num)
          exact ⟨f, by
            rw [zero32] at f ⊢
            rw [F32.val_eq_wordVal f (by rw [t]; norm_num), t]; norm_num [F32.wordVal]⟩
        rw [v, ← f0.2]
        exact F32.enclX_self f0.1
    · rcases key x y with e | ⟨e, fx, fy, ⟨c, -⟩ | ⟨c, z⟩⟩
      · exact Or.inl (by simp only [e])
      · exact Or.inr ⟨fx, fy, Or.inl c⟩
      · exact Or.inr ⟨fx, fy, Or.inr ⟨c, congrArg Prod.fst (e.trans z)⟩⟩
    · rcases key x y with e | ⟨e, fx, fy, ⟨c, -⟩ | ⟨c, z⟩⟩
      · exact Or.inl (by simp only [e])
      · exact Or.inr ⟨fx, fy, Or.inl c⟩
      · exact Or.inr ⟨fx, fy, Or.inr ⟨c, congrArg Prod.snd (e.trans z)⟩⟩
  theorem_ := "Mathri.Special.Cathetus.F32.IN.AnyMode.cathetusfTryIn"

end Mathri.Special.Cathetus.F32.IN.AnyMode
