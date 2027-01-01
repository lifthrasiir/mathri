/-
The interval versions of `asinhf`, `acoshf` and `atanhf` with FMA (docs/asinhf.md), in every rounding mode: the
kernels of the fast paths of the correctly rounded functions (`Mathri.Asinh.F32.CR.Tab`), with the ends cut from
the word of their value (`Mathri.F32.TruncEnds`):

    asinhf:  2^-4 ≤ |x| < 8:       y = the cells' kernel             within 25·2^-42 of arsinh x, relatively
             2^-12 ≤ |x| < 2^-4:   y = Taylor's polynomial           2^-39
             8 ≤ |x| < ∞:          y = the logarithm of 2|x| and a correction      2^-38 + 2^-43, absolutely
    acoshf:  1 < x < 8:            y = the cells' kernel             30·2^-40
             8 ≤ x < ∞:            y = the logarithm as above        2^-38 + 2^-43, absolutely
    atanhf:  2^-5 ≤ |x| < 1:       y = log(1 + x)/2 - log(1 - x)/2   2.9·10^-12, absolutely
             2^-12 ≤ |x| < 2^-5:   y = Taylor's polynomial           2^-44

Where `y` is nearer to a binary32 than `T` of its last places, `T` from `2^14` to `2^20` by these errors, and on
the other inputs, `slow` runs: a whole interval version proved in every mode, called cold. For the tiny inputs
of `asinhf` and `atanhf` its ends (`x` and a neighbour) are in line; `asinhf` selects them against those from
`2^22` up without a branch. The fast paths need no axiom.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Acosh
public import Mathri.Asinh.F32.CR.Tab.Atanh
public import Mathri.Asinh.F32.CR.Tab.End
public import Mathri.Asinh.F32.IN.TinyEnds
public import Mathri.F32.InShell
public import Mathri.F32.TruncEnds
public import Mathri.IR.Cold
public import Mathri.IR.ModeIn
import Mathri.Asinh.HalfReal
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Exact
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Log.F32.CR.LK.Err
import Mathri.Log.F32.CR.LK.Spec

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (Words OK lkHiM wBr rnd_le)
open Mathri.F32 (truncF truncIR truncIR_evalM trunc_enclX EnclX tinyBelowF tinyAboveF)

/-! ## The parts -/

/-- The ends of the kernel's value `y` where `c`, else `e`. -/
def cutArm (T : BitVec 32) (c : Bool) (y : Binary64) (z e : Binary32 × Binary32) : Binary32 × Binary32 :=
  if c = true then truncF T y z else e

/-- It as a program. -/
def cutArmIR {Γ : List Ty} (T : BitVec 32) (c : Exp Γ .bool) (k : Exp Γ .f64)
    (slow : Exp (.u64 :: .f64 :: Γ) (.tup [.f32, .f32])) (els : Exp Γ (.tup [.f32, .f32])) :
    Exp Γ (.tup [.f32, .f32]) := .ite c (.let_ "y" k (truncIR T (v# 0) slow)) els

theorem cutArmIR_evalM (m : Mode) {Γ : List Ty} (T : BitVec 32) {c : Exp Γ .bool} {k : Exp Γ .f64}
    {slow : Exp (.u64 :: .f64 :: Γ) (.tup [.f32, .f32])} {els : Exp Γ (.tup [.f32, .f32])}
    {ρ : Env Γ} {b : Bool} {y : Binary64} {z e : Binary32 × Binary32}
    (hc : c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = b)
    (hk : k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = y)
    (hz : ∀ a b, slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b ρ)) = (z.1, z.2, ()))
    (he : els.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = (e.1, e.2, ())) :
    (cutArmIR T c k slow els).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((cutArm T b y z e).1, (cutArm T b y z e).2, ()) := by
  unfold cutArmIR cutArm
  rw [Exp.evalM, Exp.evalM, hc, hk, he, truncIR_evalM m _ T (v := y) rfl (fun b => hz b y)]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]

theorem runM_of {m : Mode} {f : Fn1I} {x : Binary32} {r : Binary32 × Binary32}
    (h : f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (r.1, r.2, ())) :
    f.runM m x = r := by
  unfold Fn1I.runM
  dsimp only
  rw [h]

/-- The ends enclose, for a `y` with `|Y - y| ≤ ε·|y|`, as `slow`'s. -/
theorem cutArm_enclX {T : BitVec 32} (T0 : 0 < T.toNat) (hT : T.toNat < 2 ^ 27) {c : Bool} {y : Binary64}
    {z e : Binary32 × Binary32} {Y ε : ℝ} (ε0 : 0 ≤ ε) (hε : ε * 2 ^ 53 ≤ T.toNat) (hε1 : ε ≤ 1 / 4)
    (h : c = true → Fin64 y ∧ 1 / 2 ^ 20 ≤ |val y| ∧ |val y| ≤ 200 ∧ |val y - Y| ≤ ε * |val y|)
    (hz : EnclX z.1 z.2 Y) (he : ¬ c = true → EnclX e.1 e.2 Y) :
    EnclX (cutArm T c y z e).1 (cutArm T c y z e).2 Y := by
  unfold cutArm
  split_ifs with hc
  · obtain ⟨f, h1, h2, h3⟩ := h hc
    refine trunc_enclX T0 hT f (le_trans ?_ h1) (h2.trans (by norm_num)) ε0 hε hε1 h3 hz
    rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · exact he hc

/-- The small arguments' kernel, from its quotient. -/
theorem small_ok {F r e : ℝ} (r0 : 1 / 2 ^ 13 ≤ |r|) (h : |F / r - 1| ≤ e - 1 / 2 ^ 50) :
    |r - F| ≤ e * |r| := by
  have hr : 0 < |r| := lt_of_lt_of_le (by norm_num) r0
  have hr0 : r ≠ 0 := abs_pos.1 hr
  rw [div_sub_one hr0, abs_div, div_le_iff₀ hr, abs_sub_comm] at h
  linarith only [h, hr]

/-- The words of a range of `|x|` are those of finite numbers, not zero. -/
theorem range_ne {x : Binary32} {a b : ℕ} (ha : 2 ^ 23 ≤ a) (hb : a + b ≤ 0x7f800000)
    (h : ((F32.wordOf x &&& 0x7fffffff#32) - BitVec.ofNat 32 a).toNat < b) :
    F32.Fin32 x ∧ F32.val x ≠ 0 := by
  have e : a % 2 ^ 32 = a := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, F32.ax_toNat, BitVec.toNat_ofNat, e] at h
  have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  exact ⟨hx, (F32.val_word_sign x hx).2.2.1 (by omega)⟩

theorem cutArm_false {T : BitVec 32} {c : Bool} {y : Binary64} {z e : Binary32 × Binary32}
    (h : ¬ c = true) : cutArm T c y z e = e := ite_eq_right h

/-- `tinyBelowF` for `x ≠ 0` by the sign bit. -/
theorem tinyBelowF_shift {u : BitVec 32} (h : 1 ≤ (u &&& 0x7fffffff#32).toNat) :
    tinyBelowF u = (ExecFloat.Binary.ofNatBits (u - (1#32 - u >>> 31)).toNat,
      ExecFloat.Binary.ofNatBits (u - u >>> 31).toNat, ()) := by
  have hu := u.isLt
  have e : (u >>> 31).toNat = u.toNat / 2 ^ 31 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold tinyBelowF
  rw [ite_eq_right (by rw [show (1#32).toNat = 1 from rfl]; omega), show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  split_ifs with hs
  · rw [show u >>> 31 = 0#32 from BitVec.eq_of_toNat_eq (by rw [e, show (0#32).toNat = 0 from rfl]; omega)]
    simp only [F32.endsW, BitVec.sub_zero]
  · rw [show u >>> 31 = 1#32 from BitVec.eq_of_toNat_eq (by rw [e, show (1#32).toNat = 1 from rfl]; omega)]
    simp only [F32.endsW, BitVec.sub_self, BitVec.sub_zero]

/-- The ends of a program on the tiny inputs, `T` those in line. -/
def Tiny32 (T : BitVec 32 → F32.Ends32) (f : Binary32 → Binary32 × Binary32) : Prop :=
  ∀ x, (F32.wordOf x &&& 0x7fffffff#32).toNat < 0x39800000 →
    f x = ((T (F32.wordOf x)).1, (T (F32.wordOf x)).2.1)

/-- The word of a range of `|x|`, for the kernels from 8 up. -/
theorem ge_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : F32.wordAbs32 c ≤ |F32.val x| := by
  obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx hc
  rcases h.eq_or_lt with h | h
  · exact (c2 h.symm).ge
  · exact (c3 h).le

theorem val8 : F32.wordAbs32 0x41000000 = 8 ∧ F32.wordAbs32 0x4a800000 = 2 ^ 22 := by
  constructor <;> (unfold F32.wordAbs32; norm_num)

/-- `arsinh` and `arcosh` from 8 up are at least 1. -/
theorem log8 {t : ℝ} (h : 8 ≤ t) : 1 ≤ Real.log t := by
  rw [Real.le_log_iff_exp_le (by linarith only [h])]
  have := Real.exp_one_lt_d9
  linarith only [this, h]

/-- The margin of the logarithm's kernels. -/
def wTl : BitVec 32 := 0x9000#32

/-- The upper end, `2^-38` above. -/
theorem hi_near (m : Mode) {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 200) :
    |val (lkHiM m r) - (val r + 1 / 2 ^ 38)| ≤ 1 / 2 ^ 44 := by
  obtain ⟨fb, vb⟩ := of_decodes (w := wBr) (q := 1 / 2 ^ 38) (by decide +kernel)
  have vb' : val (f64w wBr) = 1 / 2 ^ 38 := by rw [vb]; push_cast; ring
  obtain ⟨-, e, -⟩ := rm_add m fr fb hr (show |val (f64w wBr)| ≤ 1 by rw [vb']; norm_num) (by norm_num)
  rw [vb'] at e
  refine (rnd_le e (B := 201) ((abs_add_le _ _).trans ?_)).trans (by norm_num)
  have : |(1 : ℝ) / 2 ^ 38| ≤ 1 := by norm_num
  linarith only [hr, this]

/-- The logarithm's kernels from 8 up. -/
theorem log_ok {m : Mode} {r : Binary64} {g : ℝ} (hg1 : 1 ≤ g)
    (he : Fin64 r ∧ Fin64 (lkHiM m r) ∧ val r ≤ g ∧ g ≤ val (lkHiM m r) ∧ 1 / 2 ≤ val r ∧ val (lkHiM m r) ≤ 200) :
    1 / 2 ≤ val r ∧ val r ≤ 200 ∧ |val r - g| ≤ 33 / 2 ^ 43 * val r := by
  obtain ⟨fr, -, lo, hi, h2, h200⟩ := he
  have hr : val r ≤ 200 := by linarith only [lo, hi, h200]
  have e := hi_near m fr (by rw [abs_of_pos (by linarith only [h2])]; exact hr)
  have e2 := (abs_le.1 e).2
  refine ⟨h2, hr, ?_⟩
  rw [abs_le]
  constructor <;> linarith only [lo, hi, e2, hg1, h2]

/-- A kernel's value for `|x|` with the sign of `x`. -/
theorem sgn_ok {r X : Binary64} {x : Binary32} {ε : ℝ} (fX : Fin64 X) (vX : val X = F32.val x)
    (fr : Fin64 r) (h1 : 1 / 2 ≤ val r) (h2 : val r ≤ 200)
    (h : |val r - Real.arsinh (abs (F32.val x))| ≤ ε * val r) :
    Fin64 (a64Sgn r X) ∧ 1 / 2 ^ 20 ≤ |val (a64Sgn r X)| ∧ |val (a64Sgn r X)| ≤ 200 ∧
      |val (a64Sgn r X) - Real.arsinh (F32.val x)| ≤ ε * |val (a64Sgn r X)| := by
  have r0 : |val r| = val r := abs_of_pos (by linarith only [h1])
  obtain ⟨s0, s1, -, -⟩ := val_word_sign X fX
  rw [vX] at s0 s1
  rw [sp64_sgn]
  split_ifs with hs
  · rw [abs_of_nonneg (s0 hs)] at h
    exact ⟨fr, by rw [r0]; linarith only [h1], by rw [r0]; exact h2, by rw [r0]; exact h⟩
  · rw [abs_of_nonpos (s1 (by omega)), Real.arsinh_neg] at h
    refine ⟨neg_fin fr, ?_⟩
    rw [val_neg fr, abs_neg, r0]
    refine ⟨by linarith only [h1], h2, ?_⟩
    rw [show -val r - Real.arsinh (F32.val x) = -(val r - -Real.arsinh (F32.val x)) by ring, abs_neg]
    exact h

end Mathri.Asinh.Tab
