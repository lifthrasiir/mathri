/-
The fast paths of the directed roundings of the binary64 `exp_cr`, `exp2_cr` and `exp10_cr` with FMA on every
finite `x` (`withFar`): the program of a `Mathri.AltDir64` in its window, and outside it one `fma` in the
caller's mode, whose operands are chosen without a branch, as the ends of the range and the sides of `0` follow
in no order on inputs of every magnitude.

    lo ≤ |x| < B     the program of the entry
    |x| < lo         fma(x, 1, 1): 1 moved toward x's side, and 1 itself at 0
    x ≥ tp           fma(w, w, 0), w = 2^1023: the largest finite value or +inf
    x ≤ -tn          fma(w, w, 0), w = 2^-1022: 0 or 2^-1074
    else             NaN, undecided; and NaN where x is not finite

So the program decides by itself which `x` it covers, infinities and NaN included (`withFar_nonfinite`), and the
entry's window (`widenFar`) is every word, which leaves the C no range to check.

`w` takes its last bit from `x`, so that the compiler cannot work out the product on constants, which it would do
in round-to-nearest.
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.Ends
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.Sign
import Mathri.F64.TinyStep
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.DirEnds

open Mathri.IR Mathri.F64 Mathri.Exp2.NoFmaEnds FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The values outside the window `[lo, B)` on `x` (variable 0): `tp`, `tn` are the words of `|x|` from which the
result for a positive and a negative `x` overflows and underflows. -/
def farIR (lo tp tn : BitVec 64) : Exp [.f64] .f64 :=
  .note (.rem "Outside the window one fma in the mode: 1 + x next to 0, overflow or underflow far from it.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- neg: [ax, x]
  (.let_ "neg" (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 1)))
  -- t: [neg, ax, x]
  (.let_ "t" (.ite (v# 0) (.word tn) (.word tp))
  -- near: [t, neg, ax, x]
  (.let_ "near" (.ult (v# 2) (v# 0))
  -- w: [near, t, neg, ax, x]
  (.note (.rem "2^1023 or 2^-1022, the last bit from x: no constant to the compiler.") <|
    .let_ "w" (.or (.ite (v# 2) (.word 0x0010000000000000#64) (.word 0x7fe0000000000000#64))
      (.and (.bits64 (v# 4)) (.word 1#64)))
  -- a: [w, near, t, neg, ax, x]
  (.let_ "a" (.ite (v# 1) (v# 5) (.ofBits64 (v# 0)))
  -- b: [a, w, near, t, neg, ax, x]
  (.let_ "b" (.ite (v# 2) (.f64 0x3ff0000000000000) (.ofBits64 (v# 1)))
  -- c: [b, a, w, near, t, neg, ax, x]
  (.let_ "c" (.ite (v# 3) (.f64 0x3ff0000000000000) (.f64 0))
  -- [c, b, a, w, near, t, neg, ax, x]
  (.note (.rem "Between the window and the ends, and for inf and NaN, return NaN (undecided).") <|
    .ite (.expect (.ult (.isub (v# 7) (.word lo)) (.isub (v# 5) (.word lo))) false)
      (.ofBits64 (.word 0x7ff8000000000000#64))
      (.ite (.expect (.ult (v# 7) (.word wInf)) true) (.fma64 (v# 2) (v# 1) (v# 0))
        (.ofBits64 (.word 0x7ff8000000000000#64)))))))))))

/-- The program of `f` on the words of `|x|` in `[lo, B)`, `farIR` elsewhere. -/
def withFar (lo B tp tn : BitVec 64) (f : Fn1D) : Fn1D :=
  ⟨f.name, .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.word (B - lo))) true) f.body (farIR lo tp tn)⟩

/-! ## The value next to `0` -/

private theorem oneVal : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at this; exact this

/-- `1 + x` in the mode `m`. -/
noncomputable def onePlus (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma x (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m

private theorem onePlus_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 54) :
    Fin64 (onePlus m x) ∧ val (onePlus m x) = Model.roundAt fmt (1 + val x) m := by
  have hr : |val x * val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) +
      val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [oneVal.2, mul_one]
    have two : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)
      rwa [zpow_one] at this
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith only [h, two, (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1)]
  have e : val x * val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) +
      val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 + val x := by
    rw [oneVal.2, mul_one, add_comm]
  rw [← e]
  unfold onePlus Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee hx oneVal.1 oneVal.1 (hr.trans big_le_posMax)

/-- The rounding of a value next to `1` is finite and not `0`. -/
private theorem nearOne (m : Mode) {w : ℝ} (hw : |w - 1| ≤ 1 / 2 ^ 54) :
    |Model.roundAt fmt w m| ≤ maxR ∧ Model.roundAt fmt w m ≠ 0 := by
  have b := abs_le.1 hw
  have c : (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 := by norm_num
  have g1 : OnGrid ((1 : ℝ) / 2) := by
    simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
  have g2 : OnGrid (2 : ℝ) := by simpa using onGrid_int 2 (by norm_num)
  obtain ⟨l, u⟩ := roundAtM_between m g1 g2 (by linarith only [b.1, c] : 1 / 2 ≤ w) (by linarith only [b.2, c])
  have p : (0 : ℝ) < Model.roundAt fmt w m := by linarith only [l]
  refine ⟨?_, p.ne'⟩
  rw [abs_of_pos p, maxR, posMax_eq]
  have two : (2 : ℝ) ≤ 2 ^ (971 : ℤ) := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 971)
    rwa [zpow_one] at this
  exact (u.trans two).trans (le_mul_of_one_le_left (two_zpow_pos _).le (by norm_num))

/-- **Next to `0`**: `v` on the side of `1` on which `1 + x` lies, both within `2^-54` of it, rounds as
`1 + x` does. -/
theorem onePlus_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 54) {v : ℝ} (hside : 0 < (v - 1) * val x)
    (hclose : |v - 1| ≤ 1 / 2 ^ 54) : F64.IsRound m v (onePlus m x) := by
  obtain ⟨fy, vy⟩ := onePlus_spec m hx h
  obtain ⟨out, h1, h2⟩ : ∃ out : Bool, 0 < (v - 1) * (if out then 1 else -1) ∧
      0 < (1 + val x - 1) * (if out then 1 else -1) := by
    rcases mul_pos_iff.1 hside with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨true, by rw [ite_eq_left rfl]; linarith only [a], by rw [ite_eq_left rfl]; linarith only [b]⟩
    · exact ⟨false, by rw [ite_eq_right Bool.false_ne_true]; linarith only [a],
        by rw [ite_eq_right Bool.false_ne_true]; linarith only [b]⟩
  have r1 := oneStepM_isRound hm h1 hclose
  have r2 := oneStepM_isRound hm h2 (by rwa [add_sub_cancel_left])
  obtain ⟨k1, k2⟩ := nearOne m hclose
  obtain ⟨k3, -⟩ := nearOne m (w := 1 + val x) (by rwa [add_sub_cancel_left])
  unfold F64.IsRound at r1 r2 ⊢
  rw [ite_eq_left k1] at r1 ⊢
  rw [ite_eq_left k3] at r2
  exact ⟨fy, by rw [vy, ← r2.2.1, r1.2.1], fun h => absurd h k2⟩

/-- `1 + x` rounds `e^(λx)` for `|x|·max(1, λ) ≤ 2^-55`. -/
theorem onePlus_exp {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 54) {lam : ℝ} (hlam : 0 < lam)
    (hl : |val x| * lam ≤ 1 / 2 ^ 55) : F64.IsRound m (Real.exp (val x * lam)) (onePlus m x) := by
  rcases eq_or_ne (val x) 0 with h0 | h0
  · obtain ⟨fy, vy⟩ := onePlus_spec m hx h
    obtain ⟨k1, k2⟩ := nearOne m (w := 1) (by rw [sub_self, abs_zero]; positivity)
    rw [h0, add_zero] at vy
    rw [h0, zero_mul, Real.exp_zero]
    unfold F64.IsRound
    rw [ite_eq_left k1]
    exact ⟨fy, vy, fun h => absurd h k2⟩
  have ht : |val x * lam| ≤ 1 / 2 ^ 55 := by rwa [abs_mul, abs_of_pos hlam]
  refine onePlus_isRound hm hx h ?_ ?_
  · rcases lt_or_gt_of_ne h0 with n | p
    · have : Real.exp (val x * lam) < 1 := Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos n hlam)
      exact mul_pos_of_neg_of_neg (by linarith only [this]) n
    · have : 1 < Real.exp (val x * lam) := Real.one_lt_exp_iff.2 (mul_pos p hlam)
      exact mul_pos (by linarith only [this]) p
  · have := Real.abs_exp_sub_one_le (x := val x * lam) (ht.trans (by norm_num))
    linarith only [this, ht]

/-! ## The ends -/

/-- The word of the ends: `2^1023` or `2^-1022`, the last bit from `bx`. -/
abbrev farW (bx : BitVec 64) : BitVec 64 :=
  factor (if (0x7fffffffffffffff#64 : BitVec 64).toNat < bx.toNat then 0x0010000000000000#64
    else 0x7fe0000000000000#64) bx

/-- `w·w + 0` in the mode `m`. -/
noncomputable def farVal (m : Mode) (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.ofNatBits w.toNat) (ExecFloat.Binary.ofNatBits w.toNat)
    (ExecFloat.Binary.ofNatBits 0) m

private theorem bit (bx : BitVec 64) : bx &&& 1#64 = 0#64 ∨ bx &&& 1#64 = 1#64 := by
  rcases Nat.mod_two_eq_zero_or_one bx.toNat with h | h
  · left
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, h]; rfl
  · right
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, h]

/-- The sum with `+0` changes neither product of the ends. -/
theorem farVal_eq {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (bx : BitVec 64) :
    farVal m (farW bx) = prod m (farW bx) (farW bx) := by
  unfold farVal farW prod factor
  split <;> rcases bit bx with b | b <;> rcases hm with rfl | rfl | rfl <;> rw [b] <;> decide +kernel

theorem withFar_runM (lo B tp tn : BitVec 64) (f : Fn1D) (m : Mode) (x : Binary64)
    (bx : BitVec 64) (hbx : bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    (withFar lo B tp tn f).runM m x =
      (let ax := bx &&& 0x7fffffffffffffff#64
      let t := if (0x7fffffffffffffff#64 : BitVec 64).toNat < bx.toNat then tn else tp
      if (ax - lo).toNat < (B - lo).toNat then f.runM m x
      else if (ax - lo).toNat < (t - lo).toNat then altNaN64
      else if ax.toNat < wInf.toNat then
        if ax.toNat < t.toNat then onePlus m x else farVal m (farW bx)
      else altNaN64) := by
  have w : ∀ w : BitVec 64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits w.toNat : Binary64)) = w := fun w => by
    rw [toNatBits_ofNatBits64 _ w.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold withFar Fn1D.runM
  dsimp only
  by_cases h : ((bx &&& 0x7fffffffffffffff#64) - lo).toNat < (B - lo).toNat
  · rw [ite_eq_left h]
    simp only [Exp.evalM]
    refine ite_eq_left ?_
    simp only [Env.get, ← hbx, decide_eq_true h]
  · rw [ite_eq_right h]
    simp only [Exp.evalM]
    refine (ite_eq_right ?_).trans ?_
    · simp only [Env.get, ← hbx, decide_eq_false h, Bool.false_eq_true, not_false_eq_true]
    unfold farIR farVal farW factor onePlus altNaN64
    simp only [Exp.evalM, Env.get, ← hbx, decide_eq_true_eq]
    split_ifs <;> rfl

/-- Finite, by the word of `|x|`. -/
private theorem fin_iff_abs (x : Binary64) :
    Fin64 x ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wInf.toNat := by
  have h := toNatBits_lt64 x
  rw [show Fin64 x ↔ _ from fin_iff_word64 x, show wInf.toNat = 2047 * 2 ^ 52 from rfl]
  omega

/-- **Infinities and NaN are left undecided**, on which the C takes the round-to-nearest program. -/
theorem withFar_nonfinite {lo B tp tn : BitVec 64} (hlo : lo.toNat ≤ B.toNat) (hB : B.toNat ≤ wInf.toNat)
    (f : Fn1D) (m : Mode) {x : Binary64} (hx : ¬ Fin64 x) : (withFar lo B tp tn f).runM m x = altNaN64 := by
  have h : wInf.toNat ≤ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat := by
    rw [word64_abs_toNat]
    exact not_lt.1 (mt (fin_iff_abs x).2 hx)
  rw [withFar_runM lo B tp tn f m x _ rfl]
  dsimp only
  rw [ite_eq_right (not_lt.2 h)]
  split_ifs with h1
  · exfalso
    rw [BitVec.toNat_sub, BitVec.toNat_sub] at h1
    have := B.isLt
    have := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).isLt
    omega
  all_goals rfl

/-- Below the word `t` but neither in the window nor between it and `t`: below `lo`. -/
private theorem below {ax lo t : BitVec 64} (h1 : ¬ (ax - lo).toNat < (t - lo).toNat)
    (h2 : ax.toNat < t.toNat) (hlt : lo.toNat < t.toNat) : ax.toNat < lo.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub] at h1
  have := ax.isLt
  have := t.isLt
  omega

private theorem tiny_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) {bx lo : BitVec 64} (hbx : bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (h : (bx &&& 0x7fffffffffffffff#64).toNat < lo.toNat) (hw : 2 ^ 52 ≤ lo.toNat) {lam : ℝ}
    (hlam : 0 < lam) (h1 : wordAbs lo.toNat ≤ 1 / 2 ^ 54) (h2 : wordAbs lo.toNat * lam ≤ 1 / 2 ^ 55) :
    F64.IsRound m (Real.exp (val x * lam)) (onePlus m x) := by
  rw [hbx, word64_abs_toNat] at h
  have hax : |val x| < wordAbs lo.toNat := (word_cmp hx hw).1 h
  exact onePlus_exp hm hx (hax.le.trans h1) hlam ((mul_le_mul_of_nonneg_right hax.le hlam.le).trans h2)

/-- The overflow of `e^(λx)`. -/
private theorem over_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) {bx t : BitVec 64} (hbx : bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hn : ¬ (0x7fffffffffffffff#64 : BitVec 64).toNat < bx.toNat)
    (h : ¬ (bx &&& 0x7fffffffffffffff#64).toNat < t.toNat) (hw : 2 ^ 52 ≤ t.toNat) {lam : ℝ}
    (hlam : 0 < lam) (ht : 1024 * Real.log 2 ≤ wordAbs t.toNat * lam) :
    F64.IsRound m (Real.exp (val x * lam)) (farVal m (farW bx)) := by
  have hs : bx.toNat < 2 ^ 63 := by
    rw [show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl] at hn; omega
  have hv := (side hx hbx hw rfl (not_lt.1 h)).1 hs
  rw [farVal_eq hm]
  unfold farW
  rw [ite_eq_right hn]
  refine isRound_over hm bx (two_pow_le_exp ?_)
  push_cast
  exact ht.trans (mul_le_mul_of_nonneg_right hv hlam.le)

/-- The underflow of `e^(λx)`. -/
private theorem under_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) {bx t : BitVec 64} (hbx : bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hn : (0x7fffffffffffffff#64 : BitVec 64).toNat < bx.toNat)
    (h : ¬ (bx &&& 0x7fffffffffffffff#64).toNat < t.toNat) (hw : 2 ^ 52 ≤ t.toNat) {lam : ℝ}
    (hlam : 0 < lam) (ht : 1074 * Real.log 2 < wordAbs t.toNat * lam) :
    F64.IsRound m (Real.exp (val x * lam)) (farVal m (farW bx)) := by
  have hs : 2 ^ 63 ≤ bx.toNat := by
    rw [show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl] at hn; omega
  have hv := (side hx hbx hw rfl (not_lt.1 h)).2 hs
  rw [farVal_eq hm]
  unfold farW
  rw [ite_eq_left hn]
  refine isRound_under hm bx (Real.exp_pos _) ?_
  have h1 := mul_le_mul_of_nonneg_right hv hlam.le
  have := exp_neg_lt (t := -(val x * lam)) (by linarith only [h1, ht])
  rwa [neg_neg] at this

/-- What `Mathri.AltDir64.anyMode` says of `d`, of the program `f` on `[lo, bound)`. -/
def Any (d : AltDir64) (lo bound : BitVec 64) (f : Fn1D) : Prop :=
  ∀ m : IR.Mode, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ x : Binary64,
    Fin64 x → ¬ alt64Cond lo x → alt64Cond bound x →
    f.runM m x = altNaN64 ∨ AltDirOK (d.special x) m (d.F.out (val x)) (f.runM m x)

/-- `withFar` on a program `f` that is right in the window of `d`. -/
theorem widen_any (d : AltDir64) {f : Fn1D} (hf : Any d d.lo d.bound f) (tp tn : BitVec 64) (lam : Erased ℝ)
    (hlam : 0 < lam.out)
    (hF : ∀ v, d.F.out v = Real.exp (v * lam.out))
    (hw : 2 ^ 52 ≤ d.lo.toNat ∧ d.lo.toNat < d.bound.toNat ∧ d.bound.toNat ≤ tp.toNat ∧
      d.bound.toNat ≤ tn.toNat)
    (hlo : wordAbs d.lo.toNat ≤ 1 / 2 ^ 54 ∧ wordAbs d.lo.toNat * lam.out ≤ 1 / 2 ^ 55)
    (htp : 1024 * Real.log 2 ≤ wordAbs tp.toNat * lam.out)
    (htn : 1074 * Real.log 2 < wordAbs tn.toNat * lam.out) :
    Any d 0#64 wEvery64 (withFar d.lo d.bound tp tn f) := by
  intro m hm x hx _ _
  obtain ⟨bx, hbx⟩ : ∃ bx : BitVec 64, bx = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) :=
    ⟨_, rfl⟩
  obtain ⟨w1, w2, w3, w4⟩ := hw
  have i1 := d.bound.isLt
  have i2 := tp.isLt
  have i3 := tn.isLt
  have i4 := (bx &&& 0x7fffffffffffffff#64).isLt
  have hfin : (bx &&& 0x7fffffffffffffff#64).toNat < wInf.toNat := by
    rw [hbx, word64_abs_toNat]; exact (fin_iff_abs x).1 hx
  rw [withFar_runM d.lo d.bound tp tn f m x bx hbx]
  dsimp only
  rw [ite_eq_left hfin]
  split_ifs with h hn h1 h2 h1 h2
  · refine hf m hm x hx ?_ ?_ <;> unfold alt64Cond <;> rw [← hbx] <;>
      rw [BitVec.toNat_sub, BitVec.toNat_sub] at h <;> omega
  · exact Or.inl rfl
  · refine Or.inr (.of <| .inl ?_)
    rw [hF]
    exact tiny_isRound hm hx hbx (below h1 h2 (w2.trans_le w4)) w1 hlam hlo.1 hlo.2
  · refine Or.inr (.of <| .inl ?_)
    rw [hF]
    exact under_isRound hm hx hbx hn h2 (by omega) hlam htn
  · exact Or.inl rfl
  · refine Or.inr (.of <| .inl ?_)
    rw [hF]
    exact tiny_isRound hm hx hbx (below h1 h2 (w2.trans_le w3)) w1 hlam hlo.1 hlo.2
  · refine Or.inr (.of <| .inl ?_)
    rw [hF]
    exact over_isRound hm hx hbx hn h2 (by omega) hlam htp

/-- **The entry on every finite `x`**: `d` in its window `[d.lo, d.bound)`, `farIR` outside it, when `d.F` is
`e^(λx)`, its rounding next to `0` is that of `1 + x`, and it overflows from `tp` up and underflows from `-tn`
down. -/
def widenFar (d : AltDir64) (tp tn : BitVec 64) (lam : Erased ℝ) (hlam : 0 < lam.out)
    (hF : ∀ v, d.F.out v = Real.exp (v * lam.out))
    (hw : 2 ^ 52 ≤ d.lo.toNat ∧ d.lo.toNat < d.bound.toNat ∧ d.bound.toNat ≤ tp.toNat ∧
      d.bound.toNat ≤ tn.toNat)
    (hlo : wordAbs d.lo.toNat ≤ 1 / 2 ^ 54 ∧ wordAbs d.lo.toNat * lam.out ≤ 1 / 2 ^ 55)
    (htp : 1024 * Real.log 2 ≤ wordAbs tp.toNat * lam.out)
    (htn : 1074 * Real.log 2 < wordAbs tn.toNat * lam.out) (theorem_ : String) : AltDir64 where
  func := d.func
  F := d.F
  alt := withFar d.lo d.bound tp tn d.alt
  lo := 0#64
  -- past `wInf` the program returns NaN (`withFar_nonfinite`)
  bound := wEvery64
  special := d.special
  anyMode := widen_any d d.anyMode tp tn lam hlam hF hw hlo htp htn
  spmd := d.spmd.map fun f =>
    ⟨withFar d.lo d.bound tp tn f.val, widen_any d f.property tp tn lam hlam hF hw hlo htp htn⟩
  theorem_ := theorem_

end Mathri.Exp2.DirEnds
