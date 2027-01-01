/-
The tiny and the large inputs of `asinhf` and the large ones of `acoshf` (docs/asinhf.md), in any rounding
mode: `x - x·2^-27` by one FMA below `2^-12`, and the kernels `lgM` and `lhM` of `Large.lean` from 8 and from
`2^22` up. Inputs of every magnitude are mostly tiny or above `2^22`, so `asinhf` computes both and selects one
(`asEnd`): a branch would be mispredicted every other time.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Large
public import Mathri.Log.F32.CR.LK.Fn
public import Mathri.F32.TinyFma
public import Mathri.F32.Word
public import Mathri.F64.Word
import Mathri.Asinh.F32.CR.CellPoly.Tiny
import Mathri.Asinh.F32.CR.Tab.Cell
import Mathri.Asinh.HalfReal
import Mathri.Log.F32.CR.LK.Spec
import Mathri.F64.Scale
import Mathri.F64.Mode
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Dual
import Mathri.F32.InMin
import Mathri.F32.Ops
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (lkHiM wBr lkHiIR slowIR slowIR_evalM isRound_of_eq
  isRound_of_bracket bracketIR bracketIR_evalM)

/-- The words of `log`. -/
abbrev lgW := Mathri.Log.F32.CR.LK.Data.W

section
variable (m : Mode)

/-- `-2^-27`. -/
def wTs : Nat := 0xb2000000

/-- The bracket of a kernel `r` at `|x|`, both ends with the sign of `x`: `g` of the rounding, or `f`. -/
def asBr (r : Binary64) (f : Binary32) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if rndM m (a64Sgn r (extM m x)) = rndM m (a64Sgn (lkHiM m r) (extM m x)) then
    g (rndM m (a64Sgn r (extM m x)))
  else f

/-- From 8 to `2^22` the kernel `lgM`; below `2^-12` and from `2^22` up, with no branch between them,
`x - x·2^-27`, and the kernel `lhM`, whose value does not count for a tiny input; `f` on the zeros, the
infinities and NaN. -/
def asEnd (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let ax := F32.wordOf x &&& 0x7fffffff#32
  if (ax - 0x41000000#32).toNat < (0x09800000#32).toNat then
    asBr m (lgM m lgW false (extM m (ExecFloat.Binary.ofNatBits ax.toNat))) (f x) id x
  else if (ax - 1#32).toNat < (0x7f7fffff#32).toNat then
    asBr m (lhM m lgW (ExecFloat.Binary.ofNatBits (absW (extM m x)).toNat)) (f x)
      (fun y => if ax.toNat < (0x39800000#32).toNat then F32.tinyF m (ExecFloat.Binary.ofNatBits wTs) x
        else y) x
  else f x

end

/-- `r` with the sign of `x`. -/
def flipIR {Γ : List Ty} (r x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 r) (.and (.bits64 x) (.word wSgn64)))

/-- The program, in the context `[ax, ux, x]`. -/
def asEndIR (slow : String) (f : Fn1) : Exp [.u32, .u32, .f32] .f32 :=
  .ite (.ult (.isub (v# 0) (.word 0x41000000#32)) (.word 0x09800000#32))
    (.note (.rem "\n8 <= |x| < 2^22: the logarithm of 2|x| and a correction; the bracket is r,") <|
     .note (.rem "r + 2^-38, both with the sign of x") <|
     .let_ "r" (lgIR lgW false (.ext (.ofBits (v# 0))))
     -- [xd, r, ax, ux, x]
     (.let_ "xd" (.ext (v# 3))
     (.let_ "y" (.rnd (flipIR (v# 1) (v# 0)))
     (.ite (.expect (.eq (.bits (v# 0)) (.bits (.rnd (flipIR (.add64 (v# 2) (.f64 wBr)) (v# 1))))) true)
       (v# 0) (slowIR slow f (v# 5))))))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.note (.rem "\nBelow 2^-12 and from 2^22 up, with no branch between them: x - x*2^-27, and") <|
     .note (.rem "the logarithm of 2|x|, which does not count for a tiny input") <|
     .let_ "xd" (.ext (v# 2))
     -- [r, xd, ax, ux, x]
     (.let_ "r" (lhIR lgW (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
     (.let_ "y" (.rnd (flipIR (v# 0) (v# 1)))
     -- [y, r, xd, ax, ux, x]
     (.ite (.expect (.eq (.bits (v# 0)) (.bits (.rnd (flipIR (.add64 (v# 1) (.f64 wBr)) (v# 2))))) true)
       (.let_ "s" (.fma (v# 5) (.f32 wTs) (v# 5))
         (.ite (.ult (v# 4) (.word 0x39800000#32)) (v# 0) (v# 1)))
       (slowIR slow f (v# 5))))))
    (.note (.rem "0, infinity and NaN") (slowIR slow f (v# 2))))

/-- **The program in the mode `m` is the model.** -/
theorem asEndIR_evalM (m : Mode) (slow : String) (f : Fn1) (x : Binary32) :
    (asEndIR slow f).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (F32.wordOf x &&& 0x7fffffff#32) (.cons (F32.wordOf x) (.cons x .nil))) =
      asEnd m (f.runM m) x := by
  have e : ∀ y z : Binary32, (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) ↔ y = z := by
    intro y z
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt y),
      Nat.mod_eq_of_lt (F32.bits32_lt z)] at h'
    rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h', ExecFloat.Binary.ofNatBits_toNatBits]
  simp only [asEndIR, flipIR, Exp.evalM, Env.get, lgIR_evalM, lhIR_evalM, slowIR_evalM, decide_eq_true_eq, e]
  rfl

/-! ## The roundings -/

/-- **The tiny inputs** of `arsinh`. -/
theorem asinh_tiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (Real.arsinh (F32.val x)) (F32.tinyF m (ExecFloat.Binary.ofNatBits wTs) x) := by
  have hv := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 h1
  rw [show F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 by unfold F32.wordAbs32; norm_num] at hv
  have hT := cpTiny_asinh m hx h0 hv
  by_cases h2 : 2 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31
  · have hl := F32.abs_ge_word hx (k := 2) (by norm_num) h2
    obtain ⟨cf, cv⟩ : F32.Fin32 (ExecFloat.Binary.ofNatBits wTs : Binary32) ∧
        F32.val (ExecFloat.Binary.ofNatBits wTs : Binary32) = -(1 / 2 ^ 27) := by
      have := F32.of_decodes (w := wTs) (q := -(1 / 2 ^ 27)) (by decide +kernel); simpa using this
    obtain ⟨wf, wv⟩ := cpWTinyAs
    obtain ⟨yf, yv⟩ := F32.mul_short_exact m hx wf (C := 2 ^ 27 - 1) (e := -27)
      (by rw [wv]; norm_num) (by norm_num) (by norm_num) (by rw [wv]; norm_num [abs_le])
      (hv.trans (by norm_num))
    have hy : |val (mul64M m (extM m x) (f64w wTinyAs))| = |F32.val x| * (1 - 1 / 2 ^ 27) := by
      rw [yv, wv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 27)]
    refine F32.isRound_fma m hx cf yf (by rw [yv, wv, cv]; ring) ?_ ?_ hT
    · rw [hy]
      push_cast at hl
      have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
      generalize (2 : ℝ) ^ (-149 : ℤ) = q at hl hp ⊢
      linarith only [hl, hp]
    · rw [hy]; linarith only [hv, abs_nonneg (F32.val x)]
  -- the least subnormals, whose result can be 0
  · have hw := F32.bits32_lt x
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 :=
      fun h => h0 ((F32.val_word_sign x hx).2.2.2 h)
    have hx' : x = ExecFloat.Binary.ofNatBits 1 ∨ x = ExecFloat.Binary.ofNatBits 0x80000001 := by
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
      · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
      · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    have e : F32.tinyF m (ExecFloat.Binary.ofNatBits wTs) x = rndM m (mul64M m (extM m x) (f64w wTinyAs)) := by
      rcases hx' with rfl | rfl <;> cases m <;>
        float_decide [F32.tinyF, wTs, rndM, mul64M, extM, f64w, wTinyAs]
    rw [e]; exact hT

/-- `arsinh` and `arcosh` from 8 up are at least 1. -/
private theorem log8 {t : ℝ} (h : 8 ≤ t) : 1 ≤ Real.log t := by
  rw [Real.le_log_iff_exp_le (by linarith only [h])]
  have := Real.exp_one_lt_d9
  linarith only [this, h]

/-- **The bracket**: `g` of the rounding of `arsinh x`, for a kernel `r` whose ends enclose `arsinh |x|`. -/
private theorem asBr_isRound (m : Mode) {r : Binary64} {f : Binary32} {x : Binary32} (hx : F32.Fin32 x)
    (h8 : 0x41000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hf : F32.IsRound m (Real.arsinh (F32.val x)) f)
    (he : Fin64 r ∧ Fin64 (lkHiM m r) ∧ val r ≤ Real.arsinh |F32.val x| ∧
      Real.arsinh |F32.val x| ≤ val (lkHiM m r) ∧ 1 / 2 ≤ val r ∧ val (lkHiM m r) ≤ 200) :
    F32.IsRound m (Real.arsinh (F32.val x)) (asBr m r f id x) := by
  obtain ⟨fr, fh, lo, hi, hh, h200⟩ := he
  unfold asBr
  split_ifs with hq
  swap
  · exact hf
  have hs := sign_word (extM_spec m hx).1 (by rw [word_ext m hx (by omega)]; omega)
  rw [(extM_spec m hx).2] at hs
  have b127 : (200 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have p149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 := by
    rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
  rw [sp64_sgn, sp64_sgn] at hq
  rw [sp64_sgn, id]
  have ar : |val r| ≤ 2 ^ (127 : ℤ) := by
    rw [abs_of_pos (by linarith only [hh])]; linarith only [lo, hi, h200, b127]
  have ah : |val (lkHiM m r)| ≤ 2 ^ (127 : ℤ) := by
    rw [abs_of_pos (by linarith only [hh, lo, hi])]; linarith only [h200, b127]
  have hz : (2 : ℝ) ^ (-149 : ℤ) ≤ |val r| := by
    rw [abs_of_pos (by linarith only [hh])]; exact p149.trans hh
  split_ifs at hq ⊢ with hn
  · have hv : 0 < F32.val x := hs.1 hn
    rw [abs_of_pos hv] at lo hi
    exact isRound_of_eq m fr fh (.inl ⟨lo, hi⟩) ar ah hz hq
  · have hv : F32.val x < 0 := hs.2 (not_lt.1 hn)
    rw [abs_of_neg hv, Real.arsinh_neg] at lo hi
    refine isRound_of_eq m (neg_fin fr) (neg_fin fh) (.inr ?_) ?_ ?_ ?_ hq
    · rw [val_neg fr, val_neg fh]; constructor <;> linarith only [lo, hi]
    · rw [val_neg fr, abs_neg]; exact ar
    · rw [val_neg fh, abs_neg]; exact ah
    · rw [val_neg fr, abs_neg]; exact hz

private theorem ge_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : F32.wordAbs32 c ≤ |F32.val x| := by
  obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx hc
  rcases h.eq_or_lt with h | h
  · exact (c2 h.symm).ge
  · exact (c3 h).le

/-- **`arsinh` outside the cells and Taylor's polynomial**, where `f` rounds correctly. -/
theorem asEnd_isRound (m : Mode) {f : Binary32 → Binary32} {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) (hf : F32.IsRound m (Real.arsinh (F32.val x)) (f x))
    (ho : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 ∨
      0x41000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    F32.IsRound m (Real.arsinh (F32.val x)) (asEnd m f x) := by
  have ha := F32.ax_toNat x
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have i1 : ((F32.wordOf x &&& 0x7fffffff#32) - 0x41000000#32).toNat < (0x09800000#32).toNat ↔
      0x41000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4a800000 := by
    rw [BitVec.toNat_sub, ha, show (0x41000000#32).toNat = 0x41000000 from rfl,
      show (0x09800000#32).toNat = 0x09800000 from rfl]
    omega
  have i2 : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 := by rw [ha]; rfl
  unfold asEnd
  dsimp only
  simp only [i1, i2]
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_right (by omega)]
    simp only [h2, ite_true]
    split_ifs
    · unfold asBr
      split_ifs
      · exact asinh_tiny m hx h0 h2
      · exact hf
    · exact hf
  have h8 : 0x41000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have ex : (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) =
      ExecFloat.Binary.abs x := by
    rw [ha, ← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits]
  simp only [h2, ite_false, ex]
  have hax := F32.abs_fin hx
  have hav := F32.val_abs hx
  obtain ⟨fX, vX⟩ := extM_spec m hax
  have hv8 := ge_word hx (by norm_num) h8
  rw [show F32.wordAbs32 0x41000000 = 8 by unfold F32.wordAbs32; norm_num] at hv8
  have vX' : val (extM m (ExecFloat.Binary.abs x)) = |F32.val x| := by rw [vX, hav]
  have p0 : 0 < |F32.val x| := by linarith only [hv8]
  have hg := arsinh_large p0
  have hg1 : 1 ≤ Real.arsinh |F32.val x| := by
    have e1 : Real.log |F32.val x| ≤ Real.arsinh |F32.val x| := by
      unfold Real.arsinh
      exact Real.log_le_log p0 (by linarith only [Real.sqrt_nonneg (1 + |F32.val x| ^ 2)])
    exact (log8 hv8).trans e1
  split_ifs with h3 h4
  · exact asBr_isRound m hx h8 hf (lg_ends m Mathri.Log.F32.CR.LK.Data.ok false fX hax vX
      (by rw [vX']; exact hv8) (by rw [vX']; simpa only [Bool.false_eq_true, ite_false] using hg) hg1)
  · have hv22 := ge_word hx (by norm_num) (show 0x4a800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega)
    rw [show F32.wordAbs32 0x4a800000 = 2 ^ 22 by unfold F32.wordAbs32; norm_num] at hv22
    obtain ⟨fY, vY⟩ := extM_spec m hx
    obtain ⟨fa, -, a1, a2⟩ := sp64_abs fY (by rw [word_ext m hx (by omega)]; omega)
    have va : val (ExecFloat.Binary.ofNatBits (absW (extM m x)).toNat : Binary64) = |F32.val x| := by
      rw [← vY]; exact a1.trans a2.symm
    exact asBr_isRound m hx h8 hf (lh_ends m Mathri.Log.F32.CR.LK.Data.ok fa hax (va.trans hav.symm)
      (by rw [va]; exact hv22) (by rw [va]; exact hg) hg1)
  · exact hf

/-- On the zeros, the infinities and NaN `asEnd` is `f`. -/
theorem asEnd_else (m : Mode) (f : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ F32.val x ≠ 0)) : asEnd m f x = f x := by
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have key : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 →
      False := fun h1 h2 => h (by
    have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    exact ⟨hx, (F32.val_word_sign x hx).2.2.1 (by omega)⟩)
  unfold asEnd
  dsimp only
  rw [ite_eq_right fun h1 => ?_, ite_eq_right fun h1 => ?_]
  · rw [BitVec.toNat_sub, F32.ax_toNat, show (1#32).toNat = 1 from rfl,
      show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl] at h1
    exact key (by omega) (by omega)
  · rw [BitVec.toNat_sub, F32.ax_toNat, show (0x41000000#32).toNat = 0x41000000 from rfl,
      show (0x09800000#32).toNat = 0x09800000 from rfl] at h1
    exact key (by omega) (by omega)

/-! ## `arcosh` -/

/-- `acoshf` from 8 up: the kernel with its bracket; `f` elsewhere. -/
def acEnd (m : Mode) (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (F32.wordOf x - 0x41000000#32).toNat < (0x3e800000#32).toNat then
    let r := lgM m lgW true (extM m x)
    if rndM m r < rndM m (lkHiM m r) then f x else rndM m r
  else f x

/-- The program, in the context `[ux, x]`. -/
def acEndIR (slow : String) (f : Fn1) : Exp [.u32, .f32] .f32 :=
  .ite (.expect (.ult (.isub (v# 0) (.word 0x41000000#32)) (.word 0x3e800000#32)) true)
    (.note (.rem "\nFrom 8 up: the logarithm, a lower bound of arcosh x by at most 2^-38") <|
      bracketIR (lgIR lgW true (.ext (v# 1))) lkHiIR (slowIR slow f (v# 3)))
    (.note (.rem "x <= 1, infinity and NaN") (slowIR slow f (v# 1)))

/-- **The program in the mode `m` is the model.** -/
theorem acEndIR_evalM (m : Mode) (slow : String) (f : Fn1) (x : Binary32) :
    (acEndIR slow f).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (F32.wordOf x) (.cons x .nil)) = acEnd m (f.runM m) x := by
  have hb := bracketIR_evalM m (Γ := [.u32, .f32]) (r := lgIR lgW true (.ext (v# 1))) (h := lkHiIR)
    (slow := slowIR slow f (v# 3)) (ρ := .cons (F32.wordOf x) (.cons x .nil))
    (lgIR_evalM m lgW true _ _) rfl (slowIR_evalM m slow f _ _)
  simp only [acEndIR, Exp.evalM, Env.get, hb, slowIR_evalM, decide_eq_true_eq]
  rfl

private theorem large_word {x : Binary32}
    (h1 : (F32.wordOf x - 0x41000000#32).toNat < (0x3e800000#32).toNat) :
    0x41000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  have hw := F32.bits32_lt x
  have e : (F32.wordOf x).toNat = ExecFloat.Binary.toNatBits x :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hw)
  rw [BitVec.toNat_sub, e, show (0x41000000#32).toNat = 0x41000000 from rfl,
    show (0x3e800000#32).toNat = 0x3e800000 from rfl] at h1
  omega

/-- **`arcosh` from 8 up**, where `f` rounds correctly. -/
theorem acEnd_isRound (m : Mode) {f : Binary32 → Binary32} {x : Binary32}
    (hf : F32.IsRound m (Real.arcosh (F32.val x)) (f x)) :
    F32.IsRound m (Real.arcosh (F32.val x)) (acEnd m f x) := by
  unfold acEnd
  dsimp only
  split_ifs with h1 hq
  · exact hf
  · have h1' := large_word h1
    have hn : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x := by omega
    have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    have h0 := (F32.val_word_sign x hx).1 (by omega)
    have hv8 : 8 ≤ F32.val x := by
      have hc := F32.word_cmp32 hx (c := 0x41000000) (by norm_num)
      rw [show F32.wordAbs32 0x41000000 = 8 by unfold F32.wordAbs32; norm_num, abs_of_nonneg h0, hn] at hc
      rcases h1'.1.eq_or_lt with h | h
      · exact (hc.2.1 h.symm).ge
      · exact (hc.2.2 h).le
    obtain ⟨fX, vX⟩ := extM_spec m hx
    have hg := arcosh_large (x := F32.val x) (by linarith only [hv8])
    have hg1 : 1 ≤ Real.arcosh (F32.val x) := by
      have e1 : Real.log (F32.val x) ≤ Real.arcosh (F32.val x) := by
        unfold Real.arcosh
        exact Real.log_le_log (by linarith only [hv8])
          (by linarith only [Real.sqrt_nonneg (F32.val x ^ 2 - 1)])
      exact (log8 hv8).trans e1
    obtain ⟨fr, fh, lo, hi, hh, h200⟩ := lg_ends m Mathri.Log.F32.CR.LK.Data.ok true fX hx vX
      (by rw [vX]; exact hv8) (g := Real.arcosh (F32.val x))
      (by rw [vX]; simpa only [ite_true] using hg) hg1
    have b127 : (200 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    have p149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 := by
      rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
    refine isRound_of_bracket m fr fh lo hi ?_ ?_ (Or.inr (p149.trans (hh.trans (lo.trans hi)))) hq
    · rw [abs_of_pos (by linarith only [hh])]; linarith only [lo, hi, h200, b127]
    · rw [abs_of_pos (by linarith only [hh, lo, hi])]; linarith only [h200, b127]
  · exact hf

/-- Below 8, at the infinities and NaN `acEnd` is `f`. -/
theorem acEnd_else (m : Mode) (f : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ 1 < F32.val x)) : acEnd m f x = f x := by
  unfold acEnd
  refine ite_eq_right fun h1 => h ?_
  have h1' := large_word h1
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  have h0 := (F32.val_word_sign x hx).1 (by omega)
  have hc := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.2 (by omega)
  rw [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num, abs_of_nonneg h0] at hc
  exact ⟨hx, hc⟩

end Mathri.Asinh.Tab
