/-
The interval programs of the binary32 `cot`, `csc` and `sec` (`Mathri.Special.Cot.Kind`) for
`Mathri.TryIn`: in
every rounding mode the strict ends, cut from the word of a binary64 kernel (`Mathri.F32.cutFn`,
`Mathri.Special.Cot.F32.IN.AnyKer`), or NaN.

             |x|                with FMA                    without FMA
    [2^-12, 2^20)               the row kernels             the `CellPoly` kernel of `sinf`
    [2^20, 2^128)               the `CellPoly` kernel of `sinf`
    [2^-126, 2^-12)             `cot`, `csc`: `1/x` and its correction
    (0, 2^-128]                 `cot`, `csc`: `±[largest finite, ∞]`
    (0, 2^-12)                  `sec`: `[1, 1 + 2^-23]`

Every other `x` gives NaN: `±0`, `±∞`, NaN and, for `cot` and `csc`, `2^-128 < |x| < 2^-126`.
-/
module

public import Mathri.Special.Cot.F32.IN.AnyKer
import Mathri.Special.Cot.F32.IN.AnyTiny
public import Mathri.Special.F32.CutTry
public import Mathri.Special.Cot.Spec
public import Mathri.Special.Sec.Spec
public import Mathri.F32.EndsEx
import Mathri.Special.Cot.F32.CR.Huge
import Mathri.Special.Cot.F32.CR.Small
import Mathri.F32.CellWords
import Mathri.F32.Outer
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Decode
import Mathri.F32.InMin

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.IR Mathri.F32 Mathri.FastM FloatLib.Floats
open Mathri.Tgamma (nzero32)

/-! ## The programs -/

/-- `[2^-12, 2^20)`, `[2^20, 2^128)`, `[2^-12, 2^128)` and `[2^-126, 2^-12)`. -/
def rMid : Range := ⟨0x39800000, 0x49800000, 0⟩
def rBig : Range := ⟨0x49800000, 0x7f800000, 0⟩
def rAll : Range := ⟨0x39800000, 0x7f800000, 0⟩
def rTiny : Range := ⟨0x00800000, 0x39800000, 0⟩

/-- A kernel value within `2^12` of its last places of a binary32 gives NaN. -/
def wT : BitVec 32 := 0x1000#32

/-- The constant ends, in the context `[ux, x]`. -/
def constIR : Kind → Exp [.u32, .f32] (.tup [.f32, .f32])
  | .sec =>
    .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x397fffff#32))
      (endsWIR 0x3f800000#32 0x3f800001#32) nanEndsIR
  | _ =>
    .note (.rem "0 < |x| <= 2^-128: the function is past the largest finite float.") <|
    .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x00200000#32))
      (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0x7f7fffff#32 0x7f800000#32)
        (endsWIR 0xff800000#32 0xff7fffff#32)) nanEndsIR

/-- Below `2^-12`. -/
def lowIR (k : Kind) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  match k with
  | .sec => constIR .sec
  | _ => cutTryIR rTiny wT (kerTinyIR k) (constIR k)

/-- The program with FMA. -/
def anyFn (k : Kind) (name : String) : Fn1I :=
  cutFn rMid wT (kerFmaIR k) (cutTryIR rBig wT (kerPlainIR k) (lowIR k)) name

/-- The program without FMA. -/
def anyNfFn (k : Kind) (name : String) : Fn1I := cutFn rAll wT (kerPlainIR k) (lowIR k) name

/-! ## Their models -/

noncomputable def constF (k : Kind) (x : Binary32) : Binary32 × Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  match k with
  | .sec =>
    if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x397fffff#32).toNat then
      (ExecFloat.Binary.ofNatBits 0x3f800000, ExecFloat.Binary.ofNatBits 0x3f800001)
    else nanEnds
  | _ =>
    if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x00200000#32).toNat then
      if ux.toNat < (0x80000000#32).toNat then
        (ExecFloat.Binary.ofNatBits 0x7f7fffff, ExecFloat.Binary.ofNatBits 0x7f800000)
      else (ExecFloat.Binary.ofNatBits 0xff800000, ExecFloat.Binary.ofNatBits 0xff7fffff)
    else nanEnds

noncomputable def lowF (k : Kind) (m : IR.Mode) (x : Binary32) : Binary32 × Binary32 :=
  match k with
  | .sec => constF .sec x
  | _ => cutF rTiny wT (kerTiny k m) (constF k) x

private theorem constIR_evalM (k : Kind) (m : IR.Mode) (x : Binary32) :
    (constIR k).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        ((constF k x).1, (constF k x).2, ()) := by
  cases k <;> simp only [constIR, constF, Exp.evalM, Env.get, decide_eq_true_eq] <;> split_ifs <;> rfl

private theorem lowIR_evalM (k : Kind) (m : IR.Mode) (x : Binary32) :
    (lowIR k).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
        ((lowF k m x).1, (lowF k m x).2, ()) := by
  cases k
  · exact cutTryIR_evalM m rTiny wT (kerTinyIR_evalM .cot m) x (constIR_evalM .cot m x)
  · exact cutTryIR_evalM m rTiny wT (kerTinyIR_evalM .csc m) x (constIR_evalM .csc m x)
  · exact constIR_evalM .sec m x

theorem anyFn_runM (k : Kind) (name : String) (m : IR.Mode) (x : Binary32) :
    (anyFn k name).runM m x = cutF rMid wT (kerFma k m) (cutF rBig wT (kerPlain k m) (lowF k m)) x :=
  cutFn_runM m rMid wT (kerFmaIR_evalM k m) name x
    (cutTryIR_evalM m rBig wT (kerPlainIR_evalM k m) x (lowIR_evalM k m x))

theorem anyNfFn_runM (k : Kind) (name : String) (m : IR.Mode) (x : Binary32) :
    (anyNfFn k name).runM m x = cutF rAll wT (kerPlain k m) (lowF k m) x :=
  cutFn_runM m rAll wT (kerPlainIR_evalM k m) name x (lowIR_evalM k m x)

/-! ## Right or NaN -/

private theorem words : wordAbs32 0x00800000 = 1 / 2 ^ 126 ∧ wordAbs32 0x39800000 = 1 / 4096 ∧
    wordAbs32 0x49800000 = 1048576 ∧ wordAbs32 0x7f800000 = 2 ^ 128 := by
  unfold wordAbs32; norm_num

/-- A branch of a kernel within `KerOK` on its range. -/
private theorem cut_ok (k : Kind) {R : Range} (hR : R.ok) {K : Binary32 → Binary64}
    {els : Binary32 → Binary32 × Binary32} (hels : ∀ x, NaNOr (· ≠ 0) k.F x (els x))
    (hK : ∀ x : Binary32, Fin32 x → wordAbs32 R.lo ≤ |val x| → |val x| < wordAbs32 R.hi → val x ≠ 0 →
      KerOK (K x) (k.F (val x)))
    (h0 : 0 < wordAbs32 R.lo) (x : Binary32) : NaNOr (· ≠ 0) k.F x (cutF R wT K els x) := by
  refine cutF_spec hR (T := wT) (by decide) (by decide) (ε := 1 / 2 ^ 42) (by norm_num)
    (by rw [show wT.toNat = 4096 from rfl]; norm_num) (by norm_num) hels (fun y hy _ _ a b => ?_) x
  have n : val y ≠ 0 := abs_pos.1 (h0.trans_le a)
  obtain ⟨h1, h2, h3, h4⟩ := hK y hy a b n
  exact ⟨n, h1, h2, h3, h4⟩

/-- `cot` and `csc` are past the largest finite binary32 for `0 < v ≤ 2^-128`. -/
private theorem pole_big {k : Kind} (hk : k.odd = true) {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1 / 2 ^ 128) :
    maxR < k.F v := by
  have hv : v ≤ 1 / 4096 := h1.trans (by norm_num)
  have h2 : (2 : ℝ) ^ 128 ≤ 1 / v := by
    rw [le_div_iff₀ h0]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 128)
    have e : (2 : ℝ) ^ 128 * (1 / 2 ^ 128) = 1 := by norm_num
    linarith only [this, e]
  have hm : maxR < 2 ^ 128 - 1 := by rw [maxR, posMax_eq]; norm_num
  have h3 : v ^ 3 ≤ 1 := pow_le_one₀ h0.le (hv.trans (by norm_num))
  cases k
  · have h := (cot_small h0 hv).1
    rw [Real.cot_eq_cos_div_sin] at h
    change maxR < Real.cos v / Real.sin v
    linarith only [h, h2, hm, h3, hv]
  · have h := (csc_small h0 hv).1
    change maxR < 1 / Real.sin v
    linarith only [h, h2, hm, h0]
  · exact absurd hk (by decide)

private theorem const_pole {k : Kind} (hk : k.odd = true) (x : Binary32) : NaNOr (· ≠ 0) k.F x (constF k
    x) := by
  have hw := bits32_lt x
  have e : constF k x = constF .cot x := by cases k <;> first | rfl | exact absurd hk (by decide)
  rw [e]
  unfold constF
  dsimp only
  by_cases h : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 2147483647#32) - 1#32).toNat <
      (2097152#32).toNat
  case neg => rw [ite_eq_right h]; exact nanOr_nan _ _ _
  rw [ite_eq_left h]
  split_ifs with h'
  all_goals
    have hax : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤
        0x00200000 := by
      rw [BitVec.toNat_sub, word_abs_toNat _ hw] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    have hx : Fin32 x := fin_of_magword (by omega)
    have hv : |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) :=
      abs_val_sub (by omega)
    have h1 : (1 : ℝ) ≤ ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) := by exact_mod_cast hax.1
    have h2 : ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) ≤ 0x00200000 := by exact_mod_cast hax.2
    have hpos : 0 < |val x| := by
      rw [hv]; exact mul_pos (lt_of_lt_of_le one_pos h1) (zpow_pos (by norm_num) _)
    have hle : |val x| ≤ 1 / 2 ^ 128 := by
      rw [hv]
      refine (mul_le_mul_of_nonneg_right h2 (zpow_pos (by norm_num) _).le).trans (le_of_eq ?_)
      norm_num
    have hbig := pole_big (k := k) hk hpos hle
    refine Or.inr ⟨hx, abs_pos.1 hpos, ?_⟩
  · -- `x > 0`
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at h'
    have x0 : 0 ≤ val x := by
      rw [val_eq_wordVal hx hs]; unfold wordVal; split_ifs
      · positivity
      · unfold wordAbs32; positivity
    rw [abs_of_nonneg x0] at hbig
    have := huge_enclX hbig
    rwa [show tail2FM .nearest (F64.f64w wHuge) =
      (ExecFloat.Binary.ofNatBits 0x7f7fffff, ExecFloat.Binary.ofNatBits 0x7f800000, ()) by
        decide +kernel] at this
  · -- `x < 0`
    have x0 : val x < 0 := by
      rcases lt_trichotomy (val x) 0 with c | c | c
      · exact c
      · rw [c, abs_zero] at hpos; exact absurd hpos (lt_irrefl _)
      · obtain ⟨-, zb⟩ := word_pos hx c
        exact absurd (show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32).toNat by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]; exact lt_trans zb (by decide)) h'
    rw [abs_of_neg x0, k.F_neg, ite_eq_left hk] at hbig
    have := nhuge_enclX (v := k.F (val x)) (by linarith only [hbig])
    rwa [show tail2FM .nearest (F64.f64w wNHuge) =
      (ExecFloat.Binary.ofNatBits 0xff800000, ExecFloat.Binary.ofNatBits 0xff7fffff, ()) by
        decide +kernel] at this

private theorem const_sec (x : Binary32) : NaNOr (· ≠ 0) Kind.sec.F x (constF .sec x) := by
  have hw := bits32_lt x
  unfold constF
  dsimp only
  by_cases h : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 2147483647#32) - 1#32).toNat <
      (964689919#32).toNat
  case neg => rw [ite_eq_right h]; exact nanOr_nan _ _ _
  rw [ite_eq_left h]
  have hax : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 <
      0x39800000 := by
    rw [BitVec.toNat_sub, word_abs_toNat _ hw] at h
    simp only [BitVec.toNat_ofNat] at h
    omega
  have hx : Fin32 x := fin_of_magword (by omega)
  have hlt : |val x| < 1 / 4096 := by
    have := (word_cmp32 hx (c := 0x39800000) (by norm_num)).1 hax.2
    rwa [words.2.1] at this
  have hpos : 0 < |val x| := by
    by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
    · rw [abs_val_sub hs]
      refine mul_pos ?_ (zpow_pos (by norm_num) _)
      exact_mod_cast hax.1
    · have hc := word_cmp32 hx (c := 2 ^ 23) le_rfl
      have h0 : 0 < wordAbs32 (2 ^ 23) := by unfold wordAbs32; positivity
      rcases (not_lt.1 hs).eq_or_lt with e | e
      · rw [hc.2.1 e.symm]; exact h0
      · exact h0.trans (hc.2.2 e)
  have hs := sec_small hpos hlt.le
  rw [Real.cos_abs] at hs
  obtain ⟨c1, c2, -, -, -⟩ := wordVal_consts
  refine Or.inr ⟨hx, abs_pos.1 hpos, ?_⟩
  exact enclX_words (W := 0x3f800000) (by norm_num) (X := Kind.sec.F (val x)) (by rw [c1]; exact hs.1)
    (by
      change _ < wordVal 0x3f800001
      rw [c2]
      change 1 / Real.cos (val x) < _
      exact hs.2.trans (by norm_num)) false

private theorem low_ok (k : Kind) (m : IR.Mode) (x : Binary32) : NaNOr (· ≠ 0) k.F x (lowF k m x) := by
  have tiny : ∀ j : Kind, j.odd = true → NaNOr (· ≠ 0) j.F x (cutF rTiny wT (kerTiny j m) (constF j) x) := by
    intro j hj
    refine cut_ok j (by unfold Range.ok rTiny; norm_num) (const_pole hj) (fun y hy a b _ => ?_)
      (by change 0 < wordAbs32 0x00800000; rw [words.1]; positivity) x
    change wordAbs32 0x00800000 ≤ _ at a
    change _ < wordAbs32 0x39800000 at b
    rw [words.1] at a; rw [words.2.1] at b
    exact kerTiny_spec hj m hy a b
  cases k
  · exact tiny .cot rfl
  · exact tiny .csc rfl
  · exact const_sec x

private theorem big_ok (k : Kind) (m : IR.Mode) (x : Binary32) :
    NaNOr (· ≠ 0) k.F x (cutF rBig wT (kerPlain k m) (lowF k m) x) := by
  refine cut_ok k (by unfold Range.ok rBig; norm_num) (low_ok k m) (fun y hy a _ _ => ?_)
    (by change 0 < wordAbs32 0x49800000; rw [words.2.2.1]; positivity) x
  change wordAbs32 0x49800000 ≤ _ at a
  rw [words.2.2.1] at a
  exact kerPlain_spec k m hy (le_trans (by norm_num) a)

/-- **With FMA: right or NaN**, in every mode. -/
theorem anyFn_ok (k : Kind) (name : String) (m : IR.Mode) (x : Binary32) :
    NaNOr (· ≠ 0) k.F x ((anyFn k name).runM m x) := by
  rw [anyFn_runM]
  refine cut_ok k (by unfold Range.ok rMid; norm_num) (big_ok k m) (fun y hy a b _ => ?_)
    (by change 0 < wordAbs32 0x39800000; rw [words.2.1]; positivity) x
  change wordAbs32 0x39800000 ≤ _ at a
  change _ < wordAbs32 0x49800000 at b
  rw [words.2.1] at a; rw [words.2.2.1] at b
  exact kerFma_spec k m hy a b

/-- **Without FMA: right or NaN**, in every mode. -/
theorem anyNfFn_ok (k : Kind) (name : String) (m : IR.Mode) (x : Binary32) :
    NaNOr (· ≠ 0) k.F x ((anyNfFn k name).runM m x) := by
  rw [anyNfFn_runM]
  refine cut_ok k (by unfold Range.ok rAll; norm_num) (low_ok k m) (fun y hy a _ _ => ?_)
    (by change 0 < wordAbs32 0x39800000; rw [words.2.1]; positivity) x
  change wordAbs32 0x39800000 ≤ _ at a
  rw [words.2.1] at a
  exact kerPlain_spec k m hy a

/-! ## With the program of round-to-nearest behind -/

private theorem zeros : val zero32 = 0 ∧ val nzero32 = 0 := by
  constructor
  · obtain ⟨-, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [show zero32 = ExecFloat.Binary.ofNatBits 0 by decide +kernel, v, Rat.cast_zero]
  · obtain ⟨-, v⟩ := of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
    rw [show nzero32 = ExecFloat.Binary.ofNatBits 0x80000000 by decide +kernel, v, Rat.cast_zero]

/-- The promise of `cot` and `csc`, for a program that is right or NaN, with `f` where it is NaN. -/
theorem pole_orElse {F : ℝ → ℝ} {g f : Binary32 → Binary32 × Binary32} (hg : ∀ x, NaNOr (· ≠ 0) F x (g x))
    (hf : PoleSpec32In F f) : PoleSpec32In F (fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g
        x) := by
  have key : ∀ x, ¬(Fin32 x ∧ val x ≠ 0) → (if ExecFloat.Binary.isNaN (g x).1 then f x else g x) = f x := by
    intro x c
    rcases hg x with n | s
    · exact ite_eq_left n
    · exact (c ⟨s.1, s.2.1⟩).elim
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with n
    · exact h1 x hx h0
    · exact ((hg x).resolve_left n).2.2
  · dsimp only; rw [key _ fun c => c.2 zeros.1]; exact h2
  · dsimp only; rw [key _ fun c => c.2 zeros.2]; exact h3
  · dsimp only; rw [key x fun c => hx c.1]; exact h4 x hx

/-- The promise of `sec`, likewise. -/
theorem sec_orElse {g f : Binary32 → Binary32 × Binary32} (hg : ∀ x, NaNOr (· ≠ 0) Mathri.Special.Sec.secR
    x (g x))
    (hf : Mathri.Special.Sec.SecSpec32In f) :
    Mathri.Special.Sec.SecSpec32In (fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x) := by
  obtain ⟨h1, h2⟩ := hf
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with n
    · exact h1 x hx
    · exact ((hg x).resolve_left n).2.2
  · dsimp only
    rcases hg x with n | s
    · rw [ite_eq_left n]; exact h2 x hx
    · exact absurd s.1 hx

end Mathri.Special.Cot
