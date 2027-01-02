/-
`mathri_rerff_in` of the caller's rounding mode (`Mathri.TryIn`): in every mode its ends are right or NaN, and
then the program of round-to-nearest takes the argument. For `2^-126 ≤ |x| < 31/8` the ends are cut from the
word of `1/K`, `K` the any-mode binary64 kernel of `mathri_erff_cr` (`Mathri.Erf.sgn_specG`), within `2^-42`
(`Mathri.Special.F32.cutFn`); below `1858553·2^-149` the result overflows and from `31/8` on it is within
`2^-24` of `±1`, and the ends are constant words. No axiom: one input in `2^16` runs the program of
round-to-nearest for the test, as do `±0`, `±∞`, NaN and the `x` with `1858553·2^-149 ≤ |x| < 2^-126`. The
program with FMA and the one without differ in the Horner scheme of `K`.
-/
module

public import Mathri.Special.F32.CutWords
public import Mathri.Special.Rerf.Promise
public import Mathri.Erf.F32.Data
public import Mathri.Erf.F32.FmaFn
import Mathri.Special.Rerf.Real
import Mathri.Special.Sech.F32.IN.Spec
import Mathri.Erf.F32.CR.Spec
import Mathri.Erf.F32.HornerFma
import Mathri.F64.ModeDiv
import Mathri.F64.Err
import Mathri.F32.InMin
import Mathri.F32.Sign
import Mathri.F32.CellWords
import Mathri.F32.Outer
import Mathri.F32.Decode
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.Rerf.F32.IN.AnyMode

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Erf FloatLib.Floats
open Mathri.F32 (NaNOr nanEnds nanEndsIR cutTryIR cutF cutFn wordsIR wordsF wordF wordsIR_evalM wordsF_spec EnclX)
open FloatLib.Numerics (erf erf_pos)
open Mathri.Tgamma (nzero32)

set_option exponentiation.threshold 2000

def wOne64 : ℕ := 0x3ff0000000000000

/-! ## The kernels -/

/-- `1/K` with the kernel `k` of `erf`. -/
noncomputable def kerF (k : IR.Mode → BitVec 32 → Binary64) (m : IR.Mode) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.div (f64w wOne64) (k m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) m

/-- The program of `1/K`, in the context `[ux, x]`. -/
def kerIR (sgn : Exp [.u32, .u32, .f32] .f64) : Exp [.u32, .f32] .f64 :=
  .note (.rem "rerf x = 1/erf(x).") <| .div64 (.f64 wOne64) (.let_ "ux" (.bits (v# 1)) sgn)

/-- The test's bound, in the last places: `2^12`. -/
def wT : BitVec 32 := 4096#32

def mainR : Range := ⟨0x00800000, 0x40780000, 0⟩

/-- `mathri_rerff_in` of the caller's mode. -/
def anyFn (sgn : Exp [.u32, .u32, .f32] .f64) : Fn1I :=
  cutFn mainR wT (kerIR sgn)
    (wordsIR 1 0x001c5bf9 0x7f7fffff#32 0x7f800000#32 0xff800000#32 0xff7fffff#32
      (wordsIR 0x40780000 0x7f800000 0x3f800000#32 0x3f800001#32 0xbf800001#32 0xbf800000#32 nanEndsIR))
    "mathri_rerff_in"

/-! ## The ends -/

private theorem r_ok : mainR.ok := by unfold Range.ok mainR; norm_num

private theorem r_lo : F32.wordAbs32 mainR.lo = 1 / 2 ^ 126 := by unfold F32.wordAbs32 mainR; norm_num

private theorem r_hi : F32.wordAbs32 mainR.hi = 31 / 8 := by unfold F32.wordAbs32 mainR; norm_num

private theorem rerf_le {a : ℝ} (h : 1 / 2 ^ 126 ≤ a) : rerf a ≤ 2 ^ 127 := by
  have h0 : (0 : ℝ) < 1 / 2 ^ 126 := by positivity
  refine (rerf_anti h0 h).trans ?_
  have hs := (abs_le.1 (rerf_small (a := 1 / 2 ^ 126) h0 (by norm_num) rfl)).1
  have p := rerf_pos h0
  have c : (7982422502469483 : ℝ) / 2 ^ 53 / (1 / 2 ^ 126) ≤ 2 ^ 126 := by norm_num
  have e : (2 : ℝ) ^ 127 = 2 * 2 ^ 126 := by norm_num
  linarith only [hs, p, c, e]

/-- The kernel's error at a finite `x` of the main range. -/
private theorem ker_near {k : IR.Mode → BitVec 32 → Binary64} {m : IR.Mode} {x : Binary32}
    (h0 : F32.val x ≠ 0) (lo : 1 / 2 ^ 126 ≤ |F32.val x|)
    (hk : Fin64 (k m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (k m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - erf (F32.val x)| ≤
        erfB * |erf (F32.val x)|) :
    (2 : ℝ) ^ (-120 : ℤ) ≤ |rerf (F32.val x)| ∧ |rerf (F32.val x)| ≤ 2 ^ (127 : ℤ) ∧
      Fin64 (kerF k m x) ∧ |val (kerF k m x) - rerf (F32.val x)| ≤ 1 / 2 ^ 42 * |rerf (F32.val x)| := by
  obtain ⟨kf, ke⟩ := hk
  have hb : ((erfB : ℚ) : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; rfl
  rw [hb] at ke
  set X := F32.val x with hX
  set K := k m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with hK
  have A0 : 0 < |X| := abs_pos.2 h0
  have e0 : erf X ≠ 0 := by
    have hp := erf_pos A0
    intro c
    rcases abs_choice X with a | a
    · rw [a, c] at hp; exact lt_irrefl _ hp
    · rw [a, FloatLib.Numerics.erf_neg, c, neg_zero] at hp; exact lt_irrefl _ hp
  have hab : |rerf X| = rerf |X| := abs_rerf X
  have h1 : 1 ≤ |rerf X| := by rw [hab]; exact (one_lt_rerf A0).le
  have h2 : |rerf X| ≤ 2 ^ 127 := by rw [hab]; exact rerf_le lo
  obtain ⟨K0, hn, -⟩ := quot_near (N := 1) e0 ke (by norm_num)
  change |1 / val K - rerf X| ≤ 21 / 16 * (1 / 2 ^ 50) * |rerf X| at hn
  have n := abs_nonneg (rerf X)
  have n1 := mul_le_mul_of_nonneg_right (by norm_num : (21 : ℝ) / 16 * (1 / 2 ^ 50) ≤ 1 / 2) n
  have a1 := abs_sub_abs_le_abs_sub (rerf X) (1 / val K)
  rw [abs_sub_comm (rerf X)] at a1
  have a2 := abs_sub_abs_le_abs_sub (1 / val K) (rerf X)
  have l1 : |rerf X| / 2 ≤ |1 / val K| := by linarith only [a1, hn, n1]
  have u1 : |1 / val K| ≤ 2 * |rerf X| := by linarith only [a2, hn, n1, n]
  have one : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
    obtain ⟨o1, o2⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    exact ⟨o1, o2.trans (by push_cast; norm_num)⟩
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val (f64w wOne64) / val K| := by
    rw [one.2]
    refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)) l1)
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1)) (by norm_num)
  have hhi : |val (f64w wOne64) / val K| ≤ 2 ^ (1023 : ℤ) := by
    rw [one.2]
    refine u1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_)
    rw [show (2 : ℝ) * 2 ^ 127 = 2 ^ (128 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨qf, qe⟩ := divM_relErr (m := m) one.1 kf K0 hlo hhi
  rw [one.2] at qe
  refine ⟨le_trans (by rw [zpow_neg]; exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by norm_num))) h1,
    h2.trans (by norm_num), qf, ?_⟩
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rw [hu] at qe
  have t := abs_sub_le (val (kerF k m x)) (1 / val K) (rerf X)
  have q' : |val (kerF k m x) - 1 / val K| ≤ 1 / 2 ^ 52 * (2 * |rerf X|) :=
    qe.trans (mul_le_mul_of_nonneg_left u1 (by norm_num))
  have n2 := mul_le_mul_of_nonneg_right
    (by norm_num : (2 : ℝ) / 2 ^ 52 + 21 / 16 * (1 / 2 ^ 50) ≤ 1 / 2 ^ 42) n
  linarith only [t, q', hn, n2]

private theorem over_spec (x : Binary32) (els : Binary32 → Binary32 × Binary32)
    (hels : ∀ x, NaNOr (fun v => v ≠ 0) rerf x (els x)) :
    NaNOr (fun v => v ≠ 0) rerf x
      (wordsF 1 0x001c5bf9 0x7f7fffff#32 0x7f800000#32 0xff800000#32 0xff7fffff#32 els x) := by
  refine wordsF_spec (by norm_num) (by norm_num) hels (fun x hx h1 h2 => ?_) x
  have h0 : F32.val x ≠ 0 := fun h => by have := F32.word_zero hx h; omega
  have ha : |F32.val x| ≤ 1858552 / 2 ^ 149 := by
    rw [F32.abs_val_sub (by omega)]
    have h3 : ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) ≤ 1858552 := by
      exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 1858552)
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num, mul_one_div]
    exact div_le_div_of_nonneg_right h3 (by positivity)
  have hb := rerf_big (abs_pos.2 h0) ha
  have hm : (2 : ℝ) ^ 128 - 2 ^ 103 ≤ 2 ^ 128 := by norm_num
  have hw := F32.bits32_lt x
  obtain ⟨sp, sm, -, -⟩ := F32.val_word_sign x hx
  refine ⟨h0, fun h => ?_, fun h => ?_⟩
  · rw [abs_of_nonneg (sp h)] at hb
    exact Mathri.Special.Sech.enclX_max (hm.trans hb.le)
  · rw [abs_of_nonpos (sm (not_lt.1 h)), rerf_neg] at hb
    exact Mathri.Special.Sech.enclX_nmax (by linarith only [hm, hb])

private theorem far_spec (x : Binary32) : NaNOr (fun v => v ≠ 0) rerf x
    (wordsF 0x40780000 0x7f800000 0x3f800000#32 0x3f800001#32 0xbf800001#32 0xbf800000#32
      (fun _ => nanEnds) x) := by
  refine wordsF_spec (by norm_num) le_rfl (fun x => Mathri.F32.nanOr_nan _ _ x) (fun x hx h1 _ => ?_) x
  have hc := F32.word_cmp32 hx (c := 0x40780000) (by norm_num)
  have hv : F32.wordAbs32 0x40780000 = 31 / 8 := by unfold F32.wordAbs32; norm_num
  rw [hv] at hc
  have ha : 31 / 8 ≤ |F32.val x| := by
    rcases h1.eq_or_lt with e | e
    · exact (hc.2.1 e.symm).ge
    · exact (hc.2.2 e).le
  have h0 : F32.val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) ha)
  obtain ⟨b1, b2⟩ := rerf_far ha
  obtain ⟨c1, c2, -, -, -⟩ := F32.wordVal_consts
  have key := F32.enclX_words (W := 0x3f800000) (by norm_num) (X := rerf |F32.val x|) (by rw [c1]; exact b1)
    (by rw [c2]; exact lt_trans b2 (by norm_num))
  obtain ⟨sp, sm, -, -⟩ := F32.val_word_sign x hx
  refine ⟨h0, fun h => ?_, fun h => ?_⟩
  · rw [abs_of_nonneg (sp h)] at key
    exact key false
  · have e : rerf (F32.val x) = -rerf |F32.val x| := by
      rw [abs_of_nonpos (sm (not_lt.1 h)), rerf_neg, neg_neg]
    rw [e]; exact key true

/-- **Right or NaN**, for a kernel `k` of `erf` within `erfB`. -/
theorem anyFn_spec (m : IR.Mode) {sgn : Exp [.u32, .u32, .f32] .f64} {k : IR.Mode → BitVec 32 → Binary64}
    (hs : ∀ v ux x, sgn.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons v (.cons ux (.cons x .nil))) = k m v)
    (hk : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig →
      Fin64 (k m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
        |val (k m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - erf (F32.val x)| ≤
          erfB * |erf (F32.val x)|)
    (x : Binary32) : NaNOr (fun v => v ≠ 0) rerf x ((anyFn sgn).runM m x) := by
  set e2 := wordsF 0x40780000 0x7f800000 0x3f800000#32 0x3f800001#32 0xbf800001#32 0xbf800000#32
    (fun _ => nanEnds) with he2
  set e1 := wordsF 1 0x001c5bf9 0x7f7fffff#32 0x7f800000#32 0xff800000#32 0xff7fffff#32 e2 with he1
  have s1 : ∀ x, NaNOr (fun v => v ≠ 0) rerf x (e1 x) := fun x => over_spec x e2 far_spec
  have e : (anyFn sgn).runM m x = cutF mainR wT (kerF k m) e1 x := by
    refine Mathri.F32.cutFn_runM m mainR wT (K := kerF k m) (fun _ _ => ?_) (elsF := e1) _ x ?_
    swap
    · exact wordsIR_evalM m _ _ _ _ _ _ x (wordsIR_evalM m _ _ _ _ _ _ x
        (elsF := fun _ => nanEnds) (Mathri.F32.nanEndsIR_evalM m _ _))
    unfold kerF kerIR
    simp only [Exp.evalM, Env.get, hs]
  rw [e]
  refine Mathri.F32.cutF_spec r_ok (T := wT) (ε := 1 / 2 ^ 42) (by decide) (by decide) (by norm_num) ?_
    (by norm_num) s1 (fun x hx _ _ h1 h2 => ?_) x
  · rw [show wT.toNat = 4096 from rfl]; norm_num
  · rw [r_lo] at h1
    rw [r_hi] at h2
    have h0 : F32.val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h1)
    have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig := by
      have hc := F32.word_cmp32 hx (c := 0x40780000) (by norm_num)
      have hv : F32.wordAbs32 0x40780000 = 31 / 8 := by unfold F32.wordAbs32; norm_num
      rw [hv] at hc
      have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40780000 := by
        by_contra c
        rcases (not_lt.1 c).eq_or_lt with e | e
        · exact (ne_of_lt h2) (hc.2.1 e.symm)
        · exact lt_asymm h2 (hc.2.2 e)
      unfold wBig; omega
    obtain ⟨a, b, c, d⟩ := ker_near h0 h1 (hk x hx h0 hw)
    exact ⟨h0, a, b, c, d⟩

/-! ## The two programs -/

def fmaFn : Fn1I := anyFn (erfSgnFIR Mathri.Erf.F32.Data.words)
def nofmaFn : Fn1I := anyFn (erfSgnIR Mathri.Erf.F32.Data.words)

theorem fmaFn_spec (m : IR.Mode) (x : Binary32) : NaNOr (fun v => v ≠ 0) rerf x (fmaFn.runM m x) :=
  anyFn_spec m (k := fun m ux => erfSgnFM m Mathri.Erf.F32.Data.words ux) (fun v _ _ => erfSgnFIR_evalM m _ v _)
    (fun _ hx h0 hw => let h := sgn_specG hornerFM_HornerErr m hx h0 hw; ⟨h.1, h.2.1⟩) x

theorem nofmaFn_spec (m : IR.Mode) (x : Binary32) : NaNOr (fun v => v ≠ 0) rerf x (nofmaFn.runM m x) :=
  anyFn_spec m (k := fun m ux => erfSgnM m Mathri.Erf.F32.Data.words ux) (fun v _ _ => erfSgnIR_evalM m _ v _)
    (fun _ hx h0 hw => let h := sgn_specG hornerM_HornerErr m hx h0 hw; ⟨h.1, h.2.1⟩) x

/-! ## The entries -/

theorem spec_orElse {f g : Binary32 → Binary32 × Binary32} (hf : Spec32In f)
    (hg : ∀ x, NaNOr (fun v => v ≠ 0) rerf x (g x)) :
    Spec32In (fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x) := by
  have key : ∀ x : Binary32, ¬(F32.Fin32 x ∧ F32.val x ≠ 0) →
      (if ExecFloat.Binary.isNaN (g x).1 then f x else g x) = f x := fun x c => by
    rcases hg x with n | s
    · exact ite_eq_left n
    · exact absurd ⟨s.1, s.2.1⟩ c
  have z : ∀ w : Binary32, F32.val w = 0 → ¬(F32.Fin32 w ∧ F32.val w ≠ 0) := fun w h c => c.2 h
  have nf : ∀ w : Binary32, ¬F32.Fin32 w → ¬(F32.Fin32 w ∧ F32.val w ≠ 0) := fun w h c => h c.1
  have z1 : F32.val Mathri.F32.zero32 = 0 := by
    have := (F32.of_decodes (w := 0) (q := 0) (by decide +kernel)).2
    push_cast at this
    exact this
  have z2 : F32.val nzero32 = 0 := by
    have := (F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)).2
    push_cast at this
    exact this
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with n
    · exact h1 x hx h0
    · exact ((hg x).resolve_left n).2.2
  · dsimp only
    rw [key x (nf _ fun f => Bool.false_ne_true ((F32.not_nan_of_fin f).symm.trans hx))]; exact h2 x hx
  · dsimp only
    rw [key _ (z _ z1)]; exact h3
  · dsimp only
    rw [key _ (z _ z2)]; exact h4
  · dsimp only
    rw [key _ (nf _ (by unfold F32.Fin32; decide +kernel))]; exact h5
  · dsimp only
    rw [key _ (nf _ (by unfold F32.Fin32; decide +kernel))]; exact h6

def entry (fn : Fn1I) (h : ∀ m x, NaNOr (fun v => v ≠ 0) rerf x (fn.runM m x)) (name : String) :
    TryIn where
  F := rerffIn
  onRun := Spec32In
  promise_iff f := by
    show Spec32In f.run ↔ Spec32In (f.runM .nearest)
    rw [show f.runM .nearest = f.run from f.runM_nearest]
  fn := fn
  anyMode m _ hf := spec_orElse hf (h m)
  theorem_ := name

/-- `mathri_rerff_in` in the caller's mode, with FMA. -/
def rerffTryInFma : TryIn := entry fmaFn fmaFn_spec "Mathri.Special.Rerf.F32.IN.AnyMode.rerffTryInFma"

/-- `mathri_rerff_in` in the caller's mode, without FMA. -/
def rerffTryIn : TryIn := entry nofmaFn nofmaFn_spec "Mathri.Special.Rerf.F32.IN.AnyMode.rerffTryIn"

end Mathri.Special.Rerf.F32.IN.AnyMode
