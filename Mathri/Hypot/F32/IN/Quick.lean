/-
The fast path of `mathri_hypotf_in` in round-to-nearest: the kernel of `mathri_hypotf_cr`, `r = √(x² + y²)`
in binary64 within `1.51·2^-53·h` of `h` (`rF_err`), and the neighbour test (`Mathri.F32.NbrAt`):

    s = |x|·|x| + |y|·|y|, r = √s             2^-125 ≤ r < 3·2^126 (one comparison of words)
    w = half a binary32 unit of the binade of √s (from the exponent of s), less a 2^-25th part
    lo = (float)(r - w);  hi = (float)(r + w)
    [lo, hi] if they are neighbours in one binade, else slow(x, y)

`slow` is a whole `hypotf_in`, called cold: on the norms that are a binary32 or as close to one (`lo = hi`:
`y = 0`, `|y|` far below `|x|`), on about one other pair in `2^25`, and out of the range. No FMA.
-/
module

public import Mathri.Hypot.F32.Err
public import Mathri.Hypot.Spec
public import Mathri.F32.NbrAt
public import Mathri.Promise.DualIn
import Mathri.F32.Bits
import Mathri.F32.Bits
import Mathri.F32.Special
import Mathri.F32.Dual
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nbrSel32 nbrF32S nbrF32SIR sqrtScale sqrtScaleIR)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- `24·2^52 + δ·2^53` for `δ = 2^-25`. -/
def wNbrHF : BitVec 64 := 0x0180000010000000#64

/-- The test of the range `2^-125 ≤ r < 3·2^126` on the word of `r`. -/
def qWin (x y : Binary32) : Prop :=
  (bits64 (rF x y) - 0x3820000000000000#64).toNat < (0x0fc8000000000000#64).toNat

instance (x y : Binary32) : Decidable (qWin x y) := inferInstanceAs (Decidable (_ < _))

/-- The Lean model. -/
def hfInF (slow : Binary32 → Binary32 → Binary32 × Binary32) (x y : Binary32) : Binary32 × Binary32 :=
  if qWin x y then nbrSel32 (nbrF32S wNbrHF (sqrtScale (bits64 (sF x y))) (rF x y)) (slow x y)
  else slow x y

/-- `|x|²`. -/
def sq64IR {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .f64 := .mul64 (.ext (.abs x)) (.ext (.abs x))

/-- The program. -/
def hfInFn (slow : Fn2I) (slowName name : String) : Fn2I := ⟨name,
  -- [y, x]; s: [s, y, x]
  .let_ (.add64 (sq64IR (v# 1)) (sq64IR (v# 0)))
  -- r: [r, s, y, x]
  (.let_ (.sqrt64 (v# 0))
  (.ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word 0x3820000000000000#64))
      (.word 0x0fc8000000000000#64)) true)
    -- e: [e, r, s, y, x]
    (.let_ (sqrtScaleIR (.bits64 (v# 1)))
      (nbrF32SIR wNbrHF .zero (.succ .zero) (slow.cold slowName (v# 7) (v# 6))))
    (slow.cold slowName (v# 3) (v# 2))))⟩

theorem hfInFn_run (slow : Fn2I) (slowName name : String) (x y : Binary32) :
    (hfInFn slow slowName name).run x y = hfInF slow.run x y := by
  unfold hfInFn hfInF Fn2I.run Exp.eval sq64IR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs with h1 h h
  · rw [Mathri.F32.nbrF32SIR_eval (z := slow.run x y) wNbrHF _ _ _ (fun a b c => rfl)]
    rfl
  · exact absurd h1 h
  · exact absurd h h1
  · rfl

/-! ## The range -/

/-- A finite square root has a finite argument. -/
private theorem fin_of_modelSqrt {F : FloatFormat} (hF : F.isIEEE = true) {m : Model F}
    (h : Model.isFinite (Model.sqrt m) = true) : Model.isFinite m = true := by
  have hinv := Model.isFinite_invalidResult hF
  have hovf := Model.isFinite_nativeOverflow hF false
  rw [Model.Proof.sqrt_eq_spec, Model.Spec.sqrt] at h
  split at h
  · next nan hnan =>
    rw [Model.isFinite_eq_false_of_isNaN (Model.isNaN_of_chooseNaN1_eq_some hnan)] at h
    exact absurd h (by decide)
  · split_ifs at h with h1 h2 h3 h4
    · rw [hinv] at h; exact absurd h (by decide)
    · rw [hovf] at h; exact absurd h (by decide)
    · exact h
    · rw [hinv] at h; exact absurd h (by decide)
    · split at h
      · next d hd => exact Model.isFinite_eq_true_of_toDyadic?_some hd
      · rw [hinv] at h; exact absurd h (by decide)

private theorem fin_of_sqrt {a : Binary64} (h : Fin64 (ExecFloat.Binary.sqrt a)) : Fin64 a := by
  unfold Fin64 ExecFloat.Binary.isFinite at h ⊢
  rw [ExecFloat.Binary.toModel_sqrt] at h
  exact fin_of_modelSqrt fmt_ieee h

private theorem fin_of_ext {x : Binary32} (h : Fin64 (extF x)) : F32.Fin32 x := by
  unfold Fin64 ExecFloat.Binary.isFinite extF at h
  exact Model.isFinite_of_isFinite_cast (by decide)
    ((congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).symm.trans h)

private theorem fin_of_sq {x : Binary32} (h : Fin64 (sqF x)) : F32.Fin32 x := by
  unfold Fin64 ExecFloat.Binary.isFinite sqF at h
  rw [ExecFloat.Binary.toModel_hMul] at h
  have h1 := fin_of_ext (Model.isFinite_of_isFinite_mul fmt_ieee h).1
  have h2 := (F32.fin_iff_word _).1 h1
  have h3 := F32.toNatBits_abs32 x
  exact (F32.fin_iff_word x).2 (by rw [h3] at h2; omega)

/-- In the range the arguments are finite, not both zero, and `r` is between its bounds. -/
theorem qWin_spec {x y : Binary32} (h : qWin x y) :
    F32.Fin32 x ∧ F32.Fin32 y ∧ 0 < F32.val x ^ 2 + F32.val y ^ 2 ∧
      (2 : ℝ) ^ (-125 : ℤ) ≤ val (rF x y) ∧ val (rF x y) ≤ 3 * 2 ^ (126 : ℤ) := by
  have hw := toNatBits_lt64 (rF x y)
  unfold qWin at h
  rw [BitVec.toNat_sub, show (0x3820000000000000#64).toNat = 898 * 2 ^ 52 from rfl,
    show (0x0fc8000000000000#64).toNat = 252 * 2 ^ 52 + 2 ^ 51 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw] at h
  set n := ExecFloat.Binary.toNatBits (rF x y) with hn
  have n1 : 898 * 2 ^ 52 ≤ n := by omega
  have n2 : n < 1150 * 2 ^ 52 + 2 ^ 51 := by omega
  have fr : Fin64 (rF x y) := (fin_iff_word64 _).2 (by omega)
  have fs := fin_of_sqrt fr
  have hf : Fin64 (sqF x) ∧ Fin64 (sqF y) := by
    unfold Fin64 ExecFloat.Binary.isFinite sF at fs
    rw [ExecFloat.Binary.toModel_hAdd] at fs
    exact Model.isFinite_of_isFinite_add fmt_ieee fs
  have hx := fin_of_sq hf.1
  have hy := fin_of_sq hf.2
  have hr0 := (rF_spec hx hy).2.2
  have hc := word_cmp fr (c := 898 * 2 ^ 52) (by norm_num)
  have hc2 := word_cmp fr (c := 1150 * 2 ^ 52 + 2 ^ 51) (by norm_num)
  rw [abs_of_nonneg hr0, ← hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 63)] at hc hc2
  have w1 : wordAbs (898 * 2 ^ 52) = 2 ^ (-125 : ℤ) := by unfold wordAbs; norm_num
  have w2 : wordAbs (1150 * 2 ^ 52 + 2 ^ 51) = 3 * 2 ^ (126 : ℤ) := by unfold wordAbs; norm_num
  have r1 : (2 : ℝ) ^ (-125 : ℤ) ≤ val (rF x y) := by
    rw [← w1]
    rcases n1.eq_or_lt with e | e
    · exact (hc.2.1 e.symm).ge
    · exact (hc.2.2 e).le
  refine ⟨hx, hy, ?_, r1, by rw [← w2]; exact (hc2.1 n2).le⟩
  by_contra hcc
  have h0 : F32.val x ^ 2 + F32.val y ^ 2 = 0 :=
    le_antisymm (not_lt.1 hcc) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h1 : val (rF x y) = 0 := by
    rw [(rF_spec hx hy).2.1, (sF_spec hx hy).2, h0]
    have z : OnGrid 0 := ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
    rw [roundAt_of_onGrid z, Real.sqrt_zero, roundAt_of_onGrid z]
  rw [h1] at r1
  exact absurd r1 (not_le.2 (two_zpow_pos _))

/-- **The ends enclose strictly** when they pass the test. -/
private theorem hfEnds_encl {x y : Binary32} (h : qWin x y)
    (hn : F32.nbrOK32 (nbrF32S wNbrHF (sqrtScale (bits64 (sF x y))) (rF x y)).1
      (nbrF32S wNbrHF (sqrtScale (bits64 (sF x y))) (rF x y)).2) :
    F32.EnclX (nbrF32S wNbrHF (sqrtScale (bits64 (sF x y))) (rF x y)).1
      (nbrF32S wNbrHF (sqrtScale (bits64 (sF x y))) (rF x y)).2 (norm (F32.val x) (F32.val y)) := by
  obtain ⟨hx, hy, h0, r1, r2⟩ := qWin_spec h
  obtain ⟨fr, vr, -⟩ := rF_spec hx hy
  obtain ⟨fs, vs⟩ := sF_spec hx hy
  have e := rF_err hx hy h0
  have r0 : 0 < val (rF x y) := (two_zpow_pos _).trans_le r1
  have hs1 : (2 : ℝ) ^ (-298 : ℤ) ≤ val (sF x y) := by
    rw [vs, ← roundAt_of_onGrid (⟨1, -298, by norm_num, by norm_num, by norm_num⟩ :
      OnGrid ((2 : ℝ) ^ (-298 : ℤ)))]
    exact Model.roundAt_mono fmt (norm2_ge hx hy h0)
  obtain ⟨fe, e0, e1, e2⟩ := F32.sqrtScale_spec fs
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hs1)
  -- `r = RN(√s)`
  have er := roundAt_err (Real.sqrt (val (sF x y)))
  rw [← vr, u_val, abs_of_nonneg (Real.sqrt_nonneg _)] at er
  set q := Real.sqrt (val (sF x y))
  set E := val (sqrtScale (bits64 (sF x y)))
  have hη : η ≤ 1 / 2 ^ 60 * val (rF x y) := by
    have k : η ≤ 1 / 2 ^ 60 * 2 ^ (-125 : ℤ) := by norm_num [η]
    exact k.trans (mul_le_mul_of_nonneg_left r1 (by norm_num))
  have er' := abs_le.1 er
  have q1 : q ≤ val (rF x y) * (1 + 1 / 2 ^ 40) := by linarith only [er'.1, hη, r0, e0, e1]
  have q2 : val (rF x y) * (1 - 1 / 2 ^ 40) ≤ q := by linarith only [er'.2, hη, r0, e0, e1]
  have hN0 : 0 ≤ norm (F32.val x) (F32.val y) := Real.sqrt_nonneg _
  set H := norm (F32.val x) (F32.val y)
  have p53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [p53] at e
  have e' := abs_le.1 e
  have hH : H ≤ val (rF x y) * (1 + 1 / 2 ^ 40) := by linarith only [e'.1, hN0]
  refine F32.nbr_enclX32S (D := 2 ^ 28) (ε := 151 / 100 / 2 ^ 53) (by decide) (by norm_num)
    (by norm_num) fe fr ?_ ?_ (le_of_le_of_eq r1 (abs_of_pos r0).symm)
    (le_of_eq_of_le (abs_of_pos r0) r2) ?_ ?_ hn
  · rw [abs_of_pos r0, abs_of_pos e0]; linarith only [q2, e2, e0, r0]
  · rw [abs_of_pos r0, abs_of_pos e0]; linarith only [q1, e1, e0, r0]
  · rw [abs_of_pos r0]; linarith only [e, hH, r0]
  · rw [abs_of_pos r0, abs_of_pos e0]
    norm_num
    linarith only [q2, e2, e0, r0]

/-- **The program encloses strictly**, given a slow path that does. -/
theorem hfInFn_spec {slow : Fn2I} (hS : HypotSpec32In slow.run) (slowName name : String) :
    HypotSpec32In (hfInFn slow slowName name).run := by
  rw [show (hfInFn slow slowName name).run = hfInF slow.run from
    funext₂ (hfInFn_run slow slowName name)]
  obtain ⟨hin, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hS
  have off : ∀ {x y : Binary32}, ¬ qWin x y → hfInF slow.run x y = slow.run x y := fun h => by
    unfold hfInF; rw [ite_eq_right h]
  have ninf : ∀ {x : Binary32}, IsInf32 x → ¬ F32.Fin32 x := by
    rintro x (h | h) <;> subst h <;> decide
  have nnan : ∀ {x : Binary32}, ExecFloat.Binary.isNaN x = true → ¬ F32.Fin32 x := fun {x} hx h => by
    have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
    exact Bool.false_ne_true (h1.symm.trans h)
  have oInf : ∀ {x y : Binary32}, IsInf32 x ∨ IsInf32 y → ¬ qWin x y := fun h hr => by
    rcases h with h | h
    · exact ninf h (qWin_spec hr).1
    · exact ninf h (qWin_spec hr).2.1
  have oNan : ∀ {x y : Binary32}, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
      ¬ qWin x y := fun h hr => by
    rcases h with h | h
    · exact nnan h (qWin_spec hr).1
    · exact nnan h (qWin_spec hr).2.1
  have oZero : ∀ {x y : Binary32}, F32.val x = 0 → F32.val y = 0 → ¬ qWin x y := fun hx hy hr => by
    have h0 := (qWin_spec hr).2.2.1
    rw [hx, hy] at h0
    norm_num at h0
  refine ⟨fun x y fx fy => ?_, ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩,
    ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩⟩
  · unfold hfInF
    split_ifs with hr
    · exact F32.nbrSel32_enclX (hfEnds_encl hr) (hin x y fx fy)
    · exact hin x y fx fy
  · simp only [off (oInf h)]; exact a1 x y h
  · simp only [off (oNan h)]; exact a2 x y h h'
  · simp only [off (oZero hx hy)]; exact a3 x y fx fy hx hy
  · simp only [off (oInf h)]; exact b1 x y h
  · simp only [off (oNan h)]; exact b2 x y h h'
  · simp only [off (oZero hx hy)]; exact b3 x y fx fy hx hy

end Mathri.Hypot.F32
