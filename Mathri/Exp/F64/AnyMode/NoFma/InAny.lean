/-
The binary64 `exp_in` without FMA in every rounding mode: on `2^-56 ≤ |x| < 2^-38`, the sign of a sum
(`Mathri.Exp.NoFmaAlt.tinyDirIR`, axiom `Mathri.TMD.exp_in_tmd`); from there up to `512`, the
FMA-free kernel of the mode and the two-ended rounding test; the other inputs, and the undecided
ones, take the integer arithmetic of the accurate path (the same axiom), which rounds nothing
(`Mathri.Registry.altInsNoFma`).
-/
module

public import Mathri.Exp.F64.AnyMode.NoFma.Tiny
public import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
public import Mathri.Exp2.F64.AnyMode.NoFma.InAny
public import Mathri.Exp.F64.IN.NoFma
public import Mathri.Exp.Promise
import Mathri.Exp.F64.AnyMode.NoFma.TinySpec
import Mathri.Exp.F64.IN.Tiny
import Mathri.Exp.F64.IN.Strict
import Mathri.Exp.F64.Spec
import Mathri.Exp10.F64.IN.Shell
import Mathri.IR.LinMode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EndsX
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.F64.AnyMode.NoFma.In

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Exp.NoFmaAlt Mathri.Exp2.NoFmaAlt
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The accurate path as a function of the word. -/
abbrev accF : BitVec 64 → Binary64 := Mathri.Exp.F64.IN.Inst.accInFE

/-- `(c, e)` of the accurate path, in the context `[x, ax, ux, x]`. -/
def mainIR : Exp MainCtx (.tup [.f64, .u64]) :=
  accSplitIR (.let_ "w" (v# 2) (Mathri.Exp.F64.IN.Inst.accInCallE _))

/-- The integer interval version, for `|x| ≥ 2^-38` and `|x| < 2^-56`. -/
def intP : Exp [.f64] (.tup [.f64, .f64]) := e64InShellIRG wHiE64 wLoInE mainIR

/-- Its main path. -/
def mainF (x : Binary64) : Binary64 × BitVec 64 :=
  accSplit (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))

/-- The integer interval version as a function. -/
def intF : Binary64 → Binary64 × Binary64 := e64InShellG wHiE64 wLoInE mainF

private theorem intP_eval (x : Binary64) :
    intP.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((intF x).1, (intF x).2, ()) := by
  refine e64InShellIRG_eval wHiE64 wLoInE (mainF := mainF) (fun x ax => ?_) x
  have h : AccIR Mathri.Exp.F64.IN.Inst.accInCallE accF := Mathri.Exp2.accInCallG_ir _ _ _
  simp only [mainIR, accSplitIR, mainF, accSplit, absF, Exp.evalP, Env.get]
  rw [h]

private theorem intP_noRnd : intP.noRnd = true := by
  simp only [intP, e64InShellIRG, mainIR, accSplitIR, endsIR64, pairIR64, Exp.noRnd,
    Mathri.Exp.F64.IN.Inst.accInCallE, Mathri.Exp2.F64.AnyMode.NoFma.In.accInCallG_noRnd,
    Bool.and_self]

/-- The shell depends on its main path only where it takes it. -/
private theorem shell_indep (hi lo : BitVec 64) (m1 : Binary64 → Binary64 × BitVec 64)
    (x : Binary64) :
    (∀ m2, e64InShellG hi lo m1 x = e64InShellG hi lo m2 x) ∨
      e64InShellG hi lo m1 x = endsF (m1 x).1 (m1 x).2 := by
  unfold e64InShellG
  by_cases ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wTiny64.toNat
  · left; intro m2; simp only [ht, ite_true]
  · simp only [ht, ite_false]
    split_ifs <;> first | exact Or.inr rfl | exact Or.inl fun _ => rfl

private theorem full_spec : ExpSpec64In Mathri.Exp.F64.IN.Inst.inNoFma.fn.run :=
  Mathri.Exp.F64.IN.Inst.inNoFma.sound

private theorem wordAbs_loInE : wordAbs 0x40874385446d71c3 = 6548164122079683 / 2 ^ 43 := by
  unfold wordAbs; norm_num

private theorem loInE_le : (6548164122079683 : ℝ) / 2 ^ 43 ≤ 1074 * Real.log 2 := by
  have h : (6548164122079683 / 2 ^ 43 : ℚ) ≤ 1074 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this
  linarith only [this, ln2_lo_le]

/-- **The integer interval version encloses** but on `2^-56 ≤ |x| < 2^-38`: on its main path by its
own accurate path, elsewhere it returns what `exp_in` returns. -/
private theorem intF_spec :
    (∀ x : Binary64, Fin64 x → ¬ (1 / 2 ^ 56 ≤ |val x| ∧ |val x| < 1 / 2 ^ 38) →
      EnclX (intF x).1 (intF x).2 (Real.exp (val x))) ∧
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (intF x).1 = true ∧ ExecFloat.Binary.isNaN (intF x).2 = true) ∧
    intF inf64 = (inf64, inf64) ∧ intF ninf64 = (zero64, zero64) := by
  have hfull := full_spec
  have hrun : Mathri.Exp.F64.IN.Inst.inNoFma.fn.run =
      expInF true (efnKer64 Mathri.Exp.F64.Inst.En) accF := by
    funext x
    exact expInFn_run true (efnKer64IR_Eval _) (Mathri.Exp2.accInCallG_ir _ _ _) _ x
  rw [hrun] at hfull
  obtain ⟨hn, hi, hni⟩ := Mathri.Exp10.e64InShellG_special wHiE64 wLoInE mainF
  refine ⟨fun x hx hnt => ?_, hn, hi, hni⟩
  have hfx := hfull.1 x hx
  unfold expInF at hfx
  unfold intF
  have hw := toNatBits_lt64 x
  rcases shell_indep wHiE64 wLoInE mainF x with h | h
  · rw [h]; exact hfx
  have hhi : 967 * 2 ^ 52 ≤ wHiE64.toNat ∧ wHiE64.toNat ≤ 2 ^ 63 := hiE_ok
  have eloin : wLoInE.toNat = 2 ^ 63 + 0x40874385446d71c3 + 1 := rfl
  have ehi : wHiE64.toNat = 0x40862e42fefa39f0 := rfl
  rcases Mathri.Exp10.e64InShellG_fin wHiE64 wLoInE mainF hx hhi.1 hhi.2 (by omega) with
    ⟨hn', hl, he⟩ | ⟨hp, hh, he⟩ | ⟨hs, he⟩ | ⟨ht, hp, hn', -⟩
  · have : ∀ m2, e64InShellG wHiE64 wLoInE mainF x = e64InShellG wHiE64 wLoInE m2 x := by
      intro m2
      rw [he]
      have hf := sp64_fin_lt hx
      unfold e64InShellG
      simp only [word64_toNat, word64_abs_toNat,
        show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
        show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, hf, ite_true]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]; exact hfx
  · have : ∀ m2, e64InShellG wHiE64 wLoInE mainF x = e64InShellG wHiE64 wLoInE m2 x := by
      intro m2
      rw [he]
      have hf := sp64_fin_lt hx
      unfold e64InShellG
      simp only [word64_toNat, word64_abs_toNat,
        show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
        show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, hf, ite_true]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [this]; exact hfx
  · have : ∀ m2, e64InShellG wHiE64 wLoInE mainF x = e64InShellG wHiE64 wLoInE m2 x := by
      intro m2
      rw [he]
      have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 967 * 2 ^ 52 := by
        by_contra c
        have := word_ge hx (c := 967 * 2 ^ 52) (by norm_num) c
        rw [wordAbs_tiny] at this
        linarith only [this, hs]
      have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wHiE64.toNat := by omega
      unfold e64InShellG
      simp only [word64_toNat, word64_abs_toNat, show wTiny64.toNat = 967 * 2 ^ 52 from rfl,
        show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl, sp64_fin_lt hx, hlt, h1,
        ite_true]
    rw [this]; exact hfx
  · have h38 : 1 / 2 ^ 38 ≤ |val x| := by
      by_contra c
      exact hnt ⟨ht, not_le.1 c⟩
    have hL := Mathri.Real.log2_pos
    have hr : -1074 * Real.log 2 ≤ val x ∧ val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 := by
      have h0 := word_normal ht
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · have := hp hs
        rw [ehi] at this
        have hb := word_le hx (c := 0x40862e42fefa39ef) (by norm_num) (by omega)
        rw [wordAbs_hiE'] at hb
        have hpos := (sign_word hx h0).1 hs
        rw [abs_of_pos hpos] at hb
        exact ⟨by linarith only [hpos, hL], by linarith only [hb, hiE_le]⟩
      · have := hn' (by omega)
        rw [eloin] at this
        have hb := word_le hx (c := 0x40874385446d71c3) (by norm_num) (by omega)
        rw [wordAbs_loInE] at hb
        have hneg := (sign_word hx h0).2 (by omega)
        rw [abs_of_neg hneg] at hb
        exact ⟨by linarith only [hb, loInE_le], by linarith only [hneg, hL]⟩
    have h0 : val x ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at ht; exact absurd ht (not_le.2 (by norm_num))
    rw [h]
    exact exp_strict hx (Mathri.Exp.F64.IN.Inst.accInE x hx hr.1 hr.2 h38) ⟨h0, hr.1⟩

/-! ## The program -/

/-- The shell from `2^-38` up to `512`. -/
def midFn : Fn1DI :=
  inFnG "exp_in: the two neighboring doubles around e^x, the lower one first. The float operations \
      may round in any mode."
    (fun {_} => acKerNfIR) 0x3d90000000000000#64 0x02f0000000000000#64 "exp_in_int_any" intP
    "mathri_exp_in"

/-- The test `2^-56 ≤ |x| < 2^-38`. -/
def tinyCondIR : Exp [.f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3c70000000000000#64))
    (.word 0x0120000000000000#64)

/-- The program of `mathri_exp_in` without FMA in every rounding mode. -/
def inFn : Fn1DI := ⟨"mathri_exp_in", .ite tinyCondIR tinyDirIR midFn.body⟩

private theorem inFn_runM (m : Mode) (x : Binary64) :
    inFn.runM m x =
      if 967 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 63 < 985 * 2 ^ 52 then tinyDir m x
      else midFn.runM m x := by
  have hc : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      0x3c70000000000000#64).toNat < (0x0120000000000000#64).toNat ↔
      967 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 985 * 2 ^ 52 := by
    rw [BitVec.toNat_sub, F64.word64_abs_toNat,
      show (0x3c70000000000000#64).toNat = 967 * 2 ^ 52 from rfl,
      show (0x0120000000000000#64).toNat = 18 * 2 ^ 52 from rfl]
    omega
  simp only [inFn, Fn1DI.runM, tinyCondIR, Exp.evalM, Env.get, decide_eq_true_eq, hc]
  split
  · rw [tinyDirIR_evalM]
  · rfl

set_option maxRecDepth 20000 in
theorem inFn_spec (m : Mode) : ExpSpec64In (inFn.runM m) := by
  have run : ∀ x, midFn.runM m x = _ := fun x =>
    inFnG_encl m (ker := acKerNf) (kerIR := fun {_} => acKerNfIR)
      (fun m' pool _ x' ρ => acKerNfIR_evalM m' pool x' ρ) intP_noRnd _ x (intP_eval x)
      (hi := wHiE64) (cut := wLoInE) (main := mainF) rfl (by decide) (by decide)
  have hr : ∀ x, ((rangeIR 0x3d90000000000000#64 0x02f0000000000000#64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔ 985 * 2 ^ 52 ≤
        ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1032 * 2 ^ 52) := fun x =>
    rangeIR_iff (by decide) x
  obtain ⟨hf, hn, hi, hni⟩ := intF_spec
  -- outside both ranges, the integer version
  have out : ∀ x, ¬ (967 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1032 * 2 ^ 52) → inFn.runM m x = intF x := by
    intro x h
    rw [inFn_runM, ite_eq_right (by omega), run, ite_eq_right (fun c => h (by
      have := (hr x).1 c; omega))]
  have nonfin : ∀ x, ¬ Fin64 x → inFn.runM m x = intF x := by
    intro x hx
    refine out x fun h => hx ((fin_iff_word64 x).2 ?_)
    have := toNatBits_lt64 x
    omega
  have w38 : wordAbs (985 * 2 ^ 52) = 1 / 2 ^ 38 := by unfold wordAbs; norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases h : 967 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1032 * 2 ^ 52
    swap
    · rw [out x h]
      refine hf x hx fun c => h ⟨?_, ?_⟩
      · by_contra d
        have := (word_cmp hx (c := 967 * 2 ^ 52) (by norm_num)).1 (by omega)
        rw [wordAbs_tiny] at this
        linarith only [this, c.1]
      · by_contra d
        have := word_ge hx (c := 985 * 2 ^ 52) (by norm_num) (by omega)
        rw [w38] at this
        linarith only [this, c.2]
    have h1 : 1 / 2 ^ 56 ≤ |val x| := by
      have := word_ge hx (c := 967 * 2 ^ 52) (by norm_num) (by omega)
      rwa [wordAbs_tiny] at this
    rw [inFn_runM]
    split_ifs with ht
    · have h2 : |val x| < 1 / 2 ^ 38 := by
        have := (word_cmp hx (c := 985 * 2 ^ 52) (by norm_num)).1 ht.2
        rwa [w38] at this
      refine tinyDir_encl m hx h1 h2 fun z hz => ?_
      rcases lt_or_ge |val x| (1 / 2 ^ 53) with c | c
      · have := Mathri.Exp.tiny_far h1 c z hz; linarith only [this]
      · have hL : 6931 / 10000 < Real.log 2 := by
          have := Real.log_two_gt_d9; linarith only [this]
        have hX := abs_le.1 h2.le
        have := Mathri.TMD.exp_in_tmd x hx (by linarith only [hX.1, hL])
          (by linarith only [hX.2, hL]) c z hz
        unfold Mathri.TMD.expInB at this
        rw [ite_eq_left h2] at this
        have he : 1 / 2 ≤ Real.exp (val x) := by
          have := Real.add_one_le_exp (val x); linarith only [this, hX.1]
        linarith only [this, he]
    · have hm : 985 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      rw [run, ite_eq_left ((hr x).2 ⟨hm, h.2⟩)]
      have h38 : 1 / 2 ^ 38 ≤ |val x| := by
        have := word_ge hx (c := 985 * 2 ^ 52) (by norm_num) (by omega)
        rwa [w38] at this
      have h2 : |val x| < 512 := by
        have := (word_cmp hx (c := 1032 * 2 ^ 52) (by norm_num)).1 h.2
        rwa [show wordAbs (1032 * 2 ^ 52) = 512 by unfold wordAbs; norm_num] at this
      have bnd := abs_lt.1 h2
      have hL : 69 / 100 < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith only [this]
      have hK : KerAt (acKerNf m x) (Real.exp (val x)) := by
        obtain ⟨ie, -, h1ie, hsc, fth, ffl, t1, t2, hfl, hv⟩ :=
          acKerNf_spec m hx (lt_trans h2 (by norm_num))
        rw [Mathri.Real.exp_eq_two_rpow]
        refine ⟨ie, _, h1ie, hsc, fth, ffl, t1, t2, hfl, le_trans hv
          (by linarith only [t1]), ?_, ?_⟩
        · rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]; congr 1; ring
        · rw [← Real.rpow_intCast]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [le_div_iff₀ (by linarith only [hL])]
          push_cast; linarith only [bnd.1, hL]
      have hx2 : -750 ≤ val x / Real.log 2 ∧ val x / Real.log 2 ≤ 750 := by
        rw [le_div_iff₀ (by linarith only [hL]), div_le_iff₀ (by linarith only [hL])]
        constructor <;> linarith only [bnd.1, bnd.2, hL]
      refine endsDD_enclX m (hlM_near m hK ?_ ?_) (hf x hx (fun c => absurd c.2 (not_lt.2 h38)))
      · rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by push_cast; linarith only [hx2.1])
      · rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by push_cast; linarith only [hx2.2])
  · rw [nonfin x (fun hf' => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf'))]
    exact hn x hx
  · rw [out inf64 (by
      rw [show ExecFloat.Binary.toNatBits inf64 = 2047 * 2 ^ 52 by decide]; omega)]
    exact hi
  · rw [out ninf64 (by
      rw [show ExecFloat.Binary.toNatBits ninf64 = 4095 * 2 ^ 52 by decide]; omega)]
    exact hni

/-- `mathri_exp_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := expIn
  onRun f := ExpSpec64In f
  promise_iff f := by
    show ExpSpec64In f.run ↔ ExpSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Exp.F64.AnyMode.NoFma.In.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Exp.F64.AnyMode.NoFma.In.inFn_spec"

end Mathri.Exp.F64.AnyMode.NoFma.In
