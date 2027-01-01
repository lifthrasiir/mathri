/-
The binary64 `exp2_in` without FMA in every rounding mode: the FMA-free kernel of the mode and the
two-ended rounding test on `2^-56 ≤ |x| < 512`. The two extremes use adjacent words (`restIR`).
Remaining inputs and undecided tests take the integer arithmetic of the accurate path (axiom `Mathri.TMD.exp2_in_tmd`), which rounds nothing
(`Mathri.Registry.altInsNoFma`).
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.In
public import Mathri.Exp2.F64.AnyMode.NoFma.KerSpec
public import Mathri.Exp2.F64.IN.Gen
public import Mathri.Exp2.Promise
public import Mathri.Promise.AnyModeIn
import Mathri.Exp10.F64.IN.Shell
import Mathri.IR.LinMode
import Mathri.IR.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EndsX
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2.F64.AnyMode.NoFma.In

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp2.NoFmaAlt
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `(c, e)` of the accurate path, in the context `[x, ax, ux, x]`. -/
def mainIR : Exp MainCtx (.tup [.f64, .u64]) :=
  accSplitIR (.let_ "w" (v# 2) (Mathri.Exp2.accInCall Mathri.Exp2.F64.Data.D _))

/-- The integer interval version. -/
def intP : Exp [.f64] (.tup [.f64, .f64]) := e64InShellIRG wHi64 wLoIn mainIR

/-- Its main path. -/
def mainF (x : Binary64) : Binary64 × BitVec 64 :=
  accSplit (Mathri.Exp2.F64.IN.Gen.accInF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))

/-- The integer interval version as a function. -/
def intF : Binary64 → Binary64 × Binary64 := e64InShellG wHi64 wLoIn mainF

private theorem intP_eval (x : Binary64) :
    intP.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((intF x).1, (intF x).2, ()) := by
  refine e64InShellIRG_eval wHi64 wLoIn (mainF := mainF) (fun x ax => ?_) x
  have h := Mathri.Exp2.accInCall_ir Mathri.Exp2.F64.Data.D
  simp only [mainIR, accSplitIR, mainF, accSplit, absF, Exp.evalP, Env.get]
  rw [h]
  rfl

/-- The accurate paths' calls round nothing. -/
theorem accInCallG_noRnd (name : String) (red : Nat → Lin.Gen (List Nat)) (D : A64Data)
    (Γ : List Ty) : (accInCallG name red D Γ).noRnd = true := by
  have h : (accInIRG red D [.u64]).noRnd = true :=
    Mathri.IR.Lin.compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _
  simp only [accInCallG, Exp.noRnd, Bool.and_true]
  exact h

private theorem intP_noRnd : intP.noRnd = true := by
  simp only [intP, e64InShellIRG, mainIR, accSplitIR, endsIR64, pairIR64, Exp.noRnd,
    Mathri.Exp2.accInCall, accInCallG_noRnd, Bool.and_self]

private theorem full_spec : Exp2Spec64In Mathri.Exp2.F64.IN.Gen.inNoFma.fn.run :=
  Mathri.Exp2.F64.IN.Gen.inNoFma.sound

/-- **The integer interval version encloses**: on `2^-56 ≤ |x|` by its own accurate path, elsewhere it
returns what `exp2_in` returns. -/
private theorem intF_spec : Exp2Spec64In intF := by
  have hfull := full_spec
  have hrun : Mathri.Exp2.F64.IN.Gen.inNoFma.fn.run =
      e64InF (e64nKer Mathri.Exp2.F64.Data.W) Mathri.Exp2.F64.IN.Gen.accInF := by
    funext x
    exact e64InFn_run (e64nKerIR_Eval _) (Mathri.Exp2.accInCall_ir _) _ x
  rw [hrun] at hfull
  obtain ⟨hn, hi, hni⟩ := Mathri.Exp10.e64InShellG_special wHi64 wLoIn mainF
  refine ⟨fun x hx => ?_, hn, hi, hni⟩
  have hfx := hfull.1 x hx
  unfold e64InF at hfx
  unfold intF
  have hhi : 967 * 2 ^ 52 ≤ wHi64.toNat := by rw [show wHi64.toNat = 1033 * 2 ^ 52 from rfl]; omega
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 967 * 2 ^ 52
  · have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wHi64.toNat := by omega
    have e : ∀ main : Binary64 → Binary64 × BitVec 64, e64InShellG wHi64 wLoIn main x =
        endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) := by
      intro main
      unfold e64InShellG
      simp only [word64_toNat, word64_abs_toNat, show wTiny64.toNat = 967 * 2 ^ 52 from rfl,
        show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl, sp64_fin_lt hx, ht, h1,
        ite_true]
    rw [e] at hfx ⊢
    exact hfx
  · have hlo' : 1 / 2 ^ 56 ≤ |val x| := by
      have := word_ge hx (c := 967 * 2 ^ 52) (by norm_num) ht
      rwa [wordAbs_tiny] at this
    have hw := toNatBits_lt64 x
    rcases Mathri.Exp10.e64InShellG_fin wHi64 wLoIn mainF hx hhi (by decide) (by decide) with
      ⟨hn', hl, he⟩ | ⟨hp, hh, he⟩ | ⟨h, -⟩ | ⟨-, hp, hn', he⟩
    · rw [he]
      have hb := word_ge hx (c := 0x4090c80000000000) (by norm_num)
        (by rw [show wLoIn.toNat = 2 ^ 63 + 0x4090c80000000000 + 1 from rfl] at hl; omega)
      rw [wordAbs_loIn] at hb
      have := (sign_word hx (by omega)).2 hn'
      rw [abs_of_neg this] at hb
      exact enclX_min (by
        rcases lt_or_eq_of_le (show val x ≤ -1074 by linarith only [hb]) with h | h
        · exact h
        · have hc := (word_cmp hx (c := 0x4090c80000000000) (by norm_num)).2.2
            (by rw [show wLoIn.toNat = 2 ^ 63 + 0x4090c80000000000 + 1 from rfl] at hl; omega)
          rw [wordAbs_loIn, h] at hc
          norm_num at hc)
    · rw [he]
      have hb := word_ge hx (c := 1033 * 2 ^ 52) (by norm_num)
        (by rw [show wHi64.toNat = 1033 * 2 ^ 52 from rfl] at hh; omega)
      rw [wordAbs_hi] at hb
      have := (sign_word hx (by omega)).1 hp
      rw [abs_of_pos this] at hb
      exact enclX_max64 hb
    · exact absurd h (not_lt.2 hlo')
    · rw [he]
      have hr : -1074 ≤ val x ∧ val x < 1024 := by
        have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
        by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
        · have h1 := hp hs
          rw [show wHi64.toNat = 1033 * 2 ^ 52 from rfl] at h1
          have hc := (word_cmp hx (c := 1033 * 2 ^ 52) (by norm_num)).1 (by omega)
          rw [wordAbs_hi, abs_of_pos ((sign_word hx h0).1 hs)] at hc
          have := (sign_word hx h0).1 hs
          exact ⟨by linarith only [this], hc⟩
        · have h1 := hn' (by omega)
          rw [show wLoIn.toNat = 2 ^ 63 + 0x4090c80000000000 + 1 from rfl] at h1
          have hneg := (sign_word hx h0).2 (by omega)
          have hc := word_cmp hx (c := 0x4090c80000000000) (by norm_num)
          rw [wordAbs_loIn] at hc
          have hle : |val x| ≤ 1074 := by
            rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x4090c80000000000
              by omega) with h | h
            · exact (hc.1 h).le
            · exact (hc.2.1 h).le
          rw [abs_of_neg hneg] at hle
          exact ⟨by linarith only [hle], by linarith only [hneg]⟩
      exact Mathri.Exp2.F64.IN.Gen.accIn x hx hr.1 hr.2 hlo'

/-- The program of `mathri_exp2_in` without FMA in every rounding mode. -/
def inFn : Fn1DI :=
  inFnG "exp2_in: the two neighboring doubles around 2^x, the lower one first. The float operations \
      may round in any mode."
    (fun {_} => a2KerNfIR) 0x3c70000000000000#64 0x0410000000000000#64 "exp2_in_int_any" intP
    "mathri_exp2_in"

theorem inFn_spec (m : Mode) : Exp2Spec64In (inFn.runM m) := by
  have run : ∀ x, inFn.runM m x = _ := fun x =>
    inFnG_encl m (ker := a2KerNf) (kerIR := fun {_} => a2KerNfIR)
      (fun m' pool _ x' ρ => a2KerNfIR_evalM m' pool x' ρ) intP_noRnd _ x (intP_eval x)
      (hi := wHi64) (cut := wLoIn) (main := mainF) rfl (by decide) (by decide)
  have hr : ∀ x, ((rangeIR 0x3c70000000000000#64 0x0410000000000000#64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔ 967 * 2 ^ 52 ≤
        ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1032 * 2 ^ 52) := fun x =>
    rangeIR_iff (by decide) x
  obtain ⟨hf, hn, hi, hni⟩ := intF_spec
  -- outside the range, the integer version
  have out : ∀ x, ¬ (967 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1032 * 2 ^ 52) → inFn.runM m x = intF x := by
    intro x h
    rw [run, ite_eq_right (fun c => h ((hr x).1 c))]
  have nonfin : ∀ x, ¬ Fin64 x → inFn.runM m x = intF x := by
    intro x hx
    refine out x fun h => hx ((fin_iff_word64 x).2 ?_)
    have := toNatBits_lt64 x
    omega
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases h : 967 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1032 * 2 ^ 52
    · rw [run, ite_eq_left ((hr x).2 h)]
      have h1 : 1 / 2 ^ 56 ≤ |val x| := by
        have := word_ge hx (c := 967 * 2 ^ 52) (by norm_num) (by omega)
        rwa [wordAbs_tiny] at this
      have h2 : |val x| < 512 := by
        have := (word_cmp hx (c := 1032 * 2 ^ 52) (by norm_num)).1 h.2
        rwa [show wordAbs (1032 * 2 ^ 52) = 512 by unfold wordAbs; norm_num] at this
      have bnd := abs_lt.1 h2
      have hK : KerAt (a2KerNf m x) ((2 : ℝ) ^ val x) := by
        obtain ⟨ie, -, h1ie, hsc, fth, ffl, t1, t2, hfl, hv⟩ :=
          a2KerNf_spec m hx (lt_trans h2 (by norm_num))
        refine ⟨ie, _, h1ie, hsc, fth, ffl, t1, t2, hfl, hv, ?_, ?_⟩
        · rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]; congr 1; ring
        · rw [← Real.rpow_intCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [bnd.1])
      refine endsDD_enclX m (hlM_near m hK ?_ ?_) (hf x hx)
      · rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [bnd.1])
      · rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [bnd.2])
    · rw [out x h]; exact hf x hx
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

/-- `mathri_exp2_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := exp2In
  onRun f := Exp2Spec64In f
  promise_iff f := by
    show Exp2Spec64In f.run ↔ Exp2Spec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Exp2.F64.AnyMode.NoFma.In.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Exp2.F64.AnyMode.NoFma.In.inFn_spec"

end Mathri.Exp2.F64.AnyMode.NoFma.In
