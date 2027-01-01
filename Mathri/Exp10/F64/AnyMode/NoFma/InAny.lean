/-
The binary64 `exp10_in` without FMA in every rounding mode: the FMA-free kernel of the mode and the
two-ended rounding test on `2^-56 ≤ |x| < 256`. The two extremes use adjacent words (`restIR`).
Remaining inputs and undecided tests take the exact cases `1 … 22` and the integer arithmetic of the accurate path (axiom
`Mathri.TMD.exp10_in_tmd`), which rounds nothing (`Mathri.Registry.altInsNoFma`).
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.InAny
public import Mathri.Exp10.F64.AnyMode.NoFma.KerSpec
public import Mathri.Exp10.F64.IN.Gen
public import Mathri.Exp10.Promise
import Mathri.IR.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EndsX
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10.F64.AnyMode.NoFma.In

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp10 Mathri.Exp2.NoFmaAlt
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The accurate path. -/
abbrev acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64 :=
  accInE10 Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D

/-- The accurate path as a function of the word. -/
abbrev accF : BitVec 64 → Binary64 := accInFE10' Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D

/-- The exact cases, compared one by one, before `r`. -/
def exIR : List (ℕ × ℕ × ℕ) → Exp MainCtx (.tup [.f64, .u64]) → Exp MainCtx (.tup [.f64, .u64])
  | [], r => r
  | (_, a, b) :: t, r => .ite (.eq (v# 2) (.word (BitVec.ofNat 64 a)))
      (.tcons (.ofBits64 (.word (BitVec.ofNat 64 b))) (.tcons (.word 0#64) .tnil)) (exIR t r)

/-- `(c, e)` of the accurate path, in the context `[x, ax, ux, x]`. -/
def mainIR : Exp MainCtx (.tup [.f64, .u64]) :=
  exIR e10Ex64 (accSplitIR (.let_ "w" (v# 2) (acc _)))

/-- The integer interval version. -/
def intP : Exp [.f64] (.tup [.f64, .f64]) := e64InShellIRG wHiT64 wLoInT mainIR

/-- Its main path. -/
def mainF (x : Binary64) : Binary64 × BitVec 64 :=
  exactM e10Ex64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (accSplit (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))))

/-- The integer interval version as a function. -/
def intF : Binary64 → Binary64 × Binary64 := e64InShellG wHiT64 wLoInT mainF

private theorem exIR_eval (l : List (ℕ × ℕ × ℕ)) (r : Exp MainCtx (.tup [.f64, .u64]))
    (x : Binary64) (ax u : BitVec 64) (R : Binary64 × BitVec 64)
    (hr : r.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons ax (.cons u (.cons x .nil)))) =
      (R.1, R.2, ())) (hl : ∀ p ∈ l, p.2.2 < 2 ^ 64) :
    (exIR l r).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons ax (.cons u (.cons x .nil)))) =
      ((exactM l u R).1, (exactM l u R).2, ()) := by
  induction l with
  | nil => exact hr
  | cons p t ih =>
    obtain ⟨n, a, b⟩ := p
    have hb : (BitVec.ofNat 64 b).toNat = b := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hl _ List.mem_cons_self)
    by_cases h : u = BitVec.ofNat 64 a
    · simp only [exIR, exactM, Exp.evalP, Env.get, h, hb, decide_true, ite_true]
    · simp only [exIR, exactM, Exp.evalP, Env.get, h, decide_false, ite_false, Bool.false_eq_true]
      exact ih fun p hp => hl p (List.mem_cons_of_mem _ hp)

private theorem intP_eval (x : Binary64) :
    intP.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((intF x).1, (intF x).2, ()) := by
  refine e64InShellIRG_eval wHiT64 wLoInT (mainF := mainF) (fun x ax => ?_) x
  refine exIR_eval _ _ x ax _ (accSplit (accF _)) ?_ (by decide)
  have h := accInE10_ir Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D
  simp only [accSplitIR, accSplit, absF, Exp.evalP, Env.get]
  rw [h]

private theorem hardIR_noRnd (l : List (ℕ × ℕ × ℤ)) (Γ : List Ty) :
    (hardIR (accInCallE10 Mathri.Exp10.F64.Inst.I Mathri.Exp2.F64.Data.D) l Γ).noRnd = true := by
  induction l with
  | nil => exact Mathri.Exp2.F64.AnyMode.NoFma.In.accInCallG_noRnd _ _ _ _
  | cons p t ih =>
    obtain ⟨a, c, E⟩ := p
    simp only [hardIR, Exp.noRnd, ih, Bool.and_self]

private theorem exIR_noRnd (l : List (ℕ × ℕ × ℕ)) (r : Exp MainCtx (.tup [.f64, .u64]))
    (hr : r.noRnd = true) : (exIR l r).noRnd = true := by
  induction l with
  | nil => exact hr
  | cons p t ih =>
    obtain ⟨n, a, b⟩ := p
    simp only [exIR, Exp.noRnd, ih, Bool.and_self]

private theorem intP_noRnd : intP.noRnd = true := by
  have h : mainIR.noRnd = true := exIR_noRnd _ _ (by
    simp only [accSplitIR, Exp.noRnd, acc, accInE10, hardIR_noRnd, Bool.and_self])
  simp only [intP, e64InShellIRG, endsIR64, pairIR64, Exp.noRnd, h, Bool.and_self]

/-- **The integer interval version encloses.** -/
private theorem intF_spec : Exp10Spec64In intF := by
  obtain ⟨hn, hi, hni⟩ := e64InShellG_special wHiT64 wLoInT mainF
  refine ⟨fun x hx => ?_, hn, hi, hni⟩
  unfold intF
  rcases e10InShell_fin mainF hx with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨hl, hX, ht, he⟩
  · rw [he]; exact encl_maxT h
  · rw [he]; exact encl_minT h
  · rw [he]; exact encl_tinyT hx h
  · rw [he]
    have hv := exp10_ge_min hl
    have hlt : val x * (Real.log 10 / Real.log 2) < 1024 := by linarith only [hX]
    unfold mainF
    rcases exactM_spec e10Ex64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
        (accSplit (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))) with
      ⟨p, hp, hu, hr⟩ | ⟨hne, hr⟩
    · rw [hr]; exact exact_enclX hp hu
    · rw [hr]
      have hex : Mathri.TMD.exp10Exact64.contains (ExecFloat.Binary.toNatBits x) = false := by
        rw [Bool.eq_false_iff, show Mathri.TMD.exp10Exact64 = e10Ex64.map (·.2.1) by decide]
        intro h
        obtain ⟨p, hp, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 h)
        exact hne p hp (by rw [e])
      have hA := accInE10_spec (I := Mathri.Exp10.F64.Inst.I) Mathri.Exp10.F64.Inst.instI
        Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK Mathri.TMD.exp10_in_tmd
      exact enclX_of_ne (hA x hx hl hX ht hex)
        (e10_ne Mathri.TMD.exp10_in_tmd hx hl hlt ht hex) hv

/-- The program of `mathri_exp10_in` without FMA in every rounding mode. -/
def inFn : Fn1DI :=
  inFnG "exp10_in: the two neighboring doubles around 10^x, the lower one first. The float operations \
      may round in any mode."
    (fun {_} => a10KerNfIR) 0x3c70000000000000#64 0x0400000000000000#64 "exp10_in_int_any" intP
    "mathri_exp10_in"

theorem inFn_spec (m : Mode) : Exp10Spec64In (inFn.runM m) := by
  have run : ∀ x, inFn.runM m x = _ := fun x =>
    inFnG_encl m (ker := a10KerNf) (kerIR := fun {_} => a10KerNfIR)
      (fun m' pool _ x' ρ => a10KerNfIR_evalM m' pool x' ρ) intP_noRnd _ x (intP_eval x)
      (hi := wHiT64) (cut := wLoInT) (main := mainF) rfl (by decide) (by decide)
  have hr : ∀ x, ((rangeIR 0x3c70000000000000#64 0x0400000000000000#64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔ 967 * 2 ^ 52 ≤
        ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1031 * 2 ^ 52) := fun x =>
    rangeIR_iff (by decide) x
  obtain ⟨hf, hn, hi, hni⟩ := intF_spec
  -- outside the range, the integer version
  have out : ∀ x, ¬ (967 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1031 * 2 ^ 52) → inFn.runM m x = intF x := by
    intro x h
    rw [run, ite_eq_right (fun c => h ((hr x).1 c))]
  have nonfin : ∀ x, ¬ Fin64 x → inFn.runM m x = intF x := by
    intro x hx
    refine out x fun h => hx ((fin_iff_word64 x).2 ?_)
    have := toNatBits_lt64 x
    omega
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases h : 967 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1031 * 2 ^ 52
    · rw [run, ite_eq_left ((hr x).2 h)]
      have h2 : |val x| < 256 := by
        have := (word_cmp hx (c := 1031 * 2 ^ 52) (by norm_num)).1 h.2
        rwa [show wordAbs (1031 * 2 ^ 52) = 256 by unfold wordAbs; norm_num] at this
      have hL : 0 ≤ Real.log 10 / Real.log 2 ∧ Real.log 10 / Real.log 2 ≤ 34 / 10 := by
        have h0 := Mathri.Real.log2_pos
        refine ⟨div_nonneg (Real.log_nonneg (by norm_num)) h0.le, ?_⟩
        rw [div_le_iff₀ h0]
        have a : Real.log 10 ≤ Real.log 2 * (34 / 10) := by
          have e : Real.log ((10 : ℝ) ^ 10) ≤ Real.log ((2 : ℝ) ^ 34) :=
            Real.log_le_log (by norm_num) (by norm_num)
          rw [Real.log_pow, Real.log_pow] at e
          push_cast at e
          linarith only [e]
        linarith only [a]
      have hX : |val x * (Real.log 10 / Real.log 2)| ≤ 256 * (34 / 10) := by
        rw [abs_mul, abs_of_nonneg hL.1]
        exact mul_le_mul h2.le hL.2 hL.1 (by norm_num)
      have bnd := abs_le.1 hX
      have hK : KerAt (a10KerNf m x) ((10 : ℝ) ^ val x) := by
        obtain ⟨ie, -, h1ie, hsc, fth, ffl, t1, t2, hfl, hv⟩ :=
          a10KerNf_spec m hx (lt_trans h2 (by norm_num))
        rw [exp10_eq_two_rpow]
        refine ⟨ie, _, h1ie, hsc, fth, ffl, t1, t2, hfl, hv, ?_, ?_⟩
        · rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]; congr 1; ring
        · rw [← Real.rpow_intCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [bnd.1])
      refine endsDD_enclX m (hlM_near m hK ?_ ?_) (hf x hx)
      · rw [exp10_eq_two_rpow, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [bnd.1])
      · rw [exp10_eq_two_rpow, ← Real.rpow_intCast]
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

/-- `mathri_exp10_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := exp10In
  onRun f := Exp10Spec64In f
  promise_iff f := by
    show Exp10Spec64In f.run ↔ Exp10Spec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Exp10.F64.AnyMode.NoFma.In.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Exp10.F64.AnyMode.NoFma.In.inFn_spec"

end Mathri.Exp10.F64.AnyMode.NoFma.In
