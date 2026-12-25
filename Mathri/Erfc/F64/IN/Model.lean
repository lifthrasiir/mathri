/-
What the binary64 `erfc_in` computes in round-to-nearest (`ecfcInMT`), and the proof that the
program of `Mathri.Erfc.ecfcInIR` computes it (`ecfcInFn_run`). The paths are the models `ctInT`,
`csInT`, `cfInT` on the steps `ctInZ`, `csInZ`, `cfInZ` (`IN/Tiny`, `IN/Small`, `IN/Big`) and the
cell word of the accurate path.
-/
module

public import Mathri.Erfc.F64.IN.Fn
import Mathri.Sin.F64.IN.FastIR

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Sin (zStep mask_ofNat)
open Mathri.Erf (e64KerIR_evalM e64IdxIR zivLb zivUb ecrE wTiny64 wSmall64 wBig64 erfTab)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erfc.F64.CR.SmallData (zEc Kc)

/-- A finite word: its magnitude below `∞`'s. -/
abbrev finW (z : Binary64) : Prop :=
  (bits64 z &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000

/-- The ends of the cell `n` from the sign word `sg`. -/
def cellEndsE (sg n : BitVec 64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.ofNatBits (cellInW sg n).1.toNat,
    ExecFloat.Binary.ofNatBits (cellInW sg n).2.toNat)

/-- A pair as the tuple the program returns. -/
def tripE (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

/-- The cell word the accurate path returns. -/
noncomputable def eacNR (x : Binary64) : BitVec 64 :=
  eacN0.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- The ends of a path: those of its step `z` when it is finite, else those of the accurate path;
`fin` is the finite result, `z` the step. -/
noncomputable def pathT (nacc : Binary64 → BitVec 64) (x z r : Binary64) :
    Binary64 × Binary64 × Unit :=
  if finW z then tripE (endsSF r (bits64 r)) else tripE (cellEndsE 0#64 (nacc x))

/-- `2^-55 ≤ |x| < 2^-30`. -/
noncomputable def ctInT (nacc : Binary64 → BitVec 64) (x : Binary64) :
    Binary64 × Binary64 × Unit :=
  pathT nacc x (ctInZ x) (ctInZ x)

/-- `2^-30 ≤ |x|`, `x < 7/16` or `-95/16 < x < 0`. -/
noncomputable def csInT (nacc : Binary64 → BitVec 64) (x : Binary64) :
    Binary64 × Binary64 × Unit :=
  pathT nacc x (csInZ x) (csInZ x)

/-- `7/16 ≤ x < 26.5`. -/
noncomputable def cfInT (nacc : Binary64 → BitVec 64) (x : Binary64) :
    Binary64 × Binary64 × Unit :=
  pathT nacc x (cfInZ x) (cfInS x)

/-- The program, on the paths `ct`, `cs`, `cf` and the cell word `nacc`. -/
noncomputable def ecfcInMGT (ct cs cf : Binary64 → Binary64 × Binary64 × Unit)
    (nacc : Binary64 → BitVec 64) (x : Binary64) : Binary64 × Binary64 × Unit :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax.toNat < crW55 then
      (if ax = 0#64 then (f64w wOne64, f64w wOne64, ())
        else tripE (cellEndsE 0#64 (BitVec.ofNat 64
          (if ux.toNat < 0x8000000000000000 then nBelow1 else nAbove1))))
    else if ax.toNat < wTiny64 then ct x
    else if ux.toNat < crWNeg then
      if (ux + 0x8000000000000000#64).toNat < crWSm then cs x
      else if ax.toNat < wFast then cf x
      else if ax.toNat < wZero then tripE (cellEndsE 0#64 (nacc x))
      else tripE (cellEndsE 0#64 (BitVec.ofNat 64 0))
    else tripE (cellEndsE 0#64 (BitVec.ofNat 64 nBelow2))
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then (f64w 0, f64w 0, ())
      else (f64w wTwo, f64w wTwo, ()))
  else (f64w Erf.eNaN64, f64w Erf.eNaN64, ())

/-- The program in round-to-nearest. -/
noncomputable def ecfcInM (x : Binary64) : Binary64 × Binary64 :=
  ((ecfcInMGT (ctInT eacNR) (csInT eacNR) (cfInT eacNR) eacNR x).1,
    (ecfcInMGT (ctInT eacNR) (csInT eacNR) (cfInT eacNR) eacNR x).2.1)

/-! ## The program computes the model -/

section
variable (pool : Nat → Binary32)

theorem endsSIR_evalM' {Γ : List Ty} (c : Binary64) (e : BitVec 64) (ρ : Env Γ) :
    endsSIR.evalM .nearest pool (.cons e (.cons c ρ)) =
      ((endsSF c e).1, (endsSF c e).2, ()) := by
  simp only [endsSIR, endsSF, Exp.evalM, Env.get]

theorem zStepEIR_evalM {Γ : List Ty} (E l h : Binary64) (ρ : Env Γ) :
    (zStepEIR (Γ := Γ)).evalM .nearest pool (.cons E (.cons l (.cons h ρ))) = zStep E h l := by
  simp only [zStepEIR, Exp.evalM, Env.get, mask_ofNat, decide_eq_true_eq, zStep, stepZ]
  have e1 : h * E = ExecFloat.Binary.mul h E := rfl
  have e2 : h + l = ExecFloat.Binary.add h l := rfl
  have e3 : h - ExecFloat.Binary.add h l = ExecFloat.Binary.sub h (ExecFloat.Binary.add h l) := rfl
  have e4 : ExecFloat.Binary.sub h (ExecFloat.Binary.add h l) + l =
      ExecFloat.Binary.add (ExecFloat.Binary.sub h (ExecFloat.Binary.add h l)) l := rfl
  rw [e1, e2, e3, e4]

theorem stepCallE_evalM {Γ : List Ty} (H L E : Exp Γ .f64) (ρ : Env Γ) :
    (stepCallE H L E).evalM .nearest pool ρ =
      zStep (E.evalM .nearest pool ρ) (H.evalM .nearest pool ρ) (L.evalM .nearest pool ρ) := by
  simp only [stepCallE, Exp.evalM, Env.pushT, List.reverseAux]
  exact zStepEIR_evalM pool _ _ _ _

theorem call_evalM1 {Γ : List Ty} {t : Ty} (name : String) (hint : Inline) (B : Exp [.f64] t)
    (x : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64]) (params := ["x"]) name hint B (.tcons x .tnil)).evalM .nearest pool ρ =
      B.evalM .nearest pool (.cons (x.evalM .nearest pool ρ) .nil) := by
  simp only [Exp.evalM, Env.pushT, List.reverseAux]

theorem accPairIR_evalM {Γ : List Ty} (B : Exp [.f64] .u64) (nacc : Binary64 → BitVec 64)
    (hB : ∀ x, B.evalM .nearest pool (.cons x .nil) = nacc x) (x : Exp Γ .f64) (ρ : Env Γ) :
    (accPairIR B x).evalM .nearest pool ρ =
      tripE (cellEndsE 0#64 (nacc (x.evalM .nearest pool ρ))) := by
  have h1 : (accNCallE B x).evalM .nearest pool ρ =
      nacc (x.evalM .nearest pool ρ) := by
    unfold accNCallE
    rw [call_evalM1]
    exact hB _
  unfold accPairIR
  simp only [Exp.evalM, h1, cellInIR_evalM]
  rfl

theorem ctInIR_evalM (B : Exp [.f64] .u64) (nacc : Binary64 → BitVec 64)
    (hB : ∀ x, B.evalM .nearest pool (.cons x .nil) = nacc x) (x : Binary64) :
    (ctInIR B).evalM .nearest pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      ctInT nacc x := by
  unfold ctInIR ctInT pathT ctInZ c64Tiny
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, stepCallE_evalM,
    accPairIR_evalM pool B nacc hB, endsSIR_evalM', finIRe]
  rfl

theorem csInIR_evalM (B : Exp [.f64] .u64) (nacc : Binary64 → BitVec 64)
    (hB : ∀ x, B.evalM .nearest pool (.cons x .nil) = nacc x) (x : Binary64) :
    (csInIR B).evalM .nearest pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      csInT nacc x := by
  unfold csInIR
  rw [csPre_evalM .nearest pool _ _ _ x (e64KerIR_evalM .nearest pool _ x)]
  unfold csInTail csInT pathT csInZ csInE c64Small csE ecrE csEnv c64SmallP
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, stepCallE_evalM,
    accPairIR_evalM pool B nacc hB, endsSIR_evalM', finIRe]
  rfl

theorem cfInIR_evalM (B : Exp [.f64] .u64) (nacc : Binary64 → BitVec 64)
    (hB : ∀ x, B.evalM .nearest pool (.cons x .nil) = nacc x) (x : Binary64) :
    (cfInIR B F64.CR.FastData.words F64.CR.FastData.zE).evalM .nearest pool
        (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = cfInT nacc x := by
  unfold cfInIR
  rw [cfPre_evalM]
  unfold cfInTail cfInT pathT cfInZ cfInS cfInZG cfInSG cfInE cfBigM cfMul cfNorm c64Comb cfWl cfA
    cfT1 cfKf c64Sh c64Sq c64J c64Scale c64Idx cfEnv axw
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, stepCallE_evalM,
    accPairIR_evalM pool B nacc hB, endsSIR_evalM', finIRe]
  rfl

theorem cellConstIR_evalM {Γ : List Ty} (n : ℕ) (ρ : Env Γ) :
    (cellConstIR (Γ := Γ) n).evalM .nearest pool ρ =
      tripE (cellEndsE 0#64 (BitVec.ofNat 64 n)) := by
  simp only [cellConstIR, Exp.evalM, cellInIR_evalM]
  rfl

theorem ecfcInGG_evalM (B : Exp [.f64] .u64) (CT CS CF : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]))
    (nacc : Binary64 → BitVec 64) (ct cs cf : Binary64 → Binary64 × Binary64 × Unit)
    (hB : ∀ x, B.evalM .nearest pool (.cons x .nil) = nacc x)
    (hCT : ∀ x, CT.evalM .nearest pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = ct x)
    (hCS : ∀ x, CS.evalM .nearest pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = cs x)
    (hCF : ∀ x, CF.evalM .nearest pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = cf x)
    (x : Binary64) :
    (ecfcInGG B CT CS CF).evalM .nearest pool (.cons x .nil) = ecfcInMGT ct cs cf nacc x := by
  unfold ecfcInGG ecfcInMGT
  have hax : axw x = bits64 x &&& 0x7fffffffffffffff#64 := rfl
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cellConstIR_evalM, cellInIR_evalM,
    accPairIR_evalM pool B nacc hB,
    BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (BitVec.ofNat 64 crW55).toNat = crW55 from rfl,
    show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl,
    show (BitVec.ofNat 64 crWNeg).toNat = crWNeg from rfl,
    show (BitVec.ofNat 64 crWSm).toNat = crWSm from rfl,
    show (BitVec.ofNat 64 wFast).toNat = wFast from rfl,
    show (BitVec.ofNat 64 wZero).toNat = wZero from rfl, Erf.eNaN64, ← hax, hCT, hCS, hCF]
  unfold tripE cellEndsE f64w bits64
  split_ifs <;> rfl

end

end Mathri.Erfc

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The program computes `ecfcInM`. -/
theorem ecfcInFn_run (x : Binary64) : ecfcInFn.run x = ecfcInM x := by
  rw [← Fn1DI.runM_nearest]
  unfold Fn1DI.runM ecfcInFn ecfcInIR ecfcInM
  simp only
  have hB : ∀ y, eacN0.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) =
      eacNR y := fun y => rfl
  rw [ecfcInGG_evalM (fun w => ExecFloat.Binary.ofNatBits w) eacN0 _ _ _ eacNR (ctInT eacNR)
    (csInT eacNR) (cfInT eacNR) hB
    (ctInIR_evalM _ eacN0 eacNR hB) (csInIR_evalM _ eacN0 eacNR hB)
    (cfInIR_evalM _ eacN0 eacNR hB) x]

end Mathri.Erfc
