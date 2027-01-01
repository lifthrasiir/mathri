/-
What `Mathri.Erfc.nfcInFn` computes in the mode `m`, as a Lean function (`Mathri.Erfc.nfcInM`).
-/
module

public import Mathri.Erfc.F64.AnyMode.NoFma.Fn
public import Mathri.Erf.F64.AnyMode.NoFma.Model

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats

/-- `σ·z`, `σ` the sign that `x` has not. -/
def nfcZs (x z : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (bits64 z ^^^ ((bits64 x &&& 0x8000000000000000#64) ^^^ 0x8000000000000000#64)).toNat

/-- The pair of `erfc x` and the factor of the width, from the word of an `a` of the rows' range. -/
def nfcRow (m : Mode) (T : List (BitVec 64)) (am : BitVec 64) (x : Binary64) :
    Binary64 × Binary64 × Binary64 :=
  let z := sub64M m (f64w am.toNat) (sub64M m (f64w (nfJ am + BitVec.ofNat 64 rwM).toNat) (f64w rwM))
  let r := (nfJ am).setWidth 32 <<< 4
  let p := rowKerM false m (rowW T r (rcR x r)) z (nfcZs x z)
  (p.1, p.2, nfK m (f64w (rwAt T (rcR x r) 12)))

/-- The NaN of the undecided ends. -/
def nfcNan : Binary64 := ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- Whether `x` is in the range of the rows. -/
abbrev nfcCond (x : Binary64) : Prop :=
  ((bits64 x &&& 0x7fffffffffffffff#64) - BitVec.ofNat 64 riLo).toNat <
    (BitVec.ofNat 64 nfcP + (rcM x &&& BitVec.ofNat 64 nfcD)).toNat

/-- The program in the mode `m`. -/
noncomputable def nfcInM (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  if nfcCond x then
    let R := nfcRow m T (bits64 x &&& 0x7fffffffffffffff#64) x
    endsDD m R.2.2 R.1 R.2.1 (nfcNan, nfcNan)
  else erfcInTail (fun _ => (nfcNan, nfcNan)) x

variable {Γ : List Ty}

theorem nfcRowIR_evalM (m : Mode) (T : List (BitVec 64)) (am mm ax ux : BitVec 64) (x : Binary64)
    (hm : mm = rcM x) (hu : ux = bits64 x) (ρ : Env Γ) :
    (nfcRowIR T).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons am (.cons mm (.cons ax (.cons ux ρ)))) =
      ((nfcRow m T am x).1, (nfcRow m T am x).2.1, (nfcRow m T am x).2.2, ()) := by
  subst hm hu
  have hj : ∀ (e : Env (.u64 :: .u64 :: .u64 :: .u64 :: Γ)),
      e = .cons am (.cons (rcM x) (.cons ax (.cons (bits64 x) ρ))) →
      (nfJIR (Γ := .u64 :: .u64 :: .u64 :: Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) e = nfJ am := by
    rintro e rfl
    simp only [nfJIR, nfJ, Exp.evalM, Env.get, decide_eq_true_eq]
    rfl
  simp only [nfcRowIR, Exp.evalM, Env.get, hj _ rfl, rowKerMIR_evalM, rwIR]
  rfl

private theorem nanIR_evalM (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    nfcNanIR.evalM m pool ρ = (nfcNan, nfcNan, ()) := rfl

private theorem tailIR_evalM (m : Mode) (x : Binary64) (mm : BitVec 64) (ρ : Env Γ) :
    nfcTailIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons mm (.cons (absW x) (.cons (bits64 x) (.cons x ρ)))) =
      tup2 (erfcInTail (fun _ => (nfcNan, nfcNan)) x) := by
  unfold nfcTailIR erfcInTail tup2
  have hs : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have e1 : (BitVec.ofNat 64 (riLo - 1)).toNat = riLo - 1 := rfl
  have e2 : (BitVec.ofNat 64 (0x7ff0000000000000 - wZero)).toNat = 0x7ff0000000000000 - wZero := rfl
  have e3 : (BitVec.ofNat 64 (0xfff0000000000000 - rtM)).toNat = 0xfff0000000000000 - rtM := rfl
  have e4 : (0x8000000000000000#64).toNat = 0x8000000000000000 := rfl
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, e1, e2, e3, e4, hs, nanIR_evalM]
  split_ifs <;> rfl

theorem nfcInFn_runM (m : Mode) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (nfcInFn T name).runM m x = nfcInM m T x := by
  unfold Fn1DI.runM nfcInFn nfcInM
  simp only [nfcInIR, Exp.evalM, Env.get, decide_eq_true_eq]
  by_cases h : nfcCond x
  · rw [ite_eq_left h]
    erw [ite_eq_left h]
    erw [ite_eq_left h]
    simp only [Env.pushT]
    erw [nfcRowIR_evalM m T _ _ _ _ x rfl rfl]
    erw [endsVIR_evalM m nfcNanIR _ _ _ _ (nfcNan, nfcNan) (fun _ _ _ _ => rfl)]
  · rw [ite_eq_right h]
    erw [ite_eq_right h]
    erw [tailIR_evalM]
    rfl

end Mathri.Erfc
