/-
The programs of the binary64 `k0`, `k1` (`anyK`) and `k0e`, `k1e` (`anyKE`) outside round-to-nearest, in the caller's mode, with FMA
(`Mathri.TryMode`; docs/besselk.md), and their models. The rows from 1/4 on and the root are those of round-to-nearest in the mode
(`dirPM`, `farVM`), and at the end

    k0, k1      times e^(-x) (`expEndM`), for 1/4 ≤ x < 600; 0 from 745 on
    k0e, k1e    the sum of the pair, faithful in every mode (`fixDD`)
    next to 0   K₀(x) = log(2/x) - γ (`lnAddM`), K₁(x) = 1/x
    elsewhere   NaN, undecided
-/
module

public import Mathri.Special.BesselIn.F64.AnyMode.Scaled
public import Mathri.Special.BesselK.F64.Fn
public import Mathri.Asinh.F64.AnyMode.LnAdd
import Mathri.Special.BesselIn.F64.AnyMode.Run

@[expose] public section

namespace Mathri.Special.BesselK.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.BesselI.F64
  Mathri.Special.BesselK.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn nm wOne)
open Mathri.Special.Shi.F64 (rowCall)
open Mathri.Log2 (L64Words)
open Mathri.Asinh (lnAddM lnAddMIR lnAddMIR_evalM)
open Mathri.Special.BesselIn.F64 (w58 w500 wm500 wNaN wOneB expEndM)
open Mathri.Special.BesselIn.F64.AnyMode (expEndIR expEndIR_evalM farVMIR farVMIR_evalM sumM sumFIR sumFIR_evalM ite_evalM let_evalM
  note_evalM unpack_evalM rowCall_evalM)

/-- The words of `1/4`, `600`, `2^-1022`, `2^-34`, `2^-68`, `2^-980`; those of `-gK`, `1/2`, `3/2` and -1. -/
def wQ : BitVec 64 := 0x3fd0000000000000#64
def w600 : BitVec 64 := 0x4082c00000000000#64
def wMn : BitVec 64 := 0x0010000000000000#64
def w34 : BitVec 64 := 0x3dd0000000000000#64
def w68 : BitVec 64 := 0x3bb0000000000000#64
def w980 : BitVec 64 := 0x02b0000000000000#64
def wNG : ℕ := 0xbfbdadb014541eb2
def wHf : ℕ := 0x3fe0000000000000
def w3h : ℕ := 0x3ff8000000000000
def wM1 : ℕ := 0xbff0000000000000

/-! ## The models -/

section
variable (m : Mode) (T : List (BitVec 64))

/-- The row of `x`. -/
noncomputable def rowP (x : Binary64) : Binary64 × Binary64 := dirPM m T (ixY 48 (BitVec.ofNat 32 16336) x) x

/-- `K_n(x)`, `1/4 ≤ x < 600`. -/
noncomputable def mainK (E : List (BitVec 64)) (u : BitVec 64) (x : Binary64) : Binary64 :=
  if u.toNat < w32.toNat then expEndM E m (d64 w8th) (rowP m T x).1 (rowP m T x).2 (-x)
  else
    let r := ExecFloat.Binary.div (d64 wOne) x m
    expEndM E m (d64 w8th) (farVM m T 112 x r r).1 (farVM m T 112 x r r).2 (-x)

/-- `1/x`, `x ≤ 2^-60`, never above it: `3/2 - (1/2 + x)` is `1 - 2^-53` in the mode towards `+∞`, and 1 in the others. -/
noncomputable def rcpM (X : Binary64) : Binary64 :=
  ExecFloat.Binary.div (ExecFloat.Binary.sub (d64 w3h) (ExecFloat.Binary.add (d64 wHf) X m) m) X m

/-- `1/x` with its residual, faithful. -/
noncomputable def rcpF (X : Binary64) : Binary64 :=
  let q := ExecFloat.Binary.div (d64 wOne) X m
  fixDD m q (ExecFloat.Binary.mul (-(ExecFloat.Binary.fma q X (d64 wM1) m)) q m)

/-- Where `mainK` does not run. -/
noncomputable def edgeK (W : L64Words) (n : ℕ) (u : BitVec 64) (x : Binary64) : Binary64 :=
  if n = 0 then
    if (u - wMn).toNat < (w34 - wMn).toNat then -(lnAddM m W x (d64 wNG))
    else ofW (if (u - wMx).toNat < (wInf - wMx + 1#64).toNat then 0#64 else wNaN)
  else
    if (u - wMn).toNat < (w60 - wMn).toNat then rcpM m (if u.toNat < w60.toNat then x else d64 wOne)
    else ofW (if (u - wMx).toNat < (wInf - wMx + 1#64).toNat then 0#64 else wNaN)

/-- `k0`, `k1`. -/
noncomputable def kDM (E : List (BitVec 64)) (W : L64Words) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x
  if (u - wQ).toNat < (w600 - wQ).toNat then mainK m T E u x else edgeK m W n u x

/-- `e^x·K_n(x)` from 32 on. -/
noncomputable def farKM (u : BitVec 64) (x : Binary64) : Binary64 :=
  let A := if u.toNat < w500.toNat then x else ExecFloat.Binary.mul x (d64 wm500) m
  let r := ExecFloat.Binary.div (d64 wOne) A m
  let P := farVM m T 112 A r (if u.toNat < w58.toNat then r else d64 0)
  sumM m P.1 P.2 (if u.toNat < w500.toNat then d64 w8th else d64 wm253)

/-- Where the rows of `k0e` and `k1e` do not run. -/
noncomputable def edgeKE (W : L64Words) (n : ℕ) (u : BitVec 64) (x : Binary64) : Binary64 :=
  if n = 0 then
    if (u - wMn).toNat < (w68 - wMn).toNat then -(lnAddM m W x (d64 wNG))
    else ofW (if u = wInf then 0#64 else wNaN)
  else
    ofW (if (u - w980).toNat < (w60 - w980).toNat then bw (rcpF m (ofW (if (u - w980).toNat < (w60 - w980).toNat then u else wOneB)))
      else if u = wInf then 0#64 else wNaN)

/-- `k0e`, `k1e`. -/
noncomputable def keDM (W : L64Words) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x
  if (u - wQ).toNat < (wInf - wQ).toNat then
    if u.toNat < w32.toNat then sumM m (rowP m T x).1 (rowP m T x).2 (d64 w8th) else farKM m T u x
  else edgeKE m W n u x

end

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `rowP`, on `[u, x, …]`. -/
def rowMIR (pre : String) (T : List (BitVec 64)) : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "x < 32: 8*exp(x)*K(x) from the row of x.") <|
  .let_ "r" (ixYIR 48 (BitVec.ofNat 32 16336) (v# 1)) (rowCall pre true T (v# 2) (v# 0))

/-- What `expEndM` takes, on `[u, x, …]`. -/
def argKMIR (pre : String) (T : List (BitVec 64)) : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64, .f64]) :=
  .ite (.ult (v# 0) (.word w32))
    (.unpack (names := ["p", "q"]) (rowMIR pre T) <|
     .tcons (.f64 w8th) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.neg64 (v# 3)) .tnil))))
    (.note (.rem "x >= 32: 8*sqrt(x)*exp(x)*K(x) from the row of 1/x.") <|
     .let_ "rx" (.div64 (.f64 wOne) (v# 1)) <|
     .unpack (names := ["p", "q"]) (.let_ "A" (v# 2) (.let_ "r1" (v# 1) (.let_ "t" (v# 0) (farVMIR pre T 112)))) <|
     -- [q, p, rx, u, x, …]
     .tcons (.f64 w8th) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.neg64 (v# 4)) .tnil))))

/-- `-(lnAddM m W x (-gK))`, on `[u, x, …]`. -/
def logKIR (W : L64Words) : Exp (.u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "K0(x) = log(2) - gamma - log(x) next to 0.") <|
  .let_ "ng" (.f64 wNG) <|
  .let_ "X" (v# 2) <|
  .neg64 (lnAddMIR W)

/-- The underflow flag, where the result is 0 for a finite argument. -/
def ufFlag {t : Ty} (u : Exp Γ .u64) (e : Exp Γ t) : Exp Γ t :=
  .flag .underflow (.ofBits64 (.ite (.ult (.isub u (.word wMx)) (.word (wInf - wMx))) (.word wOneB) (.word 0#64))) e

/-- `rcpM`, on `[X, …]`. -/
def rcpMIR : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "1/x never above it: 1.5 - (0.5 + x) is 1 - 2^-53 rounding up, and 1 in the other modes.") <|
  .div64 (.sub64 (.f64 w3h) (.add64 (.f64 wHf) (v# 0))) (v# 0)

/-- `rcpF`, on `[X, …]`. -/
def rcpFIR : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "1/x with its residual.") <|
  .let_ "q" (.div64 (.f64 wOne) (v# 0)) <|
  .let_ "h" (v# 0) <|
  .let_ "lo" (.mul64 (.neg64 (.fma64 (v# 1) (v# 2) (.f64 wM1))) (v# 1)) sumFIR

/-- `0` from 745 to `∞`, else NaN, of the word `u`. -/
def zeroIR (u : Exp Γ .u64) : Exp Γ .u64 :=
  .ite (.ult (.isub u (.word wMx)) (.word (wInf - wMx + 1#64))) (.word 0#64) (.word wNaN)

/-- `edgeK`, on `[u, x]`. -/
def edgeKIR (W : L64Words) (n : ℕ) : Exp [.u64, .f64] .f64 :=
  if n = 0 then
    .ite (.ult (.isub (v# 0) (.word wMn)) (.word (w34 - wMn))) (logKIR W) <|
    .note (.rem "0 from 745 on; NaN, undecided, elsewhere.") <|
    ufFlag (v# 0) (.ofBits64 (zeroIR (v# 0)))
  else
    .note (.rem "K1(x) = 1/x next to 0; 0 from 745 on; NaN, undecided, elsewhere.") <|
    ufFlag (v# 0) <|
    .let_ "one" (.f64 wOne) <|
    .let_ "X" (.ite (.ult (v# 1) (.word w60)) (v# 2) (v# 0)) <|
    .let_ "r" rcpMIR <|
    .let_ "z" (.ofBits64 (zeroIR (v# 3))) <|
    .ite (.ult (.isub (v# 4) (.word wMn)) (.word (w60 - wMn))) (v# 1) (v# 0)

/-- `sumM` with its scale, on `[q, p, t, ra, A, as, u, x, …]`. -/
def farKOutMIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64 :=
  .let_ "c" (.ite (.ult (v# 6) (.word w500)) (.f64 w8th) (.f64 wm253)) <|
  .let_ "s" (.let_ "h" (v# 2) (.let_ "lo" (v# 2) sumFIR)) <|
  .mul64 (v# 0) (v# 1)

/-- `farKM`, on `[u, x, …]`. -/
def farKMIR (pre : String) (T : List (BitVec 64)) : Exp (.u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "x >= 32: 8*sqrt(x)*exp(x)*K(x) from the row of 1/x, which is as good as 0 from 2^58 on; 2^-500 keeps the") <|
  .note (.rem "residuals of large x in range.") <|
  .let_ "as" (.mul64 (v# 1) (.f64 wm500)) <|
  .let_ "A" (.ite (.ult (v# 1) (.word w500)) (v# 2) (v# 0)) <|
  .let_ "ra" (.div64 (.f64 wOne) (v# 0)) <|
  .let_ "t" (.ite (.ult (v# 3) (.word w58)) (v# 0) (.f64 0)) <|
  -- [t, ra, A, as, u, x, …]
  .unpack (names := ["p", "q"]) (farVMIR pre T 112) farKOutMIR

/-- `edgeKE`, on `[u, x]`. -/
def edgeKEIR (W : L64Words) (n : ℕ) : Exp [.u64, .f64] .f64 :=
  if n = 0 then
    .ite (.ult (.isub (v# 0) (.word wMn)) (.word (w68 - wMn))) (logKIR W) <|
    .note (.rem "0 at infinity; NaN, undecided, elsewhere.") <|
    .ofBits64 (.ite (.eq (v# 0) (.word wInf)) (.word 0#64) (.word wNaN))
  else
    .note (.rem "exp(x)*K1(x) = 1/x next to 0; 0 at infinity; NaN, undecided, elsewhere.") <|
    .let_ "X" (.ofBits64 (.ite (.ult (.isub (v# 0) (.word w980)) (.word (w60 - w980))) (v# 0) (.word wOneB))) <|
    .let_ "rb" (.bits64 rcpFIR) <|
    .let_ "zb" (.ite (.eq (v# 2) (.word wInf)) (.word 0#64) (.word wNaN)) <|
    .ofBits64 (.ite (.ult (.isub (v# 3) (.word w980)) (.word (w60 - w980))) (v# 1) (v# 0))

end

/-- `k0`, `k1` in the caller's mode. -/
def anyK (pre : String) (T E : List (BitVec 64)) (W : L64Words) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "u" (.bits64 (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wQ)) (.word (w600 - wQ))) true)
    (.unpack (names := ["c", "p", "q", "y"]) (argKMIR pre T) (expEndIR E))
    (edgeKIR W n)⟩

/-- `k0e`, `k1e` in the caller's mode. -/
def anyKE (pre : String) (T : List (BitVec 64)) (W : L64Words) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "u" (.bits64 (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wQ)) (.word (wInf - wQ))) true)
    (.ite (.ult (v# 0) (.word w32))
      (.unpack (names := ["p", "l"]) (rowMIR pre T) (.mul64 sumFIR (.f64 w8th)))
      (farKMIR pre T))
    (edgeKEIR W n)⟩

/-! ## They are the models -/

section
variable {Γ : List Ty} (m : Mode)

private theorem rowMIR_evalM (pre : String) (T : List (BitVec 64)) (u : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (rowMIR pre T).evalM m rwPool (.cons (t := .u64) u (.cons x ρ)) = ((rowP m T x).1, (rowP m T x).2, ()) := by
  unfold rowMIR
  rw [note_evalM, let_evalM, rowCall_evalM]; rfl

private theorem mainKIR_evalM (pre : String) (T E : List (BitVec 64)) (u : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (Exp.unpack (names := ["c", "p", "q", "y"]) (argKMIR pre T) (expEndIR E)).evalM m rwPool (.cons (t := .u64) u (.cons x ρ)) =
      mainK m T E u x := by
  have hA : (argKMIR pre T).evalM m rwPool (.cons (t := .u64) u (.cons x ρ)) =
      if u.toNat < w32.toNat then (d64 w8th, (rowP m T x).1, (rowP m T x).2, -x, ())
      else (d64 w8th, (farVM m T 112 x (ExecFloat.Binary.div (d64 wOne) x m) (ExecFloat.Binary.div (d64 wOne) x m)).1,
        (farVM m T 112 x (ExecFloat.Binary.div (d64 wOne) x m) (ExecFloat.Binary.div (d64 wOne) x m)).2, -x, ()) := by
    unfold argKMIR
    refine ite_evalM m rfl ?_ ?_
    · rw [unpack_evalM, rowMIR_evalM]; rfl
    · rw [note_evalM, let_evalM, unpack_evalM, let_evalM, let_evalM, let_evalM]
      erw [farVMIR_evalM]; rfl
  unfold mainK
  show (expEndIR E).evalM m rwPool (Env.pushT ((argKMIR pre T).evalM m rwPool (.cons (t := .u64) u (.cons x ρ)))
    (Env.cons (t := .u64) u (Env.cons (t := .f64) x ρ))) = _
  rw [hA]
  split_ifs <;> exact expEndIR_evalM m E _ _ _ _ _

private theorem logKIR_evalM (W : L64Words) (u : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (logKIR W).evalM m rwPool (.cons (t := .u64) u (.cons x ρ)) = -(lnAddM m W x (d64 wNG)) := by
  unfold logKIR
  rw [note_evalM, let_evalM, let_evalM]
  exact congrArg (fun z : Binary64 => -z) (lnAddMIR_evalM W m rwPool x (d64 wNG) _)

private theorem ite_eq_evalM {t : Ty} (a c : Exp Γ .u64) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.eq a c) p q).evalM m rwPool ρ = if a.evalM m rwPool ρ = c.evalM m rwPool ρ then p.evalM m rwPool ρ else q.evalM m rwPool ρ := by
  simp only [Exp.evalM, decide_eq_true_eq]

private theorem edgeKIR_evalM (W : L64Words) (n : ℕ) (x : Binary64) :
    (edgeKIR W n).evalM m rwPool (.cons (t := .u64) (bw x) (.cons x .nil)) = edgeK m W n (bw x) x := by
  unfold edgeKIR edgeK ufFlag zeroIR
  by_cases h0 : n = 0
  · simp only [h0, ite_true]
    refine ite_evalM m rfl (logKIR_evalM m W _ _ _) ?_
    rw [note_evalM, Exp.evalM]
    exact congrArg ofW (ite_evalM m rfl rfl rfl)
  · simp only [h0, ite_false]
    rw [note_evalM, Exp.evalM, let_evalM, let_evalM, let_evalM, let_evalM]
    refine ite_evalM m rfl ?_ (congrArg ofW (ite_evalM m rfl rfl rfl))
    exact congrArg (rcpM m) (ite_evalM m rfl rfl rfl)

private theorem edgeKEIR_evalM (W : L64Words) (n : ℕ) (x : Binary64) :
    (edgeKEIR W n).evalM m rwPool (.cons (t := .u64) (bw x) (.cons x .nil)) = edgeKE m W n (bw x) x := by
  unfold edgeKEIR edgeKE
  by_cases h0 : n = 0
  · simp only [h0, ite_true]
    refine ite_evalM m rfl (logKIR_evalM m W _ _ _) ?_
    rw [note_evalM]
    exact congrArg ofW (ite_eq_evalM m _ _ _ _ _)
  · simp only [h0, ite_false]
    rw [note_evalM, let_evalM, let_evalM, let_evalM]
    refine congrArg ofW (ite_evalM m rfl ?_ (ite_eq_evalM m _ _ _ _ _))
    exact congrArg (fun w => bw (rcpF m (ofW w))) (ite_evalM m rfl rfl rfl)

private theorem farKOutMIR_evalM (q p t r A s x : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    farKOutMIR.evalM m rwPool (.cons q (.cons p (.cons t (.cons r (.cons A (.cons s (.cons (t := .u64) u (.cons x ρ)))))))) =
      sumM m p q (if u.toNat < w500.toNat then d64 w8th else d64 wm253) := by
  unfold farKOutMIR
  rw [let_evalM]
  exact congrArg (fun z : Binary64 => sumM m p q z) (ite_evalM m rfl rfl rfl)

private theorem farKMIR_evalM (pre : String) (T : List (BitVec 64)) (x : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (farKMIR pre T).evalM m rwPool (.cons (t := .u64) u (.cons x ρ)) = farKM m T u x := by
  have hA : ∀ s : Binary64, (Exp.ite (.ult (v# 1) (.word w500)) (v# 2) (v# 0) : Exp (.f64 :: .u64 :: .f64 :: Γ) .f64).evalM m rwPool
      (.cons s (.cons (t := .u64) u (.cons x ρ))) = if u.toNat < w500.toNat then x else s := fun s => ite_evalM m rfl rfl rfl
  have hu : ∀ r A s : Binary64, (Exp.ite (.ult (v# 3) (.word w58)) (v# 0) (.f64 0) :
      Exp (.f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64).evalM m rwPool
      (.cons r (.cons A (.cons s (.cons (t := .u64) u (.cons x ρ))))) = if u.toNat < w58.toNat then r else d64 0 :=
    fun r A s => ite_evalM m rfl rfl rfl
  unfold farKMIR farKM
  rw [note_evalM, note_evalM, let_evalM, let_evalM, hA, let_evalM, let_evalM, hu]
  show farKOutMIR.evalM m rwPool (Env.pushT ((farVMIR pre T 112).evalM m rwPool _) _) = _
  rw [farVMIR_evalM]
  exact farKOutMIR_evalM m _ _ _ _ _ _ _ _ _

end

theorem anyK_runM (pre : String) (T E : List (BitVec 64)) (W : L64Words) (n : ℕ) (name : String) (m : Mode) (x : Binary64) :
    (anyK pre T E W n name).runM m x = kDM m T E W n x := by
  unfold anyK kDM Fn1D.runM
  dsimp only
  rw [let_evalM]
  exact ite_evalM m rfl (mainKIR_evalM m pre T E _ x _) (edgeKIR_evalM m W n x)

theorem anyKE_runM (pre : String) (T : List (BitVec 64)) (W : L64Words) (n : ℕ) (name : String) (m : Mode) (x : Binary64) :
    (anyKE pre T W n name).runM m x = keDM m T W n x := by
  unfold anyKE keDM Fn1D.runM
  dsimp only
  rw [let_evalM]
  refine ite_evalM m rfl (ite_evalM m rfl ?_ (farKMIR_evalM m pre T x _ _)) (edgeKEIR_evalM m W n x)
  rw [unpack_evalM, rowMIR_evalM]; rfl

end Mathri.Special.BesselK.F64.AnyMode
