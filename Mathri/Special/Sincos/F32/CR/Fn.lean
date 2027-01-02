/-
The correctly rounded binary32 `sin` and `cos` at once, with FMA: for `2^-12 ≤ |x| < 2^20` one reduction and the row
kernel of `mathri_sinf_cr` on two rows, a quarter turn apart. To nearest it is that of `Mathri.Special.Sincos.F32.CR.RowRn`,
in the other modes that of `Mathri.Sin.F32.AnyMode.RowDir`, behind the lists of exceptions. Other inputs call the program
without FMA (`Mathri.Special.Sincos.F32.CR.Full`).
-/
module

public import Mathri.Special.Sincos.F32.CR.Full
public import Mathri.Special.Sincos.F32.CR.RowRn
public import Mathri.Sin.F32.AnyMode.RowDir

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Sin Mathri.Sin.Row FloatLib.Floats

/-- `y`, or the listed result of the word `ux`. -/
def listedIR {Γ : List Ty} (name : String) (H : ExHash) (E : List (ℕ × ℕ)) (y : Exp Γ .f32) (ux : Exp Γ .u32) : Exp Γ .f32 :=
  .call (ps := [.f32, .u32]) (params := ["y", "ux"]) name .hot (cpExcIR H E (v# 1)) (.tcons y (.tcons ux .tnil))

/-- The general program `g`, called. -/
def fullCall {Γ : List Ty} (g : Fn1I) (x : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f32]) (params := ["x"]) "sincosf_cr_full" .dontCare g.body (.tcons x .tnil)

/-- Round-to-nearest. -/
def rowRnIR (g : Fn1I) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Round-to-nearest, 2^-12 <= |x| < 2^20; other x go to the general program.") <|
  .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x10000000#32)) true)
    (.let_ "xd" (.ext (v# 0))
      (r20IR (rwC false)
        (.note (.rem "The kernel on row k mod 128, eight words each, and for cos a quarter turn on.") <|
         .let_ "k" (.trunc (.bits64 (v# 1)))
          (.let_ "sinx" (.let_ "rs" (v# 1) (.let_ "i8" (.shl (.and (v# 1) (.word 127#32)) 3) (.rnd ksinIR)))
          (.let_ "cosx" (.let_ "rc" (v# 2) (.let_ "j8" (.shl (.and (.iadd (v# 2) (.word 32#32)) (.word 127#32)) 3) (.rnd ksinIR)))
          (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))
    (fullCall g (v# 0))

/-- The other modes: `Es`, `Ec` the exceptions of the sine and the cosine. -/
def rowDirIR (Hs : ExHash) (Es : List (ℕ × ℕ)) (Hc : ExHash) (Ec : List (ℕ × ℕ)) (g : Fn1I) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "The directed modes, 2^-12 <= |x| < 2^20, in the caller's mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x10000000#32)) true)
    (rdIR 0x40345f306dc9c883 0x3f90000000000000 (v# 1)
      (.note (.rem "The kernel on row k mod 128, eight words each, and for cos a quarter turn on.") <|
       .let_ "sinx" (.let_ "i8" (.shl (.and (v# 1) (.word 127#32)) 3) (.rnd ksinIR))
      (.let_ "rc" (v# 1)
      (.let_ "cosx" (.let_ "j8" (.shl (.and (.iadd (v# 3) (.word 32#32)) (.word 127#32)) 3) (.rnd ksinIR))
        (.tcons (listedIR "sinf_cr_near" Hs Es (v# 2) (v# 8)) (.tcons (listedIR "cosf_cr_near" Hc Ec (v# 0) (v# 8)) .tnil))))))
    (fullCall g (v# 1)))

/-- The program, `g` the general one. -/
def rowFn (Hs : ExHash) (Es : List (ℕ × ℕ)) (Hc : ExHash) (Ec : List (ℕ × ℕ)) (g : Fn1I) (name : String) : Fn1I :=
  ⟨name, .ite F32.rneIR (rowRnIR g) (rowDirIR Hs Es Hc Ec g)⟩

private theorem listedIR_evalM (m : Mode) {Γ : List Ty} (name : String) {H : ExHash} {E : List (ℕ × ℕ)}
    (h : cpHashOK H E = true) (y : Exp Γ .f32) (ux : Exp Γ .u32) (ρ : Env Γ) :
    (listedIR name H E y ux).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      cpExc m E (ux.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) :=
  cpExcIR_evalM m h (v# 1) _ _

/-- The result `c` to nearest, over `g`. -/
def rnF (c : Bool) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then rndF (rnK c x) else g x

theorem rowFn_nearest (Hs : ExHash) (Es : List (ℕ × ℕ)) (Hc : ExHash) (Ec : List (ℕ × ℕ)) (g : Fn1I) (name : String) :
    (rowFn Hs Es Hc Ec g name).runM .nearest =
      fun x => (rnF false (fun x => (g.runM .nearest x).1) x, rnF true (fun x => (g.runM .nearest x).2) x) := by
  funext x
  unfold rowFn Fn1I.runM rowRnIR rnF
  simp only [Exp.evalM, F32.rneIR_evalM, Env.get, decide_eq_true_eq, decide_true, ite_true]
  change ((if dirIn _ then _ else _ : Ty.denote (.tup [.f32, .f32])).1,
    (if dirIn _ then _ else _ : Ty.denote (.tup [.f32, .f32])).2.1) = _
  by_cases h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]; rfl

/-- **In the other modes each result is that of `dirF`**, over the results of `g`. -/
theorem rowFn_runM {Hs Hc : ExHash} {Es Ec : List (ℕ × ℕ)} (hs : cpHashOK Hs Es = true) (hc : cpHashOK Hc Ec = true)
    (g : Fn1I) (name : String) {m : Mode} (hm : m ≠ .nearest) :
    (rowFn Hs Es Hc Ec g name).runM m =
      fun x => (dirF m false Es (fun x => (g.runM m x).1) x, dirF m true Ec (fun x => (g.runM m x).2) x) := by
  funext x
  unfold rowFn Fn1I.runM rowDirIR dirF
  simp only [Exp.evalM, F32.rneIR_evalM, hm, decide_false, Bool.false_eq_true, ite_false, Env.get, decide_eq_true_eq]
  change ((if dirIn _ then _ else _ : Ty.denote (.tup [.f32, .f32])).1,
    (if dirIn _ then _ else _ : Ty.denote (.tup [.f32, .f32])).2.1) = _
  by_cases h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · simp only [h, ite_true]
    rw [rdIR_evalM m _ _ _ _ _ x rfl]
    simp only [Exp.evalM, Env.get, ksinIR_evalM, listedIR_evalM m _ hs, listedIR_evalM m _ hc]
    rfl
  · simp only [h, ite_false]
    rfl

/-! ## The program of the SPMD versions -/

/-- To nearest the program without FMA (`fullRnIR`), whose kernel reads two words of a table a lane and not eight, and in the
other modes `rowDirIR`, as `rowFn`. -/
def laneFn (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (Hs : ExHash) (Es : List (ℕ × ℕ)) (Hc : ExHash)
    (Ec : List (ℕ × ℕ)) (g : Fn1I) (name : String) : Fn1I :=
  ⟨name, .ite F32.rneIR (fullRnIR W ec) (rowDirIR Hs Es Hc Ec g)⟩

/-- To nearest it is `fullFn`, in the other modes `rowFn`. -/
theorem laneFn_runM (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (Hs : ExHash) (Es : List (ℕ × ℕ)) (Hc : ExHash)
    (Ec : List (ℕ × ℕ)) (S C : Fn1) (g : Fn1I) (name : String) (m : Mode) :
    (laneFn W ec Hs Es Hc Ec g name).runM m =
      if m = .nearest then (fullFn W ec S C name).runM m else (rowFn Hs Es Hc Ec g name).runM m := by
  funext x
  by_cases h : m = .nearest <;>
    simp only [laneFn, fullFn, rowFn, Fn1I.runM, Exp.evalM, F32.rneIR_evalM, h, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false]

end Mathri.Special.Sincos
