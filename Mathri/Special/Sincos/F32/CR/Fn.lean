/-
The correctly rounded binary32 `sin` and `cos` at once, with FMA. The scalar program (`rowFn`): for `2^-12 ≤ |x| < 2^20` one
reduction and the row kernel of `mathri_sinf_cr` on two rows, a quarter turn apart. To nearest it is that of
`Mathri.Special.Sincos.F32.CR.RowRn`, in the other modes that of `Mathri.Sin.F32.AnyMode.RowDir`, behind the lists of
exceptions. Other inputs call the program of the SPMD versions (`laneFn`), which is one of every input: to nearest that
without FMA (`Mathri.Special.Sincos.F32.CR.Full`), in the other modes `Mathri.Special.Sincos.F32.CR.Lane`.
-/
module

public import Mathri.Special.Sincos.F32.CR.Full
public import Mathri.Special.Sincos.F32.CR.Lane
public import Mathri.Special.Sincos.F32.CR.RowRn
public import Mathri.Sin.F32.AnyMode.RowDir

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Sin Mathri.Sin.Row FloatLib.Floats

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

/-! ## The general program and that of the SPMD versions -/

/-- The reduction from `2^20` up (`farRed`), in the context `[ax, ux, x]`. -/
def farRedIR (T0 T1 T2 T3 : List (BitVec 64)) : Exp [.u32, .u32, .f32] (.tup [.f64, .u32]) :=
  .note (.rem "Payne-Hanek reduction (|x| >= 2^20): mantissa m and biased exponent b of |x|.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem "Multiply m by 128 bits of the table of 2^(b-23)/pi, from 32-bit limbs.") <|
  .let_ "P3" (.imul (v# 1) (.table "" T3 (v# 0)))
  (.let_ "P2" (.iadd (.imul (v# 2) (.table "" T2 (v# 1))) (.shr (v# 0) 32))
  (.let_ "P1" (.iadd (.imul (v# 3) (.table "" T1 (v# 2))) (.shr (v# 0) 32))
  (.let_ "P0" (.iadd (.imul (v# 4) (.table "" T0 (v# 3))) (.shr (v# 0) 32))
  (.note (.rem "fhi, flo: the high and low 64 bits of the product.") <|
  .let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32) (.and (v# 4) (.word 0xffffffff#64)))
  (.note (.rem "\nSplit: the top 7 bits of s are the row, rounded; rem is the signed rest.") <|
  .let_ "s" (.iadd (v# 1) (.word 0x100000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0x1ffffffffffffff#64)) (.word 0x100000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.note (.rem "The rest of |x|/pi as a double, in two parts to keep its precision.") <|
  .let_ "t" (.add64 (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m63))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19))) (.f64 w2m108)))
  (.let_ "j" (.trunc (.shr (v# 3) 57))
  -- [j, t, lb, rem, s, flo, fhi, P0, P1, P2, P3, b, m, ax, ux, x]
  (.note (.rem "That was of |x|: negate both for x < 0.") <|
  .let_ "nt" (.neg64 (v# 1))
  (.let_ "nj" (.isub (.word 0#32) (v# 1))
    (.tcons (.ite (.ult (v# 16) (.word 0x80000000#32)) (v# 3) (v# 1))
      (.tcons (.ite (.ult (v# 16) (.word 0x80000000#32)) (v# 2) (v# 0)) .tnil))))))))))))))))

private theorem farRedIR_evalM (m : Mode) (W : ScpWords) (ax : BitVec 32) (x : Binary32) :
    (farRedIR W.T0 W.T1 W.T2 W.T3).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      ((farRed m W x).1, (farRed m W x).2, ()) := by
  unfold farRed
  simp only [farRedIR, Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

/-- A directed mode, on every input (`laneF`). -/
def laneDirIR (W : ScpWords) (Hs : ExHash) (Es : List (ℕ × ℕ)) (Hc : ExHash) (Ec : List (ℕ × ℕ)) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "The directed modes, in the caller's mode: two reductions, by the size of x, and one kernel for both.") <|
  shellIR
    (.unpack (ts := [.f64, .u32]) (names := ["r", "k"])
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wcpBig)))
        (rdIR 0x40345f306dc9c883 0x3f90000000000000 (v# 2) (.tcons (v# 0) (.tcons (v# 1) .tnil)))
        (farRedIR W.T0 W.T1 W.T2 W.T3))
    -- [k, r, ax, ux, x]
    (.note (.rem "The kernel on row k mod 128, eight words each, and for cos a quarter turn on.") <|
     .let_ "sinx" (.let_ "rs" (v# 1) (.let_ "i8" (.shl (.and (v# 1) (.word 127#32)) 3) (.rnd ksinIR)))
    (.let_ "cosx" (.let_ "rc" (v# 2) (.let_ "j8" (.shl (.and (.iadd (v# 2) (.word 32#32)) (.word 127#32)) 3) (.rnd ksinIR)))
      (.tcons (listedIR "sinf_cr_near" Hs Es (v# 1) (v# 5)) (.tcons (listedIR "cosf_cr_near" Hc Ec (v# 0) (v# 5)) .tnil)))))

private theorem laneDirIR_evalM (m : Mode) (W : ScpWords) {Hs Hc : ExHash} {Es Ec : List (ℕ × ℕ)}
    (hs : cpHashOK Hs Es = true) (hc : cpHashOK Hc Ec = true) (x : Binary32) :
    (laneDirIR W Hs Es Hc Ec).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      (laneF m false W Es x, laneF m true W Ec x, ()) := by
  unfold laneDirIR
  rw [Exp.evalM, shellIR_evalM m _ x (s := cpExc m Es (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (lnK m false W x)))
    (c := cpExc m Ec (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (lnK m true W x)))]
  · unfold laneF
    simp only [Bool.false_eq_true, ite_false, ite_true]
    split_ifs <;> rfl
  · unfold lnK
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    split_ifs with h
    · rw [rdIR_evalM m _ _ _ _ _ x rfl]
      simp only [Env.pushT, List.reverseAux, Exp.evalM, Env.get, ksinIR_evalM, listedIR_evalM m _ hs, listedIR_evalM m _ hc]
      rfl
    · rw [farRedIR_evalM]
      simp only [Env.pushT, List.reverseAux, Exp.evalM, Env.get, ksinIR_evalM, listedIR_evalM m _ hs, listedIR_evalM m _ hc]
      rfl

/-- To nearest `fullRnIR`, whose kernel reads two words of a table a lane and not eight; in the other modes `laneDirIR`.
`rowFn` calls it where its kernel does not run. -/
def laneFn (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (Ws : ScpWords) (Hs : ExHash) (Es : List (ℕ × ℕ)) (Hc : ExHash)
    (Ec : List (ℕ × ℕ)) (name : String) : Fn1I :=
  ⟨name, .ite F32.rneIR (fullRnIR W ec) (laneDirIR Ws Hs Es Hc Ec)⟩

theorem laneFn_nearest (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (Ws : ScpWords) (cc : List Nat) (Hs : ExHash)
    (Es : List (ℕ × ℕ)) (Hc : ExHash) (Ec : List (ℕ × ℕ)) (name : String) :
    (laneFn W ec Ws Hs Es Hc Ec name).runM .nearest = (fullFn W ec Ws cc Hs Es Hc Ec name).runM .nearest := by
  funext x
  simp only [laneFn, fullFn, Fn1I.runM, Exp.evalM, F32.rneIR_evalM, decide_true, ite_true]

theorem laneFn_runM (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (Ws : ScpWords) {Hs Hc : ExHash} {Es Ec : List (ℕ × ℕ)}
    (hs : cpHashOK Hs Es = true) (hc : cpHashOK Hc Ec = true) (name : String) {m : Mode} (h : m ≠ .nearest) :
    (laneFn W ec Ws Hs Es Hc Ec name).runM m = fun x => (laneF m false Ws Es x, laneF m true Ws Ec x) := by
  funext x
  simp only [laneFn, Fn1I.runM, Exp.evalM, F32.rneIR_evalM, h, decide_false, Bool.false_eq_true, ite_false,
    laneDirIR_evalM m Ws hs hc]

end Mathri.Special.Sincos
