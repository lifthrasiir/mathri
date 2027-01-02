/-
The correctly rounded binary32 `sin` and `cos` at once, on every input and in every rounding mode: in
round-to-nearest the programs of `Mathri.Sin.F32.CR.Fn` and `Mathri.Cos.F32.CR.Fn` with one reduction for both
(`fullFn_run`: the results are theirs), in the other modes two programs of one result. It uses no FMA. With FMA the
scalar function runs it outside `2^-12 ≤ |x| < 2^20` only (`Mathri.Special.Sincos.F32.CR.Fn`).
-/
module

public import Mathri.Sin.F32.CR.Fn
public import Mathri.Cos.F32.CR.Fn
public import Mathri.F32.Dual
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.Cos FloatLib.Floats

/-- `t` and `i` of the reduction below `2^20`, in the context `[ax, ux, x]`. -/
def fastRedIR : Exp [.u32, .u32, .f32] (.tup [.f64, .u32]) :=
  .note (.rem "|x| < 2^20: x*128/pi = K + t; kf = x*128/pi + 1.5*2^52 holds K in its low bits.") <|
  .let_ "xd" (.ext (v# 2))
  (.let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.let_ "t" (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC))) (.mul64 (v# 1) (.f64 wMLO)))
    (.tcons (v# 0) (.tcons (.trunc (.bits64 (v# 1))) .tnil))))

/-- The same of `|x|` from `2^20` up. -/
def phRedIR32 (W : CRWords) : Exp [.u32, .u32, .f32] (.tup [.f64, .u32]) :=
  .note (.rem "Payne-Hanek reduction (|x| >= 2^20): mantissa m and biased exponent b of |x|.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem "Multiply m by 128 bits of the table of 2^(b-23)/pi, from 32-bit limbs.") <|
  .let_ "P3" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "P2" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1))) (.shr (v# 0) 32))
  (.let_ "P1" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2))) (.shr (v# 0) 32))
  (.let_ "P0" (.iadd (.imul (v# 4) (.table "" W.T0 (v# 3))) (.shr (v# 0) 32))
  (.note (.rem "fhi, flo: the high and low 64 bits of the product.") <|
  .let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32) (.and (v# 4) (.word 0xffffffff#64)))
  (.note (.rem "\nSplit: the top byte of r is the index i, rounded; rem is the signed rest.") <|
  .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.note (.rem "The rest t of the fraction as a double, in two parts to keep its precision.") <|
  .let_ "t" (.add64 (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19))) (.f64 w2m101)))
    (.tcons (v# 0) (.tcons (.trunc (.shr (v# 3) 56)) .tnil)))))))))))))

/-- Round-to-nearest, on `x`; `ec` the exceptions of the cosine. -/
def fullRnIR (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Round-to-nearest: one reduction, and one kernel at two indices.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x39800000))
        (.note (.rem "|x| < 2^-12 gives x and 1.") <|
          .tcons (.flag .underflow (v# 2) (v# 2)) (.tcons (.f32 0x3f800000) .tnil))
        (.unpack (ts := [.f64, .u32]) (names := ["t", "i"])
          (.ite (.lt (.abs (v# 2)) (.f32 0x49800000)) fastRedIR (phRedIR32 W))
        -- [i, t, ax, ux, x]
        (.let_ "y" (.rnd (crKerIR W))
        (.note (.rem "From 2^20 up the reduction used |x|; sine is odd.") <|
         .let_ "s" (.ite (.lt (.abs (v# 5)) (.f32 0x49800000)) (v# 0) (.ite (.lt (v# 5) (.f32 0)) (.neg (v# 0)) (v# 0)))
        (.note (.rem "cos x = sin(x + pi/2): the index 64 further on.") <|
         .let_ "tc" (v# 3)
        (.let_ "ic" (.iadd (v# 3) (.word 64#32))
        (.let_ "c" (.rnd (crKerIR W))
        (.note (.rem "A few inputs have listed results.") <|
          .tcons (.call (ps := [.f32, .u32, .u32]) (params := ["y", "ux", "ax"]) "sinf_cr_listed" .hot
              (crExIR W.ex .empty (v# 2)) (.tcons (v# 3) (.tcons (v# 8) (.tcons (v# 7) .tnil))))
            (.tcons (.call (ps := [.f32, .u32, .u32]) (params := ["y", "ux", "ax"]) "cosf_cr_listed" .hot
              (crCosExIR ec .empty (v# 2)) (.tcons (v# 0) (.tcons (v# 8) (.tcons (v# 7) .tnil)))) .tnil)))))))))
      (.tcons (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))) (.tcons (.ofBits (.word 0x7fc00000#32)) .tnil))))

/-- The program; `S` and `C` the sine and the cosine of the other modes. -/
def fullFn (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (S C : Fn1) (name : String) : Fn1I := ⟨name,
  .ite F32.rneIR (fullRnIR W ec)
    (.note (.rem "The other modes.") <|
      .tcons (.call (ps := [.f32]) (params := ["x"]) "sinf_cr_any" .dontCare S.body (.tcons (v# 0) .tnil))
        (.tcons (.call (ps := [.f32]) (params := ["x"]) "cosf_cr_any" .dontCare C.body (.tcons (v# 0) .tnil)) .tnil))⟩

private theorem redIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (Exp.ite (.lt (.abs (v# 2)) (.f32 0x49800000)) fastRedIR (phRedIR32 W) : Exp [.u32, .u32, .f32] _).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
        ((crRedF x).1, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32, ())
      else ((crPHF W.T0 W.T1 W.T2 W.T3 ux).1, (crPHF W.T0 W.T1 W.T2 W.T3 ux).2, ()) := by
  simp only [fastRedIR, phRedIR32, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

private theorem fullRnIR_eval (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    (fullRnIR W ec).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      (crSinF W x, crCosF { W with ex := ec } x, ()) := by
  have hr := redIR_eval W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x
  unfold fullRnIR crSinF crCosF
  rw [Exp.evalP.eq_def] at hr ⊢
  simp only [Exp.evalP, Env.get, decide_eq_true_eq] at hr ⊢
  by_cases h1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat
  · simp only [h1, ite_true]
    by_cases h2 : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
    · simp only [h2, ite_true]
    · simp only [h2, ite_false, Env.pushT, List.reverseAux]
      rw [hr]
      unfold crMainF crCosMainF
      by_cases h3 : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
      · simp only [h3, ite_true, crKerIR_eval, Env.get, crExIR_eval, crCosExIR_eval, Exp.evalP]
        rfl
      · simp only [h3, ite_false, crKerIR_eval, Env.get, crExIR_eval, crCosExIR_eval, Exp.evalP]
        rfl
  · simp only [h1, ite_false]

/-- **The results are those of two programs of one result**, in every mode. -/
theorem fullFn_runM (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (S C : Fn1) (name : String) (m : Mode) :
    (fullFn W ec S C name).runM m = fun x =>
      if m = .nearest then (crSinF W x, crCosF { W with ex := ec } x) else (S.runM m x, C.runM m x) := by
  funext x
  by_cases h : m = .nearest
  · subst h
    have e := fullRnIR_eval W ec x
    rw [← Exp.evalM_nearest] at e
    unfold fullFn Fn1I.runM
    simp only [Exp.evalM, F32.rneIR_evalM, decide_true, ite_true, e]
  · unfold fullFn Fn1I.runM Fn1.runM
    simp only [Exp.evalM, F32.rneIR_evalM, h, decide_false, Bool.false_eq_true, ite_false, Env.get]
    rfl

end Mathri.Special.Sincos
