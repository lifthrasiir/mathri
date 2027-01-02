/-
The correctly rounded binary32 `sin` and `cos` at once, on every input and in every rounding mode, without FMA: in
round-to-nearest the programs of `Mathri.Sin.F32.CR.Fn` and `Mathri.Cos.F32.CR.Fn`, in the other modes the CellPoly ones
(`Mathri.Sin.scpF`), each with one reduction for both. The results are theirs (`fullFn_runM`).
-/
module

public import Mathri.Sin.F32.CR.Fn
public import Mathri.Cos.F32.CR.Fn
public import Mathri.F32.Dual
public import Mathri.Sin.F32.CR.CellPoly.Fn
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Sin Mathri.Cos FloatLib.Floats

/-- `t` and `i` of the reduction below `2^20`, in the context `[ax, ux, x]`. -/
def fastRedIR : Exp [.u32, .u32, .f32] (.tup [.f64, .u32]) :=
  .note (.rem "|x| < 2^20: x*128/pi = K + t; kf = x*128/pi + 1.5*2^52 holds K in its low bits.") <|
  .let_ "xd" (.ext (v# 2))
  (.let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.let_ "t" (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC))) (.mul64 (v# 1) (.f64 wMLO)))
    (.tcons (v# 0) (.tcons (.trunc (.bits64 (v# 1))) .tnil))))

/-- The same of `|x|` from `2^20` up. -/
def phRedIR32 (T0 T1 T2 T3 : List (BitVec 64)) : Exp [.u32, .u32, .f32] (.tup [.f64, .u32]) :=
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
          (.ite (.lt (.abs (v# 2)) (.f32 0x49800000)) fastRedIR (phRedIR32 W.T0 W.T1 W.T2 W.T3))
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

/-! ## The other modes: the CellPoly kernel (`Mathri.Sin.scpKerM`) of each function, after one reduction -/

/-- `y`, or the listed result of the word `ux`. -/
def listedIR {Γ : List Ty} (name : String) (H : ExHash) (E : List (ℕ × ℕ)) (y : Exp Γ .f32) (ux : Exp Γ .u32) : Exp Γ .f32 :=
  .call (ps := [.f32, .u32]) (params := ["y", "ux"]) name .hot (cpExcIR H E (v# 1)) (.tcons y (.tcons ux .tnil))

theorem listedIR_evalM (m : Mode) {Γ : List Ty} (name : String) {H : ExHash} {E : List (ℕ × ℕ)}
    (h : cpHashOK H E = true) (y : Exp Γ .f32) (ux : Exp Γ .u32) (ρ : Env Γ) :
    (listedIR name H E y ux).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      cpExc m E (ux.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) :=
  cpExcIR_evalM m h (v# 1) _ _

/-- `u` and the sign word of the sine and of the cosine below `2^20` (`scpRedM`), in the context `[ax, ux, x]`. -/
def cpRedIR : Exp [.u32, .u32, .f32] (.tup [.f64, .u32, .f64, .u32]) :=
  .note (.rem "|x| < 2^20, a = |x|: a/pi = N + u for the sine, a/pi + 1/2 = N + u for the cosine, |u| <= 1/2 + 2^-7.") <|
  .let_ "a" (.ext (.abs (v# 2)))
  (.note (.rem "kf = a/pi (+ 1/2) + 1.5*2^30 holds the sum to 2^-22 in its low bits.") <|
  .let_ "z" (.mul64 (v# 0) (.f64 wcpMK))
  (.let_ "kfs" (.add64 (v# 0) (.f64 (scpC false)))
  (.let_ "kfc" (.add64 (v# 1) (.f64 (scpC true)))
  (.note (.rem "n = N + 2^29, rounded to nearest on the bits, in any rounding mode.") <|
  .let_ "ns" (.shr (.iadd (.and (.bits64 (v# 1)) (.word 0xfffffffffffff#64)) (.word 0x200000#64)) 22)
  (.let_ "nc" (.shr (.iadd (.and (.bits64 (v# 1)) (.word 0xfffffffffffff#64)) (.word 0x200000#64)) 22)
  -- [nc, ns, kfc, kfs, z, a, ax, ux, x]
  (.let_ "hs" (.cvt64 (.isub (v# 1) (.word 0x20000000#64)))
  (.let_ "hc" (.sub64 (.cvt64 (.isub (v# 1) (.word 0x20000000#64))) (.f64 wcpHalf))
  -- [hc, hs, nc, ns, kfc, kfs, z, a, ax, ux, x]
  (.note (.rem "u = a/pi - h with 1/pi = M1 + M2 + M3; a*M1 and a*M2 are exact.") <|
  .let_ "a1" (.mul64 (v# 7) (.f64 wcpM1))
  (.let_ "a2" (.mul64 (v# 8) (.f64 wcpM2))
  (.let_ "a3" (.mul64 (v# 9) (.f64 wcpM3))
  -- [a3, a2, a1, hc, hs, nc, ns, kfc, kfs, z, a, ax, ux, x]
  (.note (.rem "The sign: parity of N, and for the sine the sign of x.") <|
    (.tcons (.add64 (.add64 (.sub64 (v# 2) (v# 4)) (v# 1)) (v# 0))
    (.tcons (.xor (.trunc (v# 6)) (.shr (v# 12) 31))
    (.tcons (.add64 (.add64 (.sub64 (v# 2) (v# 3)) (v# 1)) (v# 0))
    (.tcons (.xor (.trunc (v# 5)) (.word 0#32)) .tnil)))))))))))))))

/-- The same from `2^20` up (`scpPHU`), from `t` and `i` of the Payne–Hanek reduction. -/
def cpPHIR (T0 T1 T2 T3 : List (BitVec 64)) : Exp [.u32, .u32, .f32] (.tup [.f64, .u32, .f64, .u32]) :=
  .unpack (ts := [.f64, .u32]) (names := ["t", "i"]) (phRedIR32 T0 T1 T2 T3)
  -- [i, t, ax, ux, x]
  (.note (.rem "w holds (i + 64 (+ 64 for the cosine)) mod 256: its low 7 bits and the parity of N.") <|
  .let_ "ws" (.and (.iadd (v# 0) (.word 64#32)) (.word 255#32))
  (.let_ "wc" (.and (.iadd (v# 1) (.word 128#32)) (.word 255#32))
  (.note (.rem "u = (j + t) * 2^-7, j = (w & 127) - 64.") <|
    (.tcons (.mul64 (.add64 (.cvt64 (.isub (.zext (.and (v# 1) (.word 127#32))) (.word 64#64))) (v# 3)) (.f64 wcp2m7))
    (.tcons (.xor (.shr (v# 1) 7) (.shr (v# 5) 31))
    (.tcons (.mul64 (.add64 (.cvt64 (.isub (.zext (.and (v# 0) (.word 127#32))) (.word 64#64))) (v# 3)) (.f64 wcp2m7))
    (.tcons (.xor (.shr (v# 0) 7) (.word 0#32)) .tnil)))))))

/-- The results outside the kernel, around `body` in the context `[ax, ux, x]` for `2^-12 ≤ |x|` finite. -/
def shellIR (body : Exp [.u32, .u32, .f32] (.tup [.f32, .f32])) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x7f800000#32))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wcpTiny)))
      (.note (.rem "|x| < 2^-12: x and 1, rounded in the current mode.") <|
      .ite (.eq (v# 0) (.word 0#32)) (.tcons (v# 2) (.tcons (.f32 0x3f800000) .tnil))
        (.tcons (.rnd (.mul64 (.ext (v# 2)) (.f64 wcpTinyMul))) (.tcons (.rnd (.opq64 (.f64 wcpCosTiny))) .tnil)))
      body)
    (.tcons (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))) (.tcons (.ofBits (.word 0x7fc00000#32)) .tnil))))

/-- A directed mode, without FMA; `W` the words of the sine, `cc` the coefficients of the cosine. -/
def cpDirIR (W : ScpWords) (cc : List Nat) (Hs : ExHash) (Es : List (ℕ × ℕ)) (Hc : ExHash) (Ec : List (ℕ × ℕ)) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "The other modes: one reduction, and a polynomial for each result.") <|
  shellIR
    (.unpack (ts := [.f64, .u32, .f64, .u32]) (names := ["us", "nbs", "uc", "nbc"])
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wcpBig))) cpRedIR (cpPHIR W.T0 W.T1 W.T2 W.T3))
    -- [nbc, uc, nbs, us, ax, ux, x]
    (.let_ "sinx" (.let_ "u" (v# 3) (.let_ "nb" (v# 3) (.rnd (scpTailIR W.cs))))
    (.let_ "cosx" (.let_ "u" (v# 2) (.let_ "nb" (v# 2) (.rnd (scpTailIR cc))))
    (.note (.rem "A few inputs are exceptions with listed results.") <|
      .tcons (listedIR "sinf_cr_near" Hs Es (v# 1) (v# 7)) (.tcons (listedIR "cosf_cr_near" Hc Ec (v# 0) (v# 7)) .tnil)))))

/-- The program; `W` and `ec` the words of round-to-nearest, `Ws` and `cc` those of the other modes. -/
def fullFn (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (Ws : ScpWords) (cc : List Nat) (Hs : ExHash) (Es : List (ℕ × ℕ))
    (Hc : ExHash) (Ec : List (ℕ × ℕ)) (name : String) : Fn1I := ⟨name,
  .ite F32.rneIR (fullRnIR W ec) (cpDirIR Ws cc Hs Es Hc Ec)⟩

theorem phRedIR32_evalM (m : Mode) (T0 T1 T2 T3 : List (BitVec 64)) (ax ux : BitVec 32) (x : Binary32) :
    (phRedIR32 T0 T1 T2 T3).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      ((crPHFM m T0 T1 T2 T3 ux).1, (crPHFM m T0 T1 T2 T3 ux).2, ()) := rfl

private theorem cpRedIR_evalM (m : Mode) (ax ux : BitVec 32) (x : Binary32) :
    cpRedIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      ((scpRedM m false x).1, (scpRedM m false x).2.setWidth 32 ^^^ scpSgn false ux,
        (scpRedM m true x).1, (scpRedM m true x).2.setWidth 32 ^^^ scpSgn true ux, ()) := by
  simp only [cpRedIR, scpSgn, Exp.evalM, Env.get, Bool.false_eq_true, ite_false, ite_true]
  rfl

private theorem cpPHIR_evalM (m : Mode) (T0 T1 T2 T3 : List (BitVec 64)) (ax ux : BitVec 32) (x : Binary32) :
    (cpPHIR T0 T1 T2 T3).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      ((scpPHU m false (crPHFM m T0 T1 T2 T3 ux)).1, (scpPHU m false (crPHFM m T0 T1 T2 T3 ux)).2 ^^^ scpSgn false ux,
        (scpPHU m true (crPHFM m T0 T1 T2 T3 ux)).1, (scpPHU m true (crPHFM m T0 T1 T2 T3 ux)).2 ^^^ scpSgn true ux, ()) := by
  unfold cpPHIR
  rw [Exp.evalM, phRedIR32_evalM]
  simp only [scpSgn, Exp.evalM, Env.get, Env.pushT, List.reverseAux, Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- The shell in the mode `m`; `b` the body's results. -/
theorem shellIR_evalM (m : Mode) (body : Exp [.u32, .u32, .f32] (.tup [.f32, .f32])) (x : Binary32) {s c : Binary32}
    (h : body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = (s, c, ())) :
    (shellIR body).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
      if ax.toNat < (0x7f800000#32).toNat then
        if ax.toNat < (BitVec.ofNat 32 wcpTiny).toNat then
          if ax = 0#32 then (x, ExecFloat.Binary.ofNatBits 0x3f800000, ())
          else (rndM m (ExecFloat.Binary.mul (extM m x) (f64w wcpTinyMul) m), rndM m (f64w wcpCosTiny), ())
        else (s, c, ())
      else (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat, ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat, ()) := by
  unfold shellIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rw [h]
  rfl

private theorem cpDirIR_evalM (m : Mode) (W : ScpWords) (cc : List Nat) {Hs Hc : ExHash} {Es Ec : List (ℕ × ℕ)}
    (hs : cpHashOK Hs Es = true) (hc : cpHashOK Hc Ec = true) (x : Binary32) :
    (cpDirIR W cc Hs Es Hc Ec).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      (scpF m false W Es x, scpF m true { W with cs := cc } Ec x, ()) := by
  unfold cpDirIR
  rw [Exp.evalM, shellIR_evalM m _ x (s := cpExc m Es (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (scpKerM m false W x)))
    (c := cpExc m Ec (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (scpKerM m true { W with cs := cc } x)))]
  · unfold scpF
    simp only [Bool.false_eq_true, ite_false, ite_true]
    split_ifs <;> rfl
  · unfold scpKerM
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    split_ifs with h
    · rw [cpRedIR_evalM]
      simp only [Env.pushT, List.reverseAux, Exp.evalM, Env.get, scpTailIR_evalM, listedIR_evalM m _ hs, listedIR_evalM m _ hc]
      rfl
    · rw [cpPHIR_evalM]
      simp only [Env.pushT, List.reverseAux, Exp.evalM, Env.get, scpTailIR_evalM, listedIR_evalM m _ hs, listedIR_evalM m _ hc]
      rfl

private theorem redIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (Exp.ite (.lt (.abs (v# 2)) (.f32 0x49800000)) fastRedIR (phRedIR32 W.T0 W.T1 W.T2 W.T3) : Exp [.u32, .u32, .f32] _).evalP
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

/-- **The results are those of the programs of one result**, in every mode. -/
theorem fullFn_runM (W : CRWords) (ec : List (BitVec 32 × BitVec 32)) (Ws : ScpWords) (cc : List Nat) {Hs Hc : ExHash}
    {Es Ec : List (ℕ × ℕ)} (hs : cpHashOK Hs Es = true) (hc : cpHashOK Hc Ec = true) (name : String) (m : Mode) :
    (fullFn W ec Ws cc Hs Es Hc Ec name).runM m = fun x =>
      if m = .nearest then (crSinF W x, crCosF { W with ex := ec } x)
      else (scpF m false Ws Es x, scpF m true { Ws with cs := cc } Ec x) := by
  funext x
  by_cases h : m = .nearest
  · subst h
    have e := fullRnIR_eval W ec x
    rw [← Exp.evalM_nearest] at e
    unfold fullFn Fn1I.runM
    simp only [Exp.evalM, F32.rneIR_evalM, decide_true, ite_true, e]
  · unfold fullFn Fn1I.runM
    simp only [Exp.evalM, F32.rneIR_evalM, h, decide_false, Bool.false_eq_true, ite_false, cpDirIR_evalM m Ws cc hs hc]

end Mathri.Special.Sincos
