/-
The binary32 sine and cosine with one polynomial that are correctly rounded in every rounding mode
(`mathri_sinf_cr`, `mathri_cosf_cr` after RLIBM; docs/cellpoly.md, docs/sinf.md), as MathriIR
programs and their Lean model in the mode `m`. `cos` selects the function: `x/π + s0 = N + U` with
`s0 = 0` for sinf and `1/2` for cosf, `|U| ≤ 1/2 + 2^-7`, and

    sin x = (-1)^N·sign(x)·sin(πU),   cos x = (-1)^N·sin(πU)      (a = |x|)

    ux = bits(x), ax = ux & 0x7fffffff
    ax not finite        → NaN
    ax < 2^-12, x = ±0   → x (sinf), 1 (cosf)
    ax < 2^-12           → rnd(x·(1 - 2^-28)) (sinf), rnd(1 - 2^-27) (cosf)
    ux listed in E       → rnd(z), an exception (`cpExc`)
    otherwise            → rnd(±u·P(u²)), u from the fast reduction (`scpRedM`, ax < 2^20) or the
                           Payne–Hanek one (`scpPHU`), P the polynomial of tools/cellpoly

Every operation rounds in the caller's mode, the final conversion included.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Est
public import Mathri.Sin.F32.CR.CellPoly.Red
public import Mathri.Sin.F32.CR.CellPoly.RedPH
public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- The words of an instance: the coefficients of `P` (`c0 + c1·S + …`, `S = u²`) and the
Payne–Hanek tables of `mathri_sinf_cr`. -/
structure ScpWords where
  cs : List Nat
  T0 : List (BitVec 64)
  T1 : List (BitVec 64)
  T2 : List (BitVec 64)
  T3 : List (BitVec 64)

/-- `1 - 2^-27`: the result of cosf below `2^-12`, which lies in the cell of `cos x`. -/
def wcpCosTiny : Nat := 0x3feffffffc000000

/-- `1 - 2^-28`: sinf below `2^-12` returns `rnd(x·(1 - 2^-28))`, exact before the rounding. -/
def wcpTinyMul : Nat := 0x3feffffffe000000

/-- `2^-12` (binary32): below it the programs return their tiny results. -/
def wcpTiny : Nat := 0x39800000

/-- `2^20` (binary32): from it the Payne–Hanek reduction. -/
def wcpBig : Nat := 0x49800000

/-! ## The model -/

/-- The tail in the mode `m`: from `u` and the word whose bit 0 is the sign, `±u·P(u²)`. -/
def scpTailM (m : Mode) (cs : List Nat) (u : Binary64) (nb : BitVec 32) : Binary64 :=
  let q := ExecFloat.Binary.mul u
    (scpEstM m (ExecFloat.Binary.mul u u m) (cs.map fun w => ExecFloat.Binary.ofNatBits w)) m
  if nb &&& 1#32 = 1#32 then -q else q

/-- The sign word of sinf: the sign of `x`, for the parity of `N` to be added to. -/
def scpSgn (cos : Bool) (ux : BitVec 32) : BitVec 32 := if cos then 0#32 else ux >>> 31

/-- The kernel in the mode `m`, for `2^-12 ≤ |x|` finite: `±u·P(u²)`. -/
noncomputable def scpKerM (m : Mode) (cos : Bool) (W : ScpWords) (x : Binary32) : Binary64 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpBig).toNat then
    scpTailM m W.cs (scpRedM m cos x).1
      ((scpRedM m cos x).2.setWidth 32 ^^^ scpSgn cos ux)
  else
    scpTailM m W.cs (scpPHU m cos (crPHFM m W.T0 W.T1 W.T2 W.T3 ux)).1
      ((scpPHU m cos (crPHFM m W.T0 W.T1 W.T2 W.T3 ux)).2 ^^^ scpSgn cos ux)

/-- The whole function in the mode `m`. -/
noncomputable def scpF (m : Mode) (cos : Bool) (W : ScpWords) (E : List (Nat × Nat)) (x : Binary32) :
    Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpTiny).toNat then
      if ux &&& 0x7fffffff#32 = 0#32 then
        (if cos then ExecFloat.Binary.ofNatBits 0x3f800000 else x)
      else if cos then rndM m (f64w wcpCosTiny)
      else rndM m (ExecFloat.Binary.mul (extM m x) (f64w wcpTinyMul) m)
    else cpExc m E ux (rndM m (scpKerM m cos W x))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- `c + S·d`. -/
def scpPairIR {Γ : List Ty} (s : Var Γ .f64) (c d : Nat) : Exp Γ .f64 :=
  .add64 (.f64 c) (.mul64 (.var s) (.f64 d))

/-- `P(S)` by Estrin's scheme (`scpEstM`), the variables `S`, `S2 = S·S`, `S4 = S2·S2`. -/
def scpEstIR {Γ : List Ty} (s s2 s4 : Var Γ .f64) : List Nat → Exp Γ .f64
  | [c0, c1, c2, c3, c4, c5, c6, c7] =>
    .add64 (.add64 (scpPairIR s c0 c1) (.mul64 (.var s2) (scpPairIR s c2 c3)))
      (.mul64 (.var s4) (.add64 (scpPairIR s c4 c5) (.mul64 (.var s2) (scpPairIR s c6 c7))))
  | _ => .f64 0

/-- The tail, in the context `[nb, u, …]`. -/
def scpTailIR {Γ : List Ty} (cs : List Nat) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nq = u * P(u^2) approximates sin(pi*u); P by Estrin's scheme.") <|
  .let_ "S" (.mul64 (v# 1) (v# 1))
  (.let_ "S2" (.mul64 (v# 0) (v# 0))
  (.let_ "S4" (.mul64 (v# 0) (v# 0))
  (.let_ "q" (.mul64 (v# 4) (scpEstIR (.succ (.succ .zero)) (.succ .zero) .zero cs))
  -- [q, S4, S2, S, nb, u]: both signs, then a select
  (.note (.rem "Bit 0 of nb is the sign of the result.") <|
  .let_ "mq" (.neg64 (v# 0))
    (.ite (.eq (.and (v# 5) (.word 1#32)) (.word 1#32)) (v# 0) (v# 1))))))

/-- The sign word of sinf, from `ux`. -/
def scpSgnIR {Γ : List Ty} (cos : Bool) (ux : Exp Γ .u32) : Exp Γ .u32 :=
  if cos then .word 0#32 else .shr ux 31

/-- The fast reduction, in the context `[ax, ux, x]`, then the tail. -/
def scpRedIR (cos : Bool) (cs : List Nat) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "\nFast reduction (|x| < 2^20), a = |x|: a/pi + s0 = N + u, |u| <= 1/2 + 2^-7.") <|
  .note (.rem "s0 = 0 for sine, 1/2 for cosine; the result is (-1)^N * sin(pi*u).") <|
  .let_ "a" (.ext (.abs (v# 2)))
  (.note (.rem "kf = a/pi + s0 + 1.5*2^30 holds the sum to 2^-22 in its low bits.") <|
  .let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wcpMK)) (.f64 (scpC cos)))
  (.note (.rem "n = N + 2^29, rounded to nearest on the bits, in any rounding mode.") <|
  .let_ "n" (.shr (.iadd (.and (.bits64 (v# 0)) (.word 0xfffffffffffff#64)) (.word 0x200000#64)) 22)
  -- [n, kf, a, ax, ux, x]
  (.let_ "h" (if cos then .sub64 (.cvt64 (.isub (v# 0) (.word 0x20000000#64))) (.f64 wcpHalf)
    else .cvt64 (.isub (v# 0) (.word 0x20000000#64)))
  -- [h, n, kf, a, ax, ux, x]
  (.note (.rem "u = a/pi - h with 1/pi = M1 + M2 + M3; a*M1 and a*M2 are exact.") <|
  .let_ "u" (.add64 (.add64 (.sub64 (.mul64 (v# 3) (.f64 wcpM1)) (v# 0))
      (.mul64 (v# 3) (.f64 wcpM2)))
    (.mul64 (v# 3) (.f64 wcpM3)))
  -- [u, h, n, kf, a, ax, ux, x]
  (.note (.rem "The sign: parity of N, and for sine the sign of x.") <|
  .let_ "nb" (.xor (.trunc (v# 2)) (scpSgnIR cos (v# 6)))
    (scpTailIR cs))))))

/-- The Payne–Hanek reduction of `mathri_sinf_cr`, in the context `[ax, ux, x]`, then the tail. -/
def scpPHIR (cos : Bool) (W : ScpWords) : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "\nPayne-Hanek reduction (|x| >= 2^20): mantissa m and biased exponent b of |x|.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem "Multiply m by 128 bits of 2^(b-23)/pi mod 2^128, from 32-bit limbs.") <|
  .let_ "P3" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "P2" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1))) (.shr (v# 0) 32))
  (.let_ "P1" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2))) (.shr (v# 0) 32))
  (.let_ "P0" (.iadd (.imul (v# 4) (.table "" W.T0 (v# 3))) (.shr (v# 0) 32))
  (.note (.rem "fhi, flo: the high and low 64 bits of the product.") <|
  .let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
      (.and (v# 4) (.word 0xffffffff#64)))
  (.note (.rem "\nSplit: the top byte of r is the quotient, rounded; rem is the signed rest.") <|
  .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.note (.rem "The rest t of the fraction as a double, in two parts to keep its precision.") <|
  .let_ "t" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19))) (.f64 w2m101)))
  (.let_ "i" (.trunc (.shr (v# 3) 56))
  -- [idx, t, lb, rem, r, flo, fhi, p0, p1, p2, p3, b, m, ax, ux, x]
  (.note (.rem "\nw holds (quotient + 64 (+ 64 for cosine)) mod 256: its low 7 bits and parity.") <|
  .let_ "w" (.and (.iadd (v# 0) (.word (if cos then 128#32 else 64#32))) (.word 255#32))
  -- [w, idx, t, …]
  (.note (.rem "u = (j + t) * 2^-7, j = (w & 127) - 64.") <|
  .let_ "u" (.mul64 (.add64
      (.cvt64 (.isub (.zext (.and (v# 0) (.word 127#32))) (.word 64#64))) (v# 2))
    (.f64 wcp2m7))
  -- [u, w, idx, t, …]
  (.note (.rem "The sign: parity of N, and for sine the sign of x.") <|
  .let_ "nb" (.xor (.shr (v# 1) 7) (scpSgnIR cos (v# 16)))
    (scpTailIR W.cs))))))))))))))))

/-- The kernel, in the context `[ux, x]`. -/
def scpKerIR (cos : Bool) (W : ScpWords) : Exp [.u32, .f32] .f64 :=
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wcpBig))) (scpRedIR cos W.cs) (scpPHIR cos W))

/-- The whole program. -/
def scpIR (cos : Bool) (W : ScpWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Correctly rounded sine or cosine in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wcpTiny)))
      (.note (.rem "|x| < 2^-12: the answer is x, or 1, rounded in the current mode.") <|
      .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
        (if cos then .f32 0x3f800000 else v# 1)
        (if cos then .rnd (.opq64 (.f64 wcpCosTiny))
          else .rnd (.mul64 (.ext (v# 1)) (.f64 wcpTinyMul))))
      (.note (.rem "\nA few inputs are exceptions with listed results; else round the kernel.") <|
      cpExcIR H E (.rnd (scpKerIR cos W))))
    (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))

/-- The program under the name `name`. -/
def scpFn (cos : Bool) (W : ScpWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, scpIR cos W E H⟩

/-! ## The program is the model -/

theorem scpEstIR_evalM (m : Mode) {Γ : List Ty} (s s2 s4 : Var Γ .f64) (ρ : Env Γ)
    (h2 : ρ.get s2 = ExecFloat.Binary.mul (ρ.get s) (ρ.get s) m)
    (h4 : ρ.get s4 = ExecFloat.Binary.mul (ρ.get s2) (ρ.get s2) m) (cs : List Nat) :
    (scpEstIR s s2 s4 cs).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      scpEstM m (ρ.get s) (cs.map fun w => ExecFloat.Binary.ofNatBits w) := by
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, cs⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [scpEstIR, scpPairIR, Exp.evalM, List.map_cons, List.map_nil, scpEstM, h4, h2]

theorem scpTailIR_evalM (m : Mode) {Γ : List Ty} (cs : List Nat) (nb : BitVec 32) (u : Binary64)
    (ρ : Env Γ) :
    (scpTailIR cs).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons nb (.cons u ρ)) =
      scpTailM m cs u nb := by
  simp only [scpTailIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rw [scpEstIR_evalM m _ _ _ _ rfl rfl]
  rfl

private theorem scpRedIR_evalM (m : Mode) (cos : Bool) (cs : List Nat) (ax ux : BitVec 32)
    (x : Binary32) :
    (scpRedIR cos cs).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      scpTailM m cs (scpRedM m cos x).1 ((scpRedM m cos x).2.setWidth 32 ^^^ scpSgn cos ux) := by
  cases cos <;>
  · simp only [scpRedIR, scpSgnIR, scpSgn, Exp.evalM, Env.get, scpTailIR_evalM, Bool.false_eq_true,
      ite_false, ite_true]
    rfl

private theorem scpPHIR_evalM (m : Mode) (cos : Bool) (W : ScpWords) (ax : BitVec 32)
    (x : Binary32) :
    (scpPHIR cos W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      scpTailM m W.cs (scpPHU m cos (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
        ((scpPHU m cos (crPHFM m W.T0 W.T1 W.T2 W.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2 ^^^
          scpSgn cos (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) := by
  cases cos <;>
  · simp only [scpPHIR, scpSgnIR, scpSgn, Exp.evalM, Env.get, scpTailIR_evalM, Bool.false_eq_true,
      ite_false, ite_true]
    rfl

private theorem scpKerIR_evalM (m : Mode) (cos : Bool) (W : ScpWords) (x : Binary32) :
    (scpKerIR cos W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      scpKerM m cos W x := by
  simp only [scpKerIR, Exp.evalM, Env.get, decide_eq_true_eq, scpRedIR_evalM, scpPHIR_evalM]
  rfl

/-- **The program in the mode `m` is the model.** -/
theorem scpFn_runM (m : Mode) (cos : Bool) (W : ScpWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (scpFn cos W E H name).runM m x = scpF m cos W E x := by
  unfold scpFn Fn1.runM scpIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, scpKerIR_evalM]
  cases cos <;> rfl

end Mathri.Sin
