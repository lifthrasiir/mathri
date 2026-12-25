/-
The binary32 `exp10m1` as MathriIR programs, and their Lean models in the rounding mode `m`.
Both programs share one binary64 kernel, every operation rounding in the caller's mode:

    z = (double)x
    |x| < 2^-6:   y = z·LH + z·S(z)                  LH + S(z) ≈ (10^z - 1)/z, S Horner, degree 7
    otherwise:    t = z·IH;  s = t + SH               SH = 1.5·2^46: s - SH = k/64
                  r = (t - (s - SH)) + z·IL            ≈ x·log2 10 - k/64, |r| ≤ 1/63
                  te = TH[k mod 64]·2^⌊k/64⌋           exact
                  q = r·Q(r)                           Q ≈ (2^r - 1)/r, Horner, degree 5
                  y = (te - 1) + te·(q + TL[k mod 64])  ≈ 2^(k/64)·2^r - 1

`LH` and `IH ≈ log2 10` have 29 bits, so `z·LH` and `z·IH` are exact; `IH + IL ≈ log2 10`,
`TH[j]·(1 + TL[j]) ≈ 2^(j/64)`.

`mathri_exp10m1f_cr` (`x1CRF`):

    ux = bits(x), ax = ux & 0x7fffffff
    x not finite       → +∞ for +∞, -1 for -∞, NaN for NaN
    x ≥ 0x1.344136p5   → rnd(2^200)            (overflow in the mode)
    x < -8             → rnd(-(1 - 2^-40))      (-1 or its successor, in the mode)
    ux listed in X     → rnd(z), z its binary64 (`Mathri.CellPoly.cpExc`, by a perfect hash)
    otherwise          → rnd(y)

`mathri_exp10m1f_p0` (`x1P0F`) is the same without the exceptions, with `+∞` (raising overflow)
and `-1` as words at the ends, and the last rounding `Mathri.F32.rndBIR` (round to nearest in every
mode).
-/
module

public import Mathri.Exp10m1.Horner
public import Mathri.F32.CellPoly
public import Mathri.F32.RndB
public import Mathri.Exp2.F32.Fn
public import Mathri.Exp2.F32.CR.Fn

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.CellPoly FloatLib.Floats

/-- The words of an instance. -/
structure X1Words where
  /-- `LH`, the head of `log 10`. -/
  wLH : Nat
  /-- `S`: `ℓ, s₂, …, s₈`, `S(z) = ℓ + z·(s₂ + … + z·s₈)`. -/
  S : List Nat
  /-- `Q`: `q₁ … q₆`. -/
  Q : List Nat
  wIH : Nat
  wIL : Nat
  TH : List (BitVec 64)
  TL : List (BitVec 64)

/-- `2^-6`, the end of the small path, as a word magnitude. -/
def wSmall : Nat := 0x3c800000

/-- `0x1.344136p5`, the least binary32 whose `10^x - 1` exceeds the largest binary32. -/
def wXHI : Nat := 0x421a209b

/-- `-8`. -/
def wXLO : Nat := 0xc1000000

/-- `-(1 - 2^-40)`. -/
def wM1c : Nat := 0xbfefffffffffe000

/-! ## The model -/

/-- The small path. -/
def x1SmallM (m : Mode) (W : X1Words) (x : Binary32) : Binary64 :=
  add64M m (mul64M m (extM m x) (f64w W.wLH)) (mul64M m (extM m x) (hornerM m (extM m x) W.S))

/-- A table entry, from the word `sb` of `s`. -/
def x1Tab (T : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((sb.setWidth 32).toNat % T.length) 0).toNat

/-- The reduced argument. -/
def x1RedM (m : Mode) (W : X1Words) (x : Binary32) : Binary64 :=
  let t := mul64M m (extM m x) (f64w W.wIH)
  let s := add64M m t (f64w wSH)
  add64M m (sub64M m t (sub64M m s (f64w wSH))) (mul64M m (extM m x) (f64w W.wIL))

/-- The word of `s`. -/
def x1SB (m : Mode) (W : X1Words) (x : Binary32) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (add64M m (mul64M m (extM m x) (f64w W.wIH)) (f64w wSH)))

/-- The table path, from `sb` and `r`. -/
def x1CoreM (m : Mode) (W : X1Words) (sb : BitVec 64) (r : Binary64) : Binary64 :=
  let te := mul64M m (x1Tab W.TH sb) (e2ScaleF sb)
  let q := mul64M m r (hornerM m r W.Q)
  add64M m (sub64M m te (f64w wOne64)) (mul64M m te (add64M m q (x1Tab W.TL sb)))

/-- The table path. -/
def x1TabM (m : Mode) (W : X1Words) (x : Binary32) : Binary64 :=
  x1CoreM m W (x1SB m W x) (x1RedM m W x)

/-- The kernel. -/
def x1KerM (m : Mode) (W : X1Words) (x : Binary32) : Binary64 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (BitVec.ofNat 32 wSmall).toNat then x1SmallM m W x
  else x1TabM m W x

/-! ## The program -/

/-- The table path, in the context `[z, …]`. -/
def x1TabIR {Γ : List Ty} (W : X1Words) : Exp (.f64 :: Γ) .f64 :=
  -- t: [t, z, …]
  .note (.rem "\nTable path: split x*log2(10) = k/64 + r.") <|
  .let_ "t" (.mul64 (v# 0) (.f64 W.wIH)) <|
  -- s: [s, t, z, …]
  .note (.rem "Adding 1.5*2^46 rounds t to a multiple k/64 of 1/64; k is in the low bits of s.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH)) <|
  -- r: [r, s, t, z, …]
  .note (.rem "r = (t - k/64) + z*IL, with IH + IL about log2(10); z*IH is exact.") <|
  .let_ "r" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH))) (.mul64 (v# 2) (.f64 W.wIL))) <|
  -- sb: [sb, r, s, t, z, …]
  .let_ "sb" (.bits64 (v# 1)) <|
  -- te: [te, sb, r, …]
  .note (.rem "te = 2^(k/64) from the table, exact.") <|
  .let_ "te" (.mul64 (.ofBits64 (.table "" W.TH (.trunc (v# 0))))
      (.ofBits64 (.iadd (.shl (.shr (v# 0) 6) 52) (.word wBias)))) <|
  -- q: [q, te, sb, r, …]
  .note (.rem "2^r - 1 = q; the result is (te - 1) + te*(q + TL(k)), TL the low word.") <|
  .let_ "q" (.mul64 (v# 2) (hornerIR (v# 2) W.Q)) <|
  .add64 (.sub64 (v# 1) (.f64 wOne64))
    (.mul64 (v# 1) (.add64 (v# 0) (.ofBits64 (.table "" W.TL (.trunc (v# 2))))))

/-- The kernel, in the context `[ux, x]`. -/
def x1KerIR (W : X1Words) : Exp [.u32, .f32] .f64 :=
  -- z: [z, ux, x]
  .note (.rem "Kernel for 10^x - 1 in binary64.") <|
  .let_ "z" (.ext (v# 1)) <|
  .note (.rem "|x| < 2^-6: z*LH + z*S(z), with LH + S(z) about (10^z - 1)/z.") <|
  .ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wSmall)))
    (.add64 (.mul64 (v# 0) (.f64 W.wLH)) (.mul64 (v# 0) (hornerIR (v# 0) W.S))) (x1TabIR W)

theorem x1KerIR_evalM (m : Mode) (W : X1Words) (ux : BitVec 32) (x : Binary32)
    (hux : ux = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) :
    (x1KerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      x1KerM m W x := by
  subst hux
  simp only [x1KerIR, x1TabIR, Exp.evalM, Env.get, hornerIR_evalM, x1KerM, x1SmallM, x1TabM, x1CoreM,
    x1RedM, x1SB, x1Tab, e2ScaleF, decide_eq_true_eq]
  rfl

/-! ## `mathri_exp10m1f_cr` -/

/-- The model of `x1CRIR` in the mode `m`. -/
def x1CRF (m : Mode) (W : X1Words) (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits wXHI : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits wXLO : Binary32) then rndM m (f64w wM1c)
      else cpExc m X ux (rndM m (x1KerM m W x))
    else rndM m (f64w wCPBig)
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of `mathri_exp10m1f_cr`. -/
def x1CRIR (W : X1Words) (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "exp10m1f(x) = 10^x - 1, correctly rounded in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "Finite x: overflow from 128*log10(2) up; below -8 the result is -1 or next.") <|
    .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 1) (.f32 wXHI))
      (.ite (.lt (v# 1) (.f32 wXLO)) (.rnd (.opq64 (.f64 wM1c)))
        (cpExcIR H X (.rnd (x1KerIR W))))
      (.rnd (.opq64 (.f64 wCPBig))))
    (.note (.rem "\n+inf gives +inf, -inf gives -1, NaN gives NaN.") <|
      .ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xbf800000#32))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The program. -/
def x1CRFn (W : X1Words) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, x1CRIR W X H⟩

/-- **The program in the mode `m` is the model.** -/
theorem x1CRFn_runM (m : Mode) (W : X1Words) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (x1CRFn W X H name).runM m x = x1CRF m W X x := by
  unfold x1CRFn Fn1.runM x1CRIR x1CRF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok,
    x1KerIR_evalM m W _ x rfl]
  rfl

/-- `x1CRIR` with `+∞` from the overflow threshold up in every mode. -/
def x1DirIR (W : X1Words) (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "exp10m1f(x) = 10^x - 1, faithful in every rounding mode: the correctly") <|
  .note (.rem "rounded program, but +inf in every mode past the overflow.") <|
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "Finite x: +inf from 128*log10(2) up; below -8 the result is -1 or next.") <|
    .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 1) (.f32 wXHI))
      (.ite (.lt (v# 1) (.f32 wXLO)) (.rnd (.opq64 (.f64 wM1c)))
        (cpExcIR H X (.rnd (x1KerIR W))))
      (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32))))
    (.note (.rem "\n+inf gives +inf, -inf gives -1, NaN gives NaN.") <|
      .ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xbf800000#32))
        (.ofBits (.word 0x7fc00000#32)))))))

def x1DirFn (W : X1Words) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, x1DirIR W X H⟩

/-- `x1DirFn` in the mode `m`: the model of `mathri_exp10m1f_cr` but for its overflow. -/
theorem x1DirFn_runM (m : Mode) (W : X1Words) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (x1DirFn W X H name).runM m x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat ∧
          ¬ x < (ExecFloat.Binary.ofNatBits wXHI : Binary32)
      then ExecFloat.Binary.ofNatBits 0x7f800000 else x1CRF m W X x := by
  unfold x1DirFn Fn1.runM x1DirIR x1CRF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, x1KerIR_evalM m W _ x rfl]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-! ## `mathri_exp10m1f_p0` -/

/-- The model of `x1P0IR` in the mode `m`. -/
def x1P0F (m : Mode) (W : X1Words) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits wXHI : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits wXLO : Binary32) then
        ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
      else F32.rndBF m (x1KerM m W x)
    else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of `mathri_exp10m1f_p0`. -/
def x1P0IR (W : X1Words) : Exp [.f32] .f32 :=
  .note (.rem "Faithful exp10m1f(x) = 10^x - 1, with no exception list.") <|
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "Finite x: +inf from 128*log10(2) up, -1 below -8, else the kernel.") <|
    .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 1) (.f32 wXHI))
      (.ite (.lt (v# 1) (.f32 wXLO)) (.ofBits (.word 0xbf800000#32))
        (F32.rndBIR (x1KerIR W)))
      (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32))))
    (.note (.rem "\n+inf gives +inf, -inf gives -1, NaN gives NaN.") <|
      .ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xbf800000#32))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The program. -/
def x1P0Fn (W : X1Words) (name : String) : Fn1 := ⟨name, x1P0IR W⟩

/-- **The program in the mode `m` is the model.** -/
theorem x1P0Fn_runM (m : Mode) (W : X1Words) (name : String) (x : Binary32) :
    (x1P0Fn W name).runM m x = x1P0F m W x := by
  unfold x1P0Fn Fn1.runM x1P0IR x1P0F
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndBIR_evalM,
    x1KerIR_evalM m W _ x rfl]

end Mathri.Exp10m1
