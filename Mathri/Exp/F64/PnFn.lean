/-
The programs of the `pN` tiers of the binary64 `exp` and `exp10`: those of `exp2`
(`Mathri.Exp2.F64.PnFn`) after a reduction by multiples of `Λ = log 2/512`, or `log10 2/512`:

    s = fma(x, INV, SH);  k = s - SH           SH = 1.5·2^52, k = n = round(x/Λ)
    z = fma(-k, H, x)                          x - n·H exactly, H + L ≈ Λ
    l = fma(-k, L, z) + tr                     the linear term, `exp` (C1 = 1)
    l = fma(z, C1, fma(-k, L', tr))            `exp10`, L' = L·C1

`z` goes into the polynomial without the low part `n·L`, so that `l` is computed beside it: the terms
of degree 2 and above miss `n·L·(e^z - 1)`, at most `2^-56`. Without the table's tail `tr`, `l` is
`fma(-k, L, z)` or `fma(z, C1, -k·L')`. Without FMA, `s = x·INV + SH`, `H` has 30 bits and
`z = (x - k·H) - k·L` is the whole reduced argument.
-/
module

public import Mathri.Exp.F64.Fn
public import Mathri.Exp2.F64.PnFn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64)

/-- The words of a program: the polynomial, and the reduction. -/
structure PnWords where
  W : QuickWords
  wInv : Nat
  wH : Nat
  wL : Nat

/-! ## The Lean model -/

/-- The shifted argument. -/
def pnSF (f : Bool) (V : PnWords) (x : Binary64) : Binary64 :=
  match f with
  | true => ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52)
  | false => x * d64 V.wInv + d64 wSH52

/-- The reduced argument of the polynomial. -/
def pnZF (f : Bool) (V : PnWords) (x k : Binary64) : Binary64 :=
  match f with
  | true => ExecFloat.Binary.fma (-k) (d64 V.wH) x
  | false => (x - k * d64 V.wH) - k * d64 V.wL

/-- The linear term; `e` for `exp`, where `C1 = 1`. -/
def pnLF (f e tl : Bool) (V : PnWords) (k z tr : Binary64) : Binary64 :=
  match f, e, tl with
  | true, true, true => ExecFloat.Binary.fma (-k) (d64 V.wL) z + tr
  | true, true, false => ExecFloat.Binary.fma (-k) (d64 V.wL) z
  | true, false, true => ExecFloat.Binary.fma z (d64 V.W.wC1) (ExecFloat.Binary.fma (-k) (d64 V.wL) tr)
  | true, false, false => ExecFloat.Binary.fma z (d64 V.W.wC1) (-k * d64 V.wL)
  | false, true, true => z + tr
  | false, true, false => z
  | false, false, true => z * d64 V.W.wC1 + tr
  | false, false, false => z * d64 V.W.wC1

/-- The kernel: `t` and `q`. -/
def pnETQ (f e tl d4 : Bool) (V : PnWords) (T : List (BitVec 64)) (x : Binary64) :
    Binary64 × Binary64 :=
  let s := pnSF f V x
  let k := s - d64 wSH52
  let z := pnZF f V x k
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  (quickTF T v, pnQF f d4 V.W z (pnLF f e tl V k z (quickTrF T v)))

/-- The fast path. -/
def pnEF (f e tl d4 : Bool) (V : PnWords) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  pnYF f (pnETQ f e tl d4 V T x).1 (pnETQ f e tl d4 V T x).2

/-! ## The program -/

/-- The linear term on `[t, i, v, z, k, …]`. -/
def pnLIR (f e tl : Bool) (V : PnWords) (T : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .u64 :: .u64 :: .f64 :: .f64 :: Γ) .f64 :=
  match f, e, tl with
  | true, true, true => .add64 (.fma64 (.neg64 (v# 4)) (.f64 V.wL) (v# 3)) (pnTrIR T)
  | true, true, false => .fma64 (.neg64 (v# 4)) (.f64 V.wL) (v# 3)
  | true, false, true =>
      .fma64 (v# 3) (.f64 V.W.wC1) (.fma64 (.neg64 (v# 4)) (.f64 V.wL) (pnTrIR T))
  | true, false, false => .fma64 (v# 3) (.f64 V.W.wC1) (.mul64 (.neg64 (v# 4)) (.f64 V.wL))
  | false, true, true => .add64 (v# 3) (pnTrIR T)
  | false, true, false => v# 3
  | false, false, true => .add64 (.mul64 (v# 3) (.f64 V.W.wC1)) (pnTrIR T)
  | false, false, false => .mul64 (v# 3) (.f64 V.W.wC1)

/-- The context after the kernel: `[q, p, w, l, t, i, v, z, k, s, x]`. -/
abbrev PnECtx : List Ty :=
  [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]

/-- The kernel, then `c` on `q` (variable 0) and `t` (variable 4); `x` is variable 10. -/
def pnEIR (f e tl d4 : Bool) (V : PnWords) (T : List (BitVec 64)) {τ : Ty} (c : Exp PnECtx τ) :
    Exp [.f64] τ :=
  -- s: [s, x]
  .note (.rem "s = 1.5*2^52 + k, k = x*512*log2(b) rounded;") <|
  .note (.rem "z = x - k*log_b(2)/512; v = bits(s).") <|
  .let_ "s" (match f with
    | true => .fma64 (v# 0) (.f64 V.wInv) (.f64 wSH52)
    | false => .add64 (.mul64 (v# 0) (.f64 V.wInv)) (.f64 wSH52))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
  -- z: [z, k, s, x]
  (.let_ "z" (match f with
    | true => .fma64 (.neg64 (v# 0)) (.f64 V.wH) (v# 2)
    | false => .sub64 (.sub64 (v# 2) (.mul64 (v# 0) (.f64 V.wH))) (.mul64 (v# 0) (.f64 V.wL)))
  -- v: [v, z, k, s, x]
  (.let_ "v" (.bits64 (v# 2)) (pnTailIR f d4 V.W T .zero (pnLIR f e tl V T) c))))

/-- The program, where the word of `|x|` is below `hi`. -/
def pnEFn (hi : BitVec 64) (f e tl d4 : Bool) (V : PnWords) (T : List (BitVec 64)) (slow : Fn1D)
    (name : String) : Fn1D :=
  ⟨name, pnShellIR hi (pnEIR f e tl d4 V T (pnYIR f)) slow.body⟩

private theorem pnEFn_run_fma (hi : BitVec 64) (e tl d4 : Bool) (V : PnWords) {T : List (BitVec 64)} (hT : T.length = 1024)
    (slow : Fn1D) (name : String) (x : Binary64) :
    (pnEFn hi true e tl d4 V T slow name).run x =
      pnShellF hi (pnEF true e tl d4 V T) slow.run x := by
  cases e <;> cases tl <;> cases d4 <;>
  · unfold pnEFn pnShellIR pnEIR pnTailIR pnLIR pnTrIR pnEndIR pnYIR pnShellF Fn1D.run Exp.eval
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    rw [pn_idx hT]
    try rw [pn_idx1 hT]
    rfl

private theorem pnEFn_run_nf (hi : BitVec 64) (e tl d4 : Bool) (V : PnWords) {T : List (BitVec 64)} (hT : T.length = 1024)
    (slow : Fn1D) (name : String) (x : Binary64) :
    (pnEFn hi false e tl d4 V T slow name).run x =
      pnShellF hi (pnEF false e tl d4 V T) slow.run x := by
  cases e <;> cases tl <;> cases d4 <;>
  · unfold pnEFn pnShellIR pnEIR pnTailIR pnLIR pnTrIR pnEndIR pnYIR pnShellF Fn1D.run Exp.eval
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    rw [pn_idx hT]
    try rw [pn_idx1 hT]
    rfl

theorem pnEFn_run (hi : BitVec 64) (f e tl d4 : Bool) (V : PnWords) {T : List (BitVec 64)} (hT : T.length = 1024)
    (slow : Fn1D) (name : String) (x : Binary64) :
    (pnEFn hi f e tl d4 V T slow name).run x =
      pnShellF hi (pnEF f e tl d4 V T) slow.run x :=
  match f with
  | true => pnEFn_run_fma hi e tl d4 V hT slow name x
  | false => pnEFn_run_nf hi e tl d4 V hT slow name x

end Mathri.Exp
