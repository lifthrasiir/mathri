/-
The binary32 `log10p1` programs, `mathri_log10p1f_cr` (CellPoly: correctly rounded in every mode)
and `mathri_log10p1f_p0` (faithful in every mode), as MathriIR programs and their Lean models in
the mode `m`. Both run one binary64 kernel `K(x) ≈ |log10(1 + x)|`, every operation rounding in
`m`, with `a = |x|`:

    |x| < 2^-13:   K = a·(C1 + x·(C2 + x·(C3 + x·C4)))         Cᵢ = RN((-1)^(i+1)/(i·ln 10))
    otherwise:     u = a/(x < 0 ? 1 - a : 1),  K = L(u)·C1      L(u) ≈ log(1 + u)

`L` is the logarithm of the CellPoly `asinhf`, `acoshf` and `atanhf` (`Mathri.Asinh.cpLogM`), with
their tables and polynomial. For `x < 0`, `1 + u = 1/(1 + x)`, so `log(1 + u) = -log(1 + x)`; `1 - a`
is exact. The result is `±K` with the sign of `x` (`Mathri.Asinh.cpSignIR`, with the word `ux` as the
key and `sw = 0 - (ux >> 31)` as the sign word: `ux < sw` exactly when `x < 0`), rounded to binary32.

* `cr`: the conversion in the caller's mode, behind the exceptions of the axiom's listed inputs
  (`Mathri.Asinh.cpExcS`, keyed on the word of `x`) and the seven exact cases `x = 10^k - 1`
  (`k = 1 … 7`), read off two tables of 16 entries indexed by bits 24 … 27 of the word.
* `p0`: the conversion `Mathri.F32.rndBIR`, no exceptions and no exact cases.

The other inputs, on the words: `±0`, `+∞` and NaNs of positive sign give `x + x`; `-1` gives
`x / +0 = -∞` (divide-by-zero); below `-1` (with `-∞`) and NaNs of negative sign the quiet NaN, which
raises invalid for a non-NaN `x`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Fn
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats

/-- `C1 = RN(1/ln 10)`, `C2 = RN(-1/(2 ln 10))`, `C3 = RN(1/(3 ln 10))`, `C4 = RN(-1/(4 ln 10))`. -/
def wC1 : Nat := 0x3fdbcb7b1526e50e
def wC2 : Nat := 0xbfcbcb7b1526e50e
def wC3 : Nat := 0x3fc287a7636f435f
def wC4 : Nat := 0xbfbbcb7b1526e50e

/-- `2^-13`, the least `|x|` of the logarithm's path. -/
def wTiny : Nat := 0x39000000

/-- The words of `10^k - 1`, `k = 1 … 7`, at bits 24 … 27 of their own word, and `0xffffffff`
(a NaN, which never reaches the test) elsewhere. -/
def exW : List (BitVec 32) :=
  [0xffffffff#32, 0x41100000#32, 0x42c60000#32, 0xffffffff#32, 0x4479c000#32, 0xffffffff#32,
   0x461c3c00#32, 0x47c34f80#32, 0xffffffff#32, 0x497423f0#32, 0xffffffff#32, 0x4b18967f#32,
   0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0xffffffff#32]

/-- The binary32 words of `k` at the slots of `exW`. -/
def exK : List (BitVec 32) :=
  [0#32, 0x3f800000#32, 0x40000000#32, 0#32, 0x40400000#32, 0#32,
   0x40800000#32, 0x40a00000#32, 0#32, 0x40c00000#32, 0#32, 0x40e00000#32,
   0#32, 0#32, 0#32, 0#32]

/-! ## The Lean models -/

section
variable (m : Mode)

/-- The kernel `K ≈ |log10(1 + x)|` at the word `key` of `x`, with the sign word `sw`. -/
noncomputable def l1KerM (W : CPWords) (key sw : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits (key &&& 0x7fffffff#32).toNat)
  if (key &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wTiny).toNat then
    let t := extM m (ExecFloat.Binary.ofNatBits key.toNat)
    mul64M m a (add64M m (f64w wC1) (mul64M m t (add64M m (f64w wC2)
      (mul64M m t (add64M m (f64w wC3) (mul64M m t (f64w wC4)))))))
  else
    mul64M m (cpLogM m W (div64M m a
      (if key.toNat < sw.toNat then sub64M m (f64w wOne64) a else f64w wOne64))) (f64w wC1)

/-- The sign word of `ux`: all ones for a negative `x`, else `0`. -/
def sgnW (ux : BitVec 32) : BitVec 32 := 0#32 - (ux >>> 31)

/-- The kernel of the word `ux`. -/
noncomputable def l1Ker (W : CPWords) (ux : BitVec 32) : Binary64 := l1KerM m W ux (sgnW ux)

/-- The slot of the exact cases. -/
def exSlot (ux : BitVec 32) : Nat := (((ux >>> 24) &&& 15#32).toNat) % 16

/-- The model of `mathri_log10p1f_cr`. -/
noncomputable def l1CrF (W : CPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ux.toNat < (0xbf800000#32).toNat then
    if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat then
      if ux = exW.getD (exSlot ux) 0 then ExecFloat.Binary.ofNatBits (exK.getD (exSlot ux) 0).toNat
      else cpExcS m E (sgnW ux) ux (rndM m (
        let y := l1KerM m W ux (sgnW ux)
        if ux.toNat < (sgnW ux).toNat then -y else y))
    else ExecFloat.Binary.add x x m
  else if ux = 0xbf800000#32 then ExecFloat.Binary.div x (ExecFloat.Binary.ofNatBits 0) m
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `mathri_log10p1f_p0`. -/
noncomputable def l1P0F (W : CPWords) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if ux.toNat < (0xbf800000#32).toNat then
    if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat then
      F32.rndBF m (
        let y := l1KerM m W ux (sgnW ux)
        if ux.toNat < (sgnW ux).toNat then -y else y)
    else ExecFloat.Binary.add x x m
  else if ux = 0xbf800000#32 then ExecFloat.Binary.div x (ExecFloat.Binary.ofNatBits 0) m
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The MathriIR -/

/-- `l1KerM` with `key` in `v# 0` and `sw` in `v# 1`. -/
def l1KerIR {Γ : List Ty} (W : CPWords) : Exp (.u32 :: .u32 :: Γ) .f64 :=
  .note (.rem "\nKernel K ~ |log10(1 + x)| in binary64, with a = |x|.") <|
  -- a: [a, key, sw, …]
  .let_ "a" (.ext (.ofBits (.and (v# 0) (.word 0x7fffffff#32))))
  (.ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wTiny)))
    -- t: [t, a, key, sw, …]
    (.note (.rem "|x| < 2^-13: a short Taylor series, K = a*(C1 + x*(C2 + x*(C3 + x*C4)))") <|
      .let_ "t" (.ext (.ofBits (v# 1)))
      (.mul64 (v# 1) (.add64 (.f64 wC1) (.mul64 (v# 0) (.add64 (.f64 wC2)
        (.mul64 (v# 0) (.add64 (.f64 wC3) (.mul64 (v# 0) (.f64 wC4)))))))))
    (.note (.rem "u = a/(1 - a) for x < 0, else a/1; K = log(1 + u) * (1/ln 10)") <|
      .mul64 (.let_ "u" (.div64 (v# 0) (.ite (.ult (v# 1) (v# 2)) (.sub64 (.f64 wOne64) (v# 0))
      (.f64 wOne64))) (cpLogIR W)) (.f64 wC1)))

/-- The MathriIR of `mathri_log10p1f_cr`. -/
def l1CrIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "log10(1 + x), correctly rounded in every rounding mode.") <|
  -- [ux, x]
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (v# 0) (.word 0xbf800000#32))
    (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32))
      -- [slot, ux, x]
      (.note (.rem "\nExact cases x = 10^k - 1 (k = 1..7): the result is k. Bits 24..27") <|
       .note (.rem "of the word index the two tables.") <|
      .let_ "slot" (.and (.shr (v# 0) 24) (.word 15#32))
        (.ite (.eq (v# 1) (.table "" exW (v# 0))) (.ofBits (.table "" exK (v# 0)))
          -- [sw, slot, ux, x], then [key, sw, slot, ux, x]
          (.note (.rem "sw: all ones for negative x, else zero.") <|
            .let_ "sw" (.isub (.word 0#32) (.shr (v# 1) 31)) (.let_ "key" (v# 2)
            (cpExcSIR H E (cpSignIR (l1KerIR W)))))))
      (.note (.rem "+-0, +inf and NaNs of positive sign: x + x") <| .add (v# 1) (v# 1)))
    (.note (.rem "\nx = -1: -inf, divide-by-zero. x < -1 and NaNs of negative sign: quiet NaN,") <|
     .note (.rem "invalid unless x is a NaN.") <|
     .ite (.eq (v# 0) (.word 0xbf800000#32)) (.div (v# 1) (.f32 0))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))

/-- The MathriIR of `mathri_log10p1f_p0`. -/
def l1P0IR (W : CPWords) : Exp [.f32] .f32 :=
  .note (.rem "log10(1 + x), faithfully rounded in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (v# 0) (.word 0xbf800000#32))
    (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32))
      (.note (.rem "-1 < x, finite, nonzero. sw: all ones for negative x, else zero.") <|
        .let_ "sw" (.isub (.word 0#32) (.shr (v# 0) 31)) (.let_ "key" (v# 1)
        (.let_ "y" (l1KerIR W)
          (.note (.rem "\nGive K the sign of x (ux < sw exactly when x < 0), round to binary32.") <|
            F32.rndBIR (.ite (.expect (.ult (v# 1) (v# 2)) false) (.neg64 (v# 0)) (v# 0))))))
      (.note (.rem "+-0, +inf and NaNs of positive sign: x + x") <| .add (v# 1) (v# 1)))
    (.note (.rem "\nx = -1: -inf, divide-by-zero. x < -1 and -NaN: quiet NaN.") <|
     .ite (.eq (v# 0) (.word 0xbf800000#32)) (.div (v# 1) (.f32 0))
      (.ofBits (.word 0x7fc00000#32))))

def l1CrFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, l1CrIR W E H⟩

def l1P0Fn (W : CPWords) (name : String) : Fn1 := ⟨name, l1P0IR W⟩

/-! ## The programs run as their models -/

theorem l1KerIR_evalM (m : Mode) (W : CPWords) {Γ : List Ty} (key sw : BitVec 32) (ρ : Env Γ) :
    (l1KerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons key (.cons sw ρ)) =
      l1KerM m W key sw := by
  simp only [l1KerIR, Exp.evalM, Env.get, cpLogIR_evalM, decide_eq_true_eq]
  rfl

/-- **`mathri_log10p1f_cr` in the mode `m` is its model.** -/
theorem l1CrFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (l1CrFn W E H name).runM m x = l1CrF m W E x := by
  unfold l1CrFn Fn1.runM l1CrIR l1CrF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok, cpSignIR,
    l1KerIR_evalM]
  rfl

/-- **`mathri_log10p1f_p0` in the mode `m` is its model.** -/
theorem l1P0Fn_runM (m : Mode) (W : CPWords) (name : String) (x : Binary32) :
    (l1P0Fn W name).runM m x = l1P0F m W x := by
  unfold l1P0Fn Fn1.runM l1P0IR l1P0F
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndBIR_evalM, l1KerIR_evalM]
  rfl

end Mathri.Log10p1
