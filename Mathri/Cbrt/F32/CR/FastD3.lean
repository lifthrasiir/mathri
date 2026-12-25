/-
`mathri_cbrtf_cr` with FMA, as MathriIR and as its Lean model in the rounding mode `m`: the tables
of `Mathri.Cbrt.F32.Fn`, a cubic in place of the quintic, and the reduction on the binary32 word.
With `a` the word of `|x|`, `2^-126 ≤ |x| < 2^128`:

    j  = (a >> 16) & 127, N = (a >> 23) + 2, k = ⌊N/3⌋, i = N - 3k
    M  = the significand of x in binary64
    t  = fma(M, R[j], -1), |t| ≤ 299/65536
    P  = fma(t², fma(d3, t, d2), fma(d1, t, d0))     ≈ ∛(1 + t) - 1, within 2^-38.6
    g  = ±G[128i + j]·2^(k - 43)
    y  = fma(g, P, g)                                within 3·2^-40·|∛x| of ∛x
    the low 28 bits of y's word within 2^15 of a multiple of 2^28   → the cold path `cbHard`
    otherwise                                                      → rnd(y)

The cold path is that of the program without FMA, which also takes the other inputs, whole and
called cold. `cbD3F` is the model.
-/
module

public import Mathri.Cbrt.F32.Fn
public import Mathri.Cbrt.F32.CR.D3Data

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of `-1`. -/
def wNeg1 : Nat := 0xbff0000000000000

section
variable (m : Mode)

/-- The cubic. -/
noncomputable def d3Poly (t : Binary64) : Binary64 :=
  fma64M m (mul64M m t t) (fma64M m (f64w D3Data.wD3) t (f64w D3Data.wD2))
    (fma64M m (f64w D3Data.wD1) t (f64w D3Data.wD0))

/-- `y` from the scale `g`, the significand and the table entry. -/
noncomputable def d3Y (g sg r : Binary64) : Binary64 :=
  fma64M m g (d3Poly m (fma64M m sg r (f64w wNeg1))) g

/-- The index `j` of the word `u` of `x`. -/
def uJ (u : BitVec 32) : BitVec 32 := ((u &&& 0x7fffffff#32) >>> 16) &&& 127#32
/-- `N`. -/
def uN (u : BitVec 32) : BitVec 32 := ((u &&& 0x7fffffff#32) >>> 23) + 2#32
/-- `k = ⌊N/3⌋`. -/
def uK (u : BitVec 32) : BitVec 32 := (uN u * 21846#32) >>> 16

/-- The significand. -/
def uSig (u : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((((u &&& 0x7fffff#32).setWidth 64) <<< 29) ||| 0x3ff0000000000000#64).toNat

/-- `R[j]`. -/
def uR (u : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (Data.R.getD ((uJ u).toNat % Data.R.length) 0).toNat

/-- `g`. -/
def uG (u : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (((Data.G.getD ((((uN u - uK u * 3#32) <<< 7) + uJ u).toNat % Data.G.length) 0) +
      (((uK u).setWidth 64 - 43#64) <<< 52)) |||
        (((u &&& 0x80000000#32).setWidth 64) <<< 32)).toNat

/-- `y`. -/
noncomputable def uY (u : BitVec 32) : Binary64 := d3Y m (uG u) (uSig u) (uR u)

/-- The word of a binary32. -/
abbrev bits32 (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

/-- The model. -/
noncomputable def cbD3F (x : Binary32) : Binary32 :=
  if ((bits32 x &&& 0x7fffffff#32) - 0x800000#32).toNat < (0x7f000000#32).toNat then
    if ((bits64 (uY m (bits32 x)) + 0x8000#64) &&& 0xfffffff#64).toNat < (0x10000#64).toNat then
      cbHard m (bits64 (uY m (bits32 x))) (bits64 (extM m x))
    else rndM m (uY m (bits32 x))
  else cbF m x

end

/-- The table reduction of a normal `x`, down to `g`; `slow` on the other `x`. -/
def uGLetsIR {τ : Ty} (tail : Exp [.f64, .u32, .u32, .u32, .u32, .u32, .f32] τ)
    (slow : Exp [.u32, .u32, .f32] τ) : Exp [.f32] τ :=
  -- u: [u, x]
  .let_ "u" (.bits (v# 0))
  -- a: [a, u, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x800000#32)) (.word 0x7f000000#32)) true)
    -- j: [j, a, u, x]
    (.let_ "j"
        (.note
          (.rem "cbrtf(x), normal x: |x| = M*2^(3*(k - 43) + i), j = top 7 fraction bits.")
        (.and (.shr (v# 0) 16) (.word 127#32)))
    -- N: [N, j, a, u, x]
    (.let_ "N" (.iadd (.shr (v# 1) 23) (.word 2#32))
    -- k: [k, N, j, a, u, x]
    (.let_ "k" (.shr (.imul (v# 0) (.word 21846#32)) 16)
    -- g: [g, k, N, j, a, u, x]
    (.let_ "g"
        (.note (.rem "\ng = +-cbrt(2^i/R[j]) * 2^(k - 43), the table word with exponent and sign.")
        (.ofBits64 (.or
        (.iadd (.table "" Data.G (.iadd (.shl (.isub (v# 1) (.imul (v# 0) (.word 3#32))) 7) (v# 2)))
          (.shl (.isub (.zext (v# 0)) (.word 43#64)) 52))
        (.shl (.zext (.and (v# 4) (.word 0x80000000#32))) 32))))
      tail))))
    slow))

/-- The significand in the context of `uGLetsIR`. -/
def uSigIR {Γ : List Ty} : Exp (.f64 :: .u32 :: .u32 :: .u32 :: .u32 :: .u32 :: Γ) .f64 :=
  .ofBits64 (.or (.shl (.zext (.and (v# 5) (.word 0x7fffff#32))) 29) (.word 0x3ff0000000000000#64))
/-- `R[j]` in the context of `uGLetsIR`. -/
def uRIR {Γ : List Ty} : Exp (.f64 :: .u32 :: .u32 :: .u32 :: Γ) .f64 := .ofBits64 (.table "" Data.R (v# 3))

/-- The reduction of a normal `x`, down to `t` and `g`, with FMA; `slow` on the other `x`. -/
def uLetsIR {τ : Ty} (tail : Exp [.f64, .f64, .u32, .u32, .u32, .u32, .u32, .f32] τ)
    (slow : Exp [.u32, .u32, .f32] τ) : Exp [.f32] τ :=
  -- t: [t, g, k, N, j, a, u, x]
  uGLetsIR (.let_ "t" (.note (.rem "t = M*R[j] - 1, |t| <= 299/65536; P ~= cbrt(1 + t) - 1 is a cubic.")
      (.fma64 uSigIR uRIR (.f64 wNeg1))) tail) slow

/-- The program. -/
def cbD3IR : Exp [.f32] .f32 :=
  uLetsIR
    -- P: [P, t, g, k, N, j, a, u, x]
    (.let_ "P" (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (.f64 D3Data.wD3) (v# 0) (.f64 D3Data.wD2))
        (.fma64 (.f64 D3Data.wD1) (v# 0) (.f64 D3Data.wD0)))
    -- y: [y, P, t, g, k, N, j, a, u, x]
    (.let_ "y" (.note (.rem "\ny = g*(1 + P), within 3*2^-40 of cbrt(x) (relative).")
        (.fma64 (v# 2) (v# 0) (v# 2)))
      (.ite (.expect (.note (.rem "Near a binary32 value or midpoint: decide exactly.") <|
          .ult (.and (.iadd (.bits64 (v# 0)) (.word 0x8000#64)) (.word 0xfffffff#64))
          (.word 0x10000#64)) false)
        (.call (ps := [.u64, .u64]) (params := ["wy", "wd"]) "cbrtf_hard" .cold cbHardIR
          (.tcons (.bits64 (v# 0)) (.tcons (.bits64 (.ext (v# 9))) .tnil)))
        (.rnd (v# 0)))))
    (.note (.rem "\nSubnormals, zero, infinities and NaN: the program without FMA.")
      (.call (ps := [.f32]) (params := ["x"]) "cbrtf_cr_slow" .cold cbIR (.tcons (v# 2) .tnil)))

/-- The program. -/
def d3Fn : Fn1 := ⟨"mathri_cbrtf_cr", cbD3IR⟩

private theorem slow_evalM (m : Mode) (x : Binary32) :
    cbIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = cbF m x := fn_runM m x

/-- **The program in the mode `m` is its model.** -/
theorem d3Fn_runM (m : Mode) (x : Binary32) : d3Fn.runM m x = cbD3F m x := by
  unfold d3Fn Fn1.runM cbD3IR uLetsIR uGLetsIR uSigIR uRIR cbD3F
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  exact if_congr Iff.rfl (if_congr Iff.rfl (cbHardIR_evalM m _ _) rfl) (slow_evalM m x)

end Mathri.Cbrt.F32
