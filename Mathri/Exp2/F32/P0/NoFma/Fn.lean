/-
The short FMA-free binary32 `exp2` (`mathri_exp2f_p0` without FMA), in a rounding mode `m`: the
shell and last rounding of the `p0` programs (`Mathri.Exp2.F32.P0.Fn`, `e2IRGB`) around a shorter
binary64 kernel. With `SH7 = 1.5·2^45`,

    s = x + SH7;  r = x - (s - SH7)          (s - SH7 = k/128)
    te = T[k mod 128]·2^⌊k/128⌋             (exact; the power of two is built from the word of s)
    q = r·(C1 + r·C2)                        (≈ 2^r - 1)
    y = te + te·q

The kernel of `Mathri.Exp2.F32.Fn` has 64 entries and a polynomial of degree 5; this one halves
`r` and stops at degree 2, still within half an ulp. `Mathri.Exp.F32.P0.NoFma.Fn` runs the same
core for `exp`.
-/
module

public import Mathri.Exp2.F32.P0.Fn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of an instance: the binary64 coefficients of `q`, and the table `T[j] ≈ 2^(j/128)`. -/
structure E2nWords where
  wC1 : Nat
  wC2 : Nat
  T : List (BitVec 64)

/-- `1.5·2^45`: adding it to `|x| < 2^44` rounds `x` to a multiple of `1/128`. -/
def wSH7 : Nat := 0x42c8000000000000

/-- The power of two `2^⌊k/128⌋`, from the word `sb` of `s`. -/
def e2nScaleF (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((sb >>> 7) <<< 52) + wBias).toNat

/-- The table entry `T[k mod 128]`, from the word `sb` of `s`. -/
def e2nTabF (W : E2nWords) (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (W.T.getD ((sb.setWidth 32).toNat % W.T.length) 0).toNat

section
variable (m : Mode)

/-- `q ≈ 2^r - 1` in the mode `m`. -/
def e2nPolyM (W : E2nWords) (r : Binary64) : Binary64 :=
  mul64M m r (add64M m (f64w W.wC1) (mul64M m r (f64w W.wC2)))

/-- The core in the mode `m`: `T[k mod 128]·2^⌊k/128⌋·(1 + q(r))`. -/
def e2nCoreM (W : E2nWords) (sb : BitVec 64) (r : Binary64) : Binary64 :=
  let te := mul64M m (e2nTabF W sb) (e2nScaleF sb)
  add64M m te (mul64M m te (e2nPolyM m W r))

/-- The binary64 kernel of `exp2` in the mode `m`. -/
def e2nKerM (W : E2nWords) (x : Binary32) : Binary64 :=
  let xd := extM m x
  let s := add64M m xd (f64w wSH7)
  let r := sub64M m xd (sub64M m s (f64w wSH7))
  e2nCoreM m W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

end

/-- The core, in a context `[sb, r, …]`. -/
def e2nCoreIR (W : E2nWords) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .f64 :=
  -- te: context [sb, r, …]
  .note (.rem "te = 2^(k/128) = T[k mod 128] * 2^floor(k/128), k being the low bits of sb.") <|
  .let_ "te" (.mul64 (.ofBits64 (.table "" W.T (.trunc (v# 0))))
      (.ofBits64 (.iadd (.shl (.shr (v# 0) 7) 52) (.word wBias))))
  -- q: context [te, sb, r, ...]
  (.note (.rem "Without FMA a finer table allows q = r*(c1 +") <|
    .note (.rem "c2*r), approximately 2^r - 1; y = te + te*q.") <|
    .let_ "q" (.mul64 (v# 2) (.add64 (.f64 W.wC1) (.mul64 (v# 2) (.f64 W.wC2))))
    -- y: context [q, te, ...]
    (.add64 (v# 1) (.mul64 (v# 1) (v# 0))))

theorem e2nCoreIR_evalM (m : Mode) (W : E2nWords) (pool : Nat → Binary32) {Γ : List Ty}
    (sb : BitVec 64) (r : Binary64) (ρ : Env Γ) :
    (e2nCoreIR W).evalM m pool (.cons sb (.cons r ρ)) = e2nCoreM m W sb r := by
  simp only [e2nCoreIR, Exp.evalM, Env.get]
  rfl

/-- The kernel of `exp2`, in the context `[ux, x]`. -/
def e2nKerIR (W : E2nWords) : Exp [.u32, .f32] .f64 :=
  -- xd, s, r, sb
  .note (.rem "Reduction: adding SH rounds x to a multiple of 1/128") <|
  .note (.rem "(s), whose low word bits are k; r = x - k/128.") <|
  .let_ "xd" (.ext (v# 1))
  (.let_ "s" (.add64 (v# 0) (.f64 wSH7))
  (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH7)))
  (.let_ "sb" (.bits64 (v# 1)) (e2nCoreIR W))))

private theorem e2nKerIR_evalM (m : Mode) (W : E2nWords) (ux : BitVec 32) (x : Binary32) :
    (e2nKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2nKerM m W x := by
  simp only [e2nKerIR, Exp.evalM, Env.get, e2nCoreIR_evalM]
  rfl

/-- The short FMA-free `exp2`: `mathri_exp2f_p0` without FMA. -/
def e2nFn (W : E2nWords) (name : String) : Fn1 :=
  ⟨name, e2IRGB wHi32 wLo32 (e2nKerIR W)⟩

/-- **The program in the mode `m` is the model.** -/
theorem e2nFn_runM (m : Mode) (W : E2nWords) (name : String) (x : Binary32) :
    (e2nFn W name).runM m x = e2FGW wHi32 wLo32 (fun x => F32.rndBF m (e2nKerM m W x)) x :=
  e2IRGB_evalM m wHi32 wLo32 (e2nKerIR_evalM m W) x

end Mathri.Exp2
