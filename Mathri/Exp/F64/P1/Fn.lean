/-
The binary64 `exp_p1` as a MathriIR program, and its Lean model.

    if (bits(x) & 0x7fffffffffffffff) < 0x4085e00000000000     -- |x| < 700, also excludes NaN, ±∞
      s  = fma(x, INV, SH)              INV ≈ 256/log 2, SH = 1.5·2^52: s = SH + n
      n  = s - SH
      zh = fma(-n, L2H, x)              exact; L2H + L2L ≈ log 2/256
      z  = fma(-n, L2L, zh)             ≈ x - n·log 2/256, |z| ≤ 0.00136
      t  = ofBits(T[bits(s) mod 256] + ((bits(s) >>> 8) <<< 52))   = 2^k·T[j], n = 256·k + j
      q  = fma(z, fma(z, fma(z, C4, C3), C2), 1)
      y  = fma(t, z·q, t)
    else
      the faithful `exp_p0` (`Mathri.Exp.efF64`), on the same `x`

`T` is the table of the binary64 `exp2_p1` (`Mathri.Exp2.F64.P1.Data`), `C2 … C4` are `p0`'s
coefficient words. The program needs FMA.
-/
import Mathri.Exp.F64.Fn
import Mathri.Exp2.F64.P1.Fn

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats

/-- The words of `p1`: `p0`'s (for the coefficients and the slow path), the table and the
reduction's constants. -/
structure Ef64P1Words where
  E : E64eWords
  T : List (BitVec 64)
  wInv : Nat
  wL2H : Nat
  wL2L : Nat

/-- The word of `700`: the fast path runs below it. -/
def wP1E : BitVec 64 := 0x4085e00000000000#64

/-! ## The Lean model -/

/-- The polynomial `q ≈ (e^z - 1)/z`. -/
def efP1Q (E : E64eWords) (z : Binary64) : Binary64 :=
  ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3))
    (d64 E.wC2)) (d64 wOne64)

/-- The reduced argument `z`, for `s = fma(x, INV, SH)`. -/
def efP1Z (V : Ef64P1Words) (x s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 V.wL2L)
    (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 V.wL2H) x)

/-- The fast path. -/
def efP1Fast (V : Ef64P1Words) (x : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52)
  let z := efP1Z V x s
  let t := p1TF V.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  ExecFloat.Binary.fma t (z * efP1Q V.E z) t

/-- The whole function: the fast path below `700` in magnitude, `p0` otherwise. -/
def efP1F (V : Ef64P1Words) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1E.toNat
  then efP1Fast V x
  else efF64 V.E x

/-! ## The program -/

/-- The fast path on `x` (variable 0). -/
def efP1FastIR (V : Ef64P1Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .let_ (.fma64 (.var .zero) (.f64 V.wInv) (.f64 wSH52))
  -- n: [n, s, x]
  (.let_ (.sub64 (.var .zero) (.f64 wSH52))
  -- zh: [zh, n, s, x]
  (.let_ (.fma64 (.neg64 (.var .zero)) (.f64 V.wL2H) (.var (.succ (.succ .zero))))
  -- z: [z, zh, n, s, x]
  (.let_ (.fma64 (.neg64 (.var (.succ .zero))) (.f64 V.wL2L) (.var .zero))
  -- sb: [sb, z, zh, n, s, x]
  (.let_ (.bits64 (.var (.succ (.succ (.succ .zero)))))
  -- t: [t, sb, z, zh, n, s, x]
  (.let_ (.ofBits64 (.iadd (.table V.T (.trunc (.var .zero))) (.shl (.shr (.var .zero) 8) 52)))
  -- q: [q, t, sb, z, …]
  (.let_ (.fma64 (.var (.succ (.succ .zero)))
      (.fma64 (.var (.succ (.succ .zero)))
        (.fma64 (.var (.succ (.succ .zero))) (.f64 V.E.wC4) (.f64 V.E.wC3)) (.f64 V.E.wC2))
      (.f64 wOne64))
    (.fma64 (.var (.succ .zero)) (.mul64 (.var (.succ (.succ (.succ .zero)))) (.var .zero))
      (.var (.succ .zero)))))))))

/-- The whole program. -/
def efP1IR (V : Ef64P1Words) : Exp [.f64] .f64 :=
  .ite (.ult (.and (.bits64 (.var .zero)) (.word 0x7fffffffffffffff#64)) (.word wP1E))
    (efP1FastIR V) (e64ShellIRG wHiE64 wLoE64 (e64MainIRG wSubE64 (efKer64IR V.E)))

/-- The function an instance names. -/
def efP1Fn (V : Ef64P1Words) (name : String) : Fn1D :=
  ⟨name, efP1IR V⟩

theorem efP1Fn_run (V : Ef64P1Words) (name : String) (x : Binary64) :
    (efP1Fn V name).run x = efP1F V x := by
  have h0 := efFn64_run V.E name x
  unfold efFn64 Fn1D.run Exp.eval at h0
  unfold efP1Fn Fn1D.run Exp.eval efP1IR efP1FastIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0]
  rfl

end Mathri.Exp
