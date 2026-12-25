/-
The binary32 `tanhf_p3` as a MathriIR program, all in binary32 with FMA:

    ax = bits(x) & 0x7fffffff
    if ax < bits(10)
      a  = |x|,  z = a + a
      t  = fma(a, 2/log 2, 1.5·2^23),  n = t - 1.5·2^23
      r  = fma(n, LN2L, fma(n, -LN2H, z))                 -- z - n·log 2
      m  = ofBits((127 + 0x4b400000 - bits(t)) << 23)    -- 2^-n
      s  = r·r
      q  = fma(s, fma(s, E6, fma(r, E5, E4)), fma(r, E3, E2))
      N  = fma(s, q, r + (1 - m)),  D = fma(s, q, r + (1 + m))
      y  = N/D                                            -- tanh |x| = (e^ρ - m)/(e^ρ + m)
      v  = bits(x) < 2^31 ? y : -y
      ax < bits(2^-12) ? x : v
    else
      the faithful program, on the same x

`E2 … E6` are the coefficients of `mathri_expf_p1`'s polynomial; the kernel is
`Mathri.Sinh.thN`. `2/log 2` rounded is twice `1/log 2` rounded, so `t` is the `t` of
`Mathri.Sinh.shRed` on `z`.
-/
module

public import Mathri.Sinh.F32.P3.Kernel
public import Mathri.Sinh.F32.P2.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F32 FloatLib.Floats

/-! ## The Lean model -/

/-- `10`'s word, the bound of the fast path. -/
def wThr10 : BitVec 32 := 0x41200000#32
/-- `2^-12`'s word, below which the result is `x`. -/
def wThrT : BitVec 32 := 0x39800000#32
/-- `2/log 2`, rounded. -/
def wIL2E2 : Nat := 0x4038aa3b

/-- `tanh |x|`, for `|x| < 10`. -/
def thAbsF (x : Binary32) : Binary32 :=
  let a := ExecFloat.Binary.abs x
  let t := ExecFloat.Binary.fma a (k32 wIL2E2) Mathri.Pi.c15
  let r := shR (a + a) t
  let m := shM t
  thN r (one32 - m) / thN r (one32 + m)

/-- The fast path. -/
def thFastF (x : Binary32) : Binary32 :=
  if (axW x).toNat < wThrT.toNat then x
  else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32).toNat then thAbsF x
  else -thAbsF x

/-- The whole `tanh`: the fast path below `10`, `slow` otherwise. -/
def thFullF (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (axW x).toNat < wThr10.toNat then thFastF x else slow x

/-! ## The program -/

/-- The fast path, on `x` on top of the context. -/
def thIRF {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- a: [x]
  .note (.rem "tanh a = (e^rho - 2^-n)/(e^rho + 2^-n), where 2a = n*log 2 + rho.") <|
    .let_ "a" (.abs (v# 0))
  -- t: [a, x]
  (.note (.rem "n is the nearest integer to 2a/log 2 (t = n + shifter).") <|
    .let_ "t" (.fma (v# 0) (.f32 wIL2E2) (.f32 0x4b400000))
  -- n: [t, a, x]
  (.let_ "n" (.sub (v# 0) (.f32 0x4b400000))
  -- r: [n, t, a, x]
  (.let_ "r" (.fma (v# 0) (.f32 0x3102e308) (.fma (v# 0) (.f32 0xbf317218) (.add (v# 2) (v# 2))))
  -- m: [r, n, t, a, x]
  (.note (.rem "m = 2^-n, from the bits of t.") <|
    .let_ "m" (.ofBits (.shl (.isub (.word wKm) (.bits (v# 2))) 23))
  -- s: [m, r, n, t, a, x]
  (.note (.rem "\ne^rho = 1 + rho + rho^2*q.") <| .let_ "s" (.mul (v# 1) (v# 1))
  -- q: [s, m, r, n, t, a, x]
  (.let_ "q" (.fma (v# 0) (.fma (v# 0) (.f32 wE6) (.fma (v# 2) (.f32 wE5) (.f32 wE4)))
      (.fma (v# 2) (.f32 wE3) (.f32 wE2)))
  -- y: [q, s, m, r, n, t, a, x]
  (.note (.rem "\nNumerator e^rho - m and denominator e^rho + m, the small terms added first.") <|
    .let_ "y" (.div (.fma (v# 1) (v# 0) (.add (v# 3) (.sub (.f32 0x3f800000) (v# 2))))
      (.fma (v# 1) (v# 0) (.add (v# 3) (.add (.f32 0x3f800000) (v# 2)))))
  -- ny: [y, q, s, m, r, n, t, a, x]
  (.note (.rem "\nSign of x; below 2^-12 the result is x.") <| .let_ "ny" (.neg (v# 0))
  -- v: [ny, y, q, s, m, r, n, t, a, x]
  (.let_ "v" (.ite (.ult (.bits (v# 9)) (.word 0x80000000#32)) (v# 1) (v# 0))
  -- [v, ny, y, q, s, m, r, n, t, a, x]
  (.ite (.ult (.and (.bits (v# 10)) (.word 0x7fffffff#32)) (.word wThrT)) (v# 10) (v# 0)))))))))))

private theorem thIRF_eval {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    thIRF.eval (.cons x ρ) = thFastF x := by
  simp only [thIRF, Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  unfold thFastF axW
  rfl

/-- The whole program, around the program `slow` of the other inputs. -/
def thIR (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "|x| < 10: the fast path in binary32; else the slow path.") <|
  .ite (.ult axIR (.word wThr10)) thIRF slow

/-- The function an instance names. -/
def thFn (slow : Exp [.f32] .f32) (name : String) : Fn1 := ⟨name, thIR slow⟩

theorem thFn_run {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (thFn slow name).run x = thFullF slowF x := by
  have h0 := hs x
  have h1 := thIRF_eval x (.nil)
  unfold Exp.eval at h0 h1
  unfold thFn Fn1.run Exp.eval thIR thFullF axW
  simp only [axIR, Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Sinh
