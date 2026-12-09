/-
The binary64 kernel of `hypotf`: from `X = |x|` and `Y = |y|` (binary32 values, exact in binary64), a
binary64 `z` that rounds to binary32 as `h = √(X² + Y²)` does (`Mathri.Hypot.F32.Err`).

    P = X·X, Q = Y·Y                 exact: 24-bit factors
    s = P + Q                        RN(X² + Y²)
    r = √s, t = bits(r)              within 1.5·2^-53·h of h
    t mod 2^29 ∉ 2^28 + [-2, 2]      → z = r: no binary32 midpoint between r and h
    otherwise (cold, `hkSlow`)       → r below 2^-126: z = r (no midpoint is near h there);
                                       else the midpoint m nearest r (bits t mod 2^29 = 2^28),
                                       and the sign of X² + Y² - m², exactly: z = m nudged by one
                                       binary64 ulp toward h, or m itself on a tie

A binary32 midpoint above `2^-126` is a binary64 with `2^28` as its low 29 bits. The sign of
`X² + Y² - m²` is that of `sl - d`, where `sl = X² + Y² - s` exactly (Fast2Sum on the larger and
the smaller of `P` and `Q`) and `d = m² - s`, exact: `m²` has 50 bits and is within a factor 2 of
`s`. The kernel uses no FMA.
-/
import Mathri.F64.Cvt
import Mathri.IR

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of `2^-126` in binary64: below it, binary32 midpoints are not those of the bits. -/
def wSub : BitVec 64 := 0x3810000000000000#64

/-- `t + wNear` has its low 29 bits below 5 exactly when those of `t` are within 2 of `2^28`. -/
def wNear : BitVec 64 := 0xfffffffff0000002#64

/-! ## The Lean model -/

/-- The cold path: `t` the word of `r = √s`. -/
def hkSlow (P Q s : Binary64) (t : BitVec 64) : Binary64 :=
  if t.toNat < wSub.toNat then ExecFloat.Binary.ofNatBits t.toNat
  else
    let mb := (t >>> 29 <<< 29) + 0x10000000#64
    let m : Binary64 := ExecFloat.Binary.ofNatBits mb.toNat
    let d := m * m - s
    let c := decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits P)).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Q)).toNat)
    let sl := (if c = true then P else Q) - (s - (if c = true then Q else P))
    let we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sl - d))
    if (we &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat then m
    else if we.toNat < (0x8000000000000000#64).toNat then
      ExecFloat.Binary.ofNatBits (mb + 1#64).toNat
    else ExecFloat.Binary.ofNatBits (mb - 1#64).toNat

/-- The kernel. -/
def hkF (X Y : Binary64) : Binary64 :=
  let P := X * X
  let Q := Y * Y
  let s := P + Q
  let t := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.sqrt s))
  if ((t + wNear) &&& 0x1fffffff#64).toNat < (5#64).toNat then hkSlow P Q s t
  else ExecFloat.Binary.ofNatBits t.toNat

/-! ## The program -/

/-- The cold path, of the parameters `[P, Q, s, t]`. -/
def hkSlowIR : Exp [.u64, .f64, .f64, .f64] .f64 :=
  -- [t, s, Q, P]
  .ite (.ult (.var .zero) (.word wSub)) (.ofBits64 (.var .zero))
  -- mb: [mb, t, s, Q, P]
  (.let_ (.iadd (.shl (.shr (.var .zero) 29) 29) (.word 0x10000000#64))
  -- d: [d, mb, t, s, Q, P]
  (.let_ (.sub64 (.mul64 (.ofBits64 (.var .zero)) (.ofBits64 (.var .zero))) (.var (.succ (.succ .zero))))
  -- c: [c, d, mb, t, s, Q, P]
  (.let_ (.ult (.bits64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.bits64 (.var (.succ (.succ (.succ (.succ .zero)))))))
  -- sl: [sl, c, d, mb, t, s, Q, P]
  (.let_ (.sub64 (.ite (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.sub64 (.var (.succ (.succ (.succ (.succ .zero)))))
        (.ite (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  -- we: [we, sl, c, d, mb, t, s, Q, P]
  (.let_ (.bits64 (.sub64 (.var .zero) (.var (.succ (.succ .zero)))))
    (.ite (.ult (.and (.var .zero) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.ofBits64 (.var (.succ (.succ (.succ (.succ .zero))))))
      (.ite (.ult (.var .zero) (.word 0x8000000000000000#64))
        (.ofBits64 (.iadd (.var (.succ (.succ (.succ (.succ .zero))))) (.word 1#64)))
        (.ofBits64 (.isub (.var (.succ (.succ (.succ (.succ .zero))))) (.word 1#64))))))))))

/-- The kernel, of the parameters `[X, Y]`. -/
def hkIR : Exp [.f64, .f64] .f64 :=
  -- [Y, X]; P: [P, Y, X]
  .let_ (.mul64 (.var (.succ .zero)) (.var (.succ .zero)))
  -- Q: [Q, P, Y, X]
  (.let_ (.mul64 (.var (.succ .zero)) (.var (.succ .zero)))
  -- s: [s, Q, P, Y, X]
  (.let_ (.add64 (.var (.succ .zero)) (.var .zero))
  -- t: [t, s, Q, P, Y, X]
  (.let_ (.bits64 (.sqrt64 (.var .zero)))
    (.ite (.ult (.and (.iadd (.var .zero) (.word wNear)) (.word 0x1fffffff#64)) (.word 5#64))
      (.call (ps := [.f64, .f64, .f64, .u64]) "hypotf_mid" .cold hkSlowIR
        (.tcons (.var (.succ (.succ (.succ .zero))))
          (.tcons (.var (.succ (.succ .zero)))
            (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil)))))
      (.ofBits64 (.var .zero))))))

/-- The kernel as a call, on two binary64 expressions. -/
def hkCall {Γ : List Ty} (X Y : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) "hypotf_ker" .hot hkIR (.tcons X (.tcons Y .tnil))

theorem hkSlowIR_eval (P Q s : Binary64) (t : BitVec 64) :
    hkSlowIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons s (.cons Q (.cons P .nil)))) =
      hkSlow P Q s t := by
  simp only [hkSlowIR, hkSlow, Exp.evalP, Env.get, decide_eq_true_eq]

theorem hkIR_eval (X Y : Binary64) :
    hkIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X .nil)) = hkF X Y := by
  simp only [hkIR, hkF, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  split
  · exact hkSlowIR_eval _ _ _ _
  · rfl

theorem hkCall_eval {Γ : List Ty} (X Y : Exp Γ .f64) (ρ : Env Γ) :
    (hkCall X Y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      hkF (X.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (Y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [hkCall, Exp.evalP, Env.pushT]
  exact hkIR_eval _ _

end Mathri.Hypot.F32
