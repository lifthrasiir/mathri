/-
The binary64 `exp` as MathriIR programs, and their Lean models.

    ux = bits(x), ax = ux without its sign
    x not finite             → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 0x1.62e42fefa39fp9   → +∞    (the least binary64 above 1024·log 2)
    x ≤ -0x1.74910d52d3052p9 → +0    (the greatest binary64 below -1075·log 2 is next to it)
    |x| < 2^-56              → 1
    otherwise                → the main path of `exp2` (`Mathri.Exp2.e64MainG`, `e64CRMainG`)
                               around the kernel below, on 2^(x/log 2)

The kernel splits `x/log 2 = k/4096 + z/log 2` with `|z| ≤ 0.7/8192` (Cody–Waite):

    t  = x·INV;  s = t + SH;  kd = s - SH          INV ≈ 4096/log 2, SH = 1.5·2^52: kd = k
    zh = fma(-kd, L2H, x)                           exact; L2H + L2L ≈ log 2/4096
    z  = fma(-kd, L2L, zh)
    th + tl = T0[i0]·T1[i1]                         the tables of `exp2`, k = 4096·ie + 64·i0 + i1
    q  = z·(C2 + z·(C3 + z·C4))                     ≈ (e^z - 1 - z)/z
    tz = th·z;  fl = fma(tz, q, tz) + tl

and the word of `s` ends in `k` as that of `exp2`'s `s` does, so `exp2`'s main paths scale
`th + fl ≈ 2^(x/log 2 - ie)` by `2^ie` the same way. The programs need FMA.
-/
import Mathri.Exp.Spec
import Mathri.Exp2.F64.Fn

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats

/-- The words of the kernel: `exp2`'s (only its tables are read), `INV`, `L2H`, `L2L` and the
coefficients. -/
structure E64eWords where
  W : E64Words
  wInv : Nat
  wL2H : Nat
  wL2L : Nat
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat

/-- `1.5·2^52`: adding it to `|t| < 2^51` rounds `t` to an integer. -/
def wSH52 : Nat := 0x4338000000000000
/-- The least binary64 above `1024·log 2`. -/
def wHiE64 : BitVec 64 := 0x40862e42fefa39f0#64
/-- The word of the least binary64 above `1075·log 2`, negated: from it up, `x < -1075·log 2`. -/
def wLoE64 : BitVec 64 := 0xc0874910d52d3052#64
/-- The word after that of the greatest binary64 below `1022·log 2`, negated: below it,
`x > -1022·log 2` (or `x` is nonnegative). -/
def wSubE64 : BitVec 64 := 0xc086232bdd7abcd3#64

/-- The kernel: `(th, fl, sb)`. -/
def efKer64 (E : E64eWords) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let s := x * d64 E.wInv + d64 wSH52
  let kd := s - d64 wSH52
  let zh := ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x
  let z := ExecFloat.Binary.fma (-kd) (d64 E.wL2L) zh
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t0h := tabF E.W.T0h (sb >>> 6)
  let t0l := tabF E.W.T0l (sb >>> 6)
  let t1h := tabF E.W.T1h sb
  let t1l := tabF E.W.T1l sb
  let th := t0h * t1h
  let tl := ExecFloat.Binary.fma t0h t1h (-th) + (t0h * t1l + t0l * t1h)
  let q := z * (d64 E.wC2 + z * (d64 E.wC3 + z * d64 E.wC4))
  let tz := th * z
  (th, ExecFloat.Binary.fma tz q tz + tl, sb)

/-- `p0`. -/
def efF64 (E : E64eWords) : Binary64 → Binary64 :=
  e64ShellG wHiE64 wLoE64 (e64MainG wSubE64 (efKer64 E))

/-- `cr`, for an accurate path `acc` on the word of `x`. -/
def efCRF64 (E : E64eWords) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 :=
  e64ShellG wHiE64 wLoE64 (e64CRMainG wSubE64 (efKer64 E) acc)

/-! ## The programs -/

/-- The kernel on `x` on top of the context: the tuple `(th, fl, sb)`. -/
def efKer64IR (E : E64eWords) : Ker64IR := fun {_} =>
  -- s: [s, x]
  .let_ (.add64 (.mul64 (.var .zero) (.f64 E.wInv)) (.f64 wSH52))
  -- kd: [kd, s, x]
  (.let_ (.sub64 (.var .zero) (.f64 wSH52))
  -- zh: [zh, kd, s, x]
  (.let_ (.fma64 (.neg64 (.var .zero)) (.f64 E.wL2H) (.var (.succ (.succ .zero))))
  -- z: [z, zh, kd, s, x]
  (.let_ (.fma64 (.neg64 (.var (.succ .zero))) (.f64 E.wL2L) (.var .zero))
  -- sb: [sb, z, zh, kd, s, x]
  (.let_ (.bits64 (.var (.succ (.succ (.succ .zero)))))
  -- t0h, t0l, t1h, t1l: [sb, z, …]
  (.let_ (tabIR E.W.T0h (.shr (.var .zero) 6))
  (.let_ (tabIR E.W.T0l (.shr (.var (.succ .zero)) 6))
  (.let_ (tabIR E.W.T1h (.var (.succ (.succ .zero))))
  (.let_ (tabIR E.W.T1l (.var (.succ (.succ (.succ .zero)))))
  -- th: [t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
  -- tl: [th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ (.add64
      (.fma64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ .zero)))
        (.neg64 (.var .zero)))
      (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ .zero)))
        (.mul64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero))))))
  -- q: [tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.add64 (.f64 E.wC2)
        (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
          (.add64 (.f64 E.wC3)
            (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
              (.f64 E.wC4))))))
  -- tz: [q, tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ (.mul64 (.var (.succ (.succ .zero)))
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  -- [tz, q, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.tcons (.var (.succ (.succ (.succ .zero))))
    (.tcons (.add64 (.fma64 (.var .zero) (.var (.succ .zero)) (.var .zero))
        (.var (.succ (.succ .zero))))
    (.tcons (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) .tnil)))))))))))))))

theorem efKer64IR_Eval (E : E64eWords) : Ker64IR.Eval (efKer64IR E) (efKer64 E) := by
  intro pool Γ x ρ
  simp only [efKer64IR, tabIR, Exp.evalP, Env.get]
  rfl

/-- `p0` as a function. -/
def efFn64 (E : E64eWords) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHiE64 wLoE64 (e64MainIRG wSubE64 (efKer64IR E))⟩

theorem efFn64_run (E : E64eWords) (name : String) (x : Binary64) :
    (efFn64 E name).run x = efF64 E x :=
  e64ShellIRG_eval wHiE64 wLoE64
    (fun x ax => e64MainIRG_eval wSubE64 (efKer64IR_Eval E) _ x ax) x

/-- `cr` as a function. -/
def efCRFn64 (E : E64eWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1D :=
  ⟨name, e64ShellIRG wHiE64 wLoE64 (e64CRMainIRG wSubE64 (efKer64IR E) acc)⟩

theorem efCRFn64_run (E : E64eWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) (name : String) (x : Binary64) :
    (efCRFn64 E acc name).run x = efCRF64 E accF x :=
  e64ShellIRG_eval wHiE64 wLoE64
    (fun x ax => e64CRMainIRG_eval wSubE64 (efKer64IR_Eval E) hacc x ax) x

end Mathri.Exp
