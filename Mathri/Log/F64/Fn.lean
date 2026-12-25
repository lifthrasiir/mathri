/-
The binary64 natural logarithm as MathriIR programs, and their Lean models.

The shell and the kernel are the binary64 `log2`'s (`Mathri.Log2.F64.Fn`): on a finite `x > 0` the
kernel gives `h + l ≈ log2 x`. Then, with `LH + LL ≈ log 2` (`LH = RN(log 2)`):

    rh = h·LH
    t  = fma(h, LL, fma(h, LH, -rh))       ≈ h·LL + (h·LH - rh), the inner FMA exact
    rh + l·LH + t ≈ (h + l)·log 2 = log x

* `p0` (`Mathri.Log.F64.P0.Fn`, on `log2_p0`'s kernel): `rh + fma(l, LH, t)`.
* `cr` (`lnCRF`): Ziv's test, `e = rh·2^-63`, `lb = rh + fma(l, LH, t - e)`,
  `ub = rh + fma(l, LH, t + e)`; if they are the same word, `lb`; else the accurate path on the word
  that `log2`'s would get (that of `x'`, its sign bit set when `x` was scaled).

The product `l·LH` and the test share one rounding: `l` is only known to `2^-12·|log2 x|`, and a
separate rounding of `l·LH + t` would cost the test as much again. The programs need FMA.
-/
module

public import Mathri.Log2.F64.Fn

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- `LH = RN(log 2)`. -/
def wLnH : Nat := 0x3fe62e42fefa39ef
/-- `LL = RN(log 2 - LH)`. -/
def wLnL : Nat := 0x3c7abc9e3b39803f

/-! ## The Lean model -/

/-- `rh = RN(h·LH)` and `t = RN(h·LL + (h·LH - rh))`. -/
def lnHead (h : Binary64) : Binary64 × Binary64 :=
  let rh := h * d64 wLnH
  (rh, ExecFloat.Binary.fma h (d64 wLnL) (ExecFloat.Binary.fma h (d64 wLnH) (-rh)))

/-- `cr`'s main path, for an accurate path `acc` on a word. -/
def lnCRMainF (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := l64Pre x
  let r := l64Ker W p.1 p.2.1
  let q := lnHead r.1
  let e := q.1 * d64 wE63
  let lb := q.1 + ExecFloat.Binary.fma r.2 (d64 wLnH) (q.2 - e)
  let ub := q.1 + ExecFloat.Binary.fma r.2 (d64 wLnH) (q.2 + e)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then
    acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) ||| p.2.2)
  else lb

/-- `cr`. -/
def lnCRF (W : L64Words) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 :=
  l64Shell (lnCRMainF W acc)

/-! ## The programs -/

/-- `cr`'s main path, for an accurate path program on the word on top of the context. -/
def lnCRMainIR (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .f64] .f64 :=
  .note (.rem "A subnormal x is scaled by 2^52 (exact), and a adjusted to match.") <|
  .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2)
      (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.unpack (names := ["h", "l"]) (l64KerIR W)
  -- [l, h, x', a, ux, x]
  (.note (.rem "\nln x = (h + l) * ln 2, with (h, l) ~ log2(x): rh + t = h*(LH + LL)") <|
   .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
  -- [rh, l, h, x', a, ux, x]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLnL)
      (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  -- [t, rh, l, h, x', a, ux, x]
  (.let_ "e" (.mul64 (v# 1) (.f64 wE63))
  -- [e, t, rh, l, h, x', a, ux, x]
  (.note (.rem "\nZiv's test: do both ends rh + (t +- e) + l*LH round to the same double?") <|
   .let_ "lb" (.add64 (v# 2)
      (.fma64 (v# 3) (.f64 wLnH) (.sub64 (v# 1) (v# 0))))
  -- [lb, e, t, rh, l, h, x', a, ux, x]
  (.let_ "ub" (.add64 (v# 3)
      (.fma64 (v# 4) (.f64 wLnH)
        (.add64 (v# 2) (v# 1))))
  -- [ub, lb, e, t, rh, l, h, x', a, ux, x]
  (.note (.rem "If not: the accurate path on the word of x', its sign bit set if x was scaled.") <|
   .ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "w" (.or (.bits64 (v# 7))
        (.ite (.ult (v# 9)
          (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
      (acc _))
    (v# 1)))))))))

private theorem lnCRMainIR_eval (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (lnCRMainIR W acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      lnCRMainF W accF x := by
  unfold AccIR64 at hacc
  simp only [lnCRMainIR, lnCRMainF, lnHead, l64Pre, Exp.evalP, l64KerIR_eval, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq, hacc]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte] <;> rfl

/-- `cr` as a function. -/
def lnCRFn (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, l64ShellIR (lnCRMainIR W acc)⟩

theorem lnCRFn_run (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (lnCRFn W acc name).run x = lnCRF W accF x :=
  l64ShellIR_eval (fun x => lnCRMainIR_eval W hacc x) x

end Mathri.Log
