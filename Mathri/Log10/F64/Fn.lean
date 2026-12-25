/-
The binary64 base-10 logarithm as MathriIR programs, and their Lean models: the programs of the
binary64 `log` (`Mathri.Log.F64.Fn`) with `log10 2` in place of `log 2`.

The shell and the kernel are the binary64 `log2`'s (`Mathri.Log2.F64.Fn`): on a finite `x > 0` the
kernel gives `h + l ≈ log2 x`. Then, with `LH + LL ≈ log10 2` (`LH = RN(log10 2)`):

    rh = h·LH
    t  = fma(h, LL, fma(h, LH, -rh))       ≈ h·LL + (h·LH - rh), the inner FMA exact
    rh + l·LH + t ≈ (h + l)·log10 2 = log10 x

* `p0` (`Mathri.Log10.F64.P0.Fn`, on `log2_p0`'s kernel): `rh + fma(l, LH, t)`.
* `cr` (`lgCRF`): Ziv's test, `e = rh·2^-63`, `lb = rh + fma(l, LH, t - e)`,
  `ub = rh + fma(l, LH, t + e)`; if they are the same word, `lb`; else the accurate path on the word
  that `log2`'s would get (that of `x'`, its sign bit set when `x` was scaled).

The programs need FMA.
-/
module

public import Mathri.Log2.F64.Fn
public import Mathri.Log10.F64.Pow

@[expose] public section

namespace Mathri.Log10

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- `LH = RN(log10 2)`. -/
def wLgH : Nat := 0x3fd34413509f79ff
/-- `LL = RN(log10 2 - LH)`. -/
def wLgL : Nat := 0xbc49dc1da994fd21

/-! ## The Lean model -/

/-- `rh = RN(h·LH)` and `t = RN(h·LL + (h·LH - rh))`. -/
def lgHead (h : Binary64) : Binary64 × Binary64 :=
  let rh := h * d64 wLgH
  (rh, ExecFloat.Binary.fma h (d64 wLgL) (ExecFloat.Binary.fma h (d64 wLgH) (-rh)))

/-- `cr`'s main path, for an accurate path `acc` on a word. -/
def lgCRMainF (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) then
    ExecFloat.Binary.ofNatBits (lgPowK.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat
  else
    let p := l64Pre x
    let r := l64Ker W p.1 p.2.1
    let q := lgHead r.1
    let e := q.1 * d64 wE63
    let lb := q.1 + ExecFloat.Binary.fma r.2 (d64 wLgH) (q.2 - e)
    let ub := q.1 + ExecFloat.Binary.fma r.2 (d64 wLgH) (q.2 + e)
    if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then
      acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) ||| p.2.2)
    else lb

/-- `cr`. -/
def lgCRF (W : L64Words) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 :=
  l64Shell (lgCRMainF W acc)

/-! ## The programs -/

/-- `cr`'s main path, for an accurate path program on the word on top of the context. -/
def lgCRMainIR (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .f64] .f64 :=
  .note (.rem "x = 10^k (k = 0..22): the result is k, from a table indexed by the exponent") <|
  .note (.rem "field modulo 128.") <|
  .ite (.eq (.table "" lgPowT (.trunc (.shr (v# 0) 52))) (v# 0))
    (.ofBits64 (.table "" lgPowK (.trunc (.shr (v# 0) 52))))
  (.note (.rem "Subnormal x: scale by 2^52 (xp) and adjust the constant a.") <|
   .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
    (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2)
        (.f64 w2p52)) (v# 2))
    -- [x', a, ux, x]
    (.note (.rem "\nh + l ~ log2(x).") <|
     .unpack (names := ["h", "l"]) (l64KerIR W)
    -- [l, h, x', a, ux, x]
    (.note (.rem "Times log10(2) = LH + LL: rh = h*LH, t = h*LL + (h*LH - rh).") <|
     .let_ "rh" (.mul64 (v# 1) (.f64 wLgH))
    -- [rh, l, h, x', a, ux, x]
    (.let_ "t" (.fma64 (v# 2) (.f64 wLgL)
        (.fma64 (v# 2) (.f64 wLgH) (.neg64 (v# 0))))
    -- [t, rh, l, h, x', a, ux, x]
    (.note (.rem "\nZiv's test with e = rh * 2^-63: if both ends rh + (l*LH + t -+ e)") <|
     .note (.rem "round to the same number, it is the result.") <|
     .let_ "e" (.mul64 (v# 1) (.f64 wE63))
    -- [e, t, rh, l, h, x', a, ux, x]
    (.let_ "lb" (.add64 (v# 2)
        (.fma64 (v# 3) (.f64 wLgH) (.sub64 (v# 1) (v# 0))))
    -- [lb, e, t, rh, l, h, x', a, ux, x]
    (.let_ "ub" (.add64 (v# 3)
        (.fma64 (v# 4) (.f64 wLgH)
          (.add64 (v# 2) (v# 1))))
    -- [ub, lb, e, t, rh, l, h, x', a, ux, x]
    (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
      (.note (.rem "Else the accurate path on xp's word, sign bit set if x was scaled.") <|
       .let_ "xw" (.or (.bits64 (v# 7))
          (.ite (.ult (v# 9)
            (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
        (acc _))
      (v# 1))))))))))

private theorem lgCRMainIR_eval (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (lgCRMainIR W acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      lgCRMainF W accF x := by
  unfold AccIR64 at hacc
  have hT : lgPowT.length = 128 := rfl
  have hK : lgPowK.length = 128 := rfl
  simp only [lgCRMainIR, lgCRMainF, lgHead, l64Pre, Exp.evalP, l64KerIR_eval, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq, hacc, hT, hK, lgPowI]
  by_cases hp : lgPowT.getD ((BitVec.setWidth 32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 52)).toNat
      % 128) 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <;> simp only [hp, ↓reduceIte]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte] <;> rfl

/-- `cr` as a function. -/
def lgCRFn (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, l64ShellIR (lgCRMainIR W acc)⟩

theorem lgCRFn_run (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (lgCRFn W acc name).run x = lgCRF W accF x :=
  l64ShellIR_eval (fun x => lgCRMainIR_eval W hacc x) x

end Mathri.Log10
