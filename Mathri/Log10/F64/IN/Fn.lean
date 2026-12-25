/-
The binary64 `log10_in` as a MathriIR program, and its Lean model: `log_in`'s
(`Mathri.Log.F64.IN.Fn`) with `log10 2` in place of `log 2`, and the powers of ten found first.

The shell is `log2_in`'s (`Mathri.Log2.l64InShell`). The main path gives `c` and the sign word `e`
of `log10 x - c`:

    x = 10^k, k = 0 … 22                   → c = k, e = 0
    h, l = log2's kernel,  rh, t = lgHead(h),  l' = fma(l, LH, t)
    y = RN(rh + l'),  d = (rh - y) + l'
    |y|·2^-62 < |d|                        → c = y, e = bits(d)
    otherwise                              → c = the accurate path on bits(x') | flag, e = bits(c)

The powers of ten have distinct exponents: the table `lgPowT`, indexed by the exponent field
modulo `128`, holds the word of the power of ten with that exponent (or `0`), and `lgPowK` its
`log10`. Without FMA (`nf`), `h, l` come from log2's kernel with Dekker's products
(`Mathri.Log2.l64dKer`) and `rh, l'` are `lgHeadD`'s, as in `cr`'s FMA-free variant.
-/
module

public import Mathri.Log10.F64.Fn
public import Mathri.Log.F64.IN.Fn
public import Mathri.Log10.F64.NoFma.Core
public import Mathri.Log10.F64.Pow

@[expose] public section

namespace Mathri.Log10

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma Mathri.Log FloatLib.Floats

/-! ## The Lean model -/

/-- The main path of `log10_in` (`nf`: without FMA), for an accurate path `acc` on a word:
`(c, e)`. -/
def lgInMainF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  if lgPowT.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) then
    (ExecFloat.Binary.ofNatBits (lgPowK.getD (lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))
      0).toNat, 0#64)
  else
    let p := l64Pre x
    let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) ||| p.2.2
    if nf then
      let r := l64dKer W p.1 p.2.1
      let q := lgHeadD r.1 r.2
      lnInFast q.1 q.2 (acc w)
    else
      let r := l64Ker W p.1 p.2.1
      let q := lgHead r.1
      lnInFast q.1 (ExecFloat.Binary.fma r.2 (d64 wLgH) q.2) (acc w)

/-- `log10_in`. -/
def lgInF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 × Binary64 :=
  l64InShell (lgInMainF nf W acc)

/-! ## The program -/

def lgInMainIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .f64] (.tup [.f64, .u64]) :=
  .note (.rem "x = 10^k (k = 0..22): the result is k, from a table indexed by the exponent") <|
  .note (.rem "field modulo 128.") <|
  .ite (.eq (.table "" lgPowT (.trunc (.shr (v# 0) 52))) (v# 0))
    (.tcons (.ofBits64 (.table "" lgPowK (.trunc (.shr (v# 0) 52)))) (.tcons (.word 0#64) .tnil))
  (.note (.rem "Subnormal x: scale by 2^52 (xp) and adjust the constant a.") <|
   .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2) (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.note (.rem "w: the word of xp for the accurate path, sign bit set if x was scaled.") <|
   .let_ "w" (.or (.bits64 (v# 0))
      (.ite (.ult (v# 2) (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
  -- [w, x', a, ux, x]
    (if nf then
    (.let_ "a" (v# 2) (.let_ "xp" (v# 2) (.unpack (names := ["h", "l"]) (l64dKerIR W)
    -- [l, h, x', a, w, x', a, ux, x]
    (.note (.rem "\nTimes log10(2) without FMA: rh = h1*c exactly, lp the rest of the product.") <|
     .let_ "h1" (hiIR (v# 1) 27)
    -- [h1, l, h, …]
    (.let_ "rh" (.mul64 (v# 0) (.f64 wLgHa))
    -- [rh, h1, l, h, …]
    (.let_ "lp" (.add64 (.mul64 (v# 2) (.f64 wLgH))
        (.add64 (.mul64 (v# 3) (.f64 wLgHb)) (.mul64 (.sub64 (v# 3) (v# 1)) (.f64 wLgHa))))
    -- [lp, rh, h1, l, h, …]
    (.note (.rem "y = rh + lp rounded, d the part lost. If |d| > |y| * 2^-62, d") <|
     .note (.rem "gives the sign of the error; else use the accurate path.") <|
     .let_ "y" (.add64 (v# 1) (v# 0))
    -- [y, lp, rh, h1, l, h, …]
    (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- [d, y, lp, rh, h1, l, h, x', a, w, …]
      (.ite (.lt64 (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
            (.f64 Mathri.Exp2.wE62))
          (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
        (withBitsIR (.let_ "w" (v# 9) (acc _))))))))))))
    else
    (.let_ "a" (v# 2) (.let_ "xp" (v# 2) (.unpack (names := ["h", "l"]) (l64KerIR W)
    -- [l, h, x', a, w, x', a, ux, x]
    (.note (.rem "\nTimes log10(2) = LH + LL: rh = h*LH, lp = l*LH + h*LL + (h*LH - rh).") <|
     .let_ "rh" (.mul64 (v# 1) (.f64 wLgH))
    -- [rh, l, h, …]
    (.let_ "t" (.fma64 (v# 2) (.f64 wLgL) (.fma64 (v# 2) (.f64 wLgH) (.neg64 (v# 0))))
    -- [t, rh, l, h, …]
    (.let_ "lp" (.fma64 (v# 2) (.f64 wLgH) (v# 0))
    -- [lp, t, rh, l, h, …]
    (.note (.rem "y = rh + lp rounded, d the part lost. If |d| > |y| * 2^-62, d") <|
     .note (.rem "gives the sign of the error; else use the accurate path.") <|
     .let_ "y" (.add64 (v# 2) (v# 0))
    -- [y, lp, t, rh, l, h, …]
    (.let_ "d" (.add64 (.sub64 (v# 3) (v# 0)) (v# 1))
    -- [d, y, lp, t, rh, l, h, x', a, w, …]
      (.ite (.lt64 (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
            (.f64 Mathri.Exp2.wE62))
          (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
        (withBitsIR (.let_ "w" (v# 9) (acc _))))))))))))))))

private theorem lgInMainIR_eval (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (lgInMainIR nf W acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      ((lgInMainF nf W accF x).1, (lgInMainF nf W accF x).2, ()) := by
  unfold AccIR64 at hacc
  have hT : lgPowT.length = 128 := rfl
  have hK : lgPowK.length = 128 := rfl
  unfold lgInMainF lnInFast l64Pre lgHead lgPowI
  cases nf <;>
  simp only [lgInMainIR, Exp.evalP, l64KerIR_eval, l64dKerIR_eval, lgHeadD, hiIR, hi, hiWord, Env.pushT,
    List.reverseAux, Env.get, hT, hK,
    decide_eq_true_eq, hacc, withBitsIR_eval, withBits, Mathri.Exp2.absF, ite_true,
    Bool.false_eq_true, ite_false] <;>
  split_ifs <;> rfl

/-- `log10_in` as a function. -/
def lgInFn (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI :=
  ⟨name, l64InShellIR (lgInMainIR nf W acc)⟩

theorem lgInFn_run (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (lgInFn nf W acc name).run x = lgInF nf W accF x := by
  rw [Fn1DI.run, show (lgInFn nf W acc name).body = l64InShellIR (lgInMainIR nf W acc) from rfl,
    l64InShellIR_eval (fun x => lgInMainIR_eval nf W hacc x) x]
  rfl

end Mathri.Log10
