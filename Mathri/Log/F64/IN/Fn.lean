/-
The binary64 `log_in` as a MathriIR program, and its Lean model.

The shell is `log2_in`'s (`Mathri.Log2.l64InShell`), and the main path that of `cr`
(`Mathri.Log.lnCRMainF`) without its last rounding, giving `c` and the sign word `e` of `log x - c`:

    x = 1                                  → c = +0, e = 0
    h, l = log2's kernel,  rh, t = lnHead(h),  l' = fma(l, LH, t)
    y = RN(rh + l'),  d = (rh - y) + l'
    |y|·2^-62 < |d|                        → c = y, e = bits(d)
    otherwise                              → c = the accurate path on bits(x') | flag, e = bits(c)

The accurate path truncates (`Mathri.Log.F64.IN.AccOut`). Without FMA (`nf`), `h, l` come from
log2's kernel with Dekker's products (`Mathri.Log2.l64dKer`) and `rh, l'` are `rh, d` of the head
and tail without FMA (`Mathri.Log.lnHeadD`), as in `cr`'s FMA-free variant.
-/
module

public import Mathri.Log.F64.Fn
public import Mathri.Log2.F64.IN.Fn
public import Mathri.Log.F64.NoFma.Core

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats

/-! ## The Lean model -/

/-- The fast test on `h + l`, or the accurate path's result `ca`. -/
def lnInFast (h l ca : Binary64) : Binary64 × BitVec 64 :=
  let y := h + l
  let d := h - y + l
  if Mathri.Exp2.absF y * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF d then
    (y, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d))
  else withBits ca

/-- The main path of `log_in` (`nf`: without FMA), for an accurate path `acc` on a word:
`(c, e)`. -/
def lnInMainF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 then (d64 0, 0#64)
  else
    let p := l64Pre x
    let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) ||| p.2.2
    if nf then
      let r := l64dKer W p.1 p.2.1
      let q := lnHeadD r.1 r.2
      lnInFast q.1 q.2 (acc w)
    else
      let r := l64Ker W p.1 p.2.1
      let q := lnHead r.1
      lnInFast q.1 (ExecFloat.Binary.fma r.2 (d64 wLnH) q.2) (acc w)

/-- `log_in`. -/
def lnInF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 × Binary64 :=
  l64InShell (lnInMainF nf W acc)

/-! ## The program -/

/-- The main path, for an accurate path program on the word on top of the context. -/
def lnInMainIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .f64] (.tup [.f64, .u64]) :=
  .note (.rem "(c, e): c ~ ln x, e a word with the sign of ln x - c.") <|
  .note (.rem "x = 1 gives exactly (0, 0).") <|
  .ite (.eq (v# 0) (.word 0x3ff0000000000000#64))
    (.tcons (.f64 0) (.tcons (.word 0#64) .tnil))
  (.note (.rem "\nA subnormal x is scaled by 2^52 (exact), and a adjusted to match.") <|
   .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2) (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.let_ "w" (.or (.bits64 (v# 0))
      (.ite (.ult (v# 2) (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
  -- [w, x', a, ux, x]
    (if nf then
    (.let_ "a" (v# 2) (.let_ "xp" (v# 2) (.unpack (names := ["h", "l"]) (l64dKerIR W)
    -- [l, h, x', a, w, x', a, ux, x]
    (.note (.rem "\n(h + l) * ln 2 without FMA: rh = h1*LHa is exact for the head h1 of h") <|
     .let_ "h1" (hiIR (v# 1) 27)
    -- [h1, l, h, …]
    (.let_ "rh" (.mul64 (v# 0) (.f64 wLnHa))
    -- [rh, h1, l, h, …]
    (.let_ "d" (.add64 (.mul64 (v# 2) (.f64 wLnH))
        (.add64 (.mul64 (v# 3) (.f64 wLnHb)) (.mul64 (.sub64 (v# 3) (v# 1)) (.f64 wLnHa))))
    -- [d, rh, h1, l, h, …]
    (.let_ "y" (.add64 (v# 1) (v# 0))
    -- [y, d, rh, h1, l, h, …]
    (.note (.rem "y = rh + d rounded, dd the exact rest of that sum") <|
     .let_ "dd" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- [dd, y, d, rh, h1, l, h, x', a, w, …]
      (.note (.rem "\nif |dd| > |y|*2^-62, dd has the right sign: (y, dd); else accurate path,") <|
       .note (.rem "whose truncated result c gives the sign of ln x - c") <|
       .ite (.lt64 (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
            (.f64 Mathri.Exp2.wE62))
          (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
        (withBitsIR (.let_ "w" (v# 9) (acc _))))))))))))
    else
    (.let_ "a" (v# 2) (.let_ "xp" (v# 2) (.unpack (names := ["h", "l"]) (l64KerIR W)
    -- [l, h, x', a, w, x', a, ux, x]
    (.note (.rem "\nln x = (h + l) * ln 2: rh + t = h*(LH + LL), lp adds l*LH") <|
     .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
    -- [rh, l, h, …]
    (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
    -- [t, rh, l, h, …]
    (.let_ "lp" (.fma64 (v# 2) (.f64 wLnH) (v# 0))
    -- [l', t, rh, l, h, …]
    (.let_ "y" (.add64 (v# 2) (v# 0))
    -- [y, l', t, rh, l, h, …]
    (.let_ "d" (.add64 (.sub64 (v# 3) (v# 0)) (v# 1))
    -- [d, y, l', t, rh, l, h, x', a, w, …]
      (.note (.rem "\nif |d| > |y|*2^-62, d has the right sign: (y, d); else accurate path,") <|
       .note (.rem "whose truncated result c gives the sign of ln x - c") <|
       .ite (.lt64 (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
            (.f64 Mathri.Exp2.wE62))
          (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
        (withBitsIR (.let_ "w" (v# 9) (acc _))))))))))))))))

private theorem lnInMainIR_eval (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (lnInMainIR nf W acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      ((lnInMainF nf W accF x).1, (lnInMainF nf W accF x).2, ()) := by
  unfold AccIR64 at hacc
  unfold lnInMainF lnInFast l64Pre lnHead
  cases nf <;>
  simp only [lnInMainIR, Exp.evalP, l64KerIR_eval, l64dKerIR_eval, lnHeadD, hiIR, hi, hiWord, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq, hacc, withBitsIR_eval, withBits, Mathri.Exp2.absF, ite_true,
    Bool.false_eq_true, ite_false] <;>
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 <;>
  simp only [h1, ↓reduceIte] <;>
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
  simp only [hs, ↓reduceIte] <;>
  split_ifs <;> rfl

/-- `log_in` as a function. -/
def lnInFn (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI :=
  ⟨name, l64InShellIR (lnInMainIR nf W acc)⟩

theorem lnInFn_run (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (lnInFn nf W acc name).run x = lnInF nf W accF x := by
  rw [Fn1DI.run, show (lnInFn nf W acc name).body = l64InShellIR (lnInMainIR nf W acc) from rfl,
    l64InShellIR_eval (fun x => lnInMainIR_eval nf W hacc x) x]
  rfl

end Mathri.Log
