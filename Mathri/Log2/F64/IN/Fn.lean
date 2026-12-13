/-
The binary64 `log2_in` as a MathriIR program, and its Lean model.

    1 ≤ ux ≤ bits(max finite)  → the main path, then the ends endsSF(c, e) (`Mathri.F64.EndsS`)
    otherwise                  → both ends the result of `cr`'s shell: -∞ (x = ±0), +∞ or NaN

The main path scales `x` as `cr` does (`l64Pre`: `x'` and `a`) and gives `c` and the sign word `e`
of `log2 x - c`:

    x' a power of two (no fraction bits)  → c = (cvt(bits(x') >> 52) + 1) - a = log2 x, e = 0
    h, l = the kernel on x' and a,  y = RN(h + l),  d = (h - y) + l
    |y|·2^-62 < |d|                       → c = y, e = bits(d)
    otherwise                             → c = the accurate path on bits(x') | flag, e = bits(c)

The accurate path truncates (`Mathri.Log2.F64.IN.AccOut`): `c` is `RZ(log2 x)`, and `log2 x - c` has
the sign of `c`. Without FMA (`nf`) the kernel is left out: every input that is no power of two
takes the accurate path, as in `cr`'s FMA-free variant. `log_in` (`Mathri.Log.F64.IN.Fn`) runs the
same shell.
-/
module

public import Mathri.Log2.F64.Fn
public import Mathri.Exp2.F64.IN.Fn
public import Mathri.F64.EndsS

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The fraction bits of a word. -/
def wFrac64 : BitVec 64 := 0x000fffffffffffff#64

/-! ## The Lean model -/

/-- `log2 x'` for a power of two `x'` on top of `a`: `(cvt(bits(x') >> 52) + 1) - a`. -/
def l64Pow2 (x' a : Binary64) : Binary64 :=
  (cvt64F (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x') >>> 52) + d64 wOne64) - a

/-- `(c, bits(c))`. -/
def withBits (c : Binary64) : Binary64 × BitVec 64 := (c, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))

/-- The fast path, or the accurate path's result `ca`. -/
def l64InFast (W : L64Words) (x' a ca : Binary64) : Binary64 × BitVec 64 :=
  let r := l64Ker W x' a
  let y := r.1 + r.2
  let d := r.1 - y + r.2
  if Mathri.Exp2.absF y * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF d then
    (y, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d))
  else withBits ca

/-- The main path of `log2_in` (`nf`: without the kernel), for an accurate path `acc` on a word:
`(c, e)`. -/
def l64InMainF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  let p := l64Pre x
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1)
  if (ix &&& wFrac64).toNat < (1#64).toNat then (l64Pow2 p.1 p.2.1, 0#64)
  else if nf then withBits (acc (ix ||| p.2.2))
  else l64InFast W p.1 p.2.1 (acc (ix ||| p.2.2))

/-- The whole function around a main path: the ends on finite `x > 0`, else `cr`'s shell twice. -/
def l64InShell (main : Binary64 → Binary64 × BitVec 64) (x : Binary64) : Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat < (0x7fefffffffffffff#64).toNat then
    endsSF (main x).1 (main x).2
  else (l64Shell (fun _ => x) x, l64Shell (fun _ => x) x)

/-- `log2_in`. -/
def l64InF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 × Binary64 :=
  l64InShell (l64InMainF nf W acc)

/-! ## The program -/

/-- The ends from `[e, c, …]` (`endsSF`). -/
def endsSIR {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- wc: [wc, e, c]
  .let_ (.bits64 (v# 1))
  -- nz: [nz, wc, e, c]
  (.let_ (.shr (.iadd (.and (v# 1) (.word 0x7fffffffffffffff#64)) (.word 0x7fffffffffffffff#64)) 63)
  -- dn: [dn, nz, wc, e, c]
  (.let_ (.shr (.iadd (v# 0) (.shr (v# 2) 63)) 1)
  -- m: [m, dn, nz, wc, e, c]
  (.let_ (.isub (.word 0#64) (.shr (v# 2) 63))
    (.tcons (.ofBits64 (.isub (v# 3) (.isub (.xor (v# 1) (v# 0)) (v# 0))))
      (.tcons (.ofBits64 (.iadd (v# 3) (.isub (.xor (.isub (v# 2) (v# 1)) (v# 0)) (v# 0)))) .tnil)))))

theorem endsSIR_eval {Γ : List Ty} (c : Binary64) (e : BitVec 64) (ρ : Env Γ) :
    endsSIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons e (.cons c ρ)) =
      ((endsSF c e).1, (endsSF c e).2, ()) := by
  simp only [endsSIR, endsSF, Exp.evalP, Env.get]

/-- `(c, bits(c))` of a program. -/
def withBitsIR {Γ : List Ty} (r : Exp Γ .f64) : Exp Γ (.tup [.f64, .u64]) :=
  .let_ r (.tcons (v# 0) (.tcons (.bits64 (v# 0)) .tnil))

theorem withBitsIR_eval {Γ : List Ty} (r : Exp Γ .f64) (ρ : Env Γ) :
    (withBitsIR r).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((withBits (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (withBits (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := by
  simp only [withBitsIR, withBits, Exp.evalP, Env.get]

/-- The main path, for an accurate path program on the word on top of the context. -/
def l64InMainIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .f64] (.tup [.f64, .u64]) :=
  .let_ (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2) (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.let_ (.bits64 (v# 0))
  -- [ix, x', a, ux, x]
  (.let_ (.or (v# 0) (.ite (.ult (v# 3) (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64)))
  -- [w, ix, x', a, ux, x]
  (.ite (.ult (.and (v# 1) (.word wFrac64)) (.word 1#64))
    (.tcons (.sub64 (.add64 (.cvt64 (.shr (v# 1) 52)) (.f64 wOne64)) (v# 3)) (.tcons (.word 0#64) .tnil))
    (if nf then withBitsIR (.let_ (v# 0) (acc _))
    else
    (.let_ (.let_ (v# 0) (acc _))
    -- [ca, w, ix, x', a, ux, x]
    (.let_ (v# 4) (.let_ (v# 4) (.unpack (l64KerIR W)
    -- [l, h, x', a, ca, w, ix, x', a, ux, x]
    (.let_ (.add64 (v# 1) (v# 0))
    -- [y, l, h, …]
    (.let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- [d, y, l, h, x', a, ca, …]
      (.ite (.lt64 (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
            (.f64 Mathri.Exp2.wE62))
          (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
        (withBitsIR (v# 6))))))))))))))

private theorem l64InMainIR_eval (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (l64InMainIR nf W acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      ((l64InMainF nf W accF x).1, (l64InMainF nf W accF x).2, ()) := by
  unfold AccIR64 at hacc
  unfold l64InMainF l64InFast l64Pre
  cases nf <;>
  simp only [l64InMainIR, Exp.evalP, l64KerIR_eval, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq, hacc, withBitsIR_eval, withBits, l64Pow2, Mathri.Exp2.absF, ite_true,
    Bool.false_eq_true, ite_false] <;>
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
  simp only [hs, ↓reduceIte] <;>
  split_ifs <;> rfl

/-- The special inputs, from `x` on top of `[ux, x]`: `cr`'s shell without its main path. -/
def l64SpecIR : Exp [.u64, .f64] .f64 :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 1#64))
    (.ofBits64 (.word 0xfff0000000000000#64))
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ofBits64 (.word 0x7ff0000000000000#64))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- The whole program around a main path (on `[ux, x]`). -/
def l64InShellIR (main : Exp [.u64, .f64] (.tup [.f64, .u64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ (.bits64 (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    (.unpack main endsSIR)
    (.let_ l64SpecIR (.tcons (v# 0) (.tcons (v# 0) .tnil))))

theorem l64InShellIR_eval {main : Exp [.u64, .f64] (.tup [.f64, .u64])}
    {mainF : Binary64 → Binary64 × BitVec 64}
    (hm : ∀ x : Binary64, main.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = ((mainF x).1, (mainF x).2, ()))
    (x : Binary64) :
    (l64InShellIR main).eval (.cons x .nil) = ((l64InShell mainF x).1, (l64InShell mainF x).2, ()) := by
  unfold l64InShellIR l64InShell Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, hm, endsSIR_eval,
    l64SpecIR]
  unfold l64Shell
  dsimp only
  split_ifs <;> rfl

/-- `log2_in` as a function. -/
def l64InFn (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI :=
  ⟨name, l64InShellIR (l64InMainIR nf W acc)⟩

theorem l64InFn_run (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (l64InFn nf W acc name).run x = l64InF nf W accF x := by
  rw [Fn1DI.run, show (l64InFn nf W acc name).body = l64InShellIR (l64InMainIR nf W acc) from rfl,
    l64InShellIR_eval (fun x => l64InMainIR_eval nf W hacc x) x]
  rfl

end Mathri.Log2
