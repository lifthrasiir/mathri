/-
The binary32 base-2 exponential as a MathriIR program, and its Lean model.

    ux = bits(x)
    x not finite        → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 128             → +∞
    x ≤ -150            → +0
    ux listed in `ex`   → the listed word
    otherwise           → rnd(y), y the binary64 kernel below

The kernel works in binary64, where every `2^x` of the range is normal. With `SH = 1.5·2^46`,

    s = x + SH;  r = x - (s - SH)        (s - SH = k/64, k = round(64x); r is exact, |r| ≤ 1/128)
    te = T[k mod 64]·2^⌊k/64⌋            (exact; the power of two is built from the word of s)
    q = r·(C1 + r·(C2 + r·(C3 + r·(C4 + r·C5))))        (≈ 2^r - 1)
    y = te + te·q

so `y ≈ 2^(k/64)·2^r = 2^x`. It uses no FMA, and it is the same program on every target.
-/
import Mathri.Exp2.Spec
import Mathri.F64.Cvt
import Mathri.IR

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of an instance: the binary64 coefficients of `q`, and the table `T[j] ≈ 2^(j/64)`. -/
structure E2Words where
  wC1 : Nat
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat
  wC5 : Nat
  T : List (BitVec 64)

/-- `1.5·2^46`: adding it to `|x| < 2^45` rounds `x` to a multiple of `1/64`. -/
def wSH : Nat := 0x42d8000000000000

/-- The biased exponent `1023` in place: added to `e·2^52` it makes the word of `2^e`. -/
def wBias : BitVec 64 := 0x3ff0000000000000#64

/-- The binary64 value of a word. -/
abbrev f64w (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

/-! ## The Lean model -/

/-- The power of two `2^⌊k/64⌋`, from the word `sb` of `s`. -/
def e2ScaleF (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((sb >>> 6) <<< 52) + wBias).toNat

/-- The table entry `T[k mod 64]`, from the word `sb` of `s`. -/
def e2TabF (W : E2Words) (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (W.T.getD ((sb.setWidth 32).toNat % W.T.length) 0).toNat

/-- `q ≈ 2^r - 1`. -/
def e2PolyF (W : E2Words) (r : Binary64) : Binary64 :=
  r * (f64w W.wC1 + r * (f64w W.wC2 + r * (f64w W.wC3 + r * (f64w W.wC4 + r * f64w W.wC5))))

/-- The core of the kernel: `T[k mod 64]·2^⌊k/64⌋·2^r`, from the word `sb` holding `k` and the
reduced argument `r`. -/
def e2CoreF (W : E2Words) (sb : BitVec 64) (r : Binary64) : Binary64 :=
  let te := e2TabF W sb * e2ScaleF sb
  te + te * e2PolyF W r

/-- The binary64 kernel. -/
def e2KerF (W : E2Words) (x : Binary32) : Binary64 :=
  let xd := extF x
  let s := xd + f64w wSH
  let r := xd - (s - f64w wSH)
  e2CoreF W (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) r

/-- The exceptions (`(ux, RN(2^x))` as words), in front of `d`. -/
def e2ExF : List (BitVec 32 × BitVec 32) → BitVec 32 → Binary32 → Binary32
  | [], _, d => d
  | (w, y) :: l, ux, d =>
    if (ux ^^^ w).toNat < (1#32).toNat then ExecFloat.Binary.ofNatBits y.toNat else e2ExF l ux d

/-- `-0x1.2bfffep7`, the binary32 value next to `-150`: `x < cLo` is `x ≤ -150`. -/
def wLo32 : Nat := 0xc315ffff

/-- `128`. -/
def wHi32 : Nat := 0x43000000

/-- The whole function around a kernel `ker`, with the thresholds `hi` (from it up, `+∞`) and `lo`
(below it, `+0`) and the exceptions `ex`. -/
def e2FG (hi lo : Nat) (ker : Binary32 → Binary64) (ex : List (BitVec 32 × BitVec 32))
    (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits hi : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits lo : Binary32) then ExecFloat.Binary.ofNatBits 0
      else e2ExF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndF (ker x))
    else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else
    if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ 0x7f800000#32).toNat < (1#32).toNat then
      ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ 0xff800000#32).toNat <
        (1#32).toNat then ExecFloat.Binary.ofNatBits 0
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The whole function, with the exceptions `ex`. -/
abbrev e2F (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  e2FG wHi32 wLo32 (e2KerF W) ex

/-! ## The program -/

/-- The core of the kernel, in a context `[sb, r, …]`. -/
def e2CoreIR (W : E2Words) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .f64 :=
  -- te: context [sb, r, …]
  .let_ (.mul64 (.ofBits64 (.table W.T (.trunc (.var .zero))))
      (.ofBits64 (.iadd (.shl (.shr (.var .zero) 6) 52) (.word wBias))))
  -- q: context [te, sb, r, ...]
  (.let_ (.mul64 (.var (.succ (.succ .zero)))
      (.add64 (.f64 W.wC1) (.mul64 (.var (.succ (.succ .zero)))
        (.add64 (.f64 W.wC2) (.mul64 (.var (.succ (.succ .zero)))
          (.add64 (.f64 W.wC3) (.mul64 (.var (.succ (.succ .zero)))
            (.add64 (.f64 W.wC4) (.mul64 (.var (.succ (.succ .zero))) (.f64 W.wC5))))))))))
    -- y: context [q, te, ...]
    (.add64 (.var (.succ .zero)) (.mul64 (.var (.succ .zero)) (.var .zero))))

theorem e2CoreIR_eval (W : E2Words) (pool : Nat → Binary32) {Γ : List Ty} (sb : BitVec 64)
    (r : Binary64) (ρ : Env Γ) :
    (e2CoreIR W).evalP pool (.cons sb (.cons r ρ)) = e2CoreF W sb r := by
  simp only [e2CoreIR, Exp.evalP, Env.get]
  rfl

/-- The kernel, in the context `[ux, x]`. -/
def e2KerIR (W : E2Words) : Exp [.u32, .f32] .f64 :=
  -- xd, s, r, sb
  .let_ (.ext (.var (.succ .zero)))
  (.let_ (.add64 (.var .zero) (.f64 wSH))
  (.let_ (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.f64 wSH)))
  (.let_ (.bits64 (.var (.succ .zero))) (e2CoreIR W))))

/-- The exceptions, in front of `d`, in the context `[ux, x]`. -/
def e2ExIR : List (BitVec 32 × BitVec 32) → Exp [.u32, .f32] .f32 → Exp [.u32, .f32] .f32
  | [], d => d
  | (w, y) :: l, d =>
    .ite (.ult (.xor (.var .zero) (.word w)) (.word 1#32)) (.ofBits (.word y)) (e2ExIR l d)

/-- The whole program around a kernel `ker` (in the context `[ux, x]`), as `e2FG`. -/
def e2IRG (hi lo : Nat) (ker : Exp [.u32, .f32] .f64) (ex : List (BitVec 32 × BitVec 32)) :
    Exp [.f32] .f32 :=
  .let_ (.bits (.var .zero))
  (.ite (.ult (.and (.var .zero) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (.var (.succ .zero)) (.f32 hi))
      (.ite (.lt (.var (.succ .zero)) (.f32 lo)) (.f32 0)
        (e2ExIR ex (.rnd ker)))
      (.ofBits (.word 0x7f800000#32)))
    (.ite (.ult (.xor (.var .zero) (.word 0x7f800000#32)) (.word 1#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.ult (.xor (.var .zero) (.word 0xff800000#32)) (.word 1#32)) (.f32 0)
        (.ofBits (.word 0x7fc00000#32)))))

/-- The whole program. -/
abbrev e2IR (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) : Exp [.f32] .f32 :=
  e2IRG wHi32 wLo32 (e2KerIR W) ex

theorem e2KerIR_eval (W : E2Words) (ux : BitVec 32) (x : Binary32) :
    (e2KerIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2KerF W x := by
  simp only [e2KerIR, Exp.evalP, Env.get, e2CoreIR_eval]
  rfl

theorem e2ExIR_eval (l : List (BitVec 32 × BitVec 32)) (d : Exp [.u32, .f32] .f32)
    (ux : BitVec 32) (x : Binary32) :
    (e2ExIR l d).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2ExF l ux (d.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    simp only [e2ExIR, e2ExF, Exp.evalP, Env.get, decide_eq_true_eq, ih]

theorem e2IRG_eval (hi lo : Nat) {ker : Exp [.u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    (e2IRG hi lo ker ex).eval (.cons x .nil) = e2FG hi lo kerF ex x := by
  unfold Exp.eval e2IRG
  simp only [Exp.evalP, Env.get, e2ExIR_eval, decide_eq_true_eq, hk]
  rfl

/-- The function an instance names. -/
def e2Fn (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String) : Fn1 :=
  ⟨name, e2IR W ex⟩

theorem e2Fn_run (W : E2Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (x : Binary32) : (e2Fn W ex name).run x = e2F W ex x :=
  e2IRG_eval wHi32 wLo32 (e2KerIR_eval W) ex x

end Mathri.Exp2
