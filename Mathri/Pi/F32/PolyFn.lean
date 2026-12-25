/-
The binary32 `pN` `sinpi`, `cospi` and `tanpi`, all in binary32, as MathriIR programs on any pair
of kernels `ks ≈ sin(πr)`, `kc ≈ cos(πr)` for `|r| ≤ 1/4` (`Mathri.Pi.F32.Poly`):

    ux = bits(x); ax = ux & 0x7fffffff
    x not finite         → NaN
    |x| ≥ 2^24           → as `Mathri.Pi.F32.Fn` (`pfBig`)
    otherwise, on a = |x|, then the sign of x for sinpi and tanpi (`pfSign`):
      a ≥ 2^23           → an integer of parity ax & 1: sinpi +0, cospi ±1, tanpi ±0
      a < 2^-16          → sinpi, tanpi: a·PI
      2^21 ≤ a < 2^23    → MAIN(a - ((a + 2^25) - 2^25))
      otherwise          → MAIN(a)
    MAIN(a1)             → the rest of the reduction `a = N/2 + r` of `Mathri.Pi.F32.PolyRed`,
                           s = ks(r), c = kc(r), then by the quadrant q ≡ N (mod 4):
                             sp = ±(q even ? s : c) + 0,  cp = ±(q even ? c : s) + 0
                           sinpi sp, cospi cp, tanpi sp/cp.

The test against `2^21` is in the control flow, so the common path `a < 2^21` reduces with
`fma`, `-`, `fma` alone. The FMA-free programs (`nf = true`) compute each of the two FMAs of the
reduction as a product and a sum (`pqFma`), with the same values (`Mathri.Pi.F32.PolyRed`). The model `pqPos` follows the program; `pqMain` and `pqLow` are the forms
on `a` that the proof uses (`pqMain_eq`).

The `+ 0` turns a zero into `+0`, so the IEEE zeros and poles come out of the same code.
-/
module

public import Mathri.Pi.F32.PolyRed

@[expose] public section

namespace Mathri.Pi

open Mathri.IR FloatLib.Floats

/-! ## The Lean model -/

/-- `±(q even ? u : v) + 0`, negated when bit 1 of `q + j` is set. -/
def pqSel (q : BitVec 32) (u v : Binary32) (j : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
        (if (q &&& 1#32).toNat < (1#32).toNat then u else v)) ^^^
      (((q + j) <<< 30) &&& 0x80000000#32)).toNat) + ExecFloat.Binary.ofNatBits 0

/-- `MAIN(a1)`: the reduced path from `a1 = a - 4M`. -/
def pqMainA (nf : Bool) (ks kc : Binary32 → Binary32) (fn : PiFn) (a1 : Binary32) : Binary32 :=
  let t := pqFma nf a1 two c15
  let r := pqFma nf (t - c15) mhalf a1
  let q := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t)
  match fn with
  | .sin => pqSel q (ks r) (kc r) 0#32
  | .cos => pqSel q (kc r) (ks r) 1#32
  | .tan => pqSel q (ks r) (kc r) 0#32 / pqSel q (kc r) (ks r) 1#32

/-- The reduced path at `a`. -/
def pqMain (nf : Bool) (ks kc : Binary32 → Binary32) (fn : PiFn) (a : Binary32) : Binary32 :=
  match fn with
  | .sin => pqSel (pqQ nf a) (ks (pqR nf a)) (kc (pqR nf a)) 0#32
  | .cos => pqSel (pqQ nf a) (kc (pqR nf a)) (ks (pqR nf a)) 1#32
  | .tan => pqSel (pqQ nf a) (ks (pqR nf a)) (kc (pqR nf a)) 0#32 /
      pqSel (pqQ nf a) (kc (pqR nf a)) (ks (pqR nf a)) 1#32

theorem pqMain_eq (nf : Bool) (ks kc : Binary32 → Binary32) (fn : PiFn) (a : Binary32) :
    pqMain nf ks kc fn a = pqMainA nf ks kc fn (pqA a) := by
  cases fn <;> rfl

/-- The result at an integer `a ∈ [2^23, 2^24)` of word `ax`, before the sign of `x`. -/
def pqInt : PiFn → BitVec 32 → Binary32
  | .sin, _ => ExecFloat.Binary.ofNatBits 0
  | .cos, ax => ExecFloat.Binary.ofNatBits ((0x3f800000#32 ^^^ ((ax &&& 1#32) <<< 31)).toNat)
  | .tan, ax => ExecFloat.Binary.ofNatBits (((ax &&& 1#32) <<< 31).toNat)

/-- `2^-16`, below which `sinpi` and `tanpi` give `a·PI`. -/
def wTiny : Nat := 0x37800000

/-- The path below `2^23` as the proof takes it, on `a`: `a·PI` below `2^-16` for `sinpi` and
`tanpi`. -/
def pqLow (nf : Bool) (ks kc : Binary32 → Binary32) (wPI : Nat) : PiFn → Binary32 → Binary32
  | .cos, a => pqMain nf ks kc .cos a
  | .sin, a => if a < ExecFloat.Binary.ofNatBits wTiny then a * ExecFloat.Binary.ofNatBits wPI
      else pqMain nf ks kc .sin a
  | .tan, a => if a < ExecFloat.Binary.ofNatBits wTiny then a * ExecFloat.Binary.ofNatBits wPI
      else pqMain nf ks kc .tan a

/-- The path below `2^21`, on `a1 = a`. -/
def pqLowA (nf : Bool) (ks kc : Binary32 → Binary32) (wPI : Nat) : PiFn → Binary32 → Binary32
  | .cos, a => pqMainA nf ks kc .cos a
  | .sin, a => if a < ExecFloat.Binary.ofNatBits wTiny then a * ExecFloat.Binary.ofNatBits wPI
      else pqMainA nf ks kc .sin a
  | .tan, a => if a < ExecFloat.Binary.ofNatBits wTiny then a * ExecFloat.Binary.ofNatBits wPI
      else pqMainA nf ks kc .tan a

/-- The positive path on `a = |x| < 2^24` of word `ax`. -/
def pqPos (nf : Bool) (ks kc : Binary32 → Binary32) (wPI : Nat) (fn : PiFn) (ax : BitVec 32)
    (a : Binary32) : Binary32 :=
  if a < c21 then pqLowA nf ks kc wPI fn a
  else if a < c23 then pqMainA nf ks kc fn (a - ((a + c25) - c25)) else pqInt fn ax

/-- The whole function. -/
def pqF (nf : Bool) (ks kc : Binary32 → Binary32) (wPI : Nat) (fn : PiFn) (x : Binary32) :
    Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) then
      pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (pqPos nf ks kc wPI fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
          (ExecFloat.Binary.abs x))
    else pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- A kernel program on `r` (variable 0) computes `k`. -/
def PKerIR (kIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) (k : Binary32 → Binary32) : Prop :=
  ∀ {Γ : List Ty} (r : Binary32) (ρ : Env Γ),
    (kIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = k r

/-- `q + j`, without the addition when `j = 0`. -/
def qAddIR {Γ : List Ty} (j : BitVec 32) : Exp (.u32 :: Γ) .u32 :=
  if j = 0 then v# 0 else .iadd (v# 0) (.word j)

private theorem qAddIR_eval {Γ : List Ty} (pool : Nat → Binary32) (j q : BitVec 32) (ρ : Env Γ) :
    (qAddIR (Γ := Γ) j).evalP pool (.cons q ρ) = q + j := by
  unfold qAddIR; split <;> simp_all [Exp.evalP, Env.get]

/-- `pqSel` on `u`, `v` with `q` at variable 0. -/
def pqSelIR {Γ : List Ty} (u v : Exp (.u32 :: Γ) .f32) (j : BitVec 32) : Exp (.u32 :: Γ) .f32 :=
  .add (.ofBits (.xor (.bits (.ite (.ult (.and (v# 0) (.word 1#32)) (.word 1#32)) u v))
    (.and (.shl (qAddIR j) 30) (.word 0x80000000#32)))) (.f32 0)

/-- `pqFma`: an FMA, or with `nf` a product and a sum. -/
def pqFmaIR {Γ : List Ty} (nf : Bool) (a b c : Exp Γ .f32) : Exp Γ .f32 :=
  if nf then .add (.mul a b) c else .fma a b c

private theorem pqFmaIR_eval {Γ : List Ty} (nf : Bool) (a b c : Exp Γ .f32) (ρ : Env Γ) :
    (pqFmaIR nf a b c).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      pqFma nf (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (c.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  cases nf <;> rfl

/-- `MAIN`, with `a1` at variable 0. -/
def pqMainIR {Γ : List Ty} (nf : Bool) (ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32)
    (fn : PiFn) : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "Reduction: a = N/2 + r, |r| <= 1/4, with N the integer nearest to 2*a.") <|
  .note (.rem "N is in the low bits of t = 2*a + 1.5*2^23.") <|
  .let_ "t" (pqFmaIR nf (v# 0) (.f32 0x40000000) (.f32 0x4b400000))
  (.let_ "r" (pqFmaIR nf (.sub (v# 0) (.f32 0x4b400000)) (.f32 0xbf000000) (v# 1))
  (.note (.rem "s = sin(pi*r) and c = cos(pi*r).") <|
  .let_ "s" ksIR
  (.let_ "c" (.let_ "r" (v# 1) kcIR)
  (.note (.rem "The quadrant N mod 4 picks s or c and its sign. Adding +0 makes every zero +0,") <|
    .note (.rem "which gives the IEEE zeros and poles.") <|
  .let_ "q" (.bits (v# 3))
    (match fn with
    | .sin => pqSelIR (v# 2) (v# 1) 0#32
    | .cos => pqSelIR (v# 1) (v# 2) 1#32
    | .tan => .div (pqSelIR (v# 2) (v# 1) 0#32)
        (pqSelIR (v# 1) (v# 2) 1#32))))))

private theorem pqSelIR_eval {Γ : List Ty} (u v : Exp (.u32 :: Γ) .f32) (j q : BitVec 32) (ρ : Env Γ) :
    (pqSelIR u v j).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ) =
      pqSel q (u.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ))
        (v.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons q ρ)) j := by
  simp only [pqSelIR, Exp.evalP, Env.get, pqSel, decide_eq_true_eq, qAddIR_eval]

private theorem pqMainIR_eval {Γ : List Ty} {ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32}
    {ks kc : Binary32 → Binary32} (hs : PKerIR ksIR ks) (hc : PKerIR kcIR kc) (nf : Bool)
    (fn : PiFn) (a1 : Binary32) (ρ : Env Γ) :
    (pqMainIR nf ksIR kcIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a1 ρ) =
      pqMainA nf ks kc fn a1 := by
  unfold PKerIR at hs hc
  cases fn <;>
  · simp only [pqMainIR, Exp.evalP, Env.get, pqSelIR_eval, pqFmaIR_eval, hs, hc]
    rfl

/-- The path below `2^21`, with `a` at variable 0. -/
def pqLowIR {Γ : List Ty} (nf : Bool) (ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32)
    (wPI : Nat) : PiFn → Exp (.f32 :: Γ) .f32
  | .cos => pqMainIR nf ksIR kcIR .cos
  | .sin => .ite (.lt (v# 0) (.f32 wTiny))
      (.note (.rem "|x| < 2^-16: sinpi(a) is pi*a to the required accuracy.") <|
        .mul (v# 0) (.f32 wPI))
      (pqMainIR nf ksIR kcIR .sin)
  | .tan => .ite (.lt (v# 0) (.f32 wTiny))
      (.note (.rem "|x| < 2^-16: tanpi(a) is pi*a to the required accuracy.") <|
        .mul (v# 0) (.f32 wPI))
      (pqMainIR nf ksIR kcIR .tan)

/-- The integer path, with `a` at variable 0 and `ax` at variable 1. -/
def pqIntIR {Γ : List Ty} : PiFn → Exp (.f32 :: .u32 :: Γ) .f32
  | .sin => .note (.rem "|x| >= 2^23 is an integer: sinpi(|x|) = +0.") (.f32 0)
  | .cos => .note (.rem "|x| >= 2^23 is an integer, its parity the low bit of ax: cospi = +-1.") <|
      .ofBits (.xor (.word 0x3f800000#32) (.shl (.and (v# 1) (.word 1#32)) 31))
  | .tan => .note (.rem "|x| >= 2^23 is an integer, its parity the low bit of ax: tanpi = +-0.") <|
      .ofBits (.shl (.and (v# 1) (.word 1#32)) 31)

private theorem pqLowIR_eval {Γ : List Ty} {ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32}
    {ks kc : Binary32 → Binary32} (hs : PKerIR ksIR ks) (hc : PKerIR kcIR kc) (nf : Bool)
    (wPI : Nat) (fn : PiFn) (a : Binary32) (ρ : Env Γ) :
    (pqLowIR nf ksIR kcIR wPI fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      pqLowA nf ks kc wPI fn a := by
  cases fn <;> simp only [pqLowIR, pqLowA, Exp.evalP, Env.get, pqMainIR_eval hs hc, decide_eq_true_eq]

private theorem pqIntIR_eval {Γ : List Ty} (fn : PiFn) (a : Binary32) (ax : BitVec 32) (ρ : Env Γ) :
    (pqIntIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ax ρ)) =
      pqInt fn ax := by
  cases fn <;> rfl

/-- The positive path, in the context `[ax, ux, x]`. -/
def pqPosIR (nf : Bool) (ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) (wPI : Nat)
    (fn : PiFn) : Exp [.u32, .u32, .f32] .f32 :=
  .let_ "a" (.abs (v# 2))
    (.ite (.lt (v# 0) (.f32 0x4a000000)) (pqLowIR nf ksIR kcIR wPI fn)
      (.ite (.lt (v# 0) (.f32 0x4b000000))
        (.note (.rem "\n2^21 <= |x| < 2^23: first take off a multiple of 4, which changes nothing.") <|
        .let_ "a1" (.sub (v# 0) (.sub (.add (v# 0) (.f32 0x4c000000)) (.f32 0x4c000000)))
          (pqMainIR nf ksIR kcIR fn))
        (pqIntIR fn)))

private theorem pqPosIR_eval {ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32}
    {ks kc : Binary32 → Binary32} (hs : PKerIR ksIR ks) (hc : PKerIR kcIR kc) (nf : Bool)
    (wPI : Nat) (fn : PiFn) (ax ux : BitVec 32) (x : Binary32) :
    (pqPosIR nf ksIR kcIR wPI fn).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      pqPos nf ks kc wPI fn ax (ExecFloat.Binary.abs x) := by
  simp only [pqPosIR, Exp.evalP, Env.get, pqLowIR_eval hs hc, pqMainIR_eval hs hc, pqIntIR_eval,
    decide_eq_true_eq]
  rfl

/-- The whole program. -/
def pqIR (nf : Bool) (ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) (wPI : Nat)
    (fn : PiFn) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.lt (.abs (v# 2)) (.f32 0x4b800000))
        (pfSignIR fn (pqPosIR nf ksIR kcIR wPI fn))
        (pfBigIR fn))
      (.note (.rem "\nx is infinity or NaN: the result is NaN.") <|
        .flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The function an instance names. -/
def pqFn (nf : Bool) (ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) (wPI : Nat)
    (fn : PiFn) (name : String) : Fn1 :=
  ⟨name, pqIR nf ksIR kcIR wPI fn⟩

theorem pqFn_run {ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32}
    {ks kc : Binary32 → Binary32} (hs : PKerIR ksIR ks) (hc : PKerIR kcIR kc) (nf : Bool)
    (wPI : Nat) (fn : PiFn) (name : String) (x : Binary32) :
    (pqFn nf ksIR kcIR wPI fn name).run x = pqF nf ks kc wPI fn x := by
  cases fn <;>
  · unfold pqFn Fn1.run Exp.eval pqIR
    simp only [pfSignIR, pfBigIR, Exp.evalP, Env.get, decide_eq_true_eq, pqPosIR_eval hs hc]
    unfold pqF pfSign pfBig
    rfl

end Mathri.Pi
