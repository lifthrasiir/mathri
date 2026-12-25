/-
`rootnf_in`, the interval `rootnf`, as a MathriIR program and its Lean model.

The core is that of `rootnf_cr` (`Mathri.Pow.pwMag` on `|x|` and `yd = 1/(double)n`) with the tail
`rfTailIn`, which returns a word `m` of `Mathri.Pow.InN` (the ends `[L, L + 1]`) or asks the
decoding step:

    g = RN32(E) (as a binary64)
    E ≥ 2^128 - 2^103        → [max, +∞]
    g < E·(1 - 2^-39)        → [c, c + 1]       (`c` the word of `g`)
    E·(1 + 2^-39) < g        → [c - 1, c]
    otherwise                → c + 2^31: decode (`rfDecIn`)

The decoding step: for `|n| ≥ 2^32`, `[1, 1]` for `|x| = 1`, else `[1, 1⁺]` or `[1⁻, 1]` by the
side of `1` (`|x| > 1` and `n > 0`, or `|x| < 1` and `n < 0`, give `R > 1`); otherwise the
comparison of `log2 |x|` with `n·log2 g` (`Mathri.Rootn.rtCmpIR`): `0` gives `[c, c]` (`R = g`),
and its sign `[c, c + 1]` or `[c - 1, c]`.

The shell (`rootnfGIW`) is that of `rootnf` with both ends: the special values at both ends, and
the core's word decoded by `Mathri.Pow.magE` (negated and swapped for `x < 0`).
-/
module

public import Mathri.Rootn.F32.CR.Fn
public import Mathri.Pow.F32.IN.Fn
public import Mathri.Pow.F32.IN.Shell

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.F32 (wordOf Ends32)
open Mathri.Log2 (L64AccData)

/-! ## The core -/

/-- The tail of `rootnf_in`. -/
def rfTailIn (e _yd : Binary64) (_ax : BitVec 32) : BitVec 32 :=
  if decide (e < f64w wOvf) then
    if decide (extF (rndF e) < e * f64w wRlo) then wordOf (rndF e)
    else if decide (e * f64w wRhi < extF (rndF e)) then wordOf (rndF e) - 1#32
    else wordOf (rndF e) ||| 0x80000000#32
  else 0x7f800000#32

/-- The tail, in the context `[E, yd, ax, …]`. -/
def rfTailInIR {Γ : List Ty} : Exp (PwTailCtx Γ) .u32 :=
  .note (.rem "Ends of |x|^(1/n) from g = RN32(E): [c, c+1] or [c-1, c] if E is clearly off") <|
  .note (.rem "g,") <|
  .note (.rem "else bit 31 set to decide exactly; [max, +inf] on overflow. c is the word of") <|
  .note (.rem "g.") <|
  .ite (.lt64 (v# 0) (.f64 wOvf))
    -- c: [E, yd, ax, …]
    (.let_ "g" (.rnd (v# 0))
    -- [c, E, yd, ax, …]
    (.ite (.lt64 (.ext (v# 0)) (.mul64 (v# 1) (.f64 wRlo))) (.bits (v# 0))
    (.ite (.lt64 (.mul64 (v# 1) (.f64 wRhi)) (.ext (v# 0))) (.isub (.bits (v# 0)) (.word 1#32))
      (.or (.bits (v# 0)) (.word 0x80000000#32)))))
    (.word 0x7f800000#32)

theorem rfTailIn_ok : PwTailOK (fun w => ExecFloat.Binary.ofNatBits w) rfTailInIR rfTailIn := by
  intro Γ' e yd ax ρ
  rfl

/-- The decoding step of `rootnf_in`, on the word `c` of `g`. -/
def rfDecIn (DL : L64AccData) (ax : BitVec 32) (n : BitVec 64) (c : BitVec 32) : BitVec 32 :=
  if decide ((n + 0xffffffff#64).toNat < (0x1ffffffff#64).toNat) then
    let r := (rtCmpIR DL [.u64, .u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 ax))))
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 c))))
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cvt64F n))) .nil)))
    if decide (r = 0#32) then c ||| 0x80000000#32
    else if (if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then decide (r = 1#32)
      else decide (r = 2#32)) then c else c - 1#32
  else if decide (ax = 0x3f800000#32) then 0xbf800000#32
  else if decide ((if decide ((0x3f800000#32).toNat < ax.toNat) then 1#32 else 0#32) =
      (if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then 0#32 else 1#32)) then 0x3f800000#32
  else 0x3f7fffff#32

/-- The decoding step, in the context `[c, n, ax]`. -/
def rfDecInIR (DL : L64AccData) : Exp [.u32, .u64, .u32] .u32 :=
  .note (.rem "Exact ends: compare log2|x| with n*log2(g), g the float with word c.") <|
  .note (.rem "|n| >= 2^32: 1 for |x| = 1, else the neighbour of 1 on the side of the root.") <|
  .ite (.ult (.iadd (v# 1) (.word 0xffffffff#64)) (.word 0x1ffffffff#64))
    -- r: [c, n, ax]
    (.let_ "r" (rtCmpCall DL (.bits64 (.ext (.ofBits (v# 2)))) (.bits64 (.ext (.ofBits (v# 0))))
      (.bits64 (.cvt64 (v# 1))))
    -- [r, c, n, ax]
      (.ite (.eq (v# 0) (.word 0#32)) (.or (v# 1) (.word 0x80000000#32))
      (.ite (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 2)) (.eq (v# 0) (.word 1#32))
          (.eq (v# 0) (.word 2#32)))
        (v# 1) (.isub (v# 1) (.word 1#32)))))
    (.ite (.eq (v# 2) (.word 0x3f800000#32)) (.word 0xbf800000#32)
    (.ite (.eq (.ite (.ult (.word 0x3f800000#32) (v# 2)) (.word 1#32) (.word 0#32))
        (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1)) (.word 0#32) (.word 1#32)))
      (.word 0x3f800000#32) (.word 0x3f7fffff#32)))

theorem rfDecInIR_eval (DL : L64AccData) (ax : BitVec 32) (n : BitVec 64) (c : BitVec 32) :
    (rfDecInIR DL).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons c (.cons n (.cons ax .nil))) =
      rfDecIn DL ax n c := rfl

/-- The interval core: `|x|` exactly for `n = 1`, whose exactness test is slow. -/
def rfMagIn (DL : L64AccData) (lg : Binary32 → Binary64) (E : Mathri.Exp2.E2Words) (ax : BitVec 32)
    (n : BitVec 64) : BitVec 32 :=
  if decide (n = 1#64) then ax ||| 0x80000000#32 else
  let m := pwMag lg E rfTailIn ax (ydOf n)
  if decide (m.toNat < (0x80000000#32).toNat) then m else rfDecIn DL ax n (m &&& 0x7fffffff#32)

/-- The core's body, in the context `[n, ax]`. -/
def rfMagInBodyIR (DL : L64AccData) (lg : Exp [.u32, .f32] .f64) (E : Mathri.Exp2.E2Words) :
    Exp [.u64, .u32] .u32 :=
  .note (.rem "n = 1: |x| is exact; its exactness test would be slow") <|
  .ite (.eq (v# 0) (.word 1#64)) (.or (v# 1) (.word 0x80000000#32))
  -- m: [n, ax]
  (.let_ "m" (pwCallIR "rootnf_core_in" lg E rfTailInIR (v# 1) (ydIR (v# 0)))
  -- [m, n, ax]
  (.ite (.ult (v# 0) (.word 0x80000000#32)) (v# 0)
    (.call (ps := [.u32, .u64, .u32]) (params := ["ax", "n", "c"]) "rootnf_dec_in" .cold
      (rfDecInIR DL)
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (.and (v# 0) (.word 0x7fffffff#32)) .tnil))))))

/-- The core, as the C function `rootnf_mag_in` on `(|x|, n)`. -/
def rfMagInIR (DL : L64AccData) (lg : Exp [.u32, .f32] .f64) (E : Mathri.Exp2.E2Words) {Γ : List Ty}
    (ax : Exp Γ .u32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.u32, .u64]) (params := ["ax", "n"]) "rootnf_mag_in" .hot (rfMagInBodyIR DL lg E)
    (.tcons ax (.tcons n .tnil))

theorem rfMagInIR_ok (DL : L64AccData) {lg : Exp [.u32, .f32] .f64} {lgF : Binary32 → Binary64}
    (hlg : PwLogOK lg lgF) (E : Mathri.Exp2.E2Words) :
    RtMagOK (rfMagInIR DL lg E) (rfMagIn DL lgF E) := by
  intro Γ' ax n ρ
  have hb : ∀ (a : BitVec 32) (k : BitVec 64),
      (rfMagInBodyIR DL lg E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons k (.cons a .nil)) =
        rfMagIn DL lgF E a k := by
    intro a k
    unfold rfMagInBodyIR rfMagIn
    simp only [Exp.evalP]
    rw [pwCallIR_ok "rootnf_core_in" hlg E rfTailIn_ok]
    rfl
  exact hb _ _

/-! ## The shell -/

/-- `rootnf_in(x, n)` around the core `mag ax n`, as its program computes it. -/
def rootnfGIW (mag : BitVec 32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Ends32 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffff#32
  if decide (n = 0#64) then dupE (ofW32 0x7fc00000#32)
  else if decide ((0x7f800000#32).toNat < ax.toNat) then dupE (ofW32 0x7fc00000#32)
  else
    let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
    let odd := decide ((n &&& 1#64) = 1#64)
    let sx := ux &&& 0x80000000#32
    let rest := if decide (ax = 0x7f800000#32) then (if nneg then dupE (ofW32 sx) else dupE x)
      else magE (mag ax n) (decide (sx = 0x80000000#32))
    if decide (ax.toNat < (1#32).toNat) then
      (if nneg then (if odd then dupE (ofW32 (sx ||| 0x7f800000#32)) else dupE (ofW32 0x7f800000#32))
        else (if odd then dupE x else dupE (ofW32 0#32)))
    else if odd then rest
    else if decide (sx = 0x80000000#32) then dupE (ofW32 0x7fc00000#32)
    else rest

/-- The rest of the shell, in the context `[sx, odd, nneg, ax, ux, n, x]`. -/
def rootnfRestIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32) :
    Exp [.u32, .bool, .bool, .u32, .u32, .u64, .f32] (.tup [.f32, .f32]) :=
  .ite (.eq (v# 3) (.word 0x7f800000#32)) (.ite (v# 2) (dupIR (.ofBits (v# 0))) (dupIR (v# 6)))
    (magIR (mag (v# 3) (v# 5)) (.eq (v# 1) (.word 0x80000000#32)))

/-- `rootnf_in`, in the context `[n, x]`. -/
def rootnfIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32) :
    Exp [.u64, .f32] (.tup [.f32, .f32]) :=
  -- ux: [n, x]; ax: [ux, n, x]
  .let_ "ux" (.bits (v# 1))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  -- [ax, ux, n, x]
  (.ite (.eq (v# 2) (.word 0#64)) (.flag .invalid (v# 3) (dupIR (.ofBits (.word 0x7fc00000#32))))
  (.ite (.ult (.word 0x7f800000#32) (v# 0)) (dupIR (.ofBits (.word 0x7fc00000#32)))
  -- nneg: [ax, ux, n, x]; odd: [nneg, …]; sx: [odd, nneg, …]
  (.note (.rem "n != 0 and x not a NaN: sign of n, parity of n, sign of x")
  (.let_ "nneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "odd" (.eq (.and (v# 3) (.word 1#64)) (.word 1#64))
  (.let_ "sx" (.and (v# 3) (.word 0x80000000#32))
  -- [sx, odd, nneg, ax, ux, n, x]
  (.note (.rem "x = +-0")
  (.ite (.ult (v# 3) (.word 1#32))
    (.ite (v# 2)
      (.flag .divByZero (v# 6)
        (.ite (v# 1) (dupIR (.ofBits (.or (v# 0) (.word 0x7f800000#32))))
          (dupIR (.ofBits (.word 0x7f800000#32)))))
      (.ite (v# 1) (dupIR (v# 6)) (dupIR (.ofBits (.word 0#32)))))
  (.note (.rem "odd n keeps the sign of x (ends negated and swapped); even n rejects x < 0")
  (.ite (v# 1) (rootnfRestIRI mag)
  (.ite (.eq (v# 0) (.word 0x80000000#32))
    (.flag .invalid (v# 6) (dupIR (.ofBits (.word 0x7fc00000#32))))
    (rootnfRestIRI mag)))))))))))))

theorem rootnfIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32}
    {magF : BitVec 32 → BitVec 64 → BitVec 32} (hm : RtMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (rootnfIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      rootnfGIW magF x n := by
  simp only [rootnfIRI, rootnfRestIRI, dupIR, Exp.evalP, Env.get, hm, magIR_eval]
  rfl

/-! ## The fast path -/

/-- `rootnf_in` with the fast path for positive finite `x`. -/
def rootnfQGIW (mag : BitVec 32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Ends32 :=
  if pqFastNW (wordOf x) then
    (if decide (n = 0#64) then dupE (ofW32 0x7fc00000#32) else magE (mag (wordOf x) n) false)
  else rootnfGIW mag x n

def rootnfQIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32) :
    Exp [.u64, .f32] (.tup [.f32, .f32]) :=
  .ite (pqFastNIR (.bits (v# 1)))
    (.note (.rem "Fast path: x > 0 and finite; else the slow function")
    (.ite (.eq (v# 0) (.word 0#64)) (.flag .invalid (v# 1) (dupIR (.ofBits (.word 0x7fc00000#32))))
      (magPosIR (mag (.bits (v# 1)) (v# 0)))))
    (.call (ps := [.f32, .u64]) (params := ["x", "n"]) "rootnf_in_slow" .cold (rootnfIRI mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem rootnfQIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32}
    {magF : BitVec 32 → BitVec 64 → BitVec 32} (hm : RtMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (rootnfQIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      rootnfQGIW magF x n := by
  have h := rootnfIRI_eval hm x n
  have hc : (Exp.call (ps := [.f32, .u64]) (params := ["x", "n"]) "rootnf_in_slow" .cold
    (rootnfIRI mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (rootnfIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := rfl
  unfold rootnfQIRI
  rw [Exp.evalP, hc, h]
  simp only [pqFastNIR, magPosIR_eval, dupIR, Exp.evalP, Env.get, hm]
  rfl

end Mathri.Rootn
