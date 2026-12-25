/-
The tiers of `asinpif` and `acospif` in binary32 arithmetic with FMA and with `1/π` in the
coefficients: on `2^-27 ≤ a = |x| < 1`, for scalar and SPMD code alike,

    a < 1/2:   w = a·a,         asinpi:  m = a,            C = 0
                                acospi:  m = -x,           C = 1/2
    a ≥ 1/2:   w = 1/2 - a/2,   asinpi:  m = -√(2 - 2a),   C = 1/2
                                acospi:  m = ±√(2 - 2a),   C = 0 for x > 0, m < 0 and C = 1 for x < 0
    fma(m, G(w), C)             asinpi with the sign of x

where `G(w) ≈ arcsin(√w)/(π·√w)` on `[0, 1/4]` is a polynomial of degree 4.
Elsewhere another program, called cold.
-/
module

public import Mathri.IR.Cold
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atanpi.Arc32

open Mathri.IR FloatLib.Floats
open Mathri.F32 (wordOf sgnOr)

/-! ## The polynomial -/

/-- A binary32 constant. -/
def c32 (w : Nat) : Binary32 := ExecFloat.Binary.ofNatBits w

/-- `G`. -/
def g4 (c0 c1 c2 c3 c4 : Nat) (w : Binary32) : Binary32 :=
  let s := w * w
  ExecFloat.Binary.fma s
    (ExecFloat.Binary.fma s (c32 c4) (ExecFloat.Binary.fma w (c32 c3) (c32 c2)))
    (ExecFloat.Binary.fma w (c32 c1) (c32 c0))

/-- Its program, on `[w, …]`. -/
def g4IR (c0 c1 c2 c3 c4 : Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .let_ (.mul (v# 0) (v# 0))
  (.fma (v# 0) (.fma (v# 0) (.f32 c4) (.fma (v# 1) (.f32 c3) (.f32 c2)))
    (.fma (v# 1) (.f32 c1) (.f32 c0)))

/-! ## The arcs -/

/-- `√(2 - 2a)`. -/
def root (a : Binary32) : Binary32 :=
  ExecFloat.Binary.sqrt (c32 0x40000000 - c32 0x40000000 * a)

/-- `w`. -/
def argW (lo : Bool) (a : Binary32) : Binary32 :=
  if lo then a * a else c32 0x3f000000 - c32 0x3f000000 * a

/-- `asinpi a`. -/
def asinK (G : Binary32 → Binary32) (a : Binary32) (lo : Bool) : Binary32 :=
  ExecFloat.Binary.fma (if lo then a else -root a) (G (argW lo a))
    (if lo then c32 0 else c32 0x3f000000)

/-- `acospi x`, `a = |x|`. -/
def acosK (G : Binary32 → Binary32) (a x : Binary32) (lo neg : Bool) : Binary32 :=
  ExecFloat.Binary.fma (if lo then -x else if neg then -root a else root a) (G (argW lo a))
    (if lo then c32 0x3f000000 else if neg then c32 0x3f800000 else c32 0)

/-- The model of `asinpif`. -/
def asinF (G : Binary32 → Binary32) (rest : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffff#32
  if (ax - 0x32000000#32).toNat < (0x0d800000#32).toNat then
    sgnOr (asinK G (ExecFloat.Binary.ofNatBits ax.toNat) (decide (ax.toNat < (0x3f000000#32).toNat))) ux
  else rest x

/-- The model of `acospif`. -/
def acosF (G : Binary32 → Binary32) (rest : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffff#32
  if (ax - 0x32000000#32).toNat < (0x0d800000#32).toNat then
    acosK G (ExecFloat.Binary.ofNatBits ax.toNat) x (decide (ax.toNat < (0x3f000000#32).toNat))
      (decide ((0x7fffffff#32).toNat < ux.toNat))
  else rest x

/-! ## The programs -/

/-- `w` and `√(2 - 2a)`, on `[a, ax, ux, x]`. -/
def argIR (P : Exp [.f32, .f32, .f32, .u32, .u32, .f32] .f32) : Exp [.f32, .u32, .u32, .f32] .f32 :=
  -- [r, a, ax, ux, x]
  .let_ (.sqrt (.sub (.f32 0x40000000) (.mul (.f32 0x40000000) (v# 0))))
  -- [w1, r, a, ax, ux, x]
  (.let_ (.sub (.f32 0x3f000000) (.mul (.f32 0x3f000000) (v# 1))) P)

/-- `asinpi a`, on `[w1, r, a, ax, ux, x]`; `g` the polynomial, on `[w, …]`. -/
def asinKIR (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Exp [.f32, .f32, .f32, .u32, .u32, .f32] .f32 :=
  -- [w0, w1, r, a, ax, ux, x]
  .let_ (.mul (v# 2) (v# 2))
  -- [nr, w0, w1, r, a, ax, ux, x]
  (.let_ (.neg (v# 2))
  -- [w, nr, …]
  (.let_ (.ite (.ult (v# 5) (.word 0x3f000000#32)) (v# 1) (v# 2))
  -- [m, w, nr, …]
  (.let_ (.ite (.ult (v# 6) (.word 0x3f000000#32)) (v# 5) (v# 1))
  -- [C, m, w, nr, …]
  (.let_ (.ite (.ult (v# 7) (.word 0x3f000000#32)) (.f32 0) (.f32 0x3f000000))
  -- [G, C, m, w, nr, …]
  (.let_ (.let_ (v# 2) g)
  (.fma (v# 2) (v# 0) (v# 1)))))))

/-- `acospi x`, on `[w1, r, a, ax, ux, x]`. -/
def acosKIR (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Exp [.f32, .f32, .f32, .u32, .u32, .f32] .f32 :=
  -- [w0, w1, r, a, ax, ux, x]
  .let_ (.mul (v# 2) (v# 2))
  -- [nx, w0, w1, r, a, ax, ux, x]
  (.let_ (.neg (v# 6))
  -- [nr, nx, w0, w1, r, a, ax, ux, x]
  (.let_ (.neg (v# 3))
  -- [mh, nr, nx, w0, w1, r, a, ax, ux, x]
  (.let_ (.ite (.ult (.word 0x7fffffff#32) (v# 7)) (v# 0) (v# 4))
  -- [Ch, mh, nr, nx, w0, w1, r, a, ax, ux, x]
  (.let_ (.ite (.ult (.word 0x7fffffff#32) (v# 8)) (.f32 0x3f800000) (.f32 0))
  -- [w, Ch, mh, nr, nx, w0, w1, r, a, ax, ux, x]
  (.let_ (.ite (.ult (v# 8) (.word 0x3f000000#32)) (v# 4) (v# 5))
  -- [m, w, Ch, mh, nr, nx, …]
  (.let_ (.ite (.ult (v# 9) (.word 0x3f000000#32)) (v# 4) (v# 2))
  -- [C, m, w, Ch, …]
  (.let_ (.ite (.ult (v# 10) (.word 0x3f000000#32)) (.f32 0x3f000000) (v# 2))
  -- [G, C, m, w, Ch, …]
  (.let_ (.let_ (v# 2) g)
  (.fma (v# 2) (v# 0) (v# 1))))))))))

/-- The shell: `K` on `[a, ax, ux, x]`. -/
def shellIR (K : Exp [.f32, .u32, .u32, .f32] .f32) (rest : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x32000000#32)) (.word 0x0d800000#32)) true)
    (.let_ (.ofBits (v# 0)) K)
    (rest.cold cold (v# 2))))

/-- `asinpif`. -/
def asinFn (name : String) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) (rest : Fn1) (cold : String) : Fn1 :=
  ⟨name, shellIR (.let_ (argIR (asinKIR g))
    (.ofBits (.xor (.bits (v# 0)) (.and (v# 3) (.word 0x80000000#32))))) rest cold⟩

/-- `acospif`. -/
def acosFn (name : String) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) (rest : Fn1) (cold : String) : Fn1 :=
  ⟨name, shellIR (argIR (acosKIR g)) rest cold⟩

/-! ## The programs compute the models -/

/-- `g` computes `G`. -/
def PolyIs (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) (G : Binary32 → Binary32) : Prop :=
  ∀ {Γ : List Ty} (w : Binary32) (ρ : Env Γ),
    (g (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = G w

theorem g4IR_is (c0 c1 c2 c3 c4 : Nat) : PolyIs (g4IR c0 c1 c2 c3 c4) (g4 c0 c1 c2 c3 c4) := fun _ _ => rfl

theorem asinFn_run {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32} (hg : PolyIs g G)
    (rest : Fn1) (name cold : String) (x : Binary32) :
    (asinFn name g rest cold).run x = asinF G rest.run x := by
  unfold asinFn shellIR argIR asinKIR Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hg _ _]
  unfold asinF asinK argW root sgnOr
  simp only [decide_eq_true_eq, wordOf]
  split_ifs <;> rfl

theorem acosFn_run {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32} (hg : PolyIs g G)
    (rest : Fn1) (name cold : String) (x : Binary32) :
    (acosFn name g rest cold).run x = acosF G rest.run x := by
  unfold acosFn shellIR argIR acosKIR Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hg _ _]
  unfold acosF acosK argW root
  simp only [decide_eq_true_eq, wordOf]
  split_ifs <;> rfl

end Mathri.Atanpi.Arc32
