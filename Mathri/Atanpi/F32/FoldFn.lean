/-
The tiers of `atanpif` in binary32 arithmetic with FMA and with `1/π` in the coefficients: one division
and no table, for every `a = |x|`, `∞` included:

    a ≤ 1:   t = a,    m = t,   C = 0
    a > 1:   t = 1/a,  m = -t,  C = 1/2
    fma(m, G(t²), C)   with the sign of x

where `G(w) ≈ arctan(√w)/(π·√w)` on `[0, 1]` is a polynomial of degree 3, 6 or 8. For `t < 2^-15` the
square is that of `0`: `m·G(0) + C` is as good, and no product underflows. In SPMD code every choice is
a select, and the one branch is for NaN; scalar code has a branch for `a < 2^-12` and for a huge `a`
instead, with `RN(a·c0)` and `fma(-1/a, c0, 1/2)` (or `1/2`) there. Both divide before
they select.
-/
module

public import Mathri.Atanpi.F32.ArcFn

@[expose] public section

namespace Mathri.Atanpi.Fold32

open Mathri.IR FloatLib.Floats
open Mathri.Atanpi.Arc32 (c32 oddF ofAx tinyB tinyIR signedIR shellIR shellSIR shellIR_run shellSIR_run PolyIs)
open Mathri.F32 (wordOf sgnOr)

/-- `G` of degree 3. -/
def g3 (c0 c1 c2 c3 : Nat) (w : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (w * w) (ExecFloat.Binary.fma w (c32 c3) (c32 c2))
    (ExecFloat.Binary.fma w (c32 c1) (c32 c0))

/-- `G` of degree 6. -/
def g6 (c0 c1 c2 c3 c4 c5 c6 : Nat) (w : Binary32) : Binary32 :=
  let s := w * w
  ExecFloat.Binary.fma (s * s)
    (ExecFloat.Binary.fma s (c32 c6) (ExecFloat.Binary.fma w (c32 c5) (c32 c4)))
    (ExecFloat.Binary.fma s (ExecFloat.Binary.fma w (c32 c3) (c32 c2))
      (ExecFloat.Binary.fma w (c32 c1) (c32 c0)))

/-- `G` of degree 8. -/
def g8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Nat) (w : Binary32) : Binary32 :=
  let s := w * w
  ExecFloat.Binary.fma (s * s)
    (ExecFloat.Binary.fma s
      (ExecFloat.Binary.fma s (c32 c8) (ExecFloat.Binary.fma w (c32 c7) (c32 c6)))
      (ExecFloat.Binary.fma w (c32 c5) (c32 c4)))
    (ExecFloat.Binary.fma s (ExecFloat.Binary.fma w (c32 c3) (c32 c2))
      (ExecFloat.Binary.fma w (c32 c1) (c32 c0)))

/-- Their programs, on `[w, …]`. -/
def g3IR (c0 c1 c2 c3 : Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .fma (.mul (v# 0) (v# 0)) (.fma (v# 0) (.f32 c3) (.f32 c2)) (.fma (v# 0) (.f32 c1) (.f32 c0))

def g6IR (c0 c1 c2 c3 c4 c5 c6 : Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .let_ "s" (.mul (v# 0) (v# 0))
  (.fma (.mul (v# 0) (v# 0))
    (.fma (v# 0) (.f32 c6) (.fma (v# 1) (.f32 c5) (.f32 c4)))
    (.fma (v# 0) (.fma (v# 1) (.f32 c3) (.f32 c2)) (.fma (v# 1) (.f32 c1) (.f32 c0))))

def g8IR (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .let_ "s" (.mul (v# 0) (v# 0))
  (.fma (.mul (v# 0) (v# 0))
    (.fma (v# 0) (.fma (v# 0) (.f32 c8) (.fma (v# 1) (.f32 c7) (.f32 c6)))
      (.fma (v# 1) (.f32 c5) (.f32 c4)))
    (.fma (v# 0) (.fma (v# 1) (.f32 c3) (.f32 c2)) (.fma (v# 1) (.f32 c1) (.f32 c0))))

theorem g3IR_is (c0 c1 c2 c3 : Nat) : PolyIs (g3IR c0 c1 c2 c3) (g3 c0 c1 c2 c3) := fun _ _ => rfl

theorem g6IR_is (c0 c1 c2 c3 c4 c5 c6 : Nat) :
    PolyIs (g6IR c0 c1 c2 c3 c4 c5 c6) (g6 c0 c1 c2 c3 c4 c5 c6) := fun _ _ => rfl

theorem g8IR_is (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Nat) :
    PolyIs (g8IR c0 c1 c2 c3 c4 c5 c6 c7 c8) (g8 c0 c1 c2 c3 c4 c5 c6 c7 c8) := fun _ _ => rfl

/-- `a > 1`. -/
def hiB (ax : BitVec 32) : Bool := decide ((0x3f800000#32).toNat < ax.toNat)

/-- `t`: the division does not wait for the comparison. -/
def quo (a : Binary32) (hi : Bool) : Binary32 := if hi then c32 0x3f800000 / a else a

/-- `C ± t·G(s²)`, `s` for `t` or `0`. -/
def foldG (G : Binary32 → Binary32) (t s : Binary32) (hi : Bool) : Binary32 :=
  ExecFloat.Binary.fma (if hi then -t else t) (G (s * s)) (if hi then c32 0x3f000000 else c32 0)

/-- `atanpi a` with selects. -/
def foldV (G : Binary32 → Binary32) (ax : BitVec 32) : Binary32 :=
  let t := quo (ofAx ax) (hiB ax)
  foldG G t (if t < c32 0x38000000 then c32 0 else t) (hiB ax)

/-- `atanpi a` with a branch for a tiny `a` and for one from the word `hi` on, `1/2` for `half`. -/
def foldS (G : Binary32 → Binary32) (c0 : Nat) (hi : BitVec 32) (half : Bool) (ax : BitVec 32) :
    Binary32 :=
  if ax.toNat < (0x39800000#32).toNat then ofAx ax * c32 c0
  else if ax.toNat < hi.toNat then
    foldG G (quo (ofAx ax) (hiB ax)) (quo (ofAx ax) (hiB ax)) (hiB ax)
  else if half then c32 0x3f000000
  else ExecFloat.Binary.fma (-(c32 0x3f800000 / ofAx ax)) (c32 c0) (c32 0x3f000000)

/-- The core for SPMD code, on `[a, ax, ux, x]`. -/
def foldKIR (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Exp [.f32, .u32, .u32, .f32] .f32 :=
  -- [r, a, ax, …], [t, r, a, ax, …], [nt, t, r, a, ax, …]
  .let_ "r" (.note (.rem "atan(a)/pi = C + m*G(w): m = a, C = 0 up to 1; m = -1/a, C = 1/2 above; w = m^2.")
      (.div (.f32 0x3f800000) (v# 0)))
  (.let_ "t" (.ite (.ult (.word 0x3f800000#32) (v# 2)) (v# 0) (v# 1))
  (.let_ "nt" (.neg (v# 0))
  -- [m, nt, t, r, a, ax, …], [C, m, nt, t, r, a, ax, …]
  (.let_ "m" (.ite (.ult (.word 0x3f800000#32) (v# 4)) (v# 0) (v# 1))
  (.let_ "C" (.ite (.ult (.word 0x3f800000#32) (v# 5)) (.f32 0x3f000000) (.f32 0))
  -- [s, C, m, nt, t, …], [w, s, C, m, …], [G, w, s, C, m, …]
  (.let_ "s" (.ite (.lt (v# 3) (.f32 0x38000000)) (.f32 0) (v# 3))
  (.let_ "w" (.mul (v# 0) (v# 0))
  (.let_ "G" g
  (.fma (v# 4) (v# 0) (v# 3)))))))))

/-- The core for scalar code, on `[a, ax, ux, x]`. -/
def foldKSIR (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Exp [.f32, .u32, .u32, .f32] .f32 :=
  -- [r, a, ax, …], [t, r, a, ax, …], [nt, t, r, a, ax, …]
  .let_ "r" (.note (.rem "atan(a)/pi = C + m*G(w): m = a, C = 0 up to 1; m = -1/a, C = 1/2 above; w = m^2.")
      (.div (.f32 0x3f800000) (v# 0)))
  (.let_ "t" (.ite (.ult (.word 0x3f800000#32) (v# 2)) (v# 0) (v# 1))
  (.let_ "nt" (.neg (v# 0))
  -- [m, nt, t, r, a, ax, …], [C, m, nt, t, r, a, ax, …]
  (.let_ "m" (.ite (.ult (.word 0x3f800000#32) (v# 4)) (v# 0) (v# 1))
  (.let_ "C" (.ite (.ult (.word 0x3f800000#32) (v# 5)) (.f32 0x3f000000) (.f32 0))
  -- [w, C, m, nt, t, …], [G, w, C, m, …]
  (.let_ "w" (.mul (v# 3) (v# 3))
  (.let_ "G" g
  (.fma (v# 3) (v# 0) (v# 2))))))))

/-- The end of the scalar shell: a tiny `a`, a huge one, on `[ax, ux, x]`. -/
def outIR (c0 : Nat) (half : Bool) : Exp [.u32, .u32, .f32] .f32 :=
  .ite (.ult (v# 0) (.word 0x39800000#32)) (tinyIR c0)
    (.ite (.note (.rem "Huge |x| and infinities: next to +-1/2. NaN gives NaN.")
        (.expect (.ult (v# 0) (.word 0x7f800001#32)) true))
      (match half with
        | true => .ofBits (.xor (.word 0x3f000000#32) (.and (v# 1) (.word 0x80000000#32)))
        | false => .let_ "a" (.note (.rem "Huge |x|: 1/2 - G(0)/a.") (.ofBits (v# 0)))
          (signedIR (.fma (.neg (.div (.f32 0x3f800000) (v# 0))) (.f32 c0) (.f32 0x3f000000))))
      (.ofBits (.word 0x7fc00000#32)))

/-- `atanpif`, for SPMD code. -/
def foldFnV (name : String) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Fn1 :=
  ⟨name, shellIR 0x7f800001#32 (signedIR (foldKIR g))⟩

/-- `atanpif`, for scalar code. -/
def foldFnS (name : String) (c0 : Nat) (len : BitVec 32) (half : Bool) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0))
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.expect (.ult (.isub (v# 0) (.word 0x39800000#32)) (.word len)) true)
      (.let_ "a" (.ofBits (v# 0)) (signedIR (foldKSIR g))) (outIR c0 half)))⟩

/-! ## The programs compute the models -/

private theorem foldKIR_eval {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32}
    (hg : PolyIs g G) (ax ux : BitVec 32) (x : Binary32) :
    (foldKIR g).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ofAx ax) (.cons ax (.cons ux (.cons x .nil)))) = foldV G ax := by
  unfold foldKIR foldV foldG quo hiB
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hg _ _]
  rfl

private theorem foldKSIR_eval {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32}
    (hg : PolyIs g G) (ax ux : BitVec 32) (x : Binary32) :
    (foldKSIR g).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ofAx ax) (.cons ax (.cons ux (.cons x .nil)))) =
        foldG G (quo (ofAx ax) (hiB ax)) (quo (ofAx ax) (hiB ax)) (hiB ax) := by
  unfold foldKSIR foldG quo hiB
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hg _ _]
  rfl

theorem foldFnV_run {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32} (hg : PolyIs g G)
    (name : String) (x : Binary32) : (foldFnV name g).run x = oddF 0x7f800001#32 (foldV G) x :=
  shellIR_run (fun ax ux x => foldKIR_eval hg ax ux x) name x

theorem foldFnS_run {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32} (hg : PolyIs g G)
    {len hi : BitVec 32} (hl : 0x39800000 + len.toNat = hi.toNat) (hh : hi.toNat ≤ 0x7f800001)
    (c0 : Nat) (half : Bool) (name : String) (x : Binary32) :
    (foldFnS name c0 len half g).run x = oddF 0x7f800001#32 (foldS G c0 hi half) x := by
  have hw : (wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
    rw [F32.ax_toNat]; exact Nat.mod_lt _ (by norm_num)
  have hs : ((wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < len.toNat ↔
      ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat ∧
        (wordOf x &&& 0x7fffffff#32).toNat < hi.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have e1 : (0x39800000#32).toNat = 0x39800000 := rfl
  have e3 : (0x7f800001#32).toNat = 0x7f800001 := rfl
  unfold foldFnS outIR signedIR Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold oddF
  by_cases h1 : ((wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < len.toNat
  · obtain ⟨a, b⟩ := hs.1 h1
    refine (ite_eq_left h1).trans ?_
    rw [ite_eq_left (show _ < (0x7f800001#32).toNat by omega)]
    refine congrArg (fun r => sgnOr r (wordOf x)) ((foldKSIR_eval hg _ _ _).trans ?_)
    unfold foldS
    rw [ite_eq_right a, ite_eq_left b]
  · refine (ite_eq_right h1).trans ?_
    by_cases h2 : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
    · refine (ite_eq_left h2).trans ?_
      rw [ite_eq_left (show _ < (0x7f800001#32).toNat by omega)]
      unfold foldS
      rw [ite_eq_left h2]; rfl
    · refine (ite_eq_right h2).trans ?_
      by_cases h3 : (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat
      · refine (ite_eq_left h3).trans ?_
        rw [ite_eq_left h3]
        unfold foldS
        rw [ite_eq_right h2, ite_eq_right fun h => h1 (hs.2 ⟨h2, h⟩)]
        cases half <;> rfl
      · refine (ite_eq_right h3).trans ?_
        rw [ite_eq_right h3]; rfl

end Mathri.Atanpi.Fold32
