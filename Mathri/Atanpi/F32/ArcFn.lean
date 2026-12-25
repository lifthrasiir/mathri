/-
The tiers of `asinpif` and `acospif` in binary32 arithmetic with FMA and with `1/π` in the
coefficients: for every `a = |x| ≤ 1`,

    a < 1/2:   w = a·a,         asinpi:  m = a,            C = 0
                                acospi:  m = -x,           C = 1/2
    a ≥ 1/2:   w = 1/2 - a/2,   asinpi:  m = -√(2 - 2a),   C = 1/2
                                acospi:  m = ±√(2 - 2a),   C = 0 for x > 0, m < 0 and C = 1 for x < 0
    fma(m, G(w), C)             asinpi with the sign of x

where `G(w) ≈ arcsin(√w)/(π·√w)` on `[0, 1/4]` is a polynomial of degree 4. For `a < 2^-27` the
square is that of `0`: `m·G(0) + C` is as good, and no product underflows. In SPMD code every choice is
a select, and the one branch is for `|x| > 1` and NaN; scalar code has a branch for a small `a`
instead, `RN(a·c0)` for `a < 2^-12` and `1/2` for `a < 2^-24`.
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
  .let_ "s" (.mul (v# 0) (v# 0))
  (.fma (v# 0) (.fma (v# 0) (.f32 c4) (.fma (v# 1) (.f32 c3) (.f32 c2)))
    (.fma (v# 1) (.f32 c1) (.f32 c0)))

/-! ## The arcs -/

/-- `√(2 - 2a)`. -/
def root (a : Binary32) : Binary32 :=
  ExecFloat.Binary.sqrt (c32 0x40000000 - c32 0x40000000 * a)

/-- `w`; `tiny` for `a < 2^-27`. -/
def argW (lo tiny : Bool) (a : Binary32) : Binary32 :=
  if lo then (if tiny then c32 0 else a) * (if tiny then c32 0 else a) else c32 0x3f000000 - c32 0x3f000000 * a

/-- `asinpi a`. -/
def asinK (G : Binary32 → Binary32) (a : Binary32) (lo tiny : Bool) : Binary32 :=
  ExecFloat.Binary.fma (if lo then a else -root a) (G (argW lo tiny a))
    (if lo then c32 0 else c32 0x3f000000)

/-- `acospi x`, `a = |x|`. -/
def acosK (G : Binary32 → Binary32) (a x : Binary32) (lo tiny neg : Bool) : Binary32 :=
  ExecFloat.Binary.fma (if lo then -x else if neg then -root a else root a) (G (argW lo tiny a))
    (if lo then c32 0x3f000000 else if neg then c32 0x3f800000 else c32 0)

/-- The tests of the kernels, on the word of `a`. -/
def loB (ax : BitVec 32) : Bool := decide (ax.toNat < (0x3f000000#32).toNat)
def tinyB (ax : BitVec 32) : Bool := decide (ax.toNat < (0x32000000#32).toNat)

/-- An odd function on the words `ax < lim`, `K` its values on `a`; NaN elsewhere. -/
def oddF (lim : BitVec 32) (K : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < lim.toNat then
    sgnOr (K (wordOf x &&& 0x7fffffff#32)) (wordOf x) else F32.nan32

/-- `a`, from its word. -/
abbrev ofAx (ax : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits ax.toNat

/-- `asinpi a` with selects. -/
def asinV (G : Binary32 → Binary32) (ax : BitVec 32) : Binary32 := asinK G (ofAx ax) (loB ax) (tinyB ax)

/-- `asinpi a` with a branch for a tiny `a`. -/
def asinS (G : Binary32 → Binary32) (c0 : Nat) (ax : BitVec 32) : Binary32 :=
  if ax.toNat < (0x39800000#32).toNat then ofAx ax * c32 c0 else asinK G (ofAx ax) (loB ax) false

/-- The model of `acospif`: `v` for the selects, else a branch for a tiny `x`. -/
def acosF (G : Binary32 → Binary32) (v : Bool) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (0x3f800001#32).toNat then
    if !v && decide (ax.toNat < (0x33800000#32).toNat) then c32 0x3f000000
    else acosK G (ofAx ax) x (loB ax) (v && tinyB ax) (decide ((0x7fffffff#32).toNat < ux.toNat))
  else F32.nan32

/-! ## The programs -/

/-- `w` and `√(2 - 2a)`, on `[a, ax, ux, x]`. -/
def argIR (P : Exp [.f32, .f32, .f32, .u32, .u32, .f32] .f32) : Exp [.f32, .u32, .u32, .f32] .f32 :=
  -- [r, a, ax, ux, x]
  .let_ "r" (.note (.rem "a < 1/2: w = a^2; from 1/2 on w = (1 - a)/2 and the factor r = sqrt(2 - 2a).")
      (.sqrt (.sub (.f32 0x40000000) (.mul (.f32 0x40000000) (v# 0)))))
  -- [w1, r, a, ax, ux, x]
  (.let_ "w1" (.sub (.f32 0x3f000000) (.mul (.f32 0x3f000000) (v# 1))) P)

/-- `a·a`, for `v` that of `0` for a tiny `a`, on `[w1, r, a, ax, ux, x]`. -/
def sqIR (v : Bool) : Exp [.f32, .f32, .f32, .u32, .u32, .f32] .f32 :=
  match v with
  | true => .let_ "a0" (.ite (.ult (v# 3) (.word 0x32000000#32)) (.f32 0) (v# 2)) (.mul (v# 0) (v# 0))
  | false => .mul (v# 2) (v# 2)

/-- `asinpi a`, on `[w1, r, a, ax, ux, x]`; `g` the polynomial, on `[w, …]`. -/
def asinKIR (v : Bool) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Exp [.f32, .f32, .f32, .u32, .u32, .f32] .f32 :=
  -- [w0, w1, r, a, ax, ux, x]
  .let_ "w0" (sqIR v)
  -- [nr, w0, w1, r, a, ax, ux, x]
  (.let_ "nr" (.neg (v# 2))
  -- [w, nr, …]
  (.let_ "w" (.ite (.ult (v# 5) (.word 0x3f000000#32)) (v# 1) (v# 2))
  -- [m, w, nr, …]
  (.let_ "m" (.ite (.ult (v# 6) (.word 0x3f000000#32)) (v# 5) (v# 1))
  -- [C, m, w, nr, …]
  (.let_ "C" (.ite (.ult (v# 7) (.word 0x3f000000#32)) (.f32 0) (.f32 0x3f000000))
  -- [G, C, m, w, nr, …]
  (.let_ "G" (.note (.rem "asin(a)/pi = C + m*G(w).") (.let_ "w" (v# 2) g))
  (.fma (v# 2) (v# 0) (v# 1)))))))

/-- `acospi x`, on `[w1, r, a, ax, ux, x]`. -/
def acosKIR (v : Bool) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Exp [.f32, .f32, .f32, .u32, .u32, .f32] .f32 :=
  -- [w0, w1, r, a, ax, ux, x]
  .let_ "w0" (sqIR v)
  -- [nx, w0, w1, r, a, ax, ux, x]
  (.let_ "nx" (.neg (v# 6))
  -- [nr, nx, w0, w1, r, a, ax, ux, x]
  (.let_ "nr" (.neg (v# 3))
  -- [mh, nr, nx, w0, w1, r, a, ax, ux, x]
  (.let_ "mh" (.ite (.ult (.word 0x7fffffff#32) (v# 7)) (v# 0) (v# 4))
  -- [Ch, mh, nr, nx, w0, w1, r, a, ax, ux, x]
  (.let_ "Ch" (.ite (.ult (.word 0x7fffffff#32) (v# 8)) (.f32 0x3f800000) (.f32 0))
  -- [w, Ch, mh, nr, nx, w0, w1, r, a, ax, ux, x]
  (.let_ "w" (.ite (.ult (v# 8) (.word 0x3f000000#32)) (v# 4) (v# 5))
  -- [m, w, Ch, mh, nr, nx, …]
  (.let_ "m" (.ite (.ult (v# 9) (.word 0x3f000000#32)) (v# 4) (v# 2))
  -- [C, m, w, Ch, …]
  (.let_ "C" (.ite (.ult (v# 10) (.word 0x3f000000#32)) (.f32 0x3f000000) (v# 2))
  -- [G, C, m, w, Ch, …]
  (.let_ "G" (.note (.rem "acos(x)/pi = C + m*G(w).") (.let_ "w" (v# 2) g))
  (.fma (v# 2) (v# 0) (v# 1))))))))))

/-- The shell with one branch: `K` on `[a, ax, ux, x]`, NaN from the word `lim` on. -/
def shellIR (lim : BitVec 32) (K : Exp [.f32, .u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (v# 0) (.word lim)) true)
    (.let_ "a" (.ofBits (v# 0)) K)
    (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The shell with a branch for a word below `lo`: `T` on `[ax, ux, x]`. -/
def shellSIR (lo len : BitVec 32) (K : Exp [.f32, .u32, .u32, .f32] .f32) (T : Exp [.u32, .u32, .f32] .f32) :
    Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word len)) true)
    (.let_ "a" (.ofBits (v# 0)) K)
    (.ite (.expect (.ult (v# 0) (.word lo)) true) T
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

/-- `r` with the sign of `x`, for `r` on `[a, ax, ux, x]`. -/
def signedIR (r : Exp [.f32, .u32, .u32, .f32] .f32) : Exp [.f32, .u32, .u32, .f32] .f32 :=
  .let_ "y" r (.ofBits (.xor (.bits (v# 0)) (.and (v# 3) (.word 0x80000000#32))))

/-- `RN(a·c0)` with the sign of `x`. -/
def tinyIR (c0 : Nat) : Exp [.u32, .u32, .f32] .f32 :=
  .let_ "a" (.note (.rem "Tiny |x|: a*G(0).") (.ofBits (v# 0))) (signedIR (.mul (v# 0) (.f32 c0)))

/-- `asinpif`, for SPMD code. -/
def asinFnV (name : String) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Fn1 :=
  ⟨name, shellIR 0x3f800001#32 (signedIR (argIR (asinKIR true g)))⟩

/-- `asinpif`, for scalar code. -/
def asinFnS (name : String) (c0 : Nat) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Fn1 :=
  ⟨name, shellSIR 0x39800000#32 0x06000001#32 (signedIR (argIR (asinKIR false g))) (tinyIR c0)⟩

/-- `acospif`, for SPMD code. -/
def acosFnV (name : String) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Fn1 :=
  ⟨name, shellIR 0x3f800001#32 (argIR (acosKIR true g))⟩

/-- `acospif`, for scalar code. -/
def acosFnS (name : String) (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) : Fn1 :=
  ⟨name, shellSIR 0x33800000#32 0x0c000001#32 (argIR (acosKIR false g)) (.f32 0x3f000000)⟩

/-! ## The programs compute the models -/

/-- `g` computes `G`. -/
def PolyIs (g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32) (G : Binary32 → Binary32) : Prop :=
  ∀ {Γ : List Ty} (w : Binary32) (ρ : Env Γ),
    (g (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = G w

theorem g4IR_is (c0 c1 c2 c3 c4 : Nat) : PolyIs (g4IR c0 c1 c2 c3 c4) (g4 c0 c1 c2 c3 c4) := fun _ _ => rfl

/-- The shell with one branch computes `oddF`. -/
theorem shellIR_run {lim : BitVec 32} {K : Exp [.f32, .u32, .u32, .f32] .f32} {k : BitVec 32 → Binary32}
    (hK : ∀ (ax ux : BitVec 32) (x : Binary32),
      K.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ofAx ax) (.cons ax (.cons ux (.cons x .nil)))) = k ax)
    (name : String) (x : Binary32) :
    (⟨name, shellIR lim (signedIR K)⟩ : Fn1).run x = oddF lim k x := by
  unfold shellIR signedIR Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold oddF
  split_ifs
  · exact congrArg (fun r => sgnOr r (wordOf x)) (hK _ _ _)
  · rfl

/-- The shell with a branch for a word below `lo` too, for `lo + len = lim`. -/
theorem shellSIR_run {lo len lim : BitVec 32} {K : Exp [.f32, .u32, .u32, .f32] .f32}
    {T : Exp [.u32, .u32, .f32] .f32} {k t : BitVec 32 → Binary32}
    (hl : lo.toNat + len.toNat = lim.toNat) (hl' : lim.toNat ≤ 2 ^ 31)
    (hK : ∀ (ax ux : BitVec 32) (x : Binary32), ¬ ax.toNat < lo.toNat →
      K.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ofAx ax) (.cons ax (.cons ux (.cons x .nil)))) = k ax)
    (hT : ∀ (ax ux : BitVec 32) (x : Binary32), ax.toNat < lo.toNat →
      T.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) = sgnOr (t ax) ux)
    (name : String) (x : Binary32) :
    (⟨name, shellSIR lo len (signedIR K) T⟩ : Fn1).run x =
      oddF lim (fun ax => if ax.toNat < lo.toNat then t ax else k ax) x := by
  have hw : (wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
    rw [F32.ax_toNat]; exact Nat.mod_lt _ (by norm_num)
  have hs : ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat ↔
      ¬ (wordOf x &&& 0x7fffffff#32).toNat < lo.toNat ∧ (wordOf x &&& 0x7fffffff#32).toNat < lim.toNat := by
    rw [BitVec.toNat_sub]; have := lo.isLt; omega
  unfold shellSIR signedIR Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold oddF
  by_cases h1 : ((wordOf x &&& 0x7fffffff#32) - lo).toNat < len.toNat
  · obtain ⟨a, b⟩ := hs.1 h1
    refine (ite_eq_left h1).trans ?_
    rw [ite_eq_left b]
    exact congrArg (fun r => sgnOr r (wordOf x)) ((hK _ _ _ a).trans (ite_eq_right a).symm)
  · refine (ite_eq_right h1).trans ?_
    by_cases h2 : (wordOf x &&& 0x7fffffff#32).toNat < lo.toNat
    · refine (ite_eq_left h2).trans ?_
      rw [ite_eq_left (by omega)]
      exact (hT _ _ _ h2).trans (congrArg (fun r => sgnOr r (wordOf x)) (ite_eq_left h2).symm)
    · refine (ite_eq_right h2).trans ?_
      rw [ite_eq_right fun h => h1 (hs.2 ⟨h2, h⟩)]; rfl

private theorem asinKIR_eval {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32}
    (hg : PolyIs g G) (v : Bool) (ax ux : BitVec 32) (x : Binary32) :
    (argIR (asinKIR v g)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ofAx ax) (.cons ax (.cons ux (.cons x .nil)))) = asinK G (ofAx ax) (loB ax) (v && tinyB ax) := by
  unfold argIR asinKIR sqIR asinK argW root loB tinyB
  cases v
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, hg _ _, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, hg _ _, Bool.true_and]
    split_ifs <;> rfl

theorem asinFnV_run {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32} (hg : PolyIs g G)
    (name : String) (x : Binary32) : (asinFnV name g).run x = oddF 0x3f800001#32 (asinV G) x :=
  shellIR_run (fun ax ux x => (asinKIR_eval hg true ax ux x).trans (by rw [Bool.true_and]; rfl)) name x

theorem asinFnS_run {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32} (hg : PolyIs g G)
    (c0 : Nat) (name : String) (x : Binary32) :
    (asinFnS name c0 g).run x = oddF 0x3f800001#32 (asinS G c0) x := by
  refine (shellSIR_run (lim := 0x3f800001#32) (t := fun ax => ofAx ax * c32 c0) (by decide) (by decide)
    (fun ax ux x _ => asinKIR_eval hg false ax ux x) (fun _ _ _ _ => rfl) name x).trans ?_
  refine congrArg (fun k => oddF 0x3f800001#32 k x) (funext fun ax => ?_)
  unfold asinS
  rw [Bool.false_and]

private theorem acosKIR_eval {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32}
    (hg : PolyIs g G) (v : Bool) (ax ux : BitVec 32) (x : Binary32) :
    (argIR (acosKIR v g)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ofAx ax) (.cons ax (.cons ux (.cons x .nil)))) =
        acosK G (ofAx ax) x (loB ax) (v && tinyB ax) (decide ((0x7fffffff#32).toNat < ux.toNat)) := by
  unfold argIR acosKIR sqIR acosK argW root loB tinyB
  cases v
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, hg _ _, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, hg _ _, Bool.true_and]
    split_ifs <;> rfl

theorem acosFnV_run {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32} (hg : PolyIs g G)
    (name : String) (x : Binary32) : (acosFnV name g).run x = acosF G true x := by
  unfold acosFnV shellIR Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold acosF
  dsimp only
  split_ifs with h h'
  · exact absurd h' (by simp)
  · exact acosKIR_eval hg true _ _ _
  · rfl

theorem acosFnS_run {g : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} {G : Binary32 → Binary32} (hg : PolyIs g G)
    (name : String) (x : Binary32) : (acosFnS name g).run x = acosF G false x := by
  have hw : (wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
    rw [F32.ax_toNat]; exact Nat.mod_lt _ (by norm_num)
  have hs : ((wordOf x &&& 0x7fffffff#32) - 0x33800000#32).toNat < (0x0c000001#32).toNat ↔
      ¬ (wordOf x &&& 0x7fffffff#32).toNat < 0x33800000 ∧ (wordOf x &&& 0x7fffffff#32).toNat < 0x3f800001 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  unfold acosFnS shellSIR Fn1.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold acosF
  dsimp only
  simp only [Bool.not_false, Bool.true_and]
  by_cases h1 : ((wordOf x &&& 0x7fffffff#32) - 0x33800000#32).toNat < (0x0c000001#32).toNat
  · obtain ⟨a, b⟩ := hs.1 h1
    refine (ite_eq_left h1).trans ?_
    rw [ite_eq_left (show _ < (0x3f800001#32).toNat from b), ite_eq_right (by rw [decide_eq_true_iff]; exact a)]
    exact acosKIR_eval hg false _ _ _
  · refine (ite_eq_right h1).trans ?_
    by_cases h2 : (wordOf x &&& 0x7fffffff#32).toNat < 0x33800000
    · refine (ite_eq_left h2).trans ?_
      rw [ite_eq_left (show _ < (0x3f800001#32).toNat from lt_trans h2 (by decide)), ite_eq_left (by rw [decide_eq_true_iff]; exact h2)]; rfl
    · refine (ite_eq_right h2).trans ?_
      rw [ite_eq_right (show ¬ _ < (0x3f800001#32).toNat from fun h => h1 (hs.2 ⟨h2, h⟩))]; rfl

end Mathri.Atanpi.Arc32
