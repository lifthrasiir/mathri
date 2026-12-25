/-
The binary32 `logistic`, `log1pexp` and `logit` as MathriIR programs and their Lean models, in
round-to-nearest, around a binary64 `e^x` (`E`) and `log(1 + x)` (`L`) as C functions of their own.
Each computes one binary64 `v` in the cell of the 25-bit grid that holds the exact value, and
returns its rounding (`_cr`) or its ends (`_in`), with `y = (double)x`:

    logistic:  -104 < y < 18, 2^-15 ≤ |y|   1/(1 + E(-y))          (or a listed exception)
               2^-24 ≤ |y| < 2^-15 (and y = -2^-15)          (1/2 + y/4) ∓ 2^-52    towards 1/2
               0 < |y| < 2^-24              1/2 ± 2^-40
               y ≤ -104, y ≥ 18             2^-200, 1 - 2^-40
    log1pexp:  y ≤ -104                     2^-200
               -104 < y < 24                L(E(y))                (or a listed exception)
               y ≥ 24                       x, or the ends x and the next binary32
    logit:     0 < y < 1, y ≠ 1/2           ±L(|1 - 2y|/min(y, 1 - y))  (or a listed exception)

The programs are written once for both outputs (`out` on `v`, `c` on a constant word).
-/
module

public import Mathri.Special.Logistic.F64.Kernel
public import Mathri.Special.Logistic.F32.Pick
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM)

/-! ## The constants -/

def wM104 : Nat := 0xc05a000000000000
def w18 : Nat := 0x4032000000000000
def w24 : Nat := 0x4038000000000000
def wP15 : Nat := 0x3f00000000000000
def wM15 : Nat := 0xbf00000000000000
def wP24 : Nat := 0x3e70000000000000
def wM24 : Nat := 0xbe70000000000000
def wQuarter : Nat := 0x3fd0000000000000
def wHalf : Nat := 0x3fe0000000000000
def wP52 : Nat := 0x3cb0000000000000
/-- `1/2 + 2^-40`, `1/2 - 2^-40`, `1 - 2^-40`, `2^-200`. -/
def wHalfP : Nat := 0x3fe0000000002000
def wHalfM : Nat := 0x3fdfffffffffc000
def wOneM : Nat := 0x3fefffffffffe000
def wTiny : Nat := 0x3370000000000000

/-! ## The models -/

/-- Whether `y` is in the main range of `logistic`: `-104 < y < -2^-15` or `2^-15 ≤ y < 18`. -/
def lgMain (y : Binary64) : Bool :=
  if decide (y < f64w 0) then
    (if decide (y < f64w wM15) then decide (f64w wM104 < y) else false)
  else (if decide (y < f64w wP15) then false else decide (y < f64w w18))

/-- `logistic` outside the main range. -/
def lgEdge (y : Binary64) : Binary64 :=
  if decide (y < f64w 0) then
    if decide (y < f64w wM15) then f64w wTiny
    else if decide (f64w wM24 < y) then f64w wHalfM
    else (f64w wHalf + f64w wQuarter * y) + f64w wP52
  else
    if decide (y < f64w wP24) then f64w wHalfP
    else if decide (y < f64w wP15) then (f64w wHalf + f64w wQuarter * y) - f64w wP52
    else f64w wOneM

/-- The binary64 of `logistic` for the word `ux` of `x` and `y = x`. -/
def lgV (E : Binary64 → Binary64) (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) : Binary64 :=
  if lgMain y then pick X ux (lgQ E y) else lgEdge y

/-- `logistic`, with the output `out` on the binary64 and `c` on a constant word. -/
def lgG {β : Type} (E : Binary64 → Binary64) (X : List (Nat × Nat)) (out : Binary64 → β)
    (c : BitVec 32 → β) (x : Binary32) : β :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if decide (ax.toNat < (0x7f800000#32).toNat) then
    (if decide (ax = 0#32) then c 0x3f000000#32 else out (lgV E X ux (extF x)))
  else if decide (ux = 0x7f800000#32) then c 0x3f800000#32
  else if decide (ux = 0xff800000#32) then c 0#32
  else c 0x7fc00000#32

/-- The binary64 of `log1pexp` below `24`. -/
def spV (E L : Binary64 → Binary64) (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) :
    Binary64 :=
  if decide (f64w wM104 < y) then pick X ux (spQ E L y) else f64w wTiny

/-- `log1pexp`, with `big` for `x ≥ 24`. -/
def spG {β : Type} (E L : Binary64 → Binary64) (X : List (Nat × Nat)) (out : Binary64 → β)
    (c : BitVec 32 → β) (big : BitVec 32 → β) (x : Binary32) : β :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if decide (ax.toNat < (0x7f800000#32).toNat) then
    (if decide (extF x < f64w w24) then out (spV E L X ux (extF x)) else big ux)
  else if decide (ux = 0x7f800000#32) then c 0x7f800000#32
  else if decide (ux = 0xff800000#32) then c 0#32
  else c 0x7fc00000#32

/-- The binary64 of `logit`, with its sign. -/
def ltV (L : Binary64 → Binary64) (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) : Binary64 :=
  let z := pick X ux (ltQ L y)
  let n := -z
  if decide (y < f64w wHalf) then n else z

/-- `logit`. -/
def ltG {β : Type} (L : Binary64 → Binary64) (X : List (Nat × Nat)) (out : Binary64 → β)
    (c : BitVec 32 → β) (x : Binary32) : β :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if decide ((ux - 1#32).toNat < (0x3f7fffff#32).toNat) then
    (if decide (ux = 0x3f000000#32) then c 0#32 else out (ltV L X ux (extF x)))
  else if decide (ux &&& 0x7fffffff#32 = 0#32) then c 0xff800000#32
  else if decide (ux = 0x3f800000#32) then c 0x7f800000#32
  else c 0x7fc00000#32

/-! ## The programs -/

/-- A C function `name` of one binary64, applied to `a`. -/
def call1 (name : String) (h : Inline) (k : Exp [.f64] .f64) {Γ : List Ty} (a : Exp Γ .f64) :
    Exp Γ .f64 :=
  .call (ps := [.f64]) name h k (.tcons a .tnil)

theorem call1_eval (name : String) (h : Inline) (k : Exp [.f64] .f64) {Γ : List Ty}
    (a : Exp Γ .f64) (ρ : Env Γ) :
    (call1 name h k a).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      k.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (a.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil) := rfl

/-- The same, for a program run as `f.run`. -/
theorem body_eval (f : Fn1D) (y : Binary64) :
    f.body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) = f.run y :=
  Fn1D.runM_nearest f y

/-- `lgQ`, in the context `[y]`. -/
def lgQIR (e : String) (E : Fn1D) : Exp [.f64] .f64 :=
  .div64 (.f64 0x3ff0000000000000) (.add64 (.f64 0x3ff0000000000000) (call1 e .hot E.body (.neg64 (v# 0))))

/-- `spQ`, in the context `[y]`. -/
def spQIR (e l : String) (E L : Fn1D) : Exp [.f64] .f64 := call1 l .hot L.body (call1 e .hot E.body (v# 0))

/-- `ltQ`, in the context `[y]`: the quotient's operands are chosen, and there is one logarithm. -/
def ltQIR (l : String) (L : Fn1D) : Exp [.f64] .f64 :=
  -- y2: [y2, y]
  .let_ "y2" (.add64 (v# 0) (v# 0))
  (.ite (.lt64 (v# 1) (.f64 0x3fe0000000000000))
    (call1 l .hot L.body (.div64 (.sub64 (.f64 0x3ff0000000000000) (v# 0)) (v# 1)))
    (call1 l .hot L.body (.div64 (.sub64 (v# 0) (.f64 0x3ff0000000000000))
      (.sub64 (.f64 0x3ff0000000000000) (v# 1)))))

/-- `lgMain`, on `y` in `v# 1`. -/
def lgMainIR : Exp [.u32, .f64, .f32] .bool :=
  .ite (.lt64 (v# 1) (.f64 0))
    (.ite (.lt64 (v# 1) (.f64 wM15)) (.lt64 (.f64 wM104) (v# 1)) (.bconst false))
    (.ite (.lt64 (v# 1) (.f64 wP15)) (.bconst false) (.lt64 (v# 1) (.f64 w18)))

/-- `lgEdge`, in the context `[y]`. -/
def lgEdgeIR : Exp [.f64] .f64 :=
  .ite (.lt64 (v# 0) (.f64 0))
    (.ite (.lt64 (v# 0) (.f64 wM15)) (.f64 wTiny)
      (.ite (.lt64 (.f64 wM24) (v# 0)) (.f64 wHalfM)
        (.add64 (.add64 (.f64 wHalf) (.mul64 (.f64 wQuarter) (v# 0))) (.f64 wP52))))
    (.ite (.lt64 (v# 0) (.f64 wP24)) (.f64 wHalfP)
      (.ite (.lt64 (v# 0) (.f64 wP15))
        (.sub64 (.add64 (.f64 wHalf) (.mul64 (.f64 wQuarter) (v# 0))) (.f64 wP52))
        (.f64 wOneM)))

/-- `lgG`, in the context `[x]`. -/
def lgIR (E : Fn1D) (X : List (Nat × Nat)) (H : ExHash) {t : Ty} (out : Exp [.f64, .u32, .f64, .f32] t)
    (c : BitVec 32 → Exp [.u32, .f64, .f32] t) : Exp [.f32] t :=
  -- y: [y, x]; ux: [ux, y, x]
  .let_ "y" (.ext (v# 0))
  (.let_ "" (.bits (v# 1))
  (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (c 0x3f000000#32)
      (.let_ "" (.ite (.expect lgMainIR true)
          (pickIR H X (call1 "logisticf_ker" .hot (lgQIR "logistic_exp" E) (v# 1)))
          (call1 "logisticf_edge" .cold lgEdgeIR (v# 1)))
        out))
  (.ite (.eq (v# 0) (.word 0x7f800000#32)) (c 0x3f800000#32)
  (.ite (.eq (v# 0) (.word 0xff800000#32)) (c 0#32) (c 0x7fc00000#32)))))

/-- `spG`, in the context `[x]`. -/
def spIR (E L : Fn1D) (X : List (Nat × Nat)) (H : ExHash) {t : Ty}
    (out : Exp [.f64, .u32, .f64, .f32] t) (c : BitVec 32 → Exp [.u32, .f64, .f32] t)
    (big : Exp [.u32, .f64, .f32] t) : Exp [.f32] t :=
  .let_ "" (.ext (v# 0))
  (.let_ "" (.bits (v# 1))
  (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.ite (.lt64 (v# 1) (.f64 w24))
      (.let_ "" (.ite (.lt64 (.f64 wM104) (v# 1))
          (pickIR H X (call1 "log1pexpf_ker" .hot
            (spQIR "logistic_exp" "logistic_log1p" E L) (v# 1)))
          (.f64 wTiny))
        out)
      big)
  (.ite (.eq (v# 0) (.word 0x7f800000#32)) (c 0x7f800000#32)
  (.ite (.eq (v# 0) (.word 0xff800000#32)) (c 0#32) (c 0x7fc00000#32)))))

/-- `ltG`, in the context `[x]`. -/
def ltIR (L : Fn1D) (X : List (Nat × Nat)) (H : ExHash) {t : Ty}
    (out : Exp [.f64, .u32, .f64, .f32] t) (c : BitVec 32 → Exp [.u32, .f64, .f32] t) : Exp [.f32] t :=
  .let_ "y" (.ext (v# 0))
  (.let_ "ux" (.bits (v# 1))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x3f7fffff#32)) true)
    (.ite (.eq (v# 0) (.word 0x3f000000#32)) (c 0#32)
      (.let_ "z"
        -- z: [z, ux, y, x]; n: [n, z, ux, y, x]
        (.let_ "z" (pickIR H X (call1 "logitf_ker" .hot (ltQIR "logistic_log1p" L) (v# 1)))
          (.let_ "n" (.neg64 (v# 0)) (.ite (.lt64 (v# 3) (.f64 wHalf)) (v# 0) (v# 1))))
        out))
  (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.flag .divByZero (v# 2) (c 0xff800000#32))
  (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.flag .divByZero (.f32 0) (c 0x7f800000#32))
  (.ite (.ult (.word 0x7f800000#32) (.and (v# 0) (.word 0x7fffffff#32))) (c 0x7fc00000#32)
    (.flag .invalid (v# 2) (c 0x7fc00000#32)))))))

/-! ## They agree -/

theorem lgQIR_eval (e : String) (E : Fn1D) (y : Binary64) :
    (lgQIR e E).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) =
      lgQ E.run y := by
  simp only [lgQIR, Exp.evalM, call1_eval, body_eval, Env.get]
  rfl

theorem spQIR_eval (e l : String) (E L : Fn1D) (y : Binary64) :
    (spQIR e l E L).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) =
      spQ E.run L.run y := by
  simp only [spQIR, Exp.evalM, call1_eval, body_eval, Env.get]
  rfl

theorem ltQIR_eval (l : String) (L : Fn1D) (y : Binary64) :
    (ltQIR l L).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) =
      ltQ L.run y := by
  simp only [ltQIR, Exp.evalM, call1_eval, body_eval, Env.get]
  rfl

theorem lgEdgeIR_eval (y : Binary64) :
    lgEdgeIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) = lgEdge y := by
  simp only [lgEdgeIR, Exp.evalM, Env.get]
  rfl

theorem lgMainIR_eval (ux : BitVec 32) (y : Binary64) (x : Binary32) :
    lgMainIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons y (.cons x .nil))) =
      lgMain y := by
  simp only [lgMainIR, Exp.evalM, Env.get]
  rfl

section
variable {t : Ty} {out : Exp [.f64, .u32, .f64, .f32] t} {c : BitVec 32 → Exp [.u32, .f64, .f32] t}
  {outF : Binary64 → t.denote} {cF : BitVec 32 → t.denote} {X : List (Nat × Nat)} {H : ExHash}

theorem lgIR_eval (E : Fn1D) (hok : cpHashOK H X = true)
    (hout : ∀ v ρ, out.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = outF v)
    (hc : ∀ w ρ, (c w).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = cF w) (x : Binary32) :
    (lgIR E X H out c).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lgG E.run X outF cF x := by
  simp only [lgIR, Exp.evalM, hout, hc, pickIR_evalM .nearest hok, call1_eval, lgQIR_eval,
    lgEdgeIR_eval, Env.get, lgMainIR_eval]
  rfl

theorem spIR_eval (E L : Fn1D) (hok : cpHashOK H X = true) {big : Exp [.u32, .f64, .f32] t}
    {bigF : BitVec 32 → t.denote}
    (hout : ∀ v ρ, out.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = outF v)
    (hc : ∀ w ρ, (c w).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = cF w)
    (hbig : ∀ ux ρ, big.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) = bigF ux)
    (x : Binary32) :
    (spIR E L X H out c big).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      spG E.run L.run X outF cF bigF x := by
  simp only [spIR, Exp.evalM, hout, hc, hbig, pickIR_evalM .nearest hok, call1_eval, spQIR_eval,
    Env.get]
  rfl

theorem ltIR_eval (L : Fn1D) (hok : cpHashOK H X = true)
    (hout : ∀ v ρ, out.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = outF v)
    (hc : ∀ w ρ, (c w).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = cF w) (x : Binary32) :
    (ltIR L X H out c).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ltG L.run X outF cF x := by
  simp only [ltIR, Exp.evalM, hout, hc, pickIR_evalM .nearest hok, call1_eval, ltQIR_eval, Env.get,
    ite_self]
  rfl
end

/-! ## The functions -/

/-- `rnd` and a constant, the outputs of `_cr`. -/
def outCR : Exp [.f64, .u32, .f64, .f32] .f32 := .rnd (v# 0)
def cCR (w : BitVec 32) : Exp [.u32, .f64, .f32] .f32 := .ofBits (.word w)
/-- The model of `cCR`. -/
def cF32 (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat
/-- `[x, next x]` on the word of `x`. -/
def nextIn (ux : BitVec 32) : Ends32 :=
  (ExecFloat.Binary.ofNatBits ux.toNat, ExecFloat.Binary.ofNatBits (ux + 1#32).toNat, ())
def nextInIR : Exp [.u32, .f64, .f32] (.tup [.f32, .f32]) :=
  .tcons (.ofBits (v# 0)) (.tcons (.ofBits (.iadd (v# 0) (.word 1#32))) .tnil)
/-- `[w, w]`. -/
def cEnds (w : BitVec 32) : Ends32 := endsW w w

def logisticCRFn (E : Fn1D) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, lgIR E X H outCR cCR⟩
def logisticInFn (E : Fn1D) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, lgIR E X H posEndsIR (fun w => endsWIR w w)⟩
def log1pexpCRFn (E L : Fn1D) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, spIR E L X H outCR cCR (.ofBits (v# 0))⟩
def log1pexpInFn (E L : Fn1D) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, spIR E L X H posEndsIR (fun w => endsWIR w w) nextInIR⟩
def logitCRFn (L : Fn1D) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, ltIR L X H outCR cCR⟩
def logitInFn (L : Fn1D) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, ltIR L X H tail2IR (fun w => endsWIR w w)⟩

theorem posEndsIR_eval {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    posEndsIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) =
      posEnds .nearest v := by
  unfold posEndsIR posEnds
  simp only [Exp.evalM, Env.get, endsWIR, endsW, tail2IR_evalM]

variable {X : List (Nat × Nat)} {H : ExHash}

theorem logisticCRFn_run (E : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (logisticCRFn E X H name).run = lgG E.run X (rndM .nearest) cF32 := by
  funext x; rw [← Fn1.runM_nearest]
  exact lgIR_eval E h (fun _ _ => rfl) (fun _ _ => rfl) x

theorem logisticInFn_run (E : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (logisticInFn E X H name).run = fun x => ((lgG E.run X (posEnds .nearest) cEnds x).1,
      (lgG E.run X (posEnds .nearest) cEnds x).2.1) := by
  rw [← Fn1I.runM_nearest]; funext x
  unfold Fn1I.runM logisticInFn
  have h1 := lgIR_eval (out := posEndsIR) (c := fun w => endsWIR w w) (outF := posEnds .nearest)
    (cF := cEnds) E h (fun v ρ => posEndsIR_eval v ρ) (fun _ _ => rfl) x
  simp only [h1]

theorem log1pexpCRFn_run (E L : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (log1pexpCRFn E L X H name).run = spG E.run L.run X (rndM .nearest) cF32 cF32 := by
  funext x; rw [← Fn1.runM_nearest]
  exact spIR_eval E L h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) x

theorem log1pexpInFn_run (E L : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (log1pexpInFn E L X H name).run = fun x =>
      ((spG E.run L.run X (posEnds .nearest) cEnds nextIn x).1,
        (spG E.run L.run X (posEnds .nearest) cEnds nextIn x).2.1) := by
  rw [← Fn1I.runM_nearest]; funext x
  unfold Fn1I.runM log1pexpInFn
  have h1 := spIR_eval (out := posEndsIR) (c := fun w => endsWIR w w) (outF := posEnds .nearest)
    (cF := cEnds) (big := nextInIR) (bigF := nextIn) E L h (fun v ρ => posEndsIR_eval v ρ) (fun _ _ => rfl) (fun _ _ => rfl) x
  simp only [h1]

theorem logitCRFn_run (L : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (logitCRFn L X H name).run = ltG L.run X (rndM .nearest) cF32 := by
  funext x; rw [← Fn1.runM_nearest]
  exact ltIR_eval L h (fun _ _ => rfl) (fun _ _ => rfl) x

theorem logitInFn_run (L : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (logitInFn L X H name).run = fun x => ((ltG L.run X (tail2FM .nearest) cEnds x).1,
      (ltG L.run X (tail2FM .nearest) cEnds x).2.1) := by
  rw [← Fn1I.runM_nearest]; funext x
  unfold Fn1I.runM logitInFn
  have h1 := ltIR_eval (out := tail2IR) (c := fun w => endsWIR w w) (outF := tail2FM .nearest)
    (cF := cEnds) L h (fun v ρ => tail2IR_evalM _ _ v ρ) (fun _ _ => rfl) x
  simp only [h1]

end Mathri.Special.Logistic
