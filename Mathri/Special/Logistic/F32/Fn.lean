/-
The binary32 `logistic`, `log1pexp` and `logit` as MathriIR programs and their Lean models
(`logistic`'s in every rounding mode, the others in round-to-nearest), around a binary64 `e^x` (`E`)
and `log(1 + x)` (`L`) as C functions of their own.
`logistic` tests the word of `|x|` once for its main range and clamps at `18` with a select; outside
it, both arms are computed; `logit` chooses its quotient's operands with selects. `E` need only be
within `15/4·2^-53` on `|y| ≤ 690` for `logistic` (`ExpRelW`), within one ulp for `log1pexp`
(`ExpRel`), and `L` within `5.2u` (`L1pRel`).
Each computes one binary64 `v` in the cell of the 25-bit grid that holds the exact value, and
returns its rounding (`_cr`) or its ends (`_in`), with `y = (double)x`:

    logistic:  2^-15 ≤ |y| < 104         1/(1 + E(-min(y, 18)))         (or a listed exception)
               0 < |y| < 2^-15           (1/2 + m/4) ∓ 2^-52 towards 1/2,
                                          m = y, at least 2^-38 in magnitude
               |y| ≥ 104                  2^-200 below, 1 - 2^-40 above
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
/-- `±2^-38`; `1/2 + 2^-40`, `1/2 - 2^-40`, `1 - 2^-40`, `2^-200`. -/
def wP38 : Nat := 0x3d90000000000000
def wM38 : Nat := 0xbd90000000000000
def wHalfP : Nat := 0x3fe0000000002000
def wHalfM : Nat := 0x3fdfffffffffc000
def wOneM : Nat := 0x3fefffffffffe000
def wTiny : Nat := 0x3370000000000000

/-! ## The models -/

/-- The word of `|x|` is that of a number in `[2^-15, 104)`. -/
def lgMain (ux : BitVec 32) : Bool :=
  decide (((ux &&& 0x7fffffff#32) - 0x38000000#32).toNat < (0x42d00000#32 - 0x38000000#32).toNat)

/-- `y`, at most `18`. -/
def lgClamp (y : Binary64) : Binary64 := if decide (y < f64w w18) then y else f64w w18

/-- `logistic` outside the main range, for a finite nonzero `x`. -/
def lgEdge (md : Mode) (ux : BitVec 32) (y : Binary64) : Binary64 :=
  let m := if decide (y < f64w 0) then (if decide (f64w wM38 < y) then f64w wM38 else y)
    else (if decide (y < f64w wP38) then f64w wP38 else y)
  let p := ExecFloat.Binary.add (f64w wHalf) (ExecFloat.Binary.mul (f64w wQuarter) m md) md
  let lin := if decide (y < f64w 0) then ExecFloat.Binary.add p (f64w wP52) md
    else ExecFloat.Binary.sub p (f64w wP52) md
  let big := if decide (y < f64w 0) then f64w wTiny else f64w wOneM
  if decide ((ux &&& 0x7fffffff#32).toNat < (0x38000000#32).toNat) then lin else big

/-- The binary64 of `logistic` for the word `ux` of `x` and `y = x`, in the mode `md`. -/
def lgV (md : Mode) (E : Binary64 → Binary64) (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) :
    Binary64 :=
  if lgMain ux then pick X ux (lgQM md E (lgClamp y)) else lgEdge md ux y

/-- `logistic`, with the output `out` on the binary64 and `c` on a constant word. -/
def lgG {β : Type} (md : Mode) (E : Binary64 → Binary64) (X : List (Nat × Nat)) (out : Binary64 → β)
    (c : BitVec 32 → β) (x : Binary32) : β :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if lgMain ux then out (pick X ux (lgQM md E (lgClamp (extM md x))))
  else if decide ((ax - 1#32).toNat < (0x7f7fffff#32).toNat) then out (lgEdge md ux (extM md x))
  else if decide (ax = 0#32) then c 0x3f000000#32
  else if decide ((0x7f800000#32).toNat < ax.toNat) then c 0x7fc00000#32
  else if decide (ux.toNat < (0x80000000#32).toNat) then c 0x3f800000#32
  else c 0#32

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

/-- `spQ`, in the context `[y, …]`. -/
def spQIR (E L : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 := call1 L.name .hot L.body (call1 E.name .hot E.body (v# 0))

/-- `ltQ`, in the context `[y, …]`: the quotient's operands are selects (the side of `1/2` is
unpredictable), and there is one logarithm. -/
def ltQIR (L : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "|logit y| = log(1 + n/d): n/d = (1 - 2y)/y below 1/2, (2y - 1)/(1 - y) above.") <|
  -- y2: [y2, y]; a: [a, y2, y]; b: [b, a, y2, y]; c: [c, b, a, y2, y]
  .let_ "y2" (.add64 (v# 0) (v# 0))
  (.let_ "a" (.sub64 (.f64 0x3ff0000000000000) (v# 0))
  (.let_ "b" (.sub64 (v# 1) (.f64 0x3ff0000000000000))
  (.let_ "c" (.sub64 (.f64 0x3ff0000000000000) (v# 3))
  -- n: [n, c, b, a, y2, y]; d: [d, n, …]
  (.let_ "n" (.ite (.lt64 (v# 4) (.f64 0x3fe0000000000000)) (v# 2) (v# 1))
  (.let_ "d" (.ite (.lt64 (v# 5) (.f64 0x3fe0000000000000)) (v# 5) (v# 1))
  (call1 L.name .hot L.body (.div64 (v# 1) (v# 0))))))))

/-- `lgEdge`, in the context `[ux, y, x]`. -/
def lgEdgeIR : Exp [.u32, .f64, .f32] .f64 :=
  .note (.rem "|x| < 2^-15: 1/2 + x/4, moved 2^-52 towards 1/2; |x| >= 104: next to 0 or 1.") <|
  -- Both arms of every choice are computed: the sign and the range are unpredictable.
  -- lo: [lo, ux, y, x]; hi: [hi, lo, …]
  .let_ "lo" (.ite (.lt64 (.f64 wM38) (v# 1)) (.f64 wM38) (v# 1))
  (.let_ "hi" (.ite (.lt64 (v# 2) (.f64 wP38)) (.f64 wP38) (v# 2))
  -- m: [m, hi, lo, ux, y, x]
  (.let_ "m" (.ite (.lt64 (v# 3) (.f64 0)) (v# 1) (v# 0))
  -- h: [h, m, hi, lo, ux, y, x]
  (.let_ "h" (.add64 (.f64 wHalf) (.mul64 (.f64 wQuarter) (v# 0)))
  (.let_ "up" (.add64 (v# 0) (.f64 wP52))
  (.let_ "down" (.sub64 (v# 1) (.f64 wP52))
  -- lin: [lin, down, up, h, m, hi, lo, ux, y, x]
  (.let_ "lin" (.ite (.lt64 (v# 7) (.f64 0)) (v# 1) (v# 0))
  -- big: [big, lin, down, up, h, m, hi, lo, ux, y, x]
  (.let_ "big" (.ite (.lt64 (v# 8) (.f64 0)) (.f64 wTiny) (.f64 wOneM))
  (.ite (.ult (.and (v# 8) (.word 0x7fffffff#32)) (.word 0x38000000#32)) (v# 1) (v# 0)))))))))

/-- `lgG`, in the context `[x]`. -/
def lgIR (E : Fn1D) (X : List (Nat × Nat)) (H : ExHash) {t : Ty} (out : Exp [.f64, .u32, .f64, .f32] t)
    (c : BitVec 32 → Exp [.u32, .f64, .f32] t) : Exp [.f32] t :=
  -- y: [y, x]; ux: [ux, y, x]
  .let_ "y" (.ext (v# 0))
  (.let_ "" (.bits (v# 1))
  (.note (.rem "2^-15 <= |x| < 104: 1/(1 + exp(-min(x, 18))), or the value listed for x.") <|
  .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x38000000#32))
      (.word (0x42d00000#32 - 0x38000000#32))) true)
    (.let_ "" (pickIR H X (.div64 (.f64 0x3ff0000000000000) (.add64 (.f64 0x3ff0000000000000)
        (call1 E.name .hot E.body (.neg64 (.ite (.lt64 (v# 1) (.f64 w18)) (v# 1) (.f64 w18)))))))
      out)
  (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
      (.word 0x7f7fffff#32)) true)
    (.let_ "" lgEdgeIR out)
  (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (c 0x3f000000#32)
  (.ite (.ult (.word 0x7f800000#32) (.and (v# 0) (.word 0x7fffffff#32))) (c 0x7fc00000#32)
  (.ite (.ult (v# 0) (.word 0x80000000#32)) (c 0x3f800000#32) (c 0#32)))))))

/-- `spG`, in the context `[x]`. -/
def spIR (E L : Fn1D) (X : List (Nat × Nat)) (H : ExHash) {t : Ty}
    (out : Exp [.f64, .u32, .f64, .f32] t) (c : BitVec 32 → Exp [.u32, .f64, .f32] t)
    (big : Exp [.u32, .f64, .f32] t) : Exp [.f32] t :=
  .let_ "" (.ext (v# 0))
  (.let_ "" (.bits (v# 1))
  (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.ite (.lt64 (v# 1) (.f64 w24))
      (.let_ "" (.ite (.lt64 (.f64 wM104) (v# 1))
          (pickIR H X (.let_ "v" (v# 1) (spQIR E L)))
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
        (.let_ "z" (pickIR H X (.let_ "v" (v# 1) (ltQIR L)))
          (.let_ "n" (.neg64 (v# 0)) (.ite (.lt64 (v# 3) (.f64 wHalf)) (v# 0) (v# 1))))
        out))
  (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.flag .divByZero (v# 2) (c 0xff800000#32))
  (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.flag .divByZero (.f32 0) (c 0x7f800000#32))
  (.ite (.ult (.word 0x7f800000#32) (.and (v# 0) (.word 0x7fffffff#32))) (c 0x7fc00000#32)
    (.flag .invalid (v# 2) (c 0x7fc00000#32)))))))

/-! ## They agree -/

theorem spQIR_eval (E L : Fn1D) {Γ : List Ty} (y : Binary64) (ρ : Env Γ) :
    (spQIR E L).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y ρ) =
      spQ E.run L.run y := by
  simp only [spQIR, Exp.evalM, call1_eval, body_eval, Env.get]
  rfl

theorem ltQIR_eval (L : Fn1D) {Γ : List Ty} (y : Binary64) (ρ : Env Γ) :
    (ltQIR L).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y ρ) =
      ltQ L.run y := by
  simp only [ltQIR, Exp.evalM, call1_eval, body_eval, Env.get, decide_eq_true_eq]
  unfold ltQ
  change L.run _ = _
  by_cases h : y < f64w wHalf
  · have h' : y < ExecFloat.Binary.ofNatBits 0x3fe0000000000000 := h
    simp only [h', ite_true]
    rfl
  · have h' : ¬ y < ExecFloat.Binary.ofNatBits 0x3fe0000000000000 := h
    simp only [h', ite_false]
    rfl

theorem lgEdgeIR_eval (md : Mode) (ux : BitVec 32) (y : Binary64) (x : Binary32) :
    lgEdgeIR.evalM md (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons y (.cons x .nil))) =
      lgEdge md ux y := by
  simp only [lgEdgeIR, Exp.evalM, Env.get]
  rfl

section
variable {t : Ty} {out : Exp [.f64, .u32, .f64, .f32] t} {c : BitVec 32 → Exp [.u32, .f64, .f32] t}
  {outF : Binary64 → t.denote} {cF : BitVec 32 → t.denote} {X : List (Nat × Nat)} {H : ExHash}

theorem lgIR_eval (md : Mode) (E : Fn1D) (hok : cpHashOK H X = true)
    (hout : ∀ v ρ, out.evalM md (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = outF v)
    (hc : ∀ w ρ, (c w).evalM md (fun w => ExecFloat.Binary.ofNatBits w) ρ = cF w) (x : Binary32) :
    (lgIR E X H out c).evalM md (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lgG md (E.runM md) X outF cF x := by
  have hE : ∀ {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ),
      (call1 E.name .hot E.body a).evalM md (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        E.runM md (a.evalM md (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun _ _ => rfl
  simp only [lgIR, Exp.evalM, hout, hc, pickIR_evalM md hok, hE, lgEdgeIR_eval, Env.get]
  rfl

theorem spIR_eval (E L : Fn1D) (hok : cpHashOK H X = true) {big : Exp [.u32, .f64, .f32] t}
    {bigF : BitVec 32 → t.denote}
    (hout : ∀ v ρ, out.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = outF v)
    (hc : ∀ w ρ, (c w).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = cF w)
    (hbig : ∀ ux ρ, big.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) = bigF ux)
    (x : Binary32) :
    (spIR E L X H out c big).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      spG E.run L.run X outF cF bigF x := by
  simp only [spIR, Exp.evalM, hout, hc, hbig, pickIR_evalM .nearest hok, spQIR_eval,
    Env.get]
  rfl

theorem ltIR_eval (L : Fn1D) (hok : cpHashOK H X = true)
    (hout : ∀ v ρ, out.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = outF v)
    (hc : ∀ w ρ, (c w).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = cF w) (x : Binary32) :
    (ltIR L X H out c).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ltG L.run X outF cF x := by
  simp only [ltIR, Exp.evalM, hout, hc, pickIR_evalM .nearest hok, ltQIR_eval, Env.get,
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

theorem posEndsIR_eval (md : Mode) {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    posEndsIR.evalM md (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) =
      posEnds md v := by
  unfold posEndsIR posEnds
  simp only [Exp.evalM, Env.get, endsWIR, endsW, tail2IR_evalM]

variable {X : List (Nat × Nat)} {H : ExHash}

theorem logisticCRFn_runM (md : Mode) (E : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (logisticCRFn E X H name).runM md = lgG md (E.runM md) X (rndM md) cF32 := by
  funext x
  exact lgIR_eval md E h (fun _ _ => rfl) (fun _ _ => rfl) x

theorem logisticInFn_runM (md : Mode) (E : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (logisticInFn E X H name).runM md = fun x => ((lgG md (E.runM md) X (posEnds md) cEnds x).1,
      (lgG md (E.runM md) X (posEnds md) cEnds x).2.1) := by
  funext x
  unfold Fn1I.runM logisticInFn
  have h1 := lgIR_eval (out := posEndsIR) (c := fun w => endsWIR w w) (outF := posEnds md)
    (cF := cEnds) md E h (fun v ρ => posEndsIR_eval md v ρ) (fun _ _ => rfl) x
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
    (cF := cEnds) (big := nextInIR) (bigF := nextIn) E L h
    (fun v ρ => posEndsIR_eval .nearest v ρ) (fun _ _ => rfl) (fun _ _ => rfl) x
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
