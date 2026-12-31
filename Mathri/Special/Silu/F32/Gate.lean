/-
The programs of `siluf` and `geluf`, and their Lean models in the rounding mode `m`, around a core
`C ≈ S(x)`, where the function is `x·S(x)` with `0 < S < 1`; every operation rounds in the caller's
mode, in binary64 up to the last one. With `a = |x|`:

    a < 2^-26:                S = 1/2 ± 2^-28 with the sign of `x`
    0 < x < B, -E < x < 0:    S = C(x)
    x ≥ B:                    S = 1 - 2^-28
    x ≤ -E:                   S = 2^-400
    y = x·S

`gateY` is `y`. The correctly rounded program (`gateF`) returns `rnd(y)`, or that of the binary64
listed for the word of `x` among the exceptions (`Mathri.CellPoly.cpExc`, by a perfect hash). The
interval program (`gateInF`) takes the ends of the same binary64: `[+0, 2^-149]` or `[-2^-149, -0]`
below `2^-149`, where the cells of the 25-bit grid do not apply, and otherwise
`Mathri.F32.tail2FM`, one comparison and two selects. `+∞ → +∞`, `-∞ → -0`, NaN → NaN.
-/
module

public import Mathri.Erfc.F32.IN.CellFn

@[expose] public section

namespace Mathri.Special.Silu

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM)
open Mathri.Erfc (erfcZ erfcZIR erfcZIR_evalM w149)

/-- `2^-26`, as a binary32 word. -/
def wLo : Nat := 0x32800000

/-- `1/2 + 2^-28`, `1/2 - 2^-28`, `1 - 2^-28`, `2^-400` and `-2^-149`. -/
def wHP : Nat := 0x3fe0000002000000
def wHM : Nat := 0x3fdffffffc000000
def wOM : Nat := 0x3feffffffe000000
def wT : Nat := 0x26f0000000000000
def wM149 : Nat := 0xb6a0000000000000

/-! ## The model -/

/-- `S`, on the word `ux`, for a core `C` of the sign (`true` for `x ≥ 0`) and the word of `|x|`. -/
def gateS (C : Bool → BitVec 32 → Binary64) (wB wE : Nat) (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  let p := decide (ux.toNat < (0x80000000#32).toNat)
  if (ax - BitVec.ofNat 32 wLo).toNat <
      (if p = true then BitVec.ofNat 32 (wB - wLo) else BitVec.ofNat 32 (wE - wLo)).toNat then
    C p ax
  else if ax.toNat < (BitVec.ofNat 32 wLo).toNat then
    if p = true then f64w wHP else f64w wHM
  else
    if p = true then f64w wOM else f64w wT

/-- `y = x·S`, on the word `ux` and the value `x`. -/
def gateY (m : Mode) (C : Mode → Bool → BitVec 32 → Binary64) (wB wE : Nat) (ux : BitVec 32)
    (x : Binary32) : Binary64 :=
  mul64M m (extM m x) (gateS (C m) wB wE ux)

/-- The correctly rounded program's model. -/
def gateF (m : Mode) (C : Mode → Bool → BitVec 32 → Binary64) (wB wE : Nat) (X : List (Nat × Nat))
    (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    cpExc m X ux (rndM m (gateY m C wB wE ux x))
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0x80000000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The ends of a binary64 `v` that is no binary32, `[+0, 2^-149]` and `[-2^-149, -0]` below
`2^-149`. -/
def gateEnds (m : Mode) (v : Binary64) : Ends32 :=
  if decide (v < f64w w149) = true then
    if decide (f64w wM149 < v) = true then
      if decide (f64w 0 < v) = true then endsW 0#32 1#32 else endsW 0x80000001#32 0x80000000#32
    else tail2FM m v
  else tail2FM m v

/-- The interval program's model. -/
def gateInF (m : Mode) (C : Mode → Bool → BitVec 32 → Binary64) (wB wE : Nat)
    (X : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then (x, x, ())
    else gateEnds m (erfcZ X ux (gateY m C wB wE ux x))
  else
    if ux = 0x7f800000#32 then endsW 0x7f800000#32 0x7f800000#32
    else if ux = 0xff800000#32 then endsW 0x80000000#32 0x80000000#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-! ## The programs -/

/-- `y`, in the context `[ux, x]`, around the core `core` in the context `[p, ax, ux, x]`. -/
def gateYIR (core : Exp [.bool, .u32, .u32, .f32] .f64) (wB wE : Nat) : Exp [.u32, .f32] .f64 :=
  -- ax: [ax, ux, x]
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  -- p: [p, ax, ux, x]
  .let_ "p" (.ult (v# 1) (.word 0x80000000#32)) <|
  .mul64 (.ext (v# 3))
    (.ite (.ult (.isub (v# 1) (.word (BitVec.ofNat 32 wLo)))
        (.ite (v# 0) (.word (BitVec.ofNat 32 (wB - wLo))) (.word (BitVec.ofNat 32 (wE - wLo)))))
      core
      (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wLo)))
        (.ite (v# 0) (.f64 wHP) (.f64 wHM))
        (.ite (v# 0) (.f64 wOM) (.f64 wT))))

/-- What the core's program computes: `C`. -/
def CoreOK (core : Exp [.bool, .u32, .u32, .f32] .f64) (C : Mode → Bool → BitVec 32 → Binary64) :
    Prop :=
  ∀ (m : Mode) (p : Bool) (ax ux : BitVec 32) (x : Binary32),
    core.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons p (.cons ax (.cons ux (.cons x .nil)))) = C m p ax

theorem gateYIR_evalM {core : Exp [.bool, .u32, .u32, .f32] .f64}
    {C : Mode → Bool → BitVec 32 → Binary64} (hc : CoreOK core C) (m : Mode) (wB wE : Nat)
    (ux : BitVec 32) (x : Binary32) :
    (gateYIR core wB wE).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = gateY m C wB wE ux x := by
  simp only [gateYIR, Exp.evalM, Env.get, hc m, gateY, gateS, decide_eq_true_eq]
  rfl

/-- Use the same range test as `gateS`. -/
def gateMiddle (wB wE : Nat) (ux : BitVec 32) : Bool :=
  decide (((ux &&& 0x7fffffff#32) - BitVec.ofNat 32 wLo).toNat <
    (if ux.toNat < (0x80000000#32).toNat then BitVec.ofNat 32 (wB - wLo)
     else BitVec.ofNat 32 (wE - wLo)).toNat)

/-- Checked when constructing the IR. Neither program needs to test for exceptions
outside the core range if every key is in that range. -/
def gateLocal (wB wE : Nat) (X : List (Nat × Nat)) : Bool :=
  decide (wB ≤ 0x7f800000 ∧ wE ≤ 0x7f800000) &&
    X.all fun p => gateMiddle wB wE (BitVec.ofNat 32 p.1)

private theorem middle_finite {wB wE : Nat} {X : List (Nat × Nat)}
    (hs : gateLocal wB wE X = true) {ux : BitVec 32} (hm : gateMiddle wB wE ux = true) :
    (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by
  simp only [gateLocal, Bool.and_eq_true, decide_eq_true_eq] at hs
  unfold gateMiddle wLo at hm
  rw [decide_eq_true_eq, BitVec.toNat_sub] at hm
  change (ux &&& 0x7fffffff#32).toNat < 0x7f800000
  split at hm <;> simp only [BitVec.toNat_ofNat] at hm <;> omega

private theorem edge_look {wB wE : Nat} {X : List (Nat × Nat)}
    (hs : gateLocal wB wE X = true) {ux : BitVec 32} (hm : gateMiddle wB wE ux ≠ true) :
    cpLook X ux = none := by
  cases hz : cpLook X ux with
  | none => rfl
  | some z =>
    obtain ⟨p, hp, e, _⟩ := F32.cpLook_some' hz
    simp only [gateLocal, Bool.and_eq_true, List.all_eq_true] at hs
    exact (hm (e ▸ hs.2 p hp)).elim

/-- Test for the core before any table load. -/
def bandIR (wB wE : Nat) : Exp [.u32, .f32] .bool :=
  .ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wLo)))
    (.ite (.ult (v# 0) (.word 0x80000000#32))
      (.word (BitVec.ofNat 32 (wB - wLo))) (.word (BitVec.ofNat 32 (wE - wLo))))

/-- Multiply the factor by the input in binary64. -/
def prodIR (f : Exp [.bool, .u32, .u32, .f32] .f64) : Exp [.u32, .f32] .f64 :=
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .let_ "p" (.ult (v# 1) (.word 0x80000000#32)) <|
  .mul64 (.ext (v# 3)) f

/-- The four simple factors for small or large inputs. -/
def edgeIR : Exp [.u32, .f32] .f64 :=
  prodIR (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wLo)))
    (.ite (v# 0) (.f64 wHP) (.f64 wHM))
    (.ite (v# 0) (.f64 wOM) (.f64 wT)))

/-- Share the compact value table with the correctly rounded version. Naming the
loaded word keeps the value gather inside the exception branch on wide vectors. -/
def gateLookupIR (H : ExHash) (X : List (Nat × Nat)) (k : Exp [.u32, .f32] .f64) :
    Exp [.u32, .f32] .f64 :=
  match X with
  | [] => k
  | _ :: _ =>
    .ite (.eq (.table "" (cpKeys H X) (cpSlotIR H)) (v# 0))
      (.let_ "z" (cpValIR H X) (.ofBits64 (v# 0))) k

private theorem gateLookupIR_evalM (m : Mode) {H : ExHash} {X : List (Nat × Nat)}
    (hok : cpHashOK H X = true) (k : Exp [.u32, .f32] .f64) (ux : BitVec 32) (x : Binary32) :
    (gateLookupIR H X k).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) =
    erfcZ X ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rw [← erfcZIR_evalM m hok]
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  cases X with
  | nil => rfl
  | cons p l =>
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [gateLookupIR, erfcZIR, Exp.evalM, Env.get, cpValIR_evalM _ _ hb,
      cpSlotIR, hs, cpVals_length, Nat.mod_eq_of_lt (H.slot_lt hb ux)]

private theorem bandIR_evalM (m : Mode) (wB wE : Nat) (ux : BitVec 32) (x : Binary32) :
    (bandIR wB wE).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      gateMiddle wB wE ux := by
  simp only [bandIR, Exp.evalM, Env.get, decide_eq_true_eq, gateMiddle]

private theorem prodIR_evalM {core : Exp [.bool, .u32, .u32, .f32] .f64}
    {C : Mode → Bool → BitVec 32 → Binary64} (hc : CoreOK core C) (m : Mode) (wB wE : Nat)
    (ux : BitVec 32) (x : Binary32) (hm : gateMiddle wB wE ux = true) :
    (prodIR core).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      gateY m C wB wE ux x := by
  simp only [gateMiddle, decide_eq_true_eq] at hm
  simp only [prodIR, Exp.evalM, Env.get, hc m, gateY, gateS, decide_eq_true_eq, hm, ↓reduceIte]
  rfl

private theorem edgeIR_evalM (m : Mode) (C : Mode → Bool → BitVec 32 → Binary64) (wB wE : Nat)
    (ux : BitVec 32) (x : Binary32) (hm : gateMiddle wB wE ux ≠ true) :
    edgeIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      gateY m C wB wE ux x := by
  simp only [ne_eq, gateMiddle, decide_eq_true_eq] at hm
  simp only [edgeIR, prodIR, Exp.evalM, Env.get, gateY, gateS, decide_eq_true_eq, hm, ↓reduceIte]
  rfl


/-- A listed value takes precedence over the core. All other arguments of the
exception table are in the core range too, as checked by `gateLocal`. -/
def gateZIR (core : Exp [.bool, .u32, .u32, .f32] .f64) (wB wE : Nat)
    (X : List (Nat × Nat)) (H : ExHash) : Exp [.u32, .f32] .f64 :=
  if gateLocal wB wE X then
    .ite (bandIR wB wE) (gateLookupIR H X (prodIR core)) edgeIR
  else erfcZIR H X (gateYIR core wB wE)

private theorem gateZIR_evalM {core : Exp [.bool, .u32, .u32, .f32] .f64}
    {C : Mode → Bool → BitVec 32 → Binary64} (hc : CoreOK core C) (m : Mode) (wB wE : Nat)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true)
    (ux : BitVec 32) (x : Binary32) :
    (gateZIR core wB wE X H).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = erfcZ X ux (gateY m C wB wE ux x) := by
  unfold gateZIR
  split_ifs with hs
  · simp only [Exp.evalM, bandIR_evalM, gateLookupIR_evalM m hok]
    split_ifs with hm
    · rw [prodIR_evalM hc m wB wE ux x hm]
    · rw [edgeIR_evalM m C wB wE ux x hm, erfcZ, edge_look hs hm]
  · rw [erfcZIR_evalM m hok, gateYIR_evalM hc]

/-- In the core range the result is finite by construction. Test the range
first so that the core can run as soon as a single mask is ready. -/
def gateBodyIR (core : Exp [.bool, .u32, .u32, .f32] .f64) (wB wE : Nat)
    (X : List (Nat × Nat)) (H : ExHash) (sp : Exp [.u32, .f32] .f32) : Exp [.u32, .f32] .f32 :=
  let fin : Exp [.u32, .f32] .bool := .ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)
  if gateLocal wB wE X then
    .ite (bandIR wB wE) (.rnd (gateLookupIR H X (prodIR core))) (.ite fin (.rnd edgeIR) sp)
  else .ite fin (cpExcIR H X (.rnd (gateYIR core wB wE))) sp

private theorem gateBodyIR_evalM {core : Exp [.bool, .u32, .u32, .f32] .f64}
    {C : Mode → Bool → BitVec 32 → Binary64} (hc : CoreOK core C) (m : Mode) (wB wE : Nat)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true)
    (sp : Exp [.u32, .f32] .f32) (ux : BitVec 32) (x : Binary32) :
    (gateBodyIR core wB wE X H sp).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) =
      if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
        cpExc m X ux (rndM m (gateY m C wB wE ux x))
      else sp.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) := by
  unfold gateBodyIR
  dsimp only
  by_cases hs : gateLocal wB wE X = true
  · rw [ite_eq_left hs, cpExc_look]
    simp only [Exp.evalM, bandIR_evalM, gateLookupIR_evalM m hok]
    by_cases hm : gateMiddle wB wE ux = true
    · rw [ite_eq_left hm, ite_eq_left (middle_finite hs hm), prodIR_evalM hc m wB wE ux x hm]
      unfold erfcZ
      cases cpLook X ux <;> rfl
    · rw [ite_eq_right hm, edgeIR_evalM m C wB wE ux x hm, edge_look hs hm]
      simp only [Env.get, decide_eq_true_eq]
      rfl
  · rw [ite_eq_right hs]
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, gateYIR_evalM hc]
    rfl



/-- The MathriIR of the correctly rounded program. -/
def gateIR (core : Exp [.bool, .u32, .u32, .f32] .f64) (wB wE : Nat) (X : List (Nat × Nat))
    (H : ExHash) : Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0))
  (gateBodyIR core wB wE X H
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0x80000000#32))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The correctly rounded program. -/
def gateFn (core : Exp [.bool, .u32, .u32, .f32] .f64) (wB wE : Nat) (X : List (Nat × Nat))
    (H : ExHash) (name : String) : Fn1 :=
  ⟨name, gateIR core wB wE X H⟩

/-- **The correctly rounded program in the mode `m` is its model.** -/
theorem gateFn_runM {core : Exp [.bool, .u32, .u32, .f32] .f64}
    {C : Mode → Bool → BitVec 32 → Binary64} (hc : CoreOK core C) (m : Mode) (wB wE : Nat)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) : (gateFn core wB wE X H name).runM m x = gateF m C wB wE X x := by
  unfold gateFn Fn1.runM gateIR gateF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, gateBodyIR_evalM hc m wB wE hok]

/-- `gateEnds`, on the binary64 in front of the context. Both pairs of ends are computed and the
choice is a select: the sign of `v` follows that of `x`, which a branch would not predict. -/
def gateEndsIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "Below 2^-149 the ends are fixed; both pairs are computed, then selected.") <|
  .unpack (ts := [.f32, .f32]) (names := ["lv", "hv"]) tail2IR
    -- ctx: [hv, lv, v, …], then each name in front
    (.let_ "s0" (.ite (.lt64 (.f64 0) (v# 2)) (.ofBits (.word 0#32)) (.ofBits (.word 0x80000001#32))) <|
     .let_ "s1" (.ite (.lt64 (.f64 0) (v# 3)) (.ofBits (.word 1#32)) (.ofBits (.word 0x80000000#32))) <|
     -- above -2^-149
     .let_ "t0" (.ite (.lt64 (.f64 wM149) (v# 4)) (v# 1) (v# 3)) <|
     .let_ "t1" (.ite (.lt64 (.f64 wM149) (v# 5)) (v# 1) (v# 3)) <|
     -- below 2^-149
     .tcons (.ite (.lt64 (v# 6) (.f64 w149)) (v# 1) (v# 5))
       (.tcons (.ite (.lt64 (v# 6) (.f64 w149)) (v# 0) (v# 4)) .tnil))

/-- The MathriIR of the interval program. -/
def gateInIR (core : Exp [.bool, .u32, .u32, .f32] .f64) (wB wE : Nat) (X : List (Nat × Nat))
    (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.tcons (v# 1) (.tcons (v# 1) .tnil))
      (.let_ "" (gateZIR core wB wE X H) gateEndsIR))
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0x80000000#32 0x80000000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

/-- The interval program. -/
def gateInFn (core : Exp [.bool, .u32, .u32, .f32] .f64) (wB wE : Nat) (X : List (Nat × Nat))
    (H : ExHash) (name : String) : Fn1I :=
  ⟨name, gateInIR core wB wE X H⟩

/-- **The interval program in the mode `m` is its model.** -/
theorem gateInFn_runM {core : Exp [.bool, .u32, .u32, .f32] .f64}
    {C : Mode → Bool → BitVec 32 → Binary64} (hc : CoreOK core C) (m : Mode) (wB wE : Nat)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) :
    (gateInFn core wB wE X H name).runM m x =
      ((gateInF m C wB wE X x).1, (gateInF m C wB wE X x).2.1) := by
  have ends : ∀ {Γ : List Ty} (v : Binary64) (ρ : Env Γ),
      gateEndsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = gateEnds m v := by
    intro Γ v ρ
    unfold gateEndsIR gateEnds
    simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, tail2IR_evalM, endsW]
    split_ifs <;> rfl
  unfold gateInFn Fn1I.runM gateInIR gateInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, gateZIR_evalM hc m wB wE hok, ends,
    endsWIR, endsW]

end Mathri.Special.Silu
