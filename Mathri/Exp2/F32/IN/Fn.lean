/-
The shell of the binary32 interval versions `exp2f_in` and `expf_in` around a binary64 kernel, as
`e2FG` is the shell of `exp2f` and `expf`, with both ends:

    x not finite             → [+∞, +∞], [+0, +0] for -∞, [NaN, NaN]
    x ≥ hi                   → [largest finite, +∞]
    x < lo                   → [+0, 2^-149]
    |x| < 2^-24              → [1, 1] for ±0, [1, 1 + 2^-23] for x > 0, [1 - 2^-24, 1] for x < 0
    ux listed in `ex`        → the listed ends
    otherwise                → the ends from the kernel value (`Mathri.F32.tailF`)

Near 0 the result lies within the kernel's error bound of 1, which the punctured
table-maker's-dilemma axioms exclude (`Mathri.TMD.ExpfInTMD`); it lies strictly between 1 and its
neighbour on the side of `x`.
-/
import Mathri.Exp2.F32.Fn
import Mathri.F32.Ends

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- A pair of ends, as the programs return it. -/
abbrev Ends32 := Binary32 × Binary32 × Unit

/-- The ends of two words. -/
def endsW (l h : BitVec 32) : Ends32 :=
  (ExecFloat.Binary.ofNatBits l.toNat, ExecFloat.Binary.ofNatBits h.toNat, ())

/-- The word no exception lists as its lower end: a NaN, never a rounding down. -/
def exNone : BitVec 32 := 0xffffffff#32

/-- The lower end listed for `ux`, or `exNone`. -/
def exWordF : List (BitVec 32 × BitVec 32) → BitVec 32 → BitVec 32
  | [], _ => exNone
  | (w, l) :: rest, ux => if ux = w then l else exWordF rest ux

theorem exWordF_look (l : List (BitVec 32 × BitVec 32)) (ux : BitVec 32) :
    exWordF l ux = (exLook l ux).getD exNone := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    by_cases h : ux = w <;> simp [exWordF, exLook, h, ih]

/-- The ends from the lower one, at a hard case (never exact): the next binary32 above it, whose
word is one more for a positive lower end and one less for a negative one. -/
def exEnds (l : BitVec 32) : Ends32 :=
  endsW l (l + 1#32 - ((l >>> 31) + (l >>> 31)))

/-- The exceptions, in front of `d`: the listed ends, or `d`. -/
def e2InExF (ex : List (BitVec 32 × BitVec 32)) (ux : BitVec 32) (d : Ends32) : Ends32 :=
  if exWordF ex ux = exNone then d else exEnds (exWordF ex ux)

/-- The magnitude mask of a binary64 word, and `46·2^52`: subtracting it from a normal word without
its sign divides the value by `2^46`. -/
def m63 : BitVec 64 := 0x7fffffffffffffff#64
def k46 : BitVec 64 := 0x2e0000000000000#64

/-- The ends from the kernel value `v`, with the exceptions consulted only when `v` lies within
`2^-46·|v|` of `RN32(v)`: at a hard case it does, as both `v` and a binary32 lie within the kernel's
bound of the exact result. Elsewhere the chain is skipped (in the SPMD versions, unless a lane
needs it). -/
def inTailF (ex : List (BitVec 32 × BitVec 32)) (ux : BitVec 32) (v : Binary64) : Ends32 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& m63) - k46).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (v - F64.extF (F64.rndF v))) &&& m63).toNat then
    F32.tailF v
  else e2InExF ex ux (F32.tailF v)

/-- The ends near 0, from the word of `x`. -/
def e2TinyF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW 0x3f800000#32 0x3f800000#32
  else if ux.toNat < (0x80000000#32).toNat then endsW 0x3f800000#32 0x3f800001#32
  else endsW 0x3f7fffff#32 0x3f800000#32

/-- The whole interval function around a kernel `ker`, with the thresholds `hi` and `lo` of `e2FG`
and the exceptions `ex`. -/
def e2InFG (hi lo : Nat) (ker : Binary32 → Binary64)
    (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits hi : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits lo : Binary32) then endsW 0#32 1#32
      else if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x33800000 : Binary32) then
        e2TinyF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      else inTailF ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ker x)
    else endsW 0x7f7fffff#32 0x7f800000#32
  else
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
      endsW 0x7f800000#32 0x7f800000#32
    else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xff800000#32 then endsW 0#32 0#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-! ## The program -/

/-- The ends of two words, as a program. -/
def endsWIR {Γ : List Ty} (l h : BitVec 32) : Exp Γ (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.word l)) (.tcons (.ofBits (.word h)) .tnil)

/-- The lower end listed for the word at `u`, or `exNone`, one key after another. -/
def exWordChainIR {Γ : List Ty} (u : Var Γ .u32) : List (BitVec 32 × BitVec 32) → Exp Γ .u32
  | [] => .word exNone
  | (w, l) :: rest => .ite (.eq (.var u) (.word w)) (.word l) (exWordChainIR u rest)

/-- The lower end listed for the word at `u`, or `exNone`: by the hash `H` where it serves
(`ExHash.use`). -/
def exWordIR {Γ : List Ty} (u : Var Γ .u32) (l : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp Γ .u32 :=
  if H.use l then exHashIR H l u (v# 0) (.word exNone) else exWordChainIR u l

/-- The exceptions, in front of `d`, for the word at `u`. -/
def e2InExIR {Γ : List Ty} (u : Var Γ .u32) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (d : Exp Γ (.tup [.f32, .f32])) : Exp Γ (.tup [.f32, .f32]) :=
  .unpack d
  -- [l, hi, lo, ...]
  (.let_ (exWordIR u.succ.succ ex H)
    (.ite (.eq (v# 0) (.word exNone))
      (.tcons (v# 2) (.tcons (v# 1) .tnil))
      (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (.isub (.iadd (v# 0) (.word 1#32))
        (.iadd (.shr (v# 0) 31) (.shr (v# 0) 31)))) .tnil))))

/-- `inTailF`, with the kernel value at variable 0 and the word at `u`. -/
def inTailIR {Γ : List Ty} (u : Var Γ .u32) (H : ExHash) :
    List (BitVec 32 × BitVec 32) → Exp (.f64 :: Γ) (.tup [.f32, .f32])
  | [] => F32.tailIR
  | ex@(_ :: _) => .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word m63)) (.word k46))
      (.and (.bits64 (.sub64 (v# 0) (.ext (.rnd (v# 0))))) (.word m63)))
    F32.tailIR (e2InExIR u.succ ex H F32.tailIR)

/-- The ends near 0, in the context `[ux, x]`. -/
def e2TinyIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (endsWIR 0x3f800000#32 0x3f800000#32)
    (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0x3f800000#32 0x3f800001#32)
      (endsWIR 0x3f7fffff#32 0x3f800000#32))

/-- The whole program around a kernel `ker` (in the context `[ux, x]`), as `e2InFG`. -/
def e2InIRG (hi lo : Nat) (ker : Exp [.u32, .f32] .f64)
    (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 1) (.f32 hi))
      (.ite (.lt (v# 1) (.f32 lo)) (endsWIR 0#32 1#32)
        (.ite (.lt (.abs (v# 1)) (.f32 0x33800000)) e2TinyIR
          (.let_ ker (inTailIR .zero H ex))))
      (endsWIR 0x7f7fffff#32 0x7f800000#32))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (endsWIR 0x7f800000#32 0x7f800000#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0#32 0#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

theorem exWordIR_eval {Γ : List Ty} (u : Var Γ .u32) (l : List (BitVec 32 × BitVec 32))
    (H : ExHash) (ρ : Env Γ) :
    (exWordIR u l H).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = exWordF l (ρ.get u) := by
  unfold exWordIR
  split
  · rename_i h
    rw [exHashIR_evalP _ (ExHash.use_ok h), exWordF_look]
    cases exLook l (ρ.get u) <;> rfl
  · rename_i h
    clear h
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨w, lw⟩ := p
      simp only [exWordChainIR, exWordF, Exp.evalP, ih]
      split_ifs <;> simp_all

theorem e2InExIR_eval {Γ : List Ty} (u : Var Γ .u32) (l : List (BitVec 32 × BitVec 32))
    (H : ExHash) (d : Exp Γ (.tup [.f32, .f32])) (ρ : Env Γ) :
    (e2InExIR u l H d).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      e2InExF l (ρ.get u) (d.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [e2InExIR, Exp.evalP]
  generalize d.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = r
  obtain ⟨lo, hi, ⟨⟩⟩ := r
  erw [exWordIR_eval]
  unfold e2InExF exEnds endsW
  show (if decide (exWordF l (ρ.get u) = exNone) = true then (lo, hi, ())
    else (ExecFloat.Binary.ofNatBits (exWordF l (ρ.get u)).toNat, ExecFloat.Binary.ofNatBits
      (exWordF l (ρ.get u) + 1#32 - ((exWordF l (ρ.get u) >>> 31) +
        (exWordF l (ρ.get u) >>> 31))).toNat, ())) = _
  by_cases h : exWordF l (ρ.get u) = exNone
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem inTailIR_eval {Γ : List Ty} (u : Var Γ .u32) (H : ExHash) (l : List (BitVec 32 × BitVec 32))
    (v : Binary64) (ρ : Env Γ) :
    (inTailIR u H l).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) =
      inTailF l (ρ.get u) v := by
  cases l with
  | nil =>
    simp only [inTailIR, F32.tailIR_eval]
    unfold inTailF e2InExF
    simp [exWordF]
  | cons p l =>
    simp only [inTailIR, Exp.evalP, e2InExIR_eval, F32.tailIR_eval]
    unfold inTailF
    exact if_congr (decide_eq_true_iff) rfl rfl

theorem e2TinyIR_eval (ux : BitVec 32) (x : Binary32) :
    e2TinyIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2TinyF ux := by
  simp only [e2TinyIR, e2TinyF, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem e2InIRG_eval (hi lo : Nat) {ker : Exp [.u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) (x : Binary32) :
    (e2InIRG hi lo ker ex H).eval (.cons x .nil) = e2InFG hi lo kerF ex x := by
  unfold Exp.eval e2InIRG
  simp only [Exp.evalP, Env.get, inTailIR_eval, e2TinyIR_eval, decide_eq_true_eq, hk]
  rfl

end Mathri.Exp2
