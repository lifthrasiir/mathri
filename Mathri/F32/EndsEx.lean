/-
What every binary32 interval version shares around its kernel value `v` (`tailF`), with the hard
cases listed as exceptions:

    ux listed in `ex`        → [l, l⁺], l the listed lower end (`exEnds`; never exact)
    otherwise                → the ends from `v` (`tailF`)

`inTailF` consults the list only when `v` lies within `2^-46·|v|` of `RN32(v)`, which every hard
case does. The list is read through a hash where it serves (`Mathri.IR.ExHash`), one key after
another otherwise (`exWordIR`). Also: `[largest finite, +∞]` encloses what lies above the largest
finite binary32 (`encl_max`), and nothing lies strictly between `1` and its neighbours
(`ne_near_one`).
-/
module

public import Mathri.F32.EndsX
import Mathri.F32.Decode
public import Mathri.IR.ExHash

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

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
def inExF (ex : List (BitVec 32 × BitVec 32)) (ux : BitVec 32) (d : Ends32) : Ends32 :=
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
  else inExF ex ux (F32.tailF v)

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
def inExIR {Γ : List Ty} (u : Var Γ .u32) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (d : Exp Γ (.tup [.f32, .f32])) : Exp Γ (.tup [.f32, .f32]) :=
  .unpack (names := ["lo", "hi"]) d
  -- [l, hi, lo, ...]
  (.note (.rem "l: the listed lower end if the input is a hard case, else all ones (none).") <|
   .let_ "l" (exWordIR u.succ.succ ex H)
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
    F32.tailIR (inExIR u.succ ex H F32.tailIR)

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

private theorem inExIR_eval {Γ : List Ty} (u : Var Γ .u32) (l : List (BitVec 32 × BitVec 32))
    (H : ExHash) (d : Exp Γ (.tup [.f32, .f32])) (ρ : Env Γ) :
    (inExIR u l H d).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      inExF l (ρ.get u) (d.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [inExIR, Exp.evalP]
  generalize d.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = r
  obtain ⟨lo, hi, ⟨⟩⟩ := r
  erw [exWordIR_eval]
  unfold inExF exEnds endsW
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
    unfold inTailF inExF
    simp [exWordF]
  | cons p l =>
    simp only [inTailIR, Exp.evalP, inExIR_eval, F32.tailIR_eval]
    unfold inTailF
    exact if_congr (decide_eq_true_iff) rfl rfl

/-! ## Words and enclosures -/

theorem word32_lit (w : ℕ) (hw : w < 2 ^ 32) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := F32.fmt) w hw

theorem endsW_eq (l h : BitVec 32) :
    endsW l h = (ExecFloat.Binary.ofNatBits l.toNat, ExecFloat.Binary.ofNatBits h.toNat, ()) := rfl

set_option maxRecDepth 8000 in
/-- `[largest finite, +∞]` encloses everything from the largest finite binary32 up. -/
theorem encl_max {f : ℝ}
    (h : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) ≤ f) :
    F32.Encl (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) f := by
  obtain ⟨hMf, hMv⟩ := Mathri.F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  refine ⟨.inr ⟨hMf, h⟩, .inl rfl, fun z hz hlo _ => ?_⟩
  rcases hlo with hlo | ⟨-, hlo⟩
  · exact absurd (hlo ▸ hMf) (by decide)
  have := ((F32.next_spec hMf (by rw [hMv]; norm_num)).2 z hz hlo).1
  rw [word32_lit _ (by norm_num)] at this
  exact absurd this (by decide)

theorem word_and_abs (w : ℕ) (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w &&& 0x7fffffff#32).toNat = w % 2 ^ 31 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem inExF_skip (l : List (BitVec 32 × BitVec 32)) (ux : BitVec 32) (d : Ends32)
    (h : ∀ p ∈ l, p.1 ≠ ux) : inExF l ux d = d := by
  have hw : exWordF l ux = exNone := by rw [exWordF_look, exLook_none h]; rfl
  unfold inExF
  rw [hw]
  simp

/-- `1` is strictly between its binary32 neighbours: what lies strictly between `1` and `1⁺`, or
`1⁻` and `1`, is no binary32. -/
theorem ne_near_one {f : ℝ}
    (h : (1 < f ∧ f < 1 + 2 ^ (-23 : ℤ)) ∨ (1 - 2 ^ (-24 : ℤ) < f ∧ f < 1)) :
    ∀ z : Binary32, F32.Fin32 z → F32.val z ≠ f := by
  obtain ⟨hof, hov⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  rcases h with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · obtain ⟨hnf, hnv⟩ := Mathri.F32.of_decodes (w := 0x3f800001) (q := 1 + 1 / 2 ^ 23)
      (by decide +kernel)
    have := F32.encl_next (f := f) hof (by rw [hov]; norm_num) (by rw [hov]; push_cast; exact b1.le)
      (by rw [word32_lit _ (by norm_num), hnv]; push_cast
          exact b2.le.trans_eq (by norm_num))
    rw [word32_lit _ (by norm_num)] at this
    exact F32.encl_ne this (.inr ⟨hof, by rw [hov]; push_cast; exact b1⟩)
      (.inr ⟨hnf, by rw [hnv]; push_cast; exact b2.trans_eq (by norm_num)⟩)
  · obtain ⟨hpf, hpv⟩ := Mathri.F32.of_decodes (w := 0x3f7fffff) (q := 1 - 1 / 2 ^ 24)
      (by decide +kernel)
    have := F32.encl_prev (f := f) hof (by rw [hov]; norm_num) (by rw [hov]; push_cast; exact b2.le)
      (by rw [word32_lit _ (by norm_num), hpv]; push_cast
          exact (le_of_eq (by norm_num)).trans b1.le)
    rw [word32_lit _ (by norm_num)] at this
    exact F32.encl_ne this (.inr ⟨hpf, by rw [hpv]; push_cast; exact (le_of_eq (by norm_num)).trans_lt b1⟩)
      (.inr ⟨hof, by rw [hov]; push_cast; exact b2⟩)

end Mathri.F32
