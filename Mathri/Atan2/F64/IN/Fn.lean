/-
The binary64 `atan2_in` as a Lean model and a MathriIR program: `atan2`'s shell
(`Mathri.Atan2.atan2G`) with ends in place of values. The magnitude's ends `[lo, hi]` take the sign
of `y` as `[-hi, -lo]`:

    NaN in                 → [NaN, NaN]
    y = ±∞                 → [w, w⁺] for w = RN(π/2) (x finite), RN(π/4) (x = +∞), RN(3π/4) (x = -∞)
    x = ±∞, y finite       → [+0, +0] (x = +∞), [RN(π), RN(π)⁺] (x = -∞)
    y = ±0, x finite       → [+0, +0] (x with a clear sign bit), [RN(π), RN(π)⁺] otherwise
    x = ±0, y ≠ 0 finite   → [RN(π/2), RN(π/2)⁺]
    otherwise              → the general case (`a2GenK`) with the clamps `[w, w⁺]`, the tiny branch
                             `a2TinyIn` and the tail `a2TailIn`

(each `RN` above lies below its value). The tail runs `cr`'s fast path (`a2Fast`) and the selection
of the binary64 `_in` programs (`Mathri.Atan.arc64InSel`): the fast path's rounding `y` with the
sign word of `d = (h - y) + l` when `|d|` exceeds `2^-62·|y|`, else the accurate path's truncation
`c = RZ` (`a2AccIn`) with its own word; the ends are `endsSF` of that pair.
-/
module

public import Mathri.Atan2.F64.CR.Fn
public import Mathri.Atan2.F64.IN.Tiny
public import Mathri.Atan.F64.IN.Fn

@[expose] public section

namespace Mathri.Atan2

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (A64CRWords wPI2h wPIh arc64InSel)

/-! ## The Lean model -/

/-- The ends `[z, z⁺]`. -/
def a2Up (z : Binary64) : Binary64 × Binary64 := (z, d64 (bits64 z + 1#64).toNat)

/-- **The tail of `atan2_in`**: the selection on the fast path's pair, with the accurate path
`acc`, and its ends. -/
def a2TailIn (fm : Bool) (W : A64CRWords) (acc : Binary64 → Binary64 → Bool → Bool → Binary64)
    (A B : Binary64) (xpos inv : Bool) : Binary64 × Binary64 :=
  endsSF (arc64InSel (a2Fast fm W A B xpos inv) (acc A B xpos inv)).1
    (arc64InSel (a2Fast fm W A B xpos inv) (acc A B xpos inv)).2

/-- The magnitude's ends on `ux`, `ax`, `ay` (no NaN), around the general case `gen`. -/
def a2MagIn (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64) (ux ax ay : BitVec 64) :
    Binary64 × Binary64 :=
  if ay.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x7ff0000000000000#64).toNat then
      if ay.toNat < (1#64).toNat then
        (if ux.toNat < (0x8000000000000000#64).toNat then (d64 wZero64, d64 wZero64)
          else a2Up (d64 wPIh))
      else if ax.toNat < (1#64).toNat then a2Up (d64 wPI2h) else gen ux ax ay
    else (if ux.toNat < (0x8000000000000000#64).toNat then (d64 wZero64, d64 wZero64)
      else a2Up (d64 wPIh))
  else if ax.toNat < (0x7ff0000000000000#64).toNat then a2Up (d64 wPI2h)
  else (if ux.toNat < (0x8000000000000000#64).toNat then a2Up (d64 wPI4h) else a2Up (d64 wPI34h))

/-- The ends `[lo, hi]` with the sign bit: `[-hi, -lo]`. -/
def a2Neg (m : Binary64 × Binary64) : Binary64 × Binary64 :=
  (d64 (bits64 m.2 ||| 0x8000000000000000#64).toNat, d64 (bits64 m.1 ||| 0x8000000000000000#64).toNat)

/-- **`atan2_in(y, x)`** around the general case. -/
def atan2GIn (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64) (y x : Binary64) :
    Binary64 × Binary64 :=
  let uy := bits64 y
  let ux := bits64 x
  let ay := uy &&& 0x7fffffffffffffff#64
  let ax := ux &&& 0x7fffffffffffffff#64
  if ay.toNat < (0x7ff0000000000001#64).toNat then
    if ax.toNat < (0x7ff0000000000001#64).toNat then
      if uy.toNat < (0x8000000000000000#64).toNat then a2MagIn gen ux ax ay
      else a2Neg (a2MagIn gen ux ax ay)
    else (d64 wNaN64, d64 wNaN64)
  else (d64 wNaN64, d64 wNaN64)

/-- **The general case of `atan2_in`**: the clamps `[w, w⁺]`, the tiny branch and the tail with
the accurate path `acc`. -/
def a2GenIn (fm : Bool) (W : A64CRWords) (acc : Binary64 → Binary64 → Bool → Bool → Binary64) :
    BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64 :=
  a2GenK a2Up a2TinyIn (a2TailIn fm W acc)

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The ends `[w, w⁺]` of the word `w`. -/
def a2UpIR (w : Nat) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "w" (.f64 w) (a2PairIR (v# 0) (.ofBits64 (.iadd (.bits64 (v# 0)) (.word 1#64))))

/-- The accurate path's call on `[d, y, l, h, A, B, xpos, inv, …]`: the binary64 of the word program
`w` on `wa`, `wb` and the code. -/
def a2AccInIR (w : Exp [.u64, .u64, .u64] .u64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Tail64Ctx Γ) .f64 :=
  .note (.rem "The fast path does not decide: take the accurate (truncated) path.") <|
  .call (ps := [.u64, .u64, .u64]) (params := ["code", "wb", "wa"]) "atan2_in_accurate" .cold
    (.ofBits64 w)
    (.tcons (a2CodeIR (v# 6) (v# 7)) (.tcons (.bits64 (v# 5)) (.tcons (.bits64 (v# 4)) .tnil)))

/-- **The tail of `atan2_in`**, around the accurate path's word program `w`. -/
def a2TailInIR (fm : Bool) (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) :
    Exp (Tail64Ctx Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["lo", "hi"]) (Mathri.Atan.arcEndsIR
    -- [l, h, A, B, xpos, inv, …]
    (.unpack (names := ["h", "l"]) (a2FastIR fm W)
    -- [y, l, h, …]
    (.let_ "y" (.note
        (.rem "y + d = h + l; d above 2^-62*|y| decides on which side of y the value is.")
      (.add64 (v# 1) (v# 0)))
    -- [d, y, l, h, A, B, xpos, inv, …]
    (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
      (.ite (.lt64 (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
            (.f64 Mathri.Exp2.wE62))
          (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
        (Mathri.Log2.withBitsIR (a2AccInIR w)))))))
    (a2PairIR (v# 1) (v# 0))

/-- The general case of `atan2_in`, in a context `[ux, ax, ay, …]`. -/
def a2GenInIR (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') (.tup [.f64, .f64]))
    (tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') (.tup [.f64, .f64])) :
    Exp (.u64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  -- [inv, ux, ax, ay]
  .note (.rem "General case: order |x|, |y| so that mn <= mx; inv: |y| > |x|.") <|
  .let_ "inv" (.ult (v# 1) (v# 2))
  -- [mn, inv, ux, ax, ay]
  (.let_ "mn" (.ite (v# 0) (v# 2) (v# 3))
  -- [mx, mn, inv, ux, ax, ay]
  (.let_ "mx" (.ite (v# 1) (v# 4) (v# 3))
  -- [xpos, mx, mn, inv, ux, ax, ay]
  (.let_ "xpos" (.ult (v# 3) (.word 0x8000000000000000#64))
  -- [sc, xpos, mx, mn, inv, …]
  (.note (.rem "Scale both by 2^968 (exact) when b is tiny, so that they become normal.") <|
  .let_ "sc" (.ult (v# 1) (.word (BitVec.ofNat 64 wScT)))
  -- [a, sc, xpos, mx, mn, inv, …]
  (.let_ "a" (.ite (v# 0) (.mul64 (.ofBits64 (v# 3)) (.f64 wSc)) (.ofBits64 (v# 3)))
  -- [b, a, sc, xpos, mx, mn, inv, …]
  (.let_ "b" (.ite (v# 1) (.mul64 (.ofBits64 (v# 3)) (.f64 wSc)) (.ofBits64 (v# 3)))
  -- [aw, b, a, sc, xpos, mx, mn, inv, …]
  (.note
    (.rem "\nUnless a/b <= about 2^-55, give A, B with B in [1/2, 1) and A/B = a/b to the tail.") <|
  .let_ "aw" (.bits64 (v# 1))
  -- [bw, aw, b, a, sc, xpos, mx, mn, inv, …]
  (.let_ "bw" (.bits64 (v# 1))
  (.ite (.ult (.isub (v# 0) (v# 1)) (.word (BitVec.ofNat 64 wTiny)))
    (.let_ "x" (.ofBits64 (v# 9)) (.let_ "ay" (.ofBits64 (v# 12)) (.let_ "inv" (v# 10) (.let_ "xpos" (v# 8)
      (.let_ "B" (a2NormIR (v# 4) (v# 4)) (.let_ "A" (a2NormIR (v# 6) (v# 5)) tl))))))
    (.note (.rem "a/b tiny: the tiny branch for x > 0 and |y| <= |x|, else ends at pi/2 or pi.") <|
    .ite (v# 5) (.ite (v# 8) (a2UpIR wPI2h) tn)
      (.ite (v# 8) (a2UpIR wPI2h) (a2UpIR wPIh))))))))))))

/-- The magnitude's ends, in a context `[ax, ay, ux, …]`. -/
def a2MagInIR (gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') (.tup [.f64, .f64])) :
    Exp (.u64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Ends of the magnitude: infinities and zeros first, else the general case.") <|
  .ite (.ult (v# 1) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 1#64))
        (.ite (.ult (v# 2) (.word 0x8000000000000000#64))
          (a2PairIR (.f64 wZero64) (.f64 wZero64)) (a2UpIR wPIh))
        (.ite (.ult (v# 0) (.word 1#64)) (a2UpIR wPI2h)
          (.let_ "ay" (v# 1) (.let_ "ax" (v# 1) (.let_ "ux" (v# 4) gen)))))
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64))
        (a2PairIR (.f64 wZero64) (.f64 wZero64)) (a2UpIR wPIh)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64)) (a2UpIR wPI2h)
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (a2UpIR wPI4h) (a2UpIR wPI34h)))

end

/-- The ends with the sign bit on `[hi, lo, …]`: `[-hi, -lo]`. -/
def a2NegIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  a2PairIR (.ofBits64 (.or (.bits64 (v# 0)) (.word 0x8000000000000000#64)))
    (.ofBits64 (.or (.bits64 (v# 1)) (.word 0x8000000000000000#64)))

/-- **`atan2_in`**, in the context `[x, y]` of `Mathri.IR.Fn2DI`. -/
def atan2InIR (gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .note (.rem "[lo, hi] of atan2(y, x): magnitude ends, swapped and negated for negative y.") <|
  .let_ "uy" (.bits64 (v# 1))
  (.let_ "ux" (.bits64 (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 1) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      (.ite (.ult (v# 3) (.word 0x8000000000000000#64)) (a2MagInIR gen)
        (.unpack (names := ["lo", "hi"]) (a2MagInIR gen) a2NegIR))
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (a2PairIR (v# 0) (v# 0))))
    (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (a2PairIR (v# 0) (v# 0)))))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

/-- What a tail of `atan2_in` computes. -/
def Tail64InOK (tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') (.tup [.f64, .f64]))
    (tF : Binary64 → Binary64 → Bool → Bool → Binary64 × Binary64) : Prop :=
  ∀ {Γ' : List Ty} (a b : Binary64) (xp iv : Bool) (yv xv : Binary64) (ρ : Env Γ'),
    tl.evalP pool (.cons a (.cons b (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) =
      ((tF a b xp iv).1, (tF a b xp iv).2, ())

private theorem a2UpIR_eval {Γ : List Ty} (w : Nat) (ρ : Env Γ) :
    (a2UpIR w).evalP pool ρ = ((a2Up (d64 w)).1, (a2Up (d64 w)).2, ()) := rfl

end

private theorem a2AccInIR_eval (w : Exp [.u64, .u64, .u64] .u64) {Γ' : List Ty} (d y l h A B : Binary64)
    (xp iv : Bool) (yv xv : Binary64) (ρ : Env Γ') :
    (a2AccInIR (Γ := Γ') w).evalP Mathri.Atan.a64Pool
        (.cons d (.cons y (.cons l (.cons h (.cons A (.cons B (.cons xp (.cons iv
          (.cons yv (.cons xv ρ)))))))))) =
      a2AccM (a2WordF Mathri.Atan.a64Pool w) A B xp iv := by
  cases xp <;> cases iv <;> rfl

/-- **The tail's program computes its model.** -/
theorem a2TailInIR_ok (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) :
    Tail64InOK Mathri.Atan.a64Pool (a2TailInIR fm W w)
      (a2TailIn fm W (a2AccM (a2WordF Mathri.Atan.a64Pool w))) := by
  intro Γ' A B xp iv yv xv ρ
  unfold a2TailInIR a2TailIn
  rw [Mathri.Atan.a64unpack_eval]
  rw [Mathri.Atan.arcEndsIR_eval (c := (arc64InSel (a2Fast fm W A B xp iv)
      (a2AccM (a2WordF Mathri.Atan.a64Pool w) A B xp iv)).1)
    (e := (arc64InSel (a2Fast fm W A B xp iv)
      (a2AccM (a2WordF Mathri.Atan.a64Pool w) A B xp iv)).2)]
  · rfl
  rw [Mathri.Atan.a64unpack_eval, a2FastIR_eval]
  unfold arc64InSel
  simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq,
    Mathri.Log2.withBitsIR_eval, Mathri.Log2.withBits, a2AccInIR_eval]
  by_cases hc : Mathri.Exp2.absF ((a2Fast fm W A B xp iv).1 + (a2Fast fm W A B xp iv).2) *
      d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF ((a2Fast fm W A B xp iv).1 -
        ((a2Fast fm W A B xp iv).1 + (a2Fast fm W A B xp iv).2) + (a2Fast fm W A B xp iv).2) <;>
  · simp only [Mathri.Exp2.absF] at hc ⊢
    simp only [hc, ↓reduceIte]

section
variable (pool : Nat → Binary32)

/-- The tuple of a pair. -/
private abbrev tupP (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

private theorem a2GenInIR_eval {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') (.tup [.f64, .f64])}
    {tnF : Binary64 → Binary64 → Binary64 × Binary64} (htn : Tiny64InOK pool tn tnF)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') (.tup [.f64, .f64])}
    {tF : Binary64 → Binary64 → Bool → Bool → Binary64 × Binary64} (htl : Tail64InOK pool tl tF)
    {Γ : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ) :
    (a2GenInIR tn tl).evalP pool (.cons ux (.cons ax (.cons ay ρ))) =
      tupP (a2GenK a2Up tnF tF ux ax ay) := by
  refine Eq.trans ?_ (a2GenK_map tupP a2Up tnF tF ux ax ay).symm
  unfold Tail64InOK at htl
  unfold Tiny64InOK at htn
  simp only [a2GenInIR, a2NormIR, a2UpIR, a2PairIR, Exp.evalP, Env.get, htl, htn]
  rfl

private theorem a2MagInIR_eval {Γ : List Ty}
    {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') (.tup [.f64, .f64])}
    {genF : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = tupP (genF ux ax ay))
    (ax ay ux : BitVec 64) (ρ : Env Γ) :
    (a2MagInIR gen).evalP pool (.cons ax (.cons ay (.cons ux ρ))) = tupP (a2MagIn genF ux ax ay) := by
  simp only [a2MagInIR, a2UpIR, a2PairIR, Exp.evalP, Env.get, hgen, decide_eq_true_eq]
  unfold a2MagIn
  split_ifs <;> rfl

private theorem atan2InIR_eval
    {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') (.tup [.f64, .f64])}
    {genF : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = tupP (genF ux ax ay))
    (y x : Binary64) :
    (atan2InIR gen).evalP pool (.cons x (.cons y .nil)) = tupP (atan2GIn genF y x) := by
  simp only [atan2InIR, a2NegIR, a2PairIR, Exp.evalP, Env.pushT, List.reverseAux, Env.get,
    a2MagInIR_eval pool hgen, decide_eq_true_eq]
  unfold atan2GIn
  dsimp only
  split_ifs <;> rfl

end

/-! ## The function -/

/-- `atan2_in` with the accurate path's word program `w`, as a function of two arguments (`y`
first). -/
def atan2InFn (fm : Bool) (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) (name : String) :
    Fn2DI :=
  ⟨name, atan2InIR (a2GenInIR a2TinyInIR (a2TailInIR fm W w))⟩

theorem atan2InFn_run (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) (name : String)
    (y x : Binary64) :
    (atan2InFn fm W w name).run y x =
      atan2GIn (a2GenIn fm W (a2AccM (a2WordF Mathri.Atan.a64Pool w))) y x := by
  have h := atan2InIR_eval Mathri.Atan.a64Pool (gen := a2GenInIR a2TinyInIR (a2TailInIR fm W w))
    (genF := a2GenIn fm W (a2AccM (a2WordF Mathri.Atan.a64Pool w)))
    (fun {Γ'} ux ax ay ρ => a2GenInIR_eval Mathri.Atan.a64Pool (Γ := Γ') (a2TinyInIR_ok _)
      (a2TailInIR_ok W w) ux ax ay ρ) y x
  exact congrArg (fun r : Binary64 × Binary64 × Unit => (r.1, r.2.1)) h

end Mathri.Atan2
