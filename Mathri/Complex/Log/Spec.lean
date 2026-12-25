/-
The promises of the complex logarithms `log w / L`, `w = z` (`clog`, `clog2`, `clog10`: `L = 1`,
`log 2`, `log 10`) or `w = 1 + z` (`clog1p`, `clog2p1`, `clog10p1`), all of one shape (`CLogSpec32`).

On finite arguments with `w ≠ 0` each part is within `2^p` ulp of the part of `Complex.log w / L`.
The branch cut is the negative real axis of `w`: `+0` for the imaginary part of `z` is on its upper
side, as Mathlib's `Complex.log` has it, and `-0` on its lower side, where the result is the
conjugate (`clogV`).

The special values are those of ISO C Annex G.6.3.2 for `clog`; Annex G has none for the others,
which follow it (the infinities of `1 + z` are those of `z`; scaling by `1/L > 0` changes no sign, and
multiples of `π` are divided by `L`):
* the pole `w = 0` gives `-∞ ± i0` for a clear sign bit of `w`'s real part, `-∞ ± iπ/L` for a set
  one, with the sign of the imaginary part of `z`;
* an infinite part gives a real part `+∞`, whatever the other part, and the imaginary part
  `±θ/L`, `θ` a multiple of `π/4` (`infDir`); a NaN beside the infinity gives an imaginary part NaN;
* any other NaN gives NaN in both parts;
* the functions of `1 + z` return `±0 ± i0` as it is.
-/
module

public import Mathri.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats

/-- `log(u + iy)/L`, or on the lower side of the cut its conjugate. -/
noncomputable def clogV (L u y : ℝ) (below : Bool) : ℂ :=
  if below then (starRingEnd ℂ) (Complex.log ⟨u, y⟩ / (L : ℂ)) else Complex.log ⟨u, y⟩ / (L : ℂ)

/-! ## binary32 -/

/-- The sign bit. -/
def neg32 (x : Binary32) : Bool := decide (0x80000000 ≤ ExecFloat.Binary.toNatBits x)

/-- `-0`. -/
def isNegZero32 (y : Binary32) : Bool := decide (ExecFloat.Binary.toNatBits y = 0x80000000)

/-- `±1`, by the sign bit. -/
noncomputable def sgn32 (y : Binary32) : ℝ := if neg32 y then -1 else 1

/-- `±0`, with the sign bit of `y`. -/
def zeroLike32 (y : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (if neg32 y then 0x80000000 else 0)

/-- What `log` or `log1p` is of: the offset `1` of the functions of `1 + z`. -/
noncomputable def off (one : Bool) : ℝ := if one then 1 else 0

/-- The magnitude of the direction of an infinite `x + iy`. -/
noncomputable def infDir (x y : Binary32) : ℝ :=
  if ExecFloat.Binary.isFinite x then Real.pi / 2
  else if ExecFloat.Binary.isFinite y then (if neg32 x then Real.pi else 0)
  else if neg32 x then 3 * Real.pi / 4 else Real.pi / 4

/-- The special values (see the header), and the signed zeros of the imaginary part. -/
def CLogEnds32 (one : Bool) (L : ℝ) (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) :
    Prop :=
  -- a zero imaginary part right of the pole
  (∀ x y, F32.Fin32 x → F32.Fin32 y → F32.val y = 0 → 0 < off one + F32.val x → (f x y).2 = y) ∧
  -- the pole
  (∀ x y, F32.Fin32 x → F32.Fin32 y → off one + F32.val x = 0 → F32.val y = 0 →
    (f x y).1 = F32.ninf32 ∧
      if one = false ∧ neg32 x = true then Close32 (f x y).2 (sgn32 y * (Real.pi / L)) p
      else (f x y).2 = y) ∧
  -- an infinite part
  (∀ x y, Inf32 x ∨ Inf32 y → (f x y).1 = F32.inf32) ∧
  (∀ x y, Inf32 x ∨ Inf32 y → ¬ NaN32 x → ¬ NaN32 y →
    Close32 (f x y).2 (sgn32 y * (infDir x y / L)) p ∧
      (infDir x y = 0 → (f x y).2 = zeroLike32 y)) ∧
  -- a NaN
  (∀ x y, NaN32 x ∨ NaN32 y → NaN32 (f x y).2 ∧ (¬ Inf32 x → ¬ Inf32 y → NaN32 (f x y).1)) ∧
  -- `±0 ± i0`
  (one = true → ∀ x y, F32.Fin32 x → F32.Fin32 y → F32.val x = 0 → F32.val y = 0 → f x y = (x, y))

/-- Each part within `2^p` ulp of `log(z)/L` (`one = false`) or `log(1 + z)/L` (`one = true`), on
finite arguments off the pole, and the special values. -/
def CLogSpec32 (one : Bool) (L : ℝ) (f : Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) :
    Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → (off one + F32.val x ≠ 0 ∨ F32.val y ≠ 0) →
    CClose32 (f x y) (clogV L (off one + F32.val x) (F32.val y) (isNegZero32 y)) p) ∧
  CLogEnds32 one L f p

theorem CLogSpec32.mono {one : Bool} {L : ℝ} {f : Binary32 → Binary32 → Binary32 × Binary32}
    {m n : ℤ} (h : CLogSpec32 one L f m) (hmn : m ≤ n) : CLogSpec32 one L f n := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun x y hx hy hw => (h0 x y hx hy hw).mono hmn, h1, fun x y hx hy hw h => ?_, h3,
    fun x y hi hx hy => ⟨(h4 x y hi hx hy).1.mono hmn, (h4 x y hi hx hy).2⟩, h5, h6⟩
  obtain ⟨a, b⟩ := h2 x y hx hy hw h
  refine ⟨a, ?_⟩
  split_ifs at b ⊢
  · exact b.mono hmn
  · exact b

/-! ## binary64 -/

/-- The sign bit. -/
def neg64 (x : Binary64) : Bool := decide (0x8000000000000000 ≤ ExecFloat.Binary.toNatBits x)

/-- `-0`. -/
def isNegZero64 (y : Binary64) : Bool := decide (ExecFloat.Binary.toNatBits y = 0x8000000000000000)

/-- `±1`, by the sign bit. -/
noncomputable def sgn64 (y : Binary64) : ℝ := if neg64 y then -1 else 1

/-- `±0`, with the sign bit of `y`. -/
def zeroLike64 (y : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (if neg64 y then 0x8000000000000000 else 0)

/-- The magnitude of the direction of an infinite `x + iy`. -/
noncomputable def infDir64 (x y : Binary64) : ℝ :=
  if ExecFloat.Binary.isFinite x then Real.pi / 2
  else if ExecFloat.Binary.isFinite y then (if neg64 x then Real.pi else 0)
  else if neg64 x then 3 * Real.pi / 4 else Real.pi / 4

/-- The special values (see the header), and the signed zeros of the imaginary part. -/
def CLogEnds64 (one : Bool) (L : ℝ) (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) :
    Prop :=
  -- a zero imaginary part right of the pole
  (∀ x y, F64.Fin64 x → F64.Fin64 y → F64.val y = 0 → 0 < off one + F64.val x → (f x y).2 = y) ∧
  -- the pole
  (∀ x y, F64.Fin64 x → F64.Fin64 y → off one + F64.val x = 0 → F64.val y = 0 →
    (f x y).1 = F64.ninf64 ∧
      if one = false ∧ neg64 x = true then F64.Close64 (f x y).2 (sgn64 y * (Real.pi / L)) p
      else (f x y).2 = y) ∧
  -- an infinite part
  (∀ x y, Inf64 x ∨ Inf64 y → (f x y).1 = F64.inf64) ∧
  (∀ x y, Inf64 x ∨ Inf64 y → ¬ NaN64 x → ¬ NaN64 y →
    F64.Close64 (f x y).2 (sgn64 y * (infDir64 x y / L)) p ∧
      (infDir64 x y = 0 → (f x y).2 = zeroLike64 y)) ∧
  -- a NaN
  (∀ x y, NaN64 x ∨ NaN64 y → NaN64 (f x y).2 ∧ (¬ Inf64 x → ¬ Inf64 y → NaN64 (f x y).1)) ∧
  -- `±0 ± i0`
  (one = true → ∀ x y, F64.Fin64 x → F64.Fin64 y → F64.val x = 0 → F64.val y = 0 → f x y = (x, y))

/-- Each part within `2^p` ulp of `log(z)/L` (`one = false`) or `log(1 + z)/L` (`one = true`), on
finite arguments off the pole, and the special values. -/
def CLogSpec64 (one : Bool) (L : ℝ) (f : Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) :
    Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → (off one + F64.val x ≠ 0 ∨ F64.val y ≠ 0) →
    CClose64 (f x y) (clogV L (off one + F64.val x) (F64.val y) (isNegZero64 y)) p) ∧
  CLogEnds64 one L f p

theorem CLogSpec64.mono {one : Bool} {L : ℝ} {f : Binary64 → Binary64 → Binary64 × Binary64}
    {m n : ℤ} (h : CLogSpec64 one L f m) (hmn : m ≤ n) : CLogSpec64 one L f n := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun x y hx hy hw => (h0 x y hx hy hw).mono hmn, h1, fun x y hx hy hw h => ?_, h3,
    fun x y hi hx hy => ⟨(h4 x y hi hx hy).1.mono hmn, (h4 x y hi hx hy).2⟩, h5, h6⟩
  obtain ⟨a, b⟩ := h2 x y hx hy hw h
  refine ⟨a, ?_⟩
  split_ifs at b ⊢
  · exact b.mono hmn
  · exact b

end Mathri.Complex.Log
