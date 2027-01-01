/-
`mathri_asinf_cr` and `mathri_acosf_cr` below the rows of `Mathri.Atan.ArcRow.ir` (docs/atanf.md, "Rows"),
with FMA and in the caller's rounding mode, whatever it is:

    |x| < 2^-12:           asin x:  fma(x, 2^-25, x), in binary32
    2^-12 ≤ |x| < 2^-6:    asin x:  rnd(fma(x·s, 1/6 + s·(3/40 + s·15/336), x)),  s = x²
    |x| < 2^-6:            acos x:  rnd(fma(-(x·s), a_0 + a_1·s, H - x))

* `x·(1 + 2^-25)` and `arcsin x` lie in the cell of the 25-bit grid next to `|x|` (`asinTiny_isRound`);
* the others are within the margin of the axioms (`asinSmall_acc`, `acosSmall_acc`), and the inputs that the
  axioms list are evaluated (`nearOddS`, `nearPosS`).

`a_0 + a_1·s` interpolates `(arcsin √s/√s - 1)/s` at `s = 0.74·2^-12` and `0.95·2^-12`, and `H` is the
binary64 above `RN(π/2)`: with these every listed input rounds right in every mode
(`tools/gen/atrig/gen_asinf_small.py`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Spec
public import Mathri.Atan.F32.CR.CellPoly.AsinSpec
public import Mathri.Atan.F32.CR.CellPoly.AcosSpec
public import Mathri.Log2.F32.CR.CellPoly.Near
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atan.F32.CR.CellPoly.Tiny
import Mathri.Real.ArcsinTaylor
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Log2 FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The programs and their models -/

/-- `RN(1/6)`, `RN(3/40)`, `RN(15/336)`. -/
def wS3 : Nat := 0x3fc5555555555555
def wS5 : Nat := 0x3fb3333333333333
def wS7 : Nat := 0x3fa6db6db6db6db7

/-- `a_0`, `a_1`, `H`. -/
def wA0 : Nat := 0x3fc555555150a7eb
def wA1 : Nat := 0x3fb334684b43988c
def wAH : Nat := 0x3ff921fb54442d19

section
variable (m : Mode)

/-- `arcsin x` for `|x| < 2^-6`. -/
def asinSmall (x : Binary32) : Binary64 :=
  let z := extM m x
  let s := mul64M m z z
  fma64M m (mul64M m z s) (fma64M m s (fma64M m s (f64w wS7) (f64w wS5)) (f64w wS3)) z

/-- `arccos x` for `|x| < 2^-6`. -/
def acosSmall (x : Binary32) : Binary64 :=
  let z := extM m x
  let s := mul64M m z z
  fma64M m (-(mul64M m z s)) (fma64M m s (f64w wA1) (f64w wA0)) (sub64M m (f64w wAH) z)

/-- `arcsin x` for `|x| < 2^-12`. -/
def asinTiny (x : Binary32) : Binary32 :=
  ExecFloat.Binary.fma x (ExecFloat.Binary.ofNatBits 0x33000000) x m

/-- The model of `asinRestIR`. -/
def asinRest (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then asinTiny m x
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x3c800000#32).toNat then rndM m (asinSmall m x)
  else slow x

/-- The model of `acosRestIR`. -/
def acosRest (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3c800000#32).toNat then rndM m (acosSmall m x)
  else slow x

end

/-- `asinSmall`, on `[aw, x]`. -/
def asinSmallIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "|x| < 2^-6: x + x*s*(1/6 + 3/40*s + 15/336*s^2), s = x^2.") <|
  .let_ "z" (.ext (v# 1)) (.let_ "s" (.mul64 (v# 0) (v# 0))
  (.fma64 (.mul64 (v# 1) (v# 0)) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wS7) (.f64 wS5)) (.f64 wS3)) (v# 1)))

/-- `acosSmall`, on `[aw, x]`. -/
def acosSmallIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "|x| < 2^-6: pi/2 - x - x*s*(a0 + a1*s), s = x^2.") <|
  .let_ "z" (.ext (v# 1)) (.let_ "s" (.mul64 (v# 0) (v# 0))
  (.fma64 (.neg64 (.mul64 (v# 1) (v# 0))) (.fma64 (v# 0) (.f64 wA1) (.f64 wA0)) (.sub64 (.f64 wAH) (v# 1))))

/-- The arcsine below the rows, on `[aw, x]`. -/
def asinRestIR (slow : Exp [.u32, .f32] .f32) : Exp [.u32, .f32] .f32 :=
  .note (.rem "|x| < 2^-12: x and a little more, to round right in every mode.") <|
  .ite (.expect (.ult (v# 0) (.word 0x39800000#32)) true) (.fma (v# 1) (.f32 0x33000000) (v# 1))
  (.ite (.expect (.ult (v# 0) (.word 0x3c800000#32)) true) (.rnd asinSmallIR) slow)

/-- The arccosine below the rows, on `[aw, x]`. -/
def acosRestIR (slow : Exp [.u32, .f32] .f32) : Exp [.u32, .f32] .f32 :=
  .ite (.expect (.ult (v# 0) (.word 0x3c800000#32)) true) (.rnd acosSmallIR) slow

theorem asinSmallIR_evalM (m : Mode) (x : Binary32) :
    asinSmallIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = asinSmall m x := rfl

theorem acosSmallIR_evalM (m : Mode) (x : Binary32) :
    acosSmallIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = acosSmall m x := rfl

theorem asinRestIR_evalM (m : Mode) (slow : Exp [.u32, .f32] .f32) (x : Binary32) :
    (asinRestIR slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) =
      asinRest m (fun x => slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil))) x := by
  unfold asinRestIR asinRest
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

theorem acosRestIR_evalM (m : Mode) (slow : Exp [.u32, .f32] .f32) (x : Binary32) :
    (acosRestIR slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) =
      acosRest m (fun x => slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil))) x := by
  unfold acosRestIR acosRest
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

/-! ## The listed inputs -/

/-- Every input of `[lo, 2^-6)` that an axiom lists for an odd function, and its negative: the kernel `K` rounds
as the listed cell. -/
def nearOddS (m : Mode) (K : Binary32 → Binary64) (lo : ℕ) (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (p.1 < lo) || decide (0x3c800000 ≤ p.1) ||
    (cpInCellMS m p.2 false (K (ExecFloat.Binary.ofNatBits p.1)) &&
      cpInCellMS m p.2 true (K (ExecFloat.Binary.ofNatBits (p.1 + 2 ^ 31))))

/-- The same for a positive function, whose list holds both signs. -/
def nearPosS (m : Mode) (K : Binary32 → Binary64) (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (0x3c800000 ≤ p.1 % 2 ^ 31) ||
    cpInCellMS m p.2 false (K (ExecFloat.Binary.ofNatBits p.1))

section
variable {m : Mode} {M : ℕ} (hM : 1 ≤ M) {K : Binary32 → Binary64} {near : List (ℕ × ℕ)} {x : Binary32}
  {F : ℝ} (hF0 : F ≠ 0) (hF4 : |F| ≤ 4) (fy : Fin64 (K x)) (hy : |val (K x) - F| ≤ 1 / 2 ^ M * |F|)
include hM hF0 hF4 fy hy

/-- **An odd function** below the rows, from its error, the axiom and the listed inputs. -/
theorem odd_small {lo : ℕ} (hN : nearOddS m K lo near = true)
    (h0 : lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000)
    (hs : F < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)
    (hax : AxCell M near (ExecFloat.Binary.toNatBits x % 2 ^ 31) |F|) : F32.IsRound m F (rndM m (K x)) := by
  unfold AxCell at hax
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
  | none => rw [hl] at hax; exact isRound_of_near m hM fy hF0 hF4 hy (.inr hax)
  | some n =>
    rw [hl] at hax
    have h2 := List.all_eq_true.1 hN _ (mem_of_lookup hl)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨p, q⟩ := h2.resolve_left (by omega)
    have hx := ExecFloat.Binary.ofNatBits_toNatBits x
    have hu := F32.bits32_lt x
    by_cases hc : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [Nat.mod_eq_of_lt hc, hx] at p
      exact cpInCellMS_spec p (by rw [hs]; constructor <;> intro h <;> [omega; cases h]) hax.1 hax.2
    · rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega, hx] at q
      exact cpInCellMS_spec q (by rw [hs]; exact iff_of_true (by omega) rfl) hax.1 hax.2

/-- **A positive function** below the rows. -/
theorem pos_small (hF : 0 < F) (hN : nearPosS m K near = true)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000)
    (hax : AxCell M near (ExecFloat.Binary.toNatBits x) F) : F32.IsRound m F (rndM m (K x)) := by
  have ha := abs_of_pos hF
  unfold AxCell at hax
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none => rw [hl] at hax; exact isRound_of_near m hM fy hF0 hF4 hy (.inr (by rw [ha]; exact hax))
  | some n =>
    rw [hl] at hax
    have h2 := List.all_eq_true.1 hN _ (mem_of_lookup hl)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
    have p := h2.resolve_left (by omega)
    rw [ExecFloat.Binary.ofNatBits_toNatBits x] at p
    exact cpInCellMS_spec p (iff_of_false (not_lt.2 hF.le) (by simp)) (by rw [ha]; exact hax.1)
      (by rw [ha]; exact hax.2)

end

/-! ## The errors -/

/-- A rounding error with numbers for the units. -/
theorem wk {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) :
    |y - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 199 := by
  have := η_le; rw [u_eq] at h; linarith only [h, this]

/-- `|x|` of a word below `2^-6`. -/
theorem small_abs {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000) :
    F32.Fin32 x ∧ |F32.val x| < 1 / 64 := by
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  have h1 := (F32.word_cmp32 hx (c := 0x3c800000) (by norm_num)).1 h
  have hc : F32.wordAbs32 0x3c800000 = 1 / 64 := by unfold F32.wordAbs32; norm_num
  exact ⟨hx, by rwa [hc] at h1⟩

/-- `|x| ≤ |arcsin x|`. -/
theorem le_abs_arcsin {z : ℝ} (h : |z| ≤ 1 / 64) : |z| ≤ |arcsin z| := by
  rw [abs_arcsin]
  have a := Real.sin_le (Real.arcsin_nonneg.2 (abs_nonneg z))
  rwa [Real.sin_arcsin (by linarith only [abs_nonneg z]) (by linarith only [h])] at a

/-- **The error of `asinSmall`**, on real numbers. -/
private theorem asin_real {X S T p q r y C3 C5 C7 : ℝ} (hX : |X| ≤ 1 / 64)
    (h3 : |C3 - 1 / 6| ≤ 1 / 2 ^ 55) (h5 : |C5 - 3 / 40| ≤ 1 / 2 ^ 55) (h7 : |C7 - 15 / 336| ≤ 1 / 2 ^ 55)
    (eS : |S - X * X| ≤ 1 / 4503599627370496 * |X * X| + 1 / 2 ^ 199)
    (eq : |q - (S * C7 + C5)| ≤ 1 / 4503599627370496 * |S * C7 + C5| + 1 / 2 ^ 199)
    (ep : |p - (S * q + C3)| ≤ 1 / 4503599627370496 * |S * q + C3| + 1 / 2 ^ 199)
    (eT : |T - X * S| ≤ 1 / 4503599627370496 * |X * S| + 1 / 2 ^ 199)
    (ey : |y - r| ≤ 1 / 4503599627370496 * |r| + 1 / 2 ^ 199) (hr : r = T * p + X) :
    |y - arcsin X| ≤ |X| / 2 ^ 50 + 1 / 2 ^ 190 := by
  have ha0 := abs_nonneg X
  have hx2 : |X| * |X| ≤ 1 / 64 * |X| := mul_le_mul_of_nonneg_right hX ha0
  have hx2' : |X * X| = |X| * |X| := abs_mul X X
  rw [hx2'] at eS
  have hS1 : |S| ≤ 1 / 4000 := by
    have := abs_le_of_sub eS; rw [hx2'] at this; linarith only [this, hx2, hX]
  have hSd : |S - X * X| ≤ 1 / 2 ^ 63 := by linarith only [eS, hx2, hX]
  -- the inner polynomial
  have hC7 : |C7| ≤ 1 := by
    have := abs_le_of_sub h7; norm_num at this ⊢; linarith only [this]
  have hSC : |S * C7| ≤ 1 / 4000 * 1 := pm hS1 hC7
  have hC5 : |C5| ≤ 1 / 10 := by
    have := abs_le_of_sub h5; norm_num at this ⊢; linarith only [this]
  have hq0 : |q - (X * X * (15 / 336) + 3 / 40)| ≤ 1 / 2 ^ 52 := by
    have e : q - (X * X * (15 / 336) + 3 / 40) =
        (q - (S * C7 + C5)) + S * (C7 - 15 / 336) + (S - X * X) * (15 / 336) + (C5 - 3 / 40) := by ring
    have k1 := abs_add4 (q - (S * C7 + C5)) (S * (C7 - 15 / 336)) ((S - X * X) * (15 / 336)) (C5 - 3 / 40)
    have k2 : |S * (C7 - 15 / 336)| ≤ 1 / 4000 * (1 / 2 ^ 55) := pm hS1 h7
    have k3 : |(S - X * X) * (15 / 336)| ≤ 1 / 2 ^ 63 * 1 := pm hSd (by norm_num [abs_of_pos])
    have k4 := abs_add_le (S * C7) C5
    rw [e]; linarith only [k1, k2, k3, k4, hSC, hC5, eq, h5]
  have hqa : |q| ≤ 1 / 4 := by
    have := abs_le_of_sub hq0
    have k := abs_add_le (X * X * (15 / 336)) (3 / 40)
    have k2 : |X * X * (15 / 336)| ≤ 1 / 64 * 1 :=
      pm (by rw [hx2']; linarith only [hx2, hX]) (by norm_num [abs_of_pos])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)] at k
    linarith only [this, k, k2]
  obtain ⟨w, hw⟩ : ∃ w, w = X * X * (X * X * (15 / 336) + 3 / 40) + 1 / 6 := ⟨_, rfl⟩
  have hSq : |S * q| ≤ 1 / 4000 * (1 / 4) := pm hS1 hqa
  have hC3 : |C3| ≤ 1 / 5 := by
    have := abs_le_of_sub h3; norm_num at this ⊢; linarith only [this]
  have hp0 : |p - w| ≤ 1 / 2 ^ 52 := by
    have e : p - w = (p - (S * q + C3)) + (S - X * X) * q +
        X * X * (q - (X * X * (15 / 336) + 3 / 40)) + (C3 - 1 / 6) := by rw [hw]; ring
    have k1 := abs_add4 (p - (S * q + C3)) ((S - X * X) * q)
      (X * X * (q - (X * X * (15 / 336) + 3 / 40))) (C3 - 1 / 6)
    have k2 : |(S - X * X) * q| ≤ 1 / 2 ^ 63 * (1 / 4) := pm hSd hqa
    have k3 : |X * X * (q - (X * X * (15 / 336) + 3 / 40))| ≤ 1 / 64 * (1 / 2 ^ 52) :=
      pm (by rw [hx2']; linarith only [hx2, hX]) hq0
    have k4 := abs_add_le (S * q) C3
    rw [e]; linarith only [k1, k2, k3, k4, hSq, hC3, ep, h3]
  have hpa : |p| ≤ 1 / 4 := by
    have h := abs_add_le (p - (S * q + C3)) (S * q + C3)
    rw [sub_add_cancel] at h
    have k4 := abs_add_le (S * q) C3
    linarith only [h, k4, hSq, hC3, ep]
  -- the cube
  have hXS : |X * S| ≤ |X| * (1 / 4000) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS1 ha0
  have hTd : |T - X * (X * X)| ≤ |X| / 2 ^ 60 + 1 / 2 ^ 199 := by
    have e : T - X * (X * X) = (T - X * S) + X * (S - X * X) := by ring
    have k := abs_add_le (T - X * S) (X * (S - X * X))
    have k2 : |X * (S - X * X)| ≤ |X| * (1 / 2 ^ 63) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hSd ha0
    rw [e]; linarith only [k, k2, eT, hXS, ha0]
  have hX3 : |X * (X * X)| ≤ |X| * (1 / 4096) := by
    rw [abs_mul, hx2']; exact mul_le_mul_of_nonneg_left (by linarith only [hx2, hX]) ha0
  -- the Taylor polynomial
  have hP := Mathri.Real.arcsin_taylor7 hX
  have h9 : |X| ^ 9 ≤ |X| / 2 ^ 48 := by
    have := pow_le_pow_left₀ ha0 hX 8
    have k := mul_le_mul_of_nonneg_left this ha0
    calc |X| ^ 9 = |X| * |X| ^ 8 := by ring
      _ ≤ |X| * (1 / 64) ^ 8 := k
      _ = |X| / 2 ^ 48 := by ring
  have hE : r - Mathri.Real.arcsinP7 X = (T - X * (X * X)) * p + X * (X * X) * (p - w) := by
    rw [hr, hw]; unfold Mathri.Real.arcsinP7; ring
  have k1 : |(T - X * (X * X)) * p| ≤ (|X| / 2 ^ 60 + 1 / 2 ^ 199) * (1 / 4) := pm hTd hpa
  have k2 : |X * (X * X) * (p - w)| ≤ |X| * (1 / 4096) * (1 / 2 ^ 52) := pm hX3 hp0
  have k3 : |r - Mathri.Real.arcsinP7 X| ≤ |X| / 2 ^ 61 + 1 / 2 ^ 200 := by
    rw [hE]; have := abs_add_le ((T - X * (X * X)) * p) (X * (X * X) * (p - w))
    linarith only [this, k1, k2, ha0]
  have hTa : |T| ≤ |X| * (1 / 2048) + 1 / 2 ^ 199 := by
    have := abs_le_of_sub hTd; linarith only [this, hX3, ha0]
  have hra : |r| ≤ 2 * |X| + 1 / 2 ^ 199 := by
    have a := abs_add_le (T * p) X
    have b : |T * p| ≤ (|X| * (1 / 2048) + 1 / 2 ^ 199) * (1 / 4) := pm hTa hpa
    rw [hr]; linarith only [a, b, ha0]
  have e : y - arcsin X = (y - r) + (r - Mathri.Real.arcsinP7 X) - (arcsin X - Mathri.Real.arcsinP7 X) := by
    ring
  have z1 := abs_sub ((y - r) + (r - Mathri.Real.arcsinP7 X)) (arcsin X - Mathri.Real.arcsinP7 X)
  have z2 := abs_add_le (y - r) (r - Mathri.Real.arcsinP7 X)
  rw [e]; linarith only [z1, z2, ey, hra, k3, hP, h9, ha0]

private theorem wS_spec : (Fin64 (f64w wS3) ∧ |val (f64w wS3) - 1 / 6| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (f64w wS5) ∧ |val (f64w wS5) - 3 / 40| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (f64w wS7) ∧ |val (f64w wS7) - 15 / 336| ≤ 1 / 2 ^ 55) := by
  have a := of_decodes (w := wS3) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  have b := of_decodes (w := wS5) (q := 5404319552844595 / 2 ^ 56) (by decide +kernel)
  have c := of_decodes (w := wS7) (q := 6433713753386423 / 2 ^ 57) (by decide +kernel)
  refine ⟨⟨a.1, ?_⟩, ⟨b.1, ?_⟩, ⟨c.1, ?_⟩⟩
  · rw [show val (f64w wS3) = _ from a.2, abs_le]; push_cast; constructor <;> norm_num
  · rw [show val (f64w wS5) = _ from b.2, abs_le]; push_cast; constructor <;> norm_num
  · rw [show val (f64w wS7) = _ from c.2, abs_le]; push_cast; constructor <;> norm_num

/-- **`asinSmall`**, for `|x| ≤ 2^-6`. -/
theorem asinSmall_acc (m : Mode) {x : Binary32} (fx : F32.Fin32 x) (hx : |F32.val x| ≤ 1 / 64) :
    Fin64 (asinSmall m x) ∧
      |val (asinSmall m x) - arcsin (F32.val x)| ≤ |F32.val x| / 2 ^ 50 + 1 / 2 ^ 190 := by
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, ⟨f7, h7⟩⟩ := wS_spec
  obtain ⟨fz, vz⟩ := extM_spec m fx
  have c1 : ∀ {c d : ℝ}, |c - d| ≤ 1 / 2 ^ 55 → |d| ≤ 1 / 2 → |c| ≤ 1 := fun h h' => by
    have := abs_le_of_sub h; linarith only [this, h']
  have b3 := c1 h3 (by norm_num [abs_of_pos]); have b5 := c1 h5 (by norm_num [abs_of_pos])
  have b7 := c1 h7 (by norm_num [abs_of_pos])
  rw [← vz] at hx ⊢
  obtain ⟨fS, eS, bS⟩ := rm_mul m fz fz hx hx (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rm_mul m fz fS hx bS (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rm_fma m fS f7 f5 bS b7 b5 (by norm_num)
  obtain ⟨fp, ep, bp⟩ := rm_fma m fS fq f3 bS bq b3 (by norm_num)
  obtain ⟨fy, ey, -⟩ := rm_fma m fT fp fz bT bp hx (by norm_num)
  exact ⟨fy, asin_real hx h3 h5 h7 (wk eS) (wk eq) (wk ep) (wk eT) (wk ey) rfl⟩

/-- `c_0 + c_1·s` against the series `1/6 + 3/40·s + 15/336·s²`, times `s`: `6·2^-46` on `[0, 2^-12]`. -/
private theorem interp_real {s A B : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4096)
    (hA : |A + 2058 / 2 ^ 40| ≤ 1 / 2 ^ 40) (hB : |B - 4946 / 2 ^ 28| ≤ 1 / 2 ^ 28) :
    |s * (A + B * s - 15 / 336 * (s * s))| ≤ 6 / 2 ^ 46 := by
  obtain ⟨a1, a2⟩ := abs_le.1 hA
  obtain ⟨b1, b2⟩ := abs_le.1 hB
  obtain ⟨t, ht⟩ : ∃ t, s = t / 4096 := ⟨s * 4096, by ring⟩
  have t0 : 0 ≤ t := by rw [ht] at h0; linarith only [h0]
  have t1 : t ≤ 1 := by rw [ht] at h1; linarith only [h1]
  have b3 : B * t ≤ 4947 / 2 ^ 28 * t := mul_le_mul_of_nonneg_right (by linarith only [b2]) t0
  have b4 : 4945 / 2 ^ 28 * t ≤ B * t := mul_le_mul_of_nonneg_right (by linarith only [b1]) t0
  obtain ⟨E, hE⟩ : ∃ E, E = A + B * s - 15 / 336 * (s * s) := ⟨_, rfl⟩
  have e1 : E ≤ -2057 / 2 ^ 40 + 4947 / 2 ^ 40 * t - 2925 / 2 ^ 40 * (t * t) := by
    rw [hE, ht]; norm_num at a2 b3 ⊢; linarith only [a2, b3, mul_nonneg t0 t0]
  have e2 : -2059 / 2 ^ 40 + 4945 / 2 ^ 40 * t - 2926 / 2 ^ 40 * (t * t) ≤ E := by
    rw [hE, ht]; norm_num at a1 b4 ⊢; linarith only [a1, b4, mul_nonneg t0 t0]
  rw [← hE, ht, div_mul_eq_mul_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4096),
    div_le_iff₀ (by norm_num), abs_le]
  have m1 := mul_le_mul_of_nonneg_left e1 t0
  have m2 := mul_le_mul_of_nonneg_left e2 t0
  constructor
  · refine le_trans ?_ m2
    nlinarith only [t0, t1, mul_nonneg t0 (sq_nonneg (t - 1 / 4)), mul_nonneg t0 (sub_nonneg.2 t1),
      mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)]
  · refine m1.trans ?_
    nlinarith only [t0, t1, mul_nonneg t0 (sq_nonneg (t - 1)), mul_nonneg t0 (sub_nonneg.2 t1),
      mul_nonneg t0 (sq_nonneg (t - 4 / 5))]

/-- **The error of a cubic correction** `c_0 + c_1·s`, on real numbers: `T·P` is within `7·2^-52` of
`arcsin X - X`. -/
theorem cubic_real {X S T P c0 c1 : ℝ} (hX : |X| ≤ 1 / 64)
    (h0 : |c0 - 1 / 6 + 2058 / 2 ^ 40| ≤ 1 / 2 ^ 40) (h1 : |c1 - 3 / 40 - 4946 / 2 ^ 28| ≤ 1 / 2 ^ 28)
    (eS : |S - X * X| ≤ 1 / 4503599627370496 * |X * X| + 1 / 2 ^ 199)
    (eP : |P - (S * c1 + c0)| ≤ 1 / 4503599627370496 * |S * c1 + c0| + 1 / 2 ^ 199)
    (eT : |T - X * S| ≤ 1 / 4503599627370496 * |X * S| + 1 / 2 ^ 199) :
    |T * P - (arcsin X - X)| ≤ 7 / 2 ^ 52 ∧ |T * P| ≤ 1 / 2 ^ 19 := by
  have ha0 := abs_nonneg X
  have hXX : |X * X| ≤ 1 / 4096 := by
    have := pm hX hX; norm_num at this ⊢; exact this
  have hSd : |S - X * X| ≤ 1 / 2 ^ 63 := by linarith only [eS, hXX]
  have hS : |S| ≤ 1 / 4000 := by have := abs_le_of_sub eS; linarith only [this, hXX]
  have hc1 : |c1| ≤ 1 / 10 := by
    obtain ⟨a, b⟩ := abs_le.1 h1; rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a, b]
  have hc0 : |c0| ≤ 1 / 5 := by
    obtain ⟨a, b⟩ := abs_le.1 h0; rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a, b]
  have hSc := pm hS hc1
  have hP1 : |P - (X * X * c1 + c0)| ≤ 1 / 2 ^ 53 := by
    have e : P - (X * X * c1 + c0) = (P - (S * c1 + c0)) + (S - X * X) * c1 := by ring
    have k1 := abs_add_le (P - (S * c1 + c0)) ((S - X * X) * c1)
    have k2 := pm hSd hc1
    have k3 := abs_add_le (S * c1) c0
    rw [e]; linarith only [k1, k2, k3, hSc, hc0, eP]
  have hPa : |P| ≤ 1 / 4 := by
    have := abs_le_of_sub hP1
    have k := abs_add_le (X * X * c1) c0
    have k2 := pm hXX hc1
    linarith only [this, k, k2, hc0]
  have hXS := pm hX hS
  have hTd : |T - X * (X * X)| ≤ 1 / 2 ^ 64 := by
    have e : T - X * (X * X) = (T - X * S) + X * (S - X * X) := by ring
    have k := abs_add_le (T - X * S) (X * (S - X * X))
    have k2 := pm hX hSd
    rw [e]; linarith only [k, k2, eT, hXS]
  have hX3 : |X * (X * X)| ≤ 1 / 2 ^ 18 := by
    have := pm hX hXX; norm_num at this ⊢; exact this
  -- the interpolant
  have hs0 : 0 ≤ X * X := mul_self_nonneg X
  have hI := interp_real (s := X * X) (A := c0 - 1 / 6) (B := c1 - 3 / 40) hs0
    (by rwa [abs_of_nonneg hs0] at hXX) h0 h1
  have hP := Mathri.Real.arcsin_taylor7 hX
  have h9 : |X| ^ 9 ≤ 1 / 2 ^ 54 := (pow_le_pow_left₀ ha0 hX 9).trans (by norm_num)
  have e : T * P - (arcsin X - X) = (T - X * (X * X)) * P + X * (X * X) * (P - (X * X * c1 + c0)) +
      X * (X * X * (c0 - 1 / 6 + (c1 - 3 / 40) * (X * X) - 15 / 336 * (X * X * (X * X)))) +
        -(arcsin X - Mathri.Real.arcsinP7 X) := by unfold Mathri.Real.arcsinP7; ring
  have t := abs_add4 ((T - X * (X * X)) * P) (X * (X * X) * (P - (X * X * c1 + c0)))
    (X * (X * X * (c0 - 1 / 6 + (c1 - 3 / 40) * (X * X) - 15 / 336 * (X * X * (X * X)))))
    (-(arcsin X - Mathri.Real.arcsinP7 X))
  have t1 := pm hTd hPa
  have t2 := pm hX3 hP1
  have t3 := pm hX hI
  rw [abs_neg] at t
  constructor
  · rw [e]; linarith only [t, t1, t2, t3, hP, h9]
  · have hTa := abs_le_of_sub hTd
    exact (pm (show |T| ≤ 1 / 2 ^ 17 by linarith only [hTa, hX3]) hPa).trans (by norm_num)

private theorem wA_spec : (Fin64 (f64w wA0) ∧ |val (f64w wA0) - 1 / 6 + 2058 / 2 ^ 40| ≤ 1 / 2 ^ 40) ∧
    (Fin64 (f64w wA1) ∧ |val (f64w wA1) - 3 / 40 - 4946 / 2 ^ 28| ≤ 1 / 2 ^ 28) ∧
    (Fin64 (f64w wAH) ∧ |val (f64w wAH) - π / 2| ≤ 1 / 2 ^ 52 ∧ |val (f64w wAH)| ≤ 2) := by
  have a := of_decodes (w := wA0) (q := (2 ^ 52 + 0x555555150a7eb) / 2 ^ 55) (by decide +kernel)
  have b := of_decodes (w := wA1) (q := (2 ^ 52 + 0x334684b43988c) / 2 ^ 56) (by decide +kernel)
  have c := of_decodes (w := wAH) (q := (2 ^ 52 + 0x921fb54442d19) / 2 ^ 52) (by decide +kernel)
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  refine ⟨⟨a.1, ?_⟩, ⟨b.1, ?_⟩, c.1, ?_, ?_⟩
  · rw [show val (f64w wA0) = _ from a.2, abs_le]; push_cast; constructor <;> norm_num
  · rw [show val (f64w wA1) = _ from b.2, abs_le]; push_cast; constructor <;> norm_num
  · rw [show val (f64w wAH) = _ from c.2, abs_le]; push_cast
    norm_num at h1 h2 ⊢; constructor <;> linarith only [h1, h2]
  · rw [show val (f64w wAH) = _ from c.2, abs_le]; push_cast; constructor <;> norm_num

/-- **`acosSmall`**, for `|x| ≤ 2^-6`. -/
theorem acosSmall_acc (m : Mode) {x : Binary32} (fx : F32.Fin32 x) (hx : |F32.val x| ≤ 1 / 64) :
    Fin64 (acosSmall m x) ∧ |val (acosSmall m x) - arccos (F32.val x)| ≤ 12 / 2 ^ 52 := by
  obtain ⟨⟨f0, h0⟩, ⟨f1, h1⟩, fH, hH, bH⟩ := wA_spec
  obtain ⟨fz, vz⟩ := extM_spec m fx
  have b0 : |val (f64w wA0)| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.1 h0; rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a, b]
  have b1 : |val (f64w wA1)| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.1 h1; rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a, b]
  rw [← vz] at hx ⊢
  obtain ⟨fS, eS, bS⟩ := rm_mul m fz fz hx hx (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rm_mul m fz fS hx bS (by norm_num)
  obtain ⟨fP, eP, bP⟩ := rm_fma m fS f1 f0 bS b1 b0 (by norm_num)
  obtain ⟨hc, hcb⟩ := cubic_real hx h0 h1 (wk eS) (wk eP) (wk eT)
  obtain ⟨fD, eD⟩ := subM_err m fH fz (by
    have t := abs_sub (val (f64w wAH)) (val (extM m x))
    have : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [t, hx, bH, this])
  replace eD := wk eD
  have bHz := abs_sub (val (f64w wAH)) (val (extM m x))
  have bD : |val (ExecFloat.Binary.sub (f64w wAH) (extM m x) m)| ≤ 3 := by
    have := abs_le_of_sub eD; linarith only [this, bHz, hx, bH]
  have bT' : |val (-(ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.mul (extM m x) (extM m x) m) m))| ≤
      2 * (1 / 64 * (2 * (1 / 64 * (1 / 64)) + 1)) + 1 := by rw [val_neg fT, abs_neg]; exact bT
  obtain ⟨fy, ey, -⟩ := rm_fma m (neg_fin fT) fP fD bT' bP bD (by norm_num)
  replace ey := wk ey
  refine ⟨fy, ?_⟩
  rw [val_neg fT] at ey
  change |val (acosSmall m x) - _| ≤ _ at ey
  generalize val (mul64M m (extM m x) (mul64M m (extM m x) (extM m x))) = T at *
  generalize val (fma64M m (mul64M m (extM m x) (extM m x)) (f64w wA1) (f64w wA0)) = P at *
  generalize val (sub64M m (f64w wAH) (extM m x)) = D at *
  generalize val (f64w wAH) = H at *
  generalize val (acosSmall m x) = y at *
  generalize val (extM m x) = X at *
  have hHX : |H - X| ≤ 8 / 5 := by
    have p1 := Real.pi_gt_d2; have p2 := Real.pi_lt_d2
    obtain ⟨a, b⟩ := abs_le.1 hH; obtain ⟨c, d⟩ := abs_le.1 hx
    rw [abs_le]; norm_num at a b p1 p2 ⊢; constructor <;> linarith only [a, b, c, d, p1, p2]
  have bTD : |-T * P + D| ≤ 17 / 10 := by
    have k := abs_add_le (-T * P) D
    rw [neg_mul, abs_neg] at k
    have k2 := abs_le_of_sub eD
    rw [neg_mul]; linarith only [k, k2, hcb, hHX]
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have e : y - (π / 2 - arcsin X) = (y - (-T * P + D)) + (D - (H - X)) + (H - π / 2) +
      -(T * P - (arcsin X - X)) := by ring
  have t := abs_add4 (y - (-T * P + D)) (D - (H - X)) (H - π / 2) (-(T * P - (arcsin X - X)))
  rw [abs_neg] at t
  rw [e]; linarith only [t, ey, eD, hH, hc, hHX, bTD]

end Mathri.Atan.ArcRow
