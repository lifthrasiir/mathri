/-
The promises of the complex powers `cpow`, `cpowr` (`z^w`), `cpown` (`z^n`) and `ccompoundn`
(`(1 + z)^n`), all of one shape: `exp(w·log u)`, `u = z` or `1 + z` (`powV`), with the principal
logarithm. The branch cut is the negative real axis of `u`, where the sign of a zero imaginary part of
`z` says the side (`Mathri.Complex.Log.clogV`).

The error grows with the condition `κ = |w|·|log u|` (`powK`): on finite arguments with `u ≠ 0` and
`κ ≤ 2^40`, each part is within `2^p·(1 + κ)` binary64 ulp, or `2^p + κ·2^-20` binary32 ulp, of the
modulus of the exact result (`Mathri.Complex.NClose64`). Nothing is said of a larger `κ`, where the
result overflows or underflows unless `w·log u` is close to an imaginary number. The functions have the
suffix `_pnNk`, for `2^N·(1 + κ)` ulp of the modulus; the binary32 promise is stronger than that.

No standard has special values for these functions; ISO C (G.6.4.1) lets `cpow` be
`cexp(w·clog(z))`. Here:
* `w = 0`: `1 + i0` for `cpow`, `cpown` and `ccompoundn`, whatever `z` is, a NaN too (as the real `pow`);
  for `cpowr` only for a finite `z ≠ 0`, otherwise NaN + i NaN (as the real `powr`). Below, `w ≠ 0`.
* `u = 0`: `+0 + i0` for `Re w > 0`, `+∞ + i NaN` for `Re w < 0` (divide-by-zero is raised), and
  NaN + i NaN for `Re w = 0` (`Lim64`);
* an infinite part of `z` and a finite `w`: `+∞ + i NaN` for `Re w > 0`, `+0 + i0` for `Re w < 0`, and
  NaN + i NaN for `Re w = 0`;
* an infinite or NaN part of `w`, or a NaN part of `z` without an infinite one: NaN + i NaN;
* `cpown` for `n = 1` is `z` itself.
-/
module

public import Mathri.Complex.Norm
public import Mathri.Complex.Log.Spec

@[expose] public section

namespace Mathri.Complex.Pow

open FloatLib.Floats
open Mathri.Complex.Log (clogV off isNegZero32 isNegZero64)

/-- `u^w = exp(w·log u)`, `u = z` or `1 + z`, `z = x + iy`; `below` for the lower side of the cut. -/
noncomputable def powV (one : Bool) (x y : ℝ) (below : Bool) (w : ℂ) : ℂ :=
  Complex.exp (w * clogV 1 (off one + x) y below)

/-- The condition `|w|·|log u|`. -/
noncomputable def powK (one : Bool) (x y : ℝ) (below : Bool) (w : ℂ) : ℝ :=
  ‖w‖ * ‖clogV 1 (off one + x) y below‖

/-- Off the lower side of the cut, the power is Mathlib's. -/
theorem powV_eq_cpow {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) (w : ℂ) :
    powV false x y false w = (⟨x, y⟩ : ℂ) ^ w := by
  have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro e
    rcases h with h | h
    · exact h (congrArg Complex.re e)
    · exact h (congrArg Complex.im e)
  rw [Complex.cpow_def_of_ne_zero h0, mul_comm]
  unfold powV clogV off
  simp only [Bool.false_eq_true, ite_false, zero_add, Complex.ofReal_one, div_one]

/-- `z^1`, on either side of the cut. -/
theorem powV_one {x y : ℝ} {b : Bool} (h : x ≠ 0 ∨ y ≠ 0) (hb : b = true → y = 0) :
    powV false x y b 1 = ⟨x, y⟩ := by
  have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro e
    rcases h with h | h
    · exact h (congrArg Complex.re e)
    · exact h (congrArg Complex.im e)
  unfold powV clogV off
  simp only [Bool.false_eq_true, ite_false, zero_add, Complex.ofReal_one, div_one, one_mul]
  cases b
  · exact Complex.exp_log h0
  · rw [ite_eq_left rfl, Complex.exp_conj, Complex.exp_log h0]
    refine Complex.ext rfl ?_
    rw [Complex.conj_im]
    change -y = y
    rw [hb rfl, neg_zero]

/-! ## binary64 -/

/-- NaN + i NaN. -/
def Nan2_64 (r : Binary64 × Binary64) : Prop := NaN64 r.1 ∧ NaN64 r.2

/-- The limit at `u = 0`, for `s = Re w`, or at infinity, for `s = -Re w`. -/
def Lim64 (r : Binary64 × Binary64) (s : ℝ) : Prop :=
  (0 < s → r = (F64.zero64, F64.zero64)) ∧ (s < 0 → r.1 = F64.inf64 ∧ NaN64 r.2) ∧
    (s = 0 → Nan2_64 r)

/-- The special values with `w ≠ 0` (see the header): `f x y c d` is on `x + iy` and `c + id`. -/
def PowEnds64 (one : Bool) (f : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64) :
    Prop :=
  (∀ x y c d, F64.Fin64 x → F64.Fin64 y → off one + F64.val x = 0 → F64.val y = 0 →
    F64.Fin64 c → F64.Fin64 d → (F64.val c ≠ 0 ∨ F64.val d ≠ 0) → Lim64 (f x y c d) (F64.val c)) ∧
  (∀ x y c d, Inf64 x ∨ Inf64 y → F64.Fin64 c → F64.Fin64 d →
    (F64.val c ≠ 0 ∨ F64.val d ≠ 0) → Lim64 (f x y c d) (-F64.val c)) ∧
  (∀ x y c d, ¬ F64.Fin64 c ∨ ¬ F64.Fin64 d → Nan2_64 (f x y c d)) ∧
  (∀ x y c d, NaN64 x ∨ NaN64 y → ¬ Inf64 x → ¬ Inf64 y → F64.Fin64 c → F64.Fin64 d →
    (F64.val c ≠ 0 ∨ F64.val d ≠ 0) → Nan2_64 (f x y c d))

/-- The finite arguments, for an accuracy `e κ` in binary64 ulps of the modulus. -/
def PowMain64 (one : Bool) (f : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64)
    (e : ℝ → ℝ) : Prop :=
  ∀ x y c d, F64.Fin64 x → F64.Fin64 y → F64.Fin64 c → F64.Fin64 d →
    (off one + F64.val x ≠ 0 ∨ F64.val y ≠ 0) →
    powK one (F64.val x) (F64.val y) (isNegZero64 y) (c64 (c, d)) ≤ 2 ^ 40 →
    NClose64 (f x y c d) (powV one (F64.val x) (F64.val y) (isNegZero64 y) (c64 (c, d)))
      (e (powK one (F64.val x) (F64.val y) (isNegZero64 y) (c64 (c, d))))

/-- `w = 0`: 1, but for `cpowr` (`powr`) only at a finite `z ≠ 0`. -/
def PowZero64 (powr : Bool) (f : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64) :
    Prop :=
  ∀ x y c d, F64.Fin64 c → F64.Fin64 d → F64.val c = 0 → F64.val d = 0 →
    if powr = true ∧ ¬ (F64.Fin64 x ∧ F64.Fin64 y ∧ (F64.val x ≠ 0 ∨ F64.val y ≠ 0)) then
      Nan2_64 (f x y c d)
    else f x y c d = (ExecFloat.Binary.ofNatBits 0x3ff0000000000000, F64.zero64)

/-- The promise of `cpow` and `cpowr`. -/
def CpowSpec64 (powr : Bool)
    (f : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64) (p : ℤ) : Prop :=
  PowMain64 false f (fun κ => 2 ^ p * (1 + κ)) ∧ PowZero64 powr f ∧ PowEnds64 false f

/-- The special values with an integer exponent `n ≠ 0`. -/
def PownEnds64 (one : Bool) (f : Binary64 → Binary64 → BitVec 64 → Binary64 × Binary64)
    (n : BitVec 64) : Prop :=
  (∀ x y, F64.Fin64 x → F64.Fin64 y → off one + F64.val x = 0 → F64.val y = 0 →
    Lim64 (f x y n) n.toInt) ∧
  (∀ x y, Inf64 x ∨ Inf64 y → Lim64 (f x y n) (-n.toInt)) ∧
  (∀ x y, NaN64 x ∨ NaN64 y → ¬ Inf64 x → ¬ Inf64 y → Nan2_64 (f x y n))

/-- The finite arguments of an integer power. -/
def PownMain64 (one : Bool) (f : Binary64 → Binary64 → BitVec 64 → Binary64 × Binary64)
    (e : ℝ → ℝ) : Prop :=
  ∀ x y n, F64.Fin64 x → F64.Fin64 y → (off one + F64.val x ≠ 0 ∨ F64.val y ≠ 0) →
    powK one (F64.val x) (F64.val y) (isNegZero64 y) n.toInt ≤ 2 ^ 40 →
    NClose64 (f x y n) (powV one (F64.val x) (F64.val y) (isNegZero64 y) n.toInt)
      (e (powK one (F64.val x) (F64.val y) (isNegZero64 y) n.toInt))

/-- The promise of `cpown` (`one = false`) and `ccompoundn` (`one = true`). -/
def CpownSpec64 (one : Bool) (f : Binary64 → Binary64 → BitVec 64 → Binary64 × Binary64)
    (p : ℤ) : Prop :=
  PownMain64 one f (fun κ => 2 ^ p * (1 + κ)) ∧
  (∀ x y, f x y 0 = (ExecFloat.Binary.ofNatBits 0x3ff0000000000000, F64.zero64)) ∧
  (one = false → ∀ x y, f x y 1 = (x, y)) ∧
  (∀ n, n ≠ 0 → (one = false → n ≠ 1) → PownEnds64 one f n)

/-! ## binary32 -/

/-- NaN + i NaN. -/
def Nan2_32 (r : Binary32 × Binary32) : Prop := NaN32 r.1 ∧ NaN32 r.2

/-- As `Lim64`. -/
def Lim32 (r : Binary32 × Binary32) (s : ℝ) : Prop :=
  (0 < s → r = (F32.zero32, F32.zero32)) ∧ (s < 0 → r.1 = F32.inf32 ∧ NaN32 r.2) ∧
    (s = 0 → Nan2_32 r)

/-- As `PowEnds64`. -/
def PowEnds32 (one : Bool) (f : Binary32 → Binary32 → Binary32 → Binary32 → Binary32 × Binary32) :
    Prop :=
  (∀ x y c d, F32.Fin32 x → F32.Fin32 y → off one + F32.val x = 0 → F32.val y = 0 →
    F32.Fin32 c → F32.Fin32 d → (F32.val c ≠ 0 ∨ F32.val d ≠ 0) → Lim32 (f x y c d) (F32.val c)) ∧
  (∀ x y c d, Inf32 x ∨ Inf32 y → F32.Fin32 c → F32.Fin32 d →
    (F32.val c ≠ 0 ∨ F32.val d ≠ 0) → Lim32 (f x y c d) (-F32.val c)) ∧
  (∀ x y c d, ¬ F32.Fin32 c ∨ ¬ F32.Fin32 d → Nan2_32 (f x y c d)) ∧
  (∀ x y c d, NaN32 x ∨ NaN32 y → ¬ Inf32 x → ¬ Inf32 y → F32.Fin32 c → F32.Fin32 d →
    (F32.val c ≠ 0 ∨ F32.val d ≠ 0) → Nan2_32 (f x y c d))

/-- As `PowMain64`. -/
def PowMain32 (one : Bool) (f : Binary32 → Binary32 → Binary32 → Binary32 → Binary32 × Binary32)
    (e : ℝ → ℝ) : Prop :=
  ∀ x y c d, F32.Fin32 x → F32.Fin32 y → F32.Fin32 c → F32.Fin32 d →
    (off one + F32.val x ≠ 0 ∨ F32.val y ≠ 0) →
    powK one (F32.val x) (F32.val y) (isNegZero32 y) (c32 (c, d)) ≤ 2 ^ 40 →
    NClose32 (f x y c d) (powV one (F32.val x) (F32.val y) (isNegZero32 y) (c32 (c, d)))
      (e (powK one (F32.val x) (F32.val y) (isNegZero32 y) (c32 (c, d))))

/-- As `PowZero64`. -/
def PowZero32 (powr : Bool) (f : Binary32 → Binary32 → Binary32 → Binary32 → Binary32 × Binary32) :
    Prop :=
  ∀ x y c d, F32.Fin32 c → F32.Fin32 d → F32.val c = 0 → F32.val d = 0 →
    if powr = true ∧ ¬ (F32.Fin32 x ∧ F32.Fin32 y ∧ (F32.val x ≠ 0 ∨ F32.val y ≠ 0)) then
      Nan2_32 (f x y c d)
    else f x y c d = (ExecFloat.Binary.ofNatBits 0x3f800000, F32.zero32)

/-- The promise of `cpowf` and `cpowrf`. -/
def CpowSpec32 (powr : Bool)
    (f : Binary32 → Binary32 → Binary32 → Binary32 → Binary32 × Binary32) (p : ℤ) : Prop :=
  PowMain32 false f (fun κ => 2 ^ p + κ * 2 ^ (-20 : ℤ)) ∧ PowZero32 powr f ∧ PowEnds32 false f

/-- As `PownEnds64`. -/
def PownEnds32 (one : Bool) (f : Binary32 → Binary32 → BitVec 64 → Binary32 × Binary32)
    (n : BitVec 64) : Prop :=
  (∀ x y, F32.Fin32 x → F32.Fin32 y → off one + F32.val x = 0 → F32.val y = 0 →
    Lim32 (f x y n) n.toInt) ∧
  (∀ x y, Inf32 x ∨ Inf32 y → Lim32 (f x y n) (-n.toInt)) ∧
  (∀ x y, NaN32 x ∨ NaN32 y → ¬ Inf32 x → ¬ Inf32 y → Nan2_32 (f x y n))

/-- As `PownMain64`. -/
def PownMain32 (one : Bool) (f : Binary32 → Binary32 → BitVec 64 → Binary32 × Binary32)
    (e : ℝ → ℝ) : Prop :=
  ∀ x y n, F32.Fin32 x → F32.Fin32 y → (off one + F32.val x ≠ 0 ∨ F32.val y ≠ 0) →
    powK one (F32.val x) (F32.val y) (isNegZero32 y) n.toInt ≤ 2 ^ 40 →
    NClose32 (f x y n) (powV one (F32.val x) (F32.val y) (isNegZero32 y) n.toInt)
      (e (powK one (F32.val x) (F32.val y) (isNegZero32 y) n.toInt))

/-- The promise of `cpownf` (`one = false`) and `ccompoundnf` (`one = true`). -/
def CpownSpec32 (one : Bool) (f : Binary32 → Binary32 → BitVec 64 → Binary32 × Binary32)
    (p : ℤ) : Prop :=
  PownMain32 one f (fun κ => 2 ^ p + κ * 2 ^ (-20 : ℤ)) ∧
  (∀ x y, f x y 0 = (ExecFloat.Binary.ofNatBits 0x3f800000, F32.zero32)) ∧
  (one = false → ∀ x y, f x y 1 = (x, y)) ∧
  (∀ n, n ≠ 0 → (one = false → n ≠ 1) → PownEnds32 one f n)

/-! ## A stronger promise implies a weaker one -/

theorem powK_nonneg (one : Bool) (x y : ℝ) (b : Bool) (w : ℂ) : 0 ≤ powK one x y b w :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem two_mono {m n : ℤ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem e64_mono {m n : ℤ} (h : m ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) :
    (2 : ℝ) ^ m * (1 + κ) ≤ 2 ^ n * (1 + κ) :=
  mul_le_mul_of_nonneg_right (two_mono h) (by linarith only [hκ])

theorem CpowSpec64.mono {powr : Bool}
    {f : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64} {m n : ℤ}
    (h : CpowSpec64 powr f m) (hmn : m ≤ n) : CpowSpec64 powr f n :=
  ⟨fun x y c d hx hy hc hd hz hκ => (h.1 x y c d hx hy hc hd hz hκ).mono
    (e64_mono hmn (powK_nonneg _ _ _ _ _)), h.2⟩

theorem CpownSpec64.mono {one : Bool} {f : Binary64 → Binary64 → BitVec 64 → Binary64 × Binary64}
    {m n : ℤ} (h : CpownSpec64 one f m) (hmn : m ≤ n) : CpownSpec64 one f n :=
  ⟨fun x y k hx hy hz hκ => (h.1 x y k hx hy hz hκ).mono
    (e64_mono hmn (powK_nonneg _ _ _ _ _)), h.2⟩

theorem CpowSpec32.mono {powr : Bool}
    {f : Binary32 → Binary32 → Binary32 → Binary32 → Binary32 × Binary32} {m n : ℤ}
    (h : CpowSpec32 powr f m) (hmn : m ≤ n) : CpowSpec32 powr f n :=
  ⟨fun x y c d hx hy hc hd hz hκ => (h.1 x y c d hx hy hc hd hz hκ).mono
    (add_le_add_left (two_mono hmn) _), h.2⟩

theorem CpownSpec32.mono {one : Bool} {f : Binary32 → Binary32 → BitVec 64 → Binary32 × Binary32}
    {m n : ℤ} (h : CpownSpec32 one f m) (hmn : m ≤ n) : CpownSpec32 one f n :=
  ⟨fun x y k hx hy hz hκ => (h.1 x y k hx hy hz hκ).mono
    (add_le_add_left (two_mono hmn) _), h.2⟩

end Mathri.Complex.Pow
