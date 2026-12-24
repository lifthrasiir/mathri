/-
The certificate of a table of polynomials for `tanh` (docs/exptab.md): over `2^-5 ≤ x < 8`, 16 cells to a
binade, the cell `j = 16·(e + 5) + i` is `[(32 + 2i)·h, (34 + 2i)·h)`, `h = 2^(e-5)`, and its row of eight
binary64 coefficients is a polynomial `P` in `x - c` about its centre `c = (33 + 2i)·h`.

`rowsGo` checks the rows by integer and rational arithmetic, which the kernel runs fast:

* `tanh c` and `tanh (c - h)` from powers of an enclosure of `e^(2h)` (`tanhN`);
* with `D(r) = P(r)·(cosh r + T·sinh r) - (T·cosh r + sinh r)`, `T = tanh c`, the Taylor polynomials for
  `cosh` and `sinh`: `|D| ≤ δ` on `|r| ≤ h`, by the sum of
  the Chebyshev coefficients of `D` in `r/h` (`polyLe`). As `D = (P - tanh(c + r))·(cosh r + T·sinh r)`,
  this bounds the error of `P` (`rowOK_spec`): `11.6·2^-52` relative to `tanh`;
* the sizes of the coefficients that the rounding error needs.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh.Tanh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## Polynomials as lists of coefficients -/

/-- `a₀ + x·(a₁ + x·(…))`. -/
noncomputable def evQ (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: l => a + x * evQ x l

noncomputable def evZ (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: l => a + x * evZ x l

def addQ : List ℚ → List ℚ → List ℚ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: addQ l m

def addZ : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: addZ l m

def smulQ (c : ℚ) (l : List ℚ) : List ℚ := l.map (c * ·)

def mulQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: l, m => addQ (smulQ a m) (0 :: mulQ l m)

theorem evQ_add (x : ℝ) : ∀ l m : List ℚ, evQ x (addQ l m) = evQ x l + evQ x m
  | [], m => by simp [addQ, evQ]
  | a :: l, [] => by simp [addQ, evQ]
  | a :: l, b :: m => by simp only [addQ, evQ, evQ_add x l m]; push_cast; ring

theorem evZ_add (x : ℝ) : ∀ l m : List ℤ, evZ x (addZ l m) = evZ x l + evZ x m
  | [], m => by simp [addZ, evZ]
  | a :: l, [] => by simp [addZ, evZ]
  | a :: l, b :: m => by simp only [addZ, evZ, evZ_add x l m]; push_cast; ring

theorem evQ_smul (x : ℝ) (c : ℚ) : ∀ l : List ℚ, evQ x (smulQ c l) = c * evQ x l
  | [] => by simp [smulQ, evQ]
  | a :: l => by
    have := evQ_smul x c l
    unfold smulQ at this ⊢
    simp only [List.map_cons, evQ, this]; push_cast; ring

theorem evQ_mul (x : ℝ) : ∀ l m : List ℚ, evQ x (mulQ l m) = evQ x l * evQ x m
  | [], m => by simp [mulQ, evQ]
  | a :: l, m => by simp only [mulQ, evQ_add, evQ_smul, evQ, evQ_mul x l m]; push_cast; ring

/-! ## A bound on `[-1, 1]` -/

/-- The coefficients in units of `2^-70`, rounded down. -/
def toZ (l : List ℚ) : List ℤ := l.map fun q => ⌊q * 2 ^ 70⌋

private theorem toZ_spec {x : ℝ} (hx : |x| ≤ 1) :
    ∀ l : List ℚ, |evQ x l * 2 ^ 70 - evZ x (toZ l)| ≤ (l.length : ℝ)
  | [] => by simp [toZ, evQ, evZ]
  | a :: l => by
    have ih := toZ_spec hx l
    unfold toZ at ih ⊢
    simp only [List.map_cons, evQ, evZ, List.length_cons]
    have h1 := Int.floor_le (a * 2 ^ 70)
    have h2 := Int.lt_floor_add_one (a * 2 ^ 70)
    have h1' : ((⌊a * 2 ^ 70⌋ : ℤ) : ℝ) ≤ a * 2 ^ 70 := by exact_mod_cast h1
    have h2' : (a : ℝ) * 2 ^ 70 < (⌊a * 2 ^ 70⌋ : ℤ) + 1 := by exact_mod_cast h2
    have e : (↑a + x * evQ x l) * 2 ^ 70 -
        (↑⌊a * 2 ^ 70⌋ + x * evZ x (l.map fun q => ⌊q * 2 ^ 70⌋)) =
        (a * 2 ^ 70 - ↑⌊a * 2 ^ 70⌋) +
          x * (evQ x l * 2 ^ 70 - evZ x (l.map fun q => ⌊q * 2 ^ 70⌋)) := by ring
    rw [e]
    have h3 := pm hx ih
    have h4 : |(a : ℝ) * 2 ^ 70 - ↑⌊a * 2 ^ 70⌋| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [h1', h2']
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith only [h3, h4]

/-- The value of a list of coefficients of the Chebyshev polynomials, `T_k(cos θ) = cos kθ`, from `k` up. -/
private noncomputable def evT (θ : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | k, a :: l => a * Real.cos (k * θ) + evT θ (k + 1) l

private theorem evT_add (θ : ℝ) : ∀ (k : ℕ) (l m : List ℤ), evT θ k (addZ l m) = evT θ k l + evT θ k m
  | _, [], m => by simp [addZ, evT]
  | _, a :: l, [] => by simp [addZ, evT]
  | k, a :: l, b :: m => by simp only [addZ, evT, evT_add θ (k + 1) l m]; push_cast; ring

/-- `2x·(…)` in Chebyshev coefficients: `2x·T_k = T_(k+1) + T_(k-1)`, `x·T_0 = T_1`. -/
def twoX (l : List ℤ) : List ℤ := addZ (0 :: l) (addZ [0, l.headD 0] l.tail)

private theorem evT_shift (θ : ℝ) : ∀ (k : ℕ) (l : List ℤ),
    evT θ (k + 2) l + evT θ k l = 2 * Real.cos θ * evT θ (k + 1) l
  | _, [] => by simp [evT]
  | k, a :: l => by
    have ih := evT_shift θ (k + 1) l
    have h : Real.cos (((k + 2 : ℕ) : ℝ) * θ) + Real.cos ((k : ℝ) * θ) =
        2 * Real.cos θ * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
      have h1 := Real.cos_add (((k + 1 : ℕ) : ℝ) * θ) θ
      have h2 := Real.cos_sub (((k + 1 : ℕ) : ℝ) * θ) θ
      rw [show ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ by push_cast; ring] at h1
      rw [show ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ by push_cast; ring] at h2
      rw [h1, h2]; ring
    simp only [evT]
    rw [show k + 2 + 1 = k + 1 + 2 by ring]
    linear_combination (a : ℝ) * h + ih

private theorem twoX_spec (θ : ℝ) (l : List ℤ) : evT θ 0 (twoX l) = 2 * Real.cos θ * evT θ 0 l := by
  unfold twoX
  rw [evT_add, evT_add]
  cases l with
  | nil => simp [evT]
  | cons a l =>
    have h := evT_shift θ 0 l
    simp only [evT, List.headD_cons, List.tail_cons, Nat.zero_add] at h ⊢
    push_cast
    simp only [zero_mul, Real.cos_zero, one_mul, mul_one, add_zero, zero_add]
    linear_combination h

/-- `2^#l·l(x)` in Chebyshev coefficients, by Horner's scheme. -/
def cheb : List ℤ → List ℤ
  | [] => []
  | a :: l => addZ [a * 2 ^ (l.length + 1)] (twoX (cheb l))

private theorem cheb_spec (θ : ℝ) :
    ∀ l : List ℤ, evT θ 0 (cheb l) = 2 ^ l.length * evZ (Real.cos θ) l
  | [] => by simp [cheb, evT, evZ]
  | a :: l => by
    rw [cheb, evT_add, twoX_spec, cheb_spec θ l]
    simp only [evT, evZ, List.length_cons]
    push_cast
    simp only [zero_mul, Real.cos_zero]
    ring

/-- The sum of the magnitudes. -/
def sumAbs : List ℤ → ℕ
  | [] => 0
  | a :: l => a.natAbs + sumAbs l

private theorem sumAbs_spec (θ : ℝ) : ∀ (k : ℕ) (l : List ℤ), |evT θ k l| ≤ sumAbs l
  | _, [] => by simp [evT, sumAbs]
  | k, a :: l => by
    have ih := sumAbs_spec θ (k + 1) l
    simp only [evT, sumAbs]
    push_cast
    have h := pm (le_refl |(a : ℝ)|) (Real.abs_cos_le_one (k * θ))
    refine (abs_add_le _ _).trans ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h, ih]

/-- `|l(x)| ≤ B·2^-70` on `[-1, 1]`: the sum of the Chebyshev coefficients. -/
def polyLe (B : ℕ) (l : List ℚ) : Bool :=
  let z := toZ l
  decide (sumAbs (cheb z) + l.length * 2 ^ z.length ≤ B * 2 ^ z.length)

theorem polyLe_spec {B : ℕ} {l : List ℚ} (h : polyLe B l = true) {x : ℝ} (hx : |x| ≤ 1) :
    |evQ x l| ≤ B / 2 ^ 70 := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  unfold polyLe at h
  simp only [decide_eq_true_eq] at h
  have h1 := sumAbs_spec (Real.arccos x) 0 (cheb (toZ l))
  rw [cheb_spec, Real.cos_arccos x1 x2] at h1
  have hP : (0 : ℝ) < 2 ^ (toZ l).length := by positivity
  rw [abs_mul, abs_of_pos hP] at h1
  have hc' : (sumAbs (cheb (toZ l)) : ℝ) + l.length * 2 ^ (toZ l).length ≤
      B * 2 ^ (toZ l).length := by exact_mod_cast h
  have h2 : |evZ x (toZ l)| + l.length ≤ B := by
    refine le_of_mul_le_mul_left ?_ hP
    linarith only [h1, hc']
  have h3 := toZ_spec hx l
  have h4 := abs_sub_abs_le_abs_sub (evQ x l * 2 ^ 70) (evZ x (toZ l))
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 70)] at h4
  rw [le_div_iff₀ (by positivity)]
  linarith only [h2, h3, h4]

/-! ## `tanh` at the multiples of `h` -/

/-- `e^(2^-9)` at 128 fractional bits, rounded down. -/
def eN : ℕ := 340947630378694842290534773400622385395

/-- `e^(2^(i-9))` at 128 fractional bits, from below and from above, by squaring. -/
def eLoN : ℕ → ℕ
  | 0 => eN
  | i + 1 => eLoN i * eLoN i / 2 ^ 128
def eHiN : ℕ → ℕ
  | 0 => eN + 1
  | i + 1 => eHiN i * eHiN i / 2 ^ 128 + 1

private theorem eN_mem : (eN : ℝ) / 2 ^ 128 ≤ Real.exp (1 / 512) ∧
    Real.exp (1 / 512) ≤ (eN + 1 : ℕ) / 2 ^ 128 := by
  have h := Real.exp_bound (x := 1 / 512) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 13) (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 512)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold eN
  norm_num
  constructor <;> linarith only [h1, h2]

private theorem e_mem : ∀ i : ℕ, (eLoN i : ℝ) / 2 ^ 128 ≤ Real.exp (2 ^ i / 512) ∧
    Real.exp (2 ^ i / 512) ≤ (eHiN i : ℝ) / 2 ^ 128
  | 0 => by simpa only [eLoN, eHiN, pow_zero] using eN_mem
  | i + 1 => by
    obtain ⟨a, b⟩ := e_mem i
    have e : Real.exp (2 ^ (i + 1) / 512) = Real.exp (2 ^ i / 512) * Real.exp (2 ^ i / 512) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have h0 : (0 : ℝ) ≤ (eLoN i : ℝ) / 2 ^ 128 := by positivity
    have hE := (Real.exp_pos (2 ^ i / 512 : ℝ)).le
    have a2 := mul_le_mul a a h0 hE
    have b2 := mul_le_mul b b hE (hE.trans b)
    have d1 : ((eLoN i * eLoN i / 2 ^ 128 : ℕ) : ℝ) ≤ (eLoN i * eLoN i : ℕ) / (2 ^ 128 : ℕ) :=
      Nat.cast_div_le
    have d2 : ((eHiN i * eHiN i : ℕ) : ℝ) / (2 ^ 128 : ℕ) ≤ (eHiN i * eHiN i / 2 ^ 128 + 1 : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)).le
    push_cast at d1 d2
    simp only [eLoN, eHiN]
    push_cast
    constructor
    · refine le_trans ?_ a2
      rw [div_mul_div_comm, ← div_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast d1) (by positivity)
    · refine b2.trans ?_
      rw [div_mul_div_comm, ← div_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast d2) (by positivity)

/-- `⌊2^100·tanh(n·h)⌋` or a little less, `h = 2^(i-10)`, from `e^(2nh)` below. -/
def tanhN (i n : ℕ) : ℕ :=
  2 ^ 100 * (eLoN i ^ n - 2 ^ (128 * n)) / (eLoN i ^ n + 2 ^ (128 * n))

/-- The upper bound of that value. -/
def tanhOK (i n : ℕ) : Bool :=
  decide (2 ^ (128 * n) ≤ eLoN i ^ n) &&
  decide (2 ^ 100 * eHiN i ^ n ≤ (tanhN i n + 2) * (eHiN i ^ n + 2 ^ (128 * n)) + 2 ^ 100 * 2 ^ (128 * n))

private theorem tanh_eq (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h0 := Real.exp_pos x
  have h1 : Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  field_simp
  ring

theorem tanhN_spec {i n : ℕ} (h : tanhOK i n = true) :
    (tanhN i n : ℝ) / 2 ^ 100 ≤ Real.tanh (n * (2 ^ i / 1024)) ∧
      Real.tanh (n * (2 ^ i / 1024)) ≤ (tanhN i n + 2 : ℝ) / 2 ^ 100 := by
  unfold tanhOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, b⟩ := e_mem i
  set E := Real.exp (2 ^ i / 512) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e : Real.exp (2 * (n * (2 ^ i / 1024))) = E ^ n := by
    rw [hE, ← Real.exp_nat_mul]; congr 1; ring
  rw [tanh_eq, e]
  set Q : ℕ := 2 ^ (128 * n) with hQ
  have hQ0 : (0 : ℝ) < Q := by rw [hQ]; positivity
  have hQe : ((2 : ℝ) ^ 128) ^ n = Q := by rw [hQ]; push_cast; rw [pow_mul]
  have a' : (eLoN i ^ n : ℕ) / (Q : ℝ) ≤ E ^ n := by
    have := pow_le_pow_left₀ (by positivity) a n
    rw [div_pow, hQe] at this; push_cast; exact this
  have b' : E ^ n ≤ (eHiN i ^ n : ℕ) / (Q : ℝ) := by
    have := pow_le_pow_left₀ hE0.le b n
    rw [div_pow, hQe] at this; push_cast; exact this
  set A : ℕ := eLoN i ^ n
  set B : ℕ := eHiN i ^ n
  have hEn : 0 < E ^ n := by positivity
  constructor
  · -- from below
    have hd : ((2 ^ 100 * (A - Q) / (A + Q) : ℕ) : ℝ) ≤ (2 ^ 100 * (A - Q) : ℕ) / (A + Q : ℕ) :=
      Nat.cast_div_le
    have hAQ : ((A - Q : ℕ) : ℝ) = A - Q := by rw [Nat.cast_sub h1]
    have hA : (0 : ℝ) < (A : ℝ) + Q := by positivity
    unfold tanhN
    rw [div_le_iff₀ (by positivity)]
    refine hd.trans ?_
    rw [Nat.cast_mul, hAQ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have h3 : 2 / (E ^ n + 1) ≤ 2 * Q / (A + Q) := by
      rw [div_le_div_iff₀ (by positivity) hA]
      rw [div_le_iff₀ hQ0] at a'
      linarith only [a']
    have h4 : (2 : ℝ) ^ 100 * (A - Q) / (A + Q) = (1 - 2 * Q / (A + Q)) * 2 ^ 100 := by
      field_simp; ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right (by linarith only [h3]) (by positivity)
  · have hB : (0 : ℝ) < (B : ℝ) + Q := by positivity
    have h2' : (2 : ℝ) ^ 100 * B ≤ (tanhN i n + 2) * (B + Q) + 2 ^ 100 * Q := by exact_mod_cast h2
    have h3 : 2 * Q / (B + Q) ≤ 2 / (E ^ n + 1) := by
      rw [div_le_div_iff₀ hB (by positivity)]
      rw [le_div_iff₀ hQ0] at b'
      linarith only [b']
    have h4 : 1 - 2 * (Q : ℝ) / (B + Q) ≤ (tanhN i n + 2 : ℝ) / 2 ^ 100 := by
      rw [le_div_iff₀ (by positivity)]
      have : (1 - 2 * (Q : ℝ) / (B + Q)) * 2 ^ 100 = (2 ^ 100 * B - 2 ^ 100 * Q) / (B + Q) := by
        field_simp; ring
      rw [this, div_le_iff₀ hB]
      linarith only [h2']
    linarith only [h3, h4]

/-! ## One row -/

/-- The rational value of a word, 0 if it is not finite (`finW`). -/
def rq (w : BitVec 64) : ℚ :=
  (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w.toNat : Binary64)).getD 0
def finW (w : BitVec 64) : Bool :=
  (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w.toNat : Binary64)).isSome

theorem finW_spec {w : BitVec 64} (h : finW w = true) :
    Fin64 (ExecFloat.Binary.ofNatBits w.toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = rq w := by
  unfold finW at h
  unfold rq
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  rw [hq]
  exact ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel _) hq,
    ExecFloat.Binary.toReal_of_toRat?_eq_some hq⟩

/-- The row's polynomial in `r = h·x`. -/
def pPoly (h a0 a1 a2 a3 a4 a5 a6 a7 : ℚ) : List ℚ :=
  [a0, a1 * h, a2 * h ^ 2, a3 * h ^ 3, a4 * h ^ 4, a5 * h ^ 5, a6 * h ^ 6, a7 * h ^ 7]

/-- The Taylor polynomial of `A·cosh r + B·sinh r`, `r = h·x`. -/
def csPoly (h A B : ℚ) : List ℚ :=
  [A, B * h, A * (h ^ 2 / 2), B * (h ^ 3 / 6), A * (h ^ 4 / 24), B * (h ^ 5 / 120),
    A * (h ^ 6 / 720), B * (h ^ 7 / 5040), A * (h ^ 8 / 40320), B * (h ^ 9 / 362880),
    A * (h ^ 10 / 3628800), B * (h ^ 11 / 39916800)]

/-- `P·(cosh r + T·sinh r) - (T·cosh r + sinh r)`. -/
def dPoly (h T a0 a1 a2 a3 a4 a5 a6 a7 : ℚ) : List ℚ :=
  addQ (mulQ (pPoly h a0 a1 a2 a3 a4 a5 a6 a7) (csPoly h 1 T)) (smulQ (-1) (csPoly h T 1))

/-- The coefficients' sizes, `A = a0`: what the rounding error needs. -/
def szOK (h a0 a1 a2 a3 a4 a5 a6 a7 : ℚ) : Bool :=
  decide (0 < a0) && decide (a0 ≤ 1) && decide (|a1| ≤ 1) && decide (|a2| ≤ 1) && decide (|a3| ≤ 1) &&
  decide (|a4| ≤ 1) && decide (|a5| ≤ 1) && decide (|a6| ≤ 1) && decide (|a7| ≤ 1) &&
  decide (|a1| * h ≤ a0 / 32) && decide (|a2| * h ^ 2 ≤ a0 / 2000) &&
  decide (|a3| * h ^ 3 ≤ a0 / 100000) && decide (|a4| * h ^ 4 ≤ a0 / 1000000) &&
  decide (|a5| * h ^ 5 ≤ a0 / 1000000) && decide (|a6| * h ^ 6 ≤ a0 / 1000000) &&
  decide (|a7| * h ^ 7 ≤ a0 / 1000000)

/-- The check of the row `j` for the cells `[(n - 1)·h, (n + 1)·h]`, `h = 2^(j/16 - 10)`,
`n = 33 + 2·(j mod 16)`. -/
def rowOK (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (j : ℕ) : Bool :=
  let i := j / 16
  let n := 33 + 2 * (j % 16)
  let h : ℚ := 2 ^ i / 1024
  let L := tanhN i (n - 1)
  let D := dPoly h (tanhN i n / 2 ^ 100) (rq w0) (rq w1) (rq w2) (rq w3) (rq w4) (rq w5) (rq w6) (rq w7)
  let B := 10 * 2 ^ 18 * L / 2 ^ 100
  finW w0 && finW w1 && finW w2 && finW w3 && finW w4 && finW w5 && finW w6 && finW w7 &&
  tanhOK i n && tanhOK i (n - 1) && decide (2 ^ 100 ≤ 33 * L) && decide (i ≤ 7) &&
  decide (rq w0 * 1000 * 2 ^ 100 ≤ 1032 * L) &&
  szOK h (rq w0) (rq w1) (rq w2) (rq w3) (rq w4) (rq w5) (rq w6) (rq w7) &&
  polyLe B D

/-- The Taylor polynomials of `cosh` and `sinh` on `|r| ≤ 1/8`. -/
private theorem taylor {r : ℝ} (hr : |r| ≤ 1 / 8) :
    |Real.cosh r - (1 + r ^ 2 / 2 + r ^ 4 / 24 + r ^ 6 / 720 + r ^ 8 / 40320 + r ^ 10 / 3628800)| ≤
        1 / 2 ^ 64 ∧
      |Real.sinh r - (r + r ^ 3 / 6 + r ^ 5 / 120 + r ^ 7 / 5040 + r ^ 9 / 362880 +
        r ^ 11 / 39916800)| ≤ 1 / 2 ^ 64 := by
  have b1 := Real.exp_bound (x := r) (hr.trans (by norm_num)) (n := 12) (by norm_num)
  have b2 := Real.exp_bound (x := -r) (by rw [abs_neg]; exact hr.trans (by norm_num)) (n := 12)
    (by norm_num)
  rw [abs_neg] at b2
  have hrem : |r| ^ 12 * ((Nat.succ 12 : ℝ) / ((Nat.factorial 12 : ℝ) * 12)) ≤ 1 / 2 ^ 64 := by
    have h1 : |r| ^ 12 ≤ (1 / 8) ^ 12 := pow_le_pow_left₀ (abs_nonneg r) hr 12
    have hf : ((Nat.succ 12 : ℝ) / ((Nat.factorial 12 : ℝ) * 12)) ≤ 1 / 2 ^ 28 := by
      simp [Nat.factorial]; norm_num
    exact (mul_le_mul h1 hf (by positivity) (by norm_num)).trans (by norm_num)
  have es : ∑ i ∈ Finset.range 12, r ^ i / (i.factorial : ℝ) +
      ∑ i ∈ Finset.range 12, (-r) ^ i / (i.factorial : ℝ) = 2 * (1 + r ^ 2 / 2 + r ^ 4 / 24 +
        r ^ 6 / 720 + r ^ 8 / 40320 + r ^ 10 / 3628800) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  have ed : ∑ i ∈ Finset.range 12, r ^ i / (i.factorial : ℝ) -
      ∑ i ∈ Finset.range 12, (-r) ^ i / (i.factorial : ℝ) = 2 * (r + r ^ 3 / 6 + r ^ 5 / 120 +
        r ^ 7 / 5040 + r ^ 9 / 362880 + r ^ 11 / 39916800) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  have c1 := abs_le.1 (b1.trans hrem)
  have c2 := abs_le.1 (b2.trans hrem)
  rw [Real.cosh_eq, Real.sinh_eq, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [c1.1, c1.2, c2.1, c2.2, es, ed]

/-- `|P - tanh(c + r)|` from the bound of `D`, `T` for `tanh c`. -/
private theorem of_D {P T t C S r c T0 : ℝ} (hr : |r| ≤ 1 / 8) (hP : |P| ≤ 2)
    (ht : t = Real.tanh c) (hT : |t - T| ≤ 1 / 2 ^ 99) (hC : |Real.cosh r - C| ≤ 1 / 2 ^ 64)
    (hS : |Real.sinh r - S| ≤ 1 / 2 ^ 64) (h0 : 1 / 33 ≤ T0)
    (hD : |P * (C + T * S) - (T * C + S)| ≤ 10 / 2 ^ 52 * T0) :
    |P - Real.tanh (c + r)| ≤ 116 / 10 / 2 ^ 52 * T0 := by
  have t1 : |t| ≤ 1 := by rw [ht]; exact (Real.abs_tanh_lt_one c).le
  have hc0 := Real.cosh_pos r
  have hcr : |Real.sinh r| ≤ Real.cosh r := by
    rw [Real.abs_sinh, ← Real.cosh_abs r]; exact (Real.sinh_lt_cosh _).le
  -- the denominator
  have hG : 7 / 8 ≤ Real.cosh r + t * Real.sinh r := by
    have h1 := pm t1 (le_refl |Real.sinh r|)
    have h2 := neg_abs_le (t * Real.sinh r)
    have h3 : Real.cosh r - |Real.sinh r| = Real.exp (-|r|) := by
      rw [Real.abs_sinh, ← Real.cosh_abs r, Real.cosh_sub_sinh]
    have h4 := Real.add_one_le_exp (-|r|)
    linarith only [h1, h2, h3, h4, hr]
  have hG0 : 0 < Real.cosh r + t * Real.sinh r := by linarith only [hG]
  have hch : Real.cosh r ≤ 2 := by
    have h1 := Real.cosh_sub_sinh |r|
    have h2 := Real.cosh_add_sinh |r|
    have h3 : Real.exp (-|r|) ≤ 1 := by simp
    have h4 : Real.exp |r| ≤ 3 := by
      have := Real.exp_one_lt_d9
      have h5 := Real.exp_le_exp.2 (hr.trans (by norm_num : (1 : ℝ) / 8 ≤ 1))
      linarith only [this, h5]
    rw [← Real.cosh_abs r]
    linarith only [h1, h2, h3, h4]
  have hsh := hcr.trans hch
  have hch' : |Real.cosh r| ≤ 2 := by rw [abs_of_pos hc0]; exact hch
  -- `tanh`'s addition theorem
  have hadd : Real.tanh (c + r) * (Real.cosh r + t * Real.sinh r) = t * Real.cosh r + Real.sinh r := by
    have hcc := (Real.cosh_pos c).ne'
    have hsum : Real.cosh c * Real.cosh r + Real.sinh c * Real.sinh r ≠ 0 := by
      rw [← Real.cosh_add]; exact (Real.cosh_pos _).ne'
    rw [ht, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
    have e : Real.cosh r + Real.sinh c / Real.cosh c * Real.sinh r =
        (Real.cosh c * Real.cosh r + Real.sinh c * Real.sinh r) / Real.cosh c := by field_simp
    rw [e, div_mul_div_comm, div_eq_iff (mul_ne_zero hsum hcc)]
    field_simp
  have hTa : |T| ≤ 2 := by
    have h := abs_sub_abs_le_abs_sub T t
    rw [abs_sub_comm] at h
    have n : (1 : ℝ) / 2 ^ 99 ≤ 1 := by norm_num
    linarith only [h, hT, t1, n]
  have e : (P - Real.tanh (c + r)) * (Real.cosh r + t * Real.sinh r) =
      (P * (C + T * S) - (T * C + S)) +
      (P * ((Real.cosh r - C) + (T * (Real.sinh r - S) + (t - T) * Real.sinh r)) -
        (((t - T) * Real.cosh r + T * (Real.cosh r - C)) + (Real.sinh r - S))) := by
    rw [sub_mul, hadd]; ring
  have k1 := pm hTa hS
  have k2 := pm hT hsh
  have k3 := pm hT hch'
  have k4 := pm hTa hC
  have k5 : |(Real.cosh r - C) + (T * (Real.sinh r - S) + (t - T) * Real.sinh r)| ≤
      1 / 2 ^ 64 + (2 * (1 / 2 ^ 64) + 1 / 2 ^ 99 * 2) :=
    (abs_add_le _ _).trans (add_le_add hC ((abs_add_le _ _).trans (add_le_add k1 k2)))
  have k6 := pm hP k5
  have k7 : |((t - T) * Real.cosh r + T * (Real.cosh r - C)) + (Real.sinh r - S)| ≤
      1 / 2 ^ 99 * 2 + 2 * (1 / 2 ^ 64) + 1 / 2 ^ 64 :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k3 k4)) hS)
  have key : |(P - Real.tanh (c + r)) * (Real.cosh r + t * Real.sinh r)| ≤
      1015 / 100 / 2 ^ 52 * T0 := by
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add hD ((abs_sub _ _).trans (add_le_add k6 k7))).trans ?_)
    have n : 2 * (1 / 2 ^ 64 + (2 * (1 / 2 ^ 64) + 1 / 2 ^ 99 * 2)) +
      (1 / 2 ^ 99 * 2 + 2 * (1 / 2 ^ 64) + 1 / 2 ^ 64) ≤ 15 / 100 / 2 ^ 52 * (1 / 33 : ℝ) := by norm_num
    linarith only [n, h0]
  rw [abs_mul, abs_of_pos hG0] at key
  have h5 := mul_le_mul_of_nonneg_left hG (abs_nonneg (P - Real.tanh (c + r)))
  linarith only [key, h5, h0]

/-- What the coefficients of a row satisfy, `h` the half-width of its cells, `c` their centre. -/
structure RowP (h c : ℝ) (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) : Prop where
  pos : 0 < a0
  low : 1 / 33 ≤ Real.tanh (c - h)
  one : a0 ≤ 1 ∧ |a1| ≤ 1 ∧ |a2| ≤ 1 ∧ |a3| ≤ 1 ∧ |a4| ≤ 1 ∧ |a5| ≤ 1 ∧ |a6| ≤ 1 ∧ |a7| ≤ 1
  a0T : a0 ≤ 1032 / 1000 * Real.tanh (c - h)
  sz : |a1| * h ≤ a0 / 32 ∧ |a2| * h ^ 2 ≤ a0 / 2000 ∧ |a3| * h ^ 3 ≤ a0 / 100000 ∧
    |a4| * h ^ 4 ≤ a0 / 1000000 ∧ |a5| * h ^ 5 ≤ a0 / 1000000 ∧ |a6| * h ^ 6 ≤ a0 / 1000000 ∧
    |a7| * h ^ 7 ≤ a0 / 1000000
  err : ∀ r : ℝ, |r| ≤ h → |a0 + a1 * r + a2 * r ^ 2 + a3 * r ^ 3 + a4 * r ^ 4 + a5 * r ^ 5 +
    a6 * r ^ 6 + a7 * r ^ 7 - Real.tanh (c + r)| ≤ 116 / 10 / 2 ^ 52 * Real.tanh (c - h)

private theorem ev_p (h x a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) {b0 b1 b2 b3 b4 b5 b6 b7 k : ℚ}
    (e0 : a0 = b0) (e1 : a1 = b1) (e2 : a2 = b2) (e3 : a3 = b3) (e4 : a4 = b4) (e5 : a5 = b5)
    (e6 : a6 = b6) (e7 : a7 = b7) (ek : h = k) : evQ x (pPoly k b0 b1 b2 b3 b4 b5 b6 b7) =
      a0 + a1 * (h * x) + a2 * (h * x) ^ 2 + a3 * (h * x) ^ 3 + a4 * (h * x) ^ 4 +
        a5 * (h * x) ^ 5 + a6 * (h * x) ^ 6 + a7 * (h * x) ^ 7 := by
  subst e0 e1 e2 e3 e4 e5 e6 e7 ek
  simp only [pPoly, evQ]; push_cast; ring

private theorem ev_cs (x : ℝ) (k A B : ℚ) : evQ x (csPoly k A B) =
    A * (1 + (k * x) ^ 2 / 2 + (k * x) ^ 4 / 24 + (k * x) ^ 6 / 720 + (k * x) ^ 8 / 40320 +
      (k * x) ^ 10 / 3628800) +
    B * (k * x + (k * x) ^ 3 / 6 + (k * x) ^ 5 / 120 + (k * x) ^ 7 / 5040 + (k * x) ^ 9 / 362880 +
        (k * x) ^ 11 / 39916800) := by
  simp only [csPoly, evQ]; push_cast; ring

private theorem szOK_spec {h a0 a1 a2 a3 a4 a5 a6 a7 : ℚ} (H : szOK h a0 a1 a2 a3 a4 a5 a6 a7 = true) :
    (0 : ℝ) < a0 ∧ ((a0 : ℝ) ≤ 1 ∧ |(a1 : ℝ)| ≤ 1 ∧ |(a2 : ℝ)| ≤ 1 ∧ |(a3 : ℝ)| ≤ 1 ∧
      |(a4 : ℝ)| ≤ 1 ∧ |(a5 : ℝ)| ≤ 1 ∧ |(a6 : ℝ)| ≤ 1 ∧ |(a7 : ℝ)| ≤ 1) ∧
    (|(a1 : ℝ)| * h ≤ a0 / 32 ∧ |(a2 : ℝ)| * h ^ 2 ≤ a0 / 2000 ∧ |(a3 : ℝ)| * h ^ 3 ≤ a0 / 100000 ∧
      |(a4 : ℝ)| * h ^ 4 ≤ a0 / 1000000 ∧ |(a5 : ℝ)| * h ^ 5 ≤ a0 / 1000000 ∧
      |(a6 : ℝ)| * h ^ 6 ≤ a0 / 1000000 ∧ |(a7 : ℝ)| * h ^ 7 ≤ a0 / 1000000) := by
  unfold szOK at H
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, k0⟩, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, l1⟩, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩ := H
  refine ⟨by exact_mod_cast h0, ⟨by exact_mod_cast k0, by exact_mod_cast k1, by exact_mod_cast k2,
    by exact_mod_cast k3, by exact_mod_cast k4, by exact_mod_cast k5, by exact_mod_cast k6,
    by exact_mod_cast k7⟩, by exact_mod_cast l1, by exact_mod_cast l2, by exact_mod_cast l3,
    by exact_mod_cast l4, by exact_mod_cast l5, by exact_mod_cast l6, by exact_mod_cast l7⟩

/-- **A row that passes the check.** -/
theorem rowOK_spec {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64} {j : ℕ}
    (H : rowOK w0 w1 w2 w3 w4 w5 w6 w7 j = true) :
    (finW w0 && finW w1 && finW w2 && finW w3 && finW w4 && finW w5 && finW w6 && finW w7) = true ∧
      RowP (2 ^ (j / 16) / 1024) ((33 + 2 * (j % 16) : ℕ) * (2 ^ (j / 16) / 1024)) (rq w0) (rq w1)
        (rq w2) (rq w3) (rq w4) (rq w5) (rq w6) (rq w7) := by
  unfold rowOK at H
  dsimp only at H
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨hf, hn⟩, hn1⟩, hL⟩, hi⟩, h0⟩, hz⟩, hD⟩ := H
  simp only [decide_eq_true_eq] at hL hi h0
  refine ⟨hf, ?_⟩
  set i := j / 16
  set n := 33 + 2 * (j % 16)
  obtain ⟨z0, z1, z2⟩ := szOK_spec hz
  obtain ⟨T1, T2⟩ := tanhN_spec hn
  obtain ⟨L1, -⟩ := tanhN_spec hn1
  set h : ℝ := 2 ^ i / 1024 with hh
  have ek : h = ((2 ^ i / 1024 : ℚ) : ℝ) := by rw [hh]; push_cast; ring
  rw [← ek] at z2
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh8 : h ≤ 1 / 8 := by
    rw [hh]
    have : (2 : ℝ) ^ i ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) hi
    linarith only [this]
  have hn' : ((n - 1 : ℕ) : ℝ) * h = n * h - h := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hn'] at L1
  set c : ℝ := n * h
  set T0 := Real.tanh (c - h)
  have hL' : (2 : ℝ) ^ 100 ≤ 33 * tanhN i (n - 1) := by exact_mod_cast hL
  rw [div_le_iff₀ (by positivity)] at L1
  have low : 1 / 33 ≤ T0 := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 100)
    linarith only [hL', L1]
  have h0' : (rq w0 : ℝ) * 1000 * 2 ^ 100 ≤ 1032 * tanhN i (n - 1) := by exact_mod_cast h0
  refine ⟨z0, low, z1, ?_, z2, ?_⟩
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 1000 * 2 ^ 100)
    linarith only [h0', L1]
  · intro r hr
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, |x| ≤ 1 ∧ r = h * x := by
      refine ⟨r / h, ?_, by field_simp⟩
      rw [abs_div, abs_of_pos hh0, div_le_one hh0]; exact hr
    have hb := polyLe_spec hD hx
    unfold dPoly at hb
    rw [evQ_add, evQ_mul, evQ_smul, ev_cs, ev_cs, ev_p h x _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
      rfl ek, ← ek] at hb
    have hr8 := hr.trans hh8
    obtain ⟨t1, t2⟩ := taylor hr8
    have hBr : ((10 * 2 ^ 18 * tanhN i (n - 1) / 2 ^ 100 : ℕ) : ℝ) / 2 ^ 70 ≤ 10 / 2 ^ 52 * T0 := by
      have h1 : ((10 * 2 ^ 18 * tanhN i (n - 1) / 2 ^ 100 : ℕ) : ℝ) ≤
          (10 * 2 ^ 18 * tanhN i (n - 1) : ℕ) / (2 ^ 100 : ℕ) := Nat.cast_div_le
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
        at h1
      rw [div_le_iff₀ (by positivity)]
      refine h1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith only [L1]
    have hxh : ∀ k : ℕ, |h * x| ^ k ≤ h ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) hr k
    refine of_D (T := ((tanhN i n / 2 ^ 100 : ℚ) : ℝ)) hr8 ?_ rfl ?_ t1 t2 low ?_
    · obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := z2
      have m : ∀ (a : ℝ) (k : ℕ) (b : ℝ), |a| * h ^ k ≤ b → |a * (h * x) ^ k| ≤ b := by
        intro a k b hb
        rw [abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_left (hxh k) (abs_nonneg _)).trans hb
      have m1 := m (rq w1) 1 (rq w0 / 32) (by rw [pow_one]; exact s1)
      rw [pow_one] at m1
      have q := z1.1
      have q0 : |((rq w0 : ℚ) : ℝ)| ≤ 1 := by rw [abs_of_pos z0]; exact q
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add_left (abs_add_le _ _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
        (abs_add_le _ _) _) _) _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
        (abs_add_le _ _) _) _) _) _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
        (add_le_add_left (abs_add_le _ _) _) _) _) _) _) _).trans ?_
      have m2 := m _ 2 _ s2
      have m3 := m _ 3 _ s3
      have m4 := m _ 4 _ s4
      have m5 := m _ 5 _ s5
      have m6 := m _ 6 _ s6
      have m7 := m _ 7 _ s7
      linarith only [q, q0, m1, m2, m3, m4, m5, m6, m7]
    · push_cast
      have h1 : (tanhN i n + 2 : ℝ) / 2 ^ 100 = tanhN i n / 2 ^ 100 + 1 / 2 ^ 99 := by
        rw [add_div]; norm_num
      rw [h1] at T2
      rw [abs_le]
      constructor
      · linarith only [T1, (by positivity : (0 : ℝ) < 1 / 2 ^ 99)]
      · linarith only [T2]
    · refine (le_of_eq ?_).trans (hb.trans hBr)
      push_cast
      ring_nf

/-! ## The table -/

/-- The check of `n` consecutive rows, the first of which is the row `j`. -/
def rowsGo : ℕ → List (BitVec 64) → ℕ → Bool
  | 0, _, _ => true
  | n + 1, w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: l, j =>
    rowOK w0 w1 w2 w3 w4 w5 w6 w7 j && rowsGo n l (j + 1)
  | _, _, _ => false

/-- The row `n` of the table passes. -/
def rowAt (T : List (BitVec 64)) (n : ℕ) : Prop :=
  rowOK (T.getD (8 * n) 0) (T.getD (8 * n + 1) 0) (T.getD (8 * n + 2) 0) (T.getD (8 * n + 3) 0)
    (T.getD (8 * n + 4) 0) (T.getD (8 * n + 5) 0) (T.getD (8 * n + 6) 0) (T.getD (8 * n + 7) 0) n = true

private theorem rowsGo_spec : ∀ (i : ℕ) {n : ℕ} {l : List (BitVec 64)} {j : ℕ}, rowsGo n l j = true →
    i < n → rowOK (l.getD (8 * i) 0) (l.getD (8 * i + 1) 0) (l.getD (8 * i + 2) 0)
      (l.getD (8 * i + 3) 0) (l.getD (8 * i + 4) 0) (l.getD (8 * i + 5) 0) (l.getD (8 * i + 6) 0)
      (l.getD (8 * i + 7) 0) (j + i) = true
  | 0, n + 1, w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: l, j, h, _ => by
    simp only [rowsGo, Bool.and_eq_true] at h
    simpa using h.1
  | i + 1, n + 1, w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: l, j, h, hl => by
    simp only [rowsGo, Bool.and_eq_true] at h
    have := rowsGo_spec i h.2 (by omega)
    rw [show j + (i + 1) = j + 1 + i by ring]
    simpa only [show 8 * (i + 1) = 8 * i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring,
      show ∀ a b : ℕ, 8 * i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + a = 8 * i + a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
        from fun a _ => by ring, List.getD_cons_succ] using this
  | _, _ + 1, [], _, h, _ => by simp [rowsGo] at h
  | _, _ + 1, [_], _, h, _ => by simp [rowsGo] at h
  | _, _ + 1, [_, _], _, h, _ => by simp [rowsGo] at h
  | _, _ + 1, [_, _, _], _, h, _ => by simp [rowsGo] at h
  | _, _ + 1, [_, _, _, _], _, h, _ => by simp [rowsGo] at h
  | _, _ + 1, [_, _, _, _, _], _, h, _ => by simp [rowsGo] at h
  | _, _ + 1, [_, _, _, _, _, _], _, h, _ => by simp [rowsGo] at h
  | _, _ + 1, [_, _, _, _, _, _, _], _, h, _ => by simp [rowsGo] at h

/-- The rows `j ≤ n < j + k`, from the check of the table's tail there. -/
theorem rowAt_of {T : List (BitVec 64)} {k j : ℕ} (h : rowsGo k (T.drop (8 * j)) j = true) {n : ℕ}
    (h1 : j ≤ n) (h2 : n < j + k) : rowAt T n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := rowsGo_spec i h (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at this
  unfold rowAt
  simp only [List.getD_eq_getElem?_getD]
  simpa only [mul_add, add_assoc] using this

end Mathri.Sinh.Tanh
