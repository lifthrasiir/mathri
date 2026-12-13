/-
The binary32 `log` (`Mathri.Log.F32.Fn`) is faithful with no axiom (`lfFn_faithful`), and correctly
rounded under `Mathri.TMD.logf_tmd` with its hard cases as exceptions (`lfFn_cr`).

The kernel of `log2f` is within `c·u·|log2 x| + 8η` of `log2 x` (`Mathri.Log2.l2Ker_spec`, `c = 7`
near `1`, `7/4` elsewhere). `LN2 = RN(log 2)` is within `2^-54` of `log 2`, and the product rounds
once, so `y = RN(y2·LN2)` is within `(c + 7/4)·u·|log x| + 7η` of `log x` (`lf_err`). On a positive
finite `x ≠ 1`, `|log x| ≥ 2^-25`, so that fits in the margin `Mathri.TMD.logfB x` (`lfMain`); at
`x = 1` the kernel is within `7η` of `0`, which rounds to `0 = log 1`.
-/
module

public import Mathri.Log.F32.Fn
public import Mathri.Log.F32.CR.TMD
public import Mathri.Log.Spec
public import Mathri.Log2.F32.Spec
import Mathri.Exp2.F32.Spec
import Mathri.F32.Hard
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Sin Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (lookup_mem round_eq_of_tmd32)

set_option exponentiation.threshold 2000

/-! ## `log 2` -/

set_option maxRecDepth 8000 in
/-- `RN(log 2)`: finite, within `2^-54` of `log 2`. -/
theorem ln2w_spec : Fin64 (f64w wLn2) ∧ |val (f64w wLn2) - Real.log 2| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLn2) (q := 6243314768165359 / 2 ^ 53) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [show f64w wLn2 = ExecFloat.Binary.ofNatBits wLn2 from rfl, v]
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  rw [abs_le]; push_cast
  constructor
  · have : ((Mathri.Real.ln2Hi : ℚ) : ℝ) - 1 / 2 ^ 54 ≤ 6243314768165359 / 2 ^ 53 := by
      unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, h2]
  · have : (6243314768165359 / 2 ^ 53 : ℝ) ≤ ((Mathri.Real.ln2Lo : ℚ) : ℝ) + 1 / 2 ^ 54 := by
      unfold Mathri.Real.ln2Lo; norm_num
    linarith only [this, h1]

/-! ## The error of the product -/

/-- **The product by `RN(log 2)`**, on real numbers: from `y2` within `c·u·|ℓ2| + 8E` of `ℓ2` and
`y = RN(y2·L)`, `y` is within `(c + 7/4)·u·|ℓ2·Λ| + 7E` of `ℓ2·Λ`, `Λ = log 2`. -/
private theorem lf_err {y2 ℓ2 L Λ y c E : ℝ} (hΛ1 : 6931 / 10000 < Λ) (hΛ2 : Λ < 6932 / 10000)
    (hL : |L - Λ| ≤ 1 / 2 ^ 54) (hc0 : 0 ≤ c) (hc : c ≤ 7) (hE : 0 ≤ E)
    (hb : |y2 - ℓ2| ≤ c * (1 / 2 ^ 53) * |ℓ2| + 8 * E)
    (hy : |y - y2 * L| ≤ 1 / 2 ^ 53 * |y2 * L| + E) :
    |y - ℓ2 * Λ| ≤ (c + 7 / 4) * (1 / 2 ^ 53) * |ℓ2 * Λ| + 7 * E := by
  set a := |ℓ2| with had
  have ha : 0 ≤ a := abs_nonneg _
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  have hL0 : 0 < L := by linarith only [l1, hΛ1]
  have hL7 : L ≤ 7 / 10 := by linarith only [l2, hΛ2]
  have hy2 : |y2| ≤ a + (c * (1 / 2 ^ 53) * a + 8 * E) := by
    have := abs_sub_abs_le_abs_sub y2 ℓ2; linarith only [this, hb]
  have hy2L : |y2 * L| = |y2| * L := by rw [abs_mul, abs_of_pos hL0]
  have hℓΛ : |ℓ2 * Λ| = a * Λ := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < Λ by linarith only [hΛ1])]
  rw [hℓΛ]
  have e : y - ℓ2 * Λ = (y - y2 * L) + (y2 - ℓ2) * L + ℓ2 * (L - Λ) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hL0, ← had]
  -- each term
  have t1 : |y - y2 * L| ≤ 1 / 2 ^ 53 * (L * a + 7 / 10 * (c * (1 / 2 ^ 53) * a + 8 * E)) + E := by
    rw [hy2L] at hy
    have : |y2| * L ≤ L * a + 7 / 10 * (c * (1 / 2 ^ 53) * a + 8 * E) := by
      have h1 := mul_le_mul_of_nonneg_right hy2 hL0.le
      have h2 : (c * (1 / 2 ^ 53) * a + 8 * E) * L ≤ (c * (1 / 2 ^ 53) * a + 8 * E) * (7 / 10) :=
        mul_le_mul_of_nonneg_left hL7 (by positivity)
      linarith only [h1, h2]
    linarith only [hy, this]
  have t2 : |y2 - ℓ2| * L ≤ (c * (1 / 2 ^ 53) * a + 8 * E) * L :=
    mul_le_mul_of_nonneg_right hb hL0.le
  have t3 : a * |L - Λ| ≤ a * (1 / 2 ^ 54) := mul_le_mul_of_nonneg_left hL ha
  -- `L ≤ Λ + 2^-54`
  have hLa : L * a ≤ Λ * a + 1 / 2 ^ 54 * a := by nlinarith only [l2, ha]
  have hca : 0 ≤ c * a := mul_nonneg hc0 ha
  have hcaL : c * (1 / 2 ^ 53) * a * L ≤ c * (1 / 2 ^ 53) * a * Λ + 7 / 2 ^ 107 * a := by
    have : c * a * L ≤ c * a * Λ + c * a * (1 / 2 ^ 54) :=
      by nlinarith only [l2, hca]
    have h7 : c * a * (1 / 2 ^ 54) ≤ 7 * a * (1 / 2 ^ 54) := by nlinarith only [hc, ha]
    nlinarith only [this, h7]
  have hEL : 8 * E * L ≤ 8 * E * (7 / 10) := by nlinarith only [hL7, hE]
  -- `a·Λ` absorbs the small terms
  have hΛa : 69 / 100 * a ≤ a * Λ := by nlinarith only [hΛ1, ha]
  have hcaΛ : c * (1 / 2 ^ 53) * a ≤ 7 * (1 / 2 ^ 53) * a := by nlinarith only [hc, ha]
  nlinarith only [t1, t2, t3, hLa, hcaL, hEL, hΛa, hcaΛ, ha, hE, hca, hc0]

/-! ## The main path -/

/-- `log` of a positive finite binary32 is at most `104` in magnitude. -/
private theorem abs_log_le {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    |Real.log (F32.val x)| ≤ 104 := by
  rw [Mathri.Real.log_eq_logb2, abs_mul, abs_of_pos Mathri.Real.log2_pos]
  have := abs_logb2_le hx hpos
  have := Mathri.Real.log2_lt
  nlinarith only [this, abs_nonneg (Real.logb 2 (F32.val x)), Mathri.Real.log2_pos,
    abs_logb2_le hx hpos]

/-- **The product by `RN(log 2)`**, for a kernel within `e·|ℓ2| + 8E` of `ℓ2`, `e ≤ 2^-20`: `y =
RN(y2·L)` is within `(e + 7/4·u)·|ℓ2·Λ| + 7E` of `ℓ2·Λ`. -/
private theorem lf_errG {y2 ℓ2 L Λ y e E : ℝ} (hΛ1 : 6931 / 10000 < Λ) (hΛ2 : Λ < 6932 / 10000)
    (hL : |L - Λ| ≤ 1 / 2 ^ 54) (he0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 20) (hE : 0 ≤ E)
    (hb : |y2 - ℓ2| ≤ e * |ℓ2| + 8 * E)
    (hy : |y - y2 * L| ≤ 1 / 2 ^ 53 * |y2 * L| + E) :
    |y - ℓ2 * Λ| ≤ (e + 7 / 4 * (1 / 2 ^ 53)) * |ℓ2 * Λ| + 7 * E := by
  set a := |ℓ2| with had
  have ha : 0 ≤ a := abs_nonneg _
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  have hL0 : 0 < L := by linarith only [l1, hΛ1]
  have hL7 : L ≤ 7 / 10 := by linarith only [l2, hΛ2]
  have hΛ0 : 0 < Λ := by linarith only [hΛ1]
  have hy2 : |y2| ≤ a + (e * a + 8 * E) := by
    have := abs_sub_abs_le_abs_sub y2 ℓ2; linarith only [this, hb]
  have hℓΛ : |ℓ2 * Λ| = a * Λ := by rw [abs_mul, abs_of_pos hΛ0]
  rw [hℓΛ]
  have e1 : y - ℓ2 * Λ = (y - y2 * L) + (y2 - ℓ2) * L + ℓ2 * (L - Λ) := by ring
  rw [e1]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hL0, ← had]
  rw [abs_mul, abs_of_pos hL0] at hy
  -- the products with `L ≤ Λ + 2^-54`, `L ≤ 7/10`
  have hea : e * a ≤ 1 / 2 ^ 20 * a := mul_le_mul_of_nonneg_right he ha
  have hy2L : |y2| * L ≤ (a + (e * a + 8 * E)) * L := mul_le_mul_of_nonneg_right hy2 hL0.le
  have hX : (a + (e * a + 8 * E)) * L ≤ (a + e * a) * Λ + (a + e * a) * (1 / 2 ^ 54) + 8 * E * (7 / 10) := by
    have h1 : (a + e * a) * L ≤ (a + e * a) * (Λ + 1 / 2 ^ 54) :=
      mul_le_mul_of_nonneg_left (by linarith only [l2]) (by positivity)
    have h2 : 8 * E * L ≤ 8 * E * (7 / 10) := mul_le_mul_of_nonneg_left hL7 (by positivity)
    nlinarith only [h1, h2]
  have t2 : |y2 - ℓ2| * L ≤ (e * a + 8 * E) * L := mul_le_mul_of_nonneg_right hb hL0.le
  have t2' : (e * a + 8 * E) * L ≤ e * a * Λ + e * a * (1 / 2 ^ 54) + 8 * E * (7 / 10) := by
    have h1 : e * a * L ≤ e * a * (Λ + 1 / 2 ^ 54) :=
      mul_le_mul_of_nonneg_left (by linarith only [l2]) (by positivity)
    have h2 : 8 * E * L ≤ 8 * E * (7 / 10) := mul_le_mul_of_nonneg_left hL7 (by positivity)
    nlinarith only [h1, h2]
  have t3 : a * |L - Λ| ≤ a * (1 / 2 ^ 54) := mul_le_mul_of_nonneg_left hL ha
  -- `a ≤ a·Λ/0.69` and `e·a·Λ ≤ 2^-20·a·Λ`
  have haΛ : 6931 / 10000 * a ≤ a * Λ := by nlinarith only [hΛ1, ha]
  have heaΛ : e * a * Λ ≤ 1 / 2 ^ 20 * (a * Λ) := by
    have := mul_le_mul_of_nonneg_right hea hΛ0.le; linarith only [this]
  have e2 : (e + 7 / 4 * (1 / 2 ^ 53)) * (a * Λ) = e * a * Λ + 7 / 4 * (1 / 2 ^ 53) * (a * Λ) := by
    ring
  rw [e2]
  have hea0 : 0 ≤ e * a := mul_nonneg he0 ha
  nlinarith only [hy, hy2L, hX, t2, t2', t3, haΛ, heaΛ, hea, hea0, ha, hE]

/-- `log` at the positive finite binary32 values, as `Mathri.Log2.l2Shell_faithful` needs it. -/
theorem log_ok (x : Binary32) (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    |Real.log (F32.val x)| ≤ 150 ∧ (F32.val x = 1 → Real.log (F32.val x) = 0) ∧
      (F32.val x ≠ 1 → 1 / 2 ^ 26 ≤ |Real.log (F32.val x)|) := by
  refine ⟨(abs_log_le hx hpos).trans (by norm_num), fun h => by rw [h, Real.log_one], fun h1 => ?_⟩
  set X := F32.val x with hXd
  have hd := f32_sub_one (F32.onGrid_val hx) h1
  have hℓ2lo : 139 / 100 * 2 ^ (-24 : ℤ) ≤ |Real.logb 2 X| ∨ 1 / 32 ≤ |Real.logb 2 X| := by
    by_cases hn : |X - 1| < 1 / 32
    · left
      have hℓn := Mathri.Real.logb2_near hpos (by linarith [(abs_lt.1 hn).2])
      have := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 139 / 100); linarith
    · right; exact Mathri.Real.logb2_far hpos (not_lt.1 hn)
  rw [Mathri.Real.log_eq_logb2, abs_mul, abs_of_pos Mathri.Real.log2_pos]
  have h2 := Mathri.Real.log2_gt
  have : (1 / 2 ^ 26 : ℝ) ≤ |Real.logb 2 X| * (6931 / 10000) := by
    rcases hℓ2lo with h | h
    · have : (1 / 2 ^ 26 : ℝ) ≤ 139 / 100 * 2 ^ (-24 : ℤ) * (6931 / 10000) := by norm_num
      nlinarith only [this, h]
    · nlinarith only [h]
  nlinarith only [this, h2, abs_nonneg (Real.logb 2 X)]

/-- **Faithful**, for any binary64 kernel of `log2` within `e·|log2 x| + 8η` with `e ≤ 0.6·2^-26`,
times `RN(log 2)`, with no exceptions. -/
theorem lfShell_faithful {ker : Binary32 → Binary64} {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ 6 / 10 / 2 ^ 26)
    (hk : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → Fin64 (ker x) ∧
      |val (ker x) - Real.logb 2 (F32.val x)| ≤ e * |Real.logb 2 (F32.val x)| + 8 * η) :
    LogSpec32 (l2Shell (fun x => ker x * f64w wLn2) []) 0 := by
  obtain ⟨fL, hL⟩ := ln2w_spec
  refine ⟨fun x hx hpos => l2Shell_faithful (e := e + 7 / 4 * (1 / 2 ^ 53))
    (by linarith only [he]) log_ok (fun x hx hpos => ?_) hx hpos, l2Shell_ends _ []⟩
  obtain ⟨hf, hb⟩ := hk x hx hpos
  set ℓ2 := Real.logb 2 (F32.val x) with hℓd
  set y2 := val (ker x) with hy2d
  set L := val (f64w wLn2) with hLd
  have hℓ150 : |ℓ2| ≤ 150 := abs_logb2_le hx hpos
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 8 := η_le.trans (by norm_num)
  have hy2 : |y2| ≤ 152 := by
    have := abs_sub_abs_le_abs_sub y2 ℓ2
    have : e * |ℓ2| ≤ 1 / 2 ^ 26 * 150 := mul_le_mul (by linarith only [he]) hℓ150 (abs_nonneg _)
      (by norm_num)
    generalize η = E at hb hη1
    linarith
  have hL1 : |L| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub L (Real.log 2)
    rw [abs_of_pos Mathri.Real.log2_pos] at this
    linarith only [this, hL, Mathri.Real.log2_lt]
  have hfm : Fin64 (ker x * f64w wLn2) := mul_fin hf fL (by
    rw [abs_mul]
    have : |y2| * |L| ≤ 152 * 1 := mul_le_mul hy2 hL1 (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num))
  have hym : |val (ker x * f64w wLn2) - y2 * L| ≤ 1 / 2 ^ 53 * |y2 * L| + η := by
    rw [mul_val hfm, show (1 : ℝ) / 2 ^ 53 = u by norm_num]; exact roundAt_err _
  have hE := lf_errG Mathri.Real.log2_gt Mathri.Real.log2_lt hL he0 (by linarith only [he]) hη0
    hb hym
  rw [← Mathri.Real.log_eq_logb2] at hE
  refine ⟨hfm, hE.trans ?_⟩
  generalize η = E at hη0 ⊢
  linarith only [hη0]

/-- The kernel, rounded to binary32: finite, the rounding of the kernel's value, and either within
the axiom's margin of `log x` or, at `x = 1`, rounding to `0 = log 1`. -/
theorem lfMain {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    F32.Fin32 (rndF (lfKerF W x)) ∧
      F32.val (rndF (lfKerF W x)) = Model.roundAt F32.fmt (val (lfKerF W x)) ∧
      (F32.val x = 1 → Model.roundAt F32.fmt (val (lfKerF W x)) = 0) ∧
      (F32.val x ≠ 1 → |val (lfKerF W x) - Real.log (F32.val x)| ≤
        Mathri.TMD.logfB (F32.val x)) := by
  obtain ⟨hf, hb⟩ := l2Ker_spec hI hx hpos
  obtain ⟨fL, hL⟩ := ln2w_spec
  set X := F32.val x with hXd
  set ℓ2 := Real.logb 2 X with hℓd
  set c : ℝ := if |X - 1| < 1 / 32 then 7 else 7 / 4 with hcd
  have hc0 : 0 ≤ c := by rw [hcd]; split_ifs <;> norm_num
  have hc7 : c ≤ 7 := by rw [hcd]; split_ifs <;> norm_num
  have hℓ150 : |ℓ2| ≤ 150 := abs_logb2_le hx hpos
  have hη : η ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  have hu : u = 1 / 2 ^ 53 := by norm_num
  rw [hu] at hb
  -- the product
  set y2 := val (l2KerF W x) with hy2d
  set L := val (f64w wLn2) with hLd
  have hy2 : |y2| ≤ 152 := by
    have := abs_sub_abs_le_abs_sub y2 ℓ2
    have : c * (1 / 2 ^ 53) * |ℓ2| ≤ 1 := by nlinarith only [hc7, hc0, hℓ150, abs_nonneg ℓ2]
    linarith only [hb, this, ‹|y2| - |ℓ2| ≤ |y2 - ℓ2|›, hℓ150, hη]
  have hL1 : |L| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub L (Real.log 2)
    rw [abs_of_pos Mathri.Real.log2_pos] at this
    linarith only [this, hL, Mathri.Real.log2_lt]
  have hfm : Fin64 (l2KerF W x * f64w wLn2) := mul_fin hf fL (by
    rw [abs_mul]
    have : |y2| * |L| ≤ 152 * 1 := mul_le_mul hy2 hL1 (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num))
  have hym : |val (l2KerF W x * f64w wLn2) - y2 * L| ≤ 1 / 2 ^ 53 * |y2 * L| + η := by
    rw [mul_val hfm, ← hu]; exact roundAt_err _
  have hE := lf_err Mathri.Real.log2_gt Mathri.Real.log2_lt hL hc0 hc7 hη0 hb hym
  rw [← Mathri.Real.log_eq_logb2] at hE
  have hker : lfKerF W x = l2KerF W x * f64w wLn2 := rfl
  rw [hker]
  set y := val (l2KerF W x * f64w wLn2) with hyd
  set ℓ := Real.log X with hℓd'
  have hℓ104 : |ℓ| ≤ 104 := abs_log_le hx hpos
  have hy : |y| ≤ 2 ^ (127 : ℤ) := by
    have := abs_le_of_sub hE
    have : (c + 7 / 4) * (1 / 2 ^ 53) * |ℓ| ≤ 1 := by
      nlinarith only [hc7, hc0, hℓ104, abs_nonneg ℓ]
    have : (104 : ℝ) + 1 + 7 ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith
  obtain ⟨f', v'⟩ := rnd_spec hfm hy
  refine ⟨f', v', fun h1 => ?_, fun h1 => ?_⟩
  · have hℓ0 : ℓ = 0 := by rw [hℓd', h1, Real.log_one]
    apply roundAt32_tiny
    rw [hℓ0, sub_zero, abs_zero, mul_zero, zero_add] at hE
    have h7 : 7 * η ≤ 1 / 2 ^ 200 :=
      (mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 7)).trans (by norm_num)
    exact hE.trans h7
  · have hd := f32_sub_one (F32.onGrid_val hx) h1
    have hℓ2lo : 139 / 100 * 2 ^ (-24 : ℤ) ≤ |ℓ2| ∨ 1 / 32 ≤ |ℓ2| := by
      by_cases hn : |X - 1| < 1 / 32
      · left
        have hℓn := Mathri.Real.logb2_near hpos (by linarith [(abs_lt.1 hn).2])
        have := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 139 / 100); linarith
      · right; exact Mathri.Real.logb2_far hpos (not_lt.1 hn)
    have hℓlo : (1 / 2 ^ 26 : ℝ) ≤ |ℓ| := by
      have hℓe : ℓ = ℓ2 * Real.log 2 := by rw [hℓd', hℓd, Mathri.Real.log_eq_logb2]
      rw [hℓe, abs_mul, abs_of_pos Mathri.Real.log2_pos]
      have h2 := Mathri.Real.log2_gt
      have : (1 / 2 ^ 26 : ℝ) ≤ |ℓ2| * (6931 / 10000) := by
        rcases hℓ2lo with h | h
        · have : (1 / 2 ^ 26 : ℝ) ≤ 139 / 100 * 2 ^ (-24 : ℤ) * (6931 / 10000) := by norm_num
          nlinarith only [this, h]
        · nlinarith only [h]
      nlinarith only [this, h2, abs_nonneg ℓ2]
    have h7 : 7 * η ≤ 1 / 4 * (1 / 2 ^ 53) * |ℓ| := by
      have : (7 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 53) * (1 / 2 ^ 26) := by norm_num
      nlinarith only [this, hℓlo, hη]
    unfold Mathri.TMD.logfB
    rw [← hℓd']
    by_cases hn : |X - 1| < 1 / 32
    · have hc : c = 7 := by rw [hcd]; simp only [hn, ↓reduceIte]
      simp only [hn, ↓reduceIte]
      rw [hc] at hE
      have e : (9 : ℝ) / 2 ^ 53 = (7 + 7 / 4 + 1 / 4) * (1 / 2 ^ 53) := by norm_num
      rw [e]; nlinarith only [hE, h7, abs_nonneg ℓ]
    · have hc : c = 7 / 4 := by rw [hcd]; simp only [hn, ↓reduceIte]
      simp only [hn, ↓reduceIte]
      rw [hc] at hE
      have e : (4 : ℝ) / 2 ^ 53 = (7 / 4 + 7 / 4 + 1 / 2) * (1 / 2 ^ 53) := by norm_num
      rw [e]; nlinarith only [hE, h7, abs_nonneg ℓ]

/-! ## The whole function -/

/-- **Faithful** without exceptions, with no axiom. -/
private theorem lfFn_faithful {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    (name : String) : LogSpec32 (lfFn W [] name).run 0 := by
  have hrun : (lfFn W [] name).run = lfF W [] := funext (lfFn_run W [] name _)
  rw [hrun]
  refine ⟨fun x hx hpos => ?_, l2Shell_ends _ []⟩
  rw [show lfF W [] x = l2Shell (lfKerF W) [] x from rfl, l2Shell_pos _ [] hx hpos, zpow_zero,
    one_mul]
  simp only [Mathri.Exp2.e2ExF]
  obtain ⟨f', v', h1, hb⟩ := lfMain hI hx hpos
  refine ⟨f', ?_⟩
  rw [v']
  by_cases hx1 : F32.val x = 1
  · rw [h1 hx1, hx1, Real.log_one, sub_zero, abs_zero]
    obtain ⟨c, -, hu, -⟩ := F32.ulp_spec 0
    rw [hu]; positivity
  · refine F32.faithful ((hb hx1).trans ?_)
    have h := F32.half_ulp_rel (Real.log (F32.val x))
    unfold Mathri.TMD.logfB
    have : ((if |F32.val x - 1| < 1 / 32 then (9 : ℝ) else 4) / 2 ^ 53) ≤ 2 ^ (-25 : ℤ) := by
      split_ifs <;> norm_num
    have := abs_nonneg (Real.log (F32.val x))
    nlinarith

/-- The program on the hard cases. -/
def lfHardOK (W : L2Words) (ex : List (BitVec 32 × BitVec 32)) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32) &&
    ExecFloat.Binary.toNatBits (lfF W ex (ExecFloat.Binary.ofNatBits p.1)) == p.2

/-- **Correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem lfFn_cr {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : Mathri.IR.ExHash} {hard : List (ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.LogfTMD hard) (hhard : lfHardOK W ex hard = true) :
    LogSpec32CR (lfFn W ex name H).run := by
  have hrun : (lfFn W ex name H).run = lfF W ex := funext (lfFn_run W ex name H)
  rw [hrun]
  refine ⟨fun x hx hpos => ?_, l2Shell_ends _ ex⟩
  have h := htmd x hx hpos
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at h
    rw [show lfF W ex x = l2Shell (lfKerF W) ex x from rfl, l2Shell_pos _ ex hx hpos,
      Mathri.Exp2.e2ExF_skip]
    · obtain ⟨f', v', h1, hb⟩ := lfMain hI hx hpos
      refine ⟨f', v'.trans ?_⟩
      by_cases hx1 : F32.val x = 1
      · rw [h1 hx1, hx1, Real.log_one]
        exact (Model.roundAt_zero F32.fmt).symm
      · have hB0 : 0 ≤ Mathri.TMD.logfB (F32.val x) := by
          unfold Mathri.TMD.logfB; split_ifs <;> positivity
        exact round_eq_of_tmd32 hB0 h (hb hx1)
    · intro p hp he
      have := List.all_eq_true.1 hex p hp
      rw [he, Mathri.F32.word32_toNat, hl] at this
      simp at this
  | some y =>
    rw [hl] at h
    have hm := List.all_eq_true.1 hhard _ (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hyf, hval⟩ := hm
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at hval
    have e : lfF W ex x = ExecFloat.Binary.ofNatBits y := by
      rw [← hval, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [e]
    exact ⟨hyf, h.symm⟩

end Mathri.Log
