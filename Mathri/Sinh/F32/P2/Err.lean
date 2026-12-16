/-
Error propagation through one binary32 operation, as explicit functions of the exact operands and
their errors: an FMA on operands within `ea`, `eb`, `ec` of `A`, `B`, `C` is within
`fe A ea B eb C ec = u·(|A·B + C| + X) + η + X` of `A·B + C`, with
`X = (|A| + ea)·eb + ea·|B| + ec` the distance of its argument to `A·B + C` (`fma_step`, as the
private step of `Mathri.Exp2.e2pE_spec`); a product, a sum and a difference are FMAs with `C = 0`,
`B = 1` and `B = -1` (`mul_step`, `add_step`, `sub_step`). The kernels of `sinhf_p2`, `coshf_p2`
and `tanhf_p3` chain these functions, which their certificates bound with `interval`.
-/
module

public import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

/-- The distance of an FMA's argument to `A·B + C`. -/
noncomputable def fx (A ea B eb ec : ℝ) : ℝ := (|A| + ea) * eb + ea * |B| + ec

/-- The error of an FMA on operands within `ea`, `eb`, `ec` of `A`, `B`, `C`. -/
noncomputable def fe (A ea B eb C ec : ℝ) : ℝ :=
  u * (|A * B + C| + fx A ea B eb ec) + η + fx A ea B eb ec

theorem fx_nonneg {A ea B eb ec : ℝ} (ha : 0 ≤ ea) (hb : 0 ≤ eb) (hc : 0 ≤ ec) :
    0 ≤ fx A ea B eb ec := by
  unfold fx; positivity

theorem fe_nonneg {A ea B eb C ec : ℝ} (ha : 0 ≤ ea) (hb : 0 ≤ eb) (hc : 0 ≤ ec) :
    0 ≤ fe A ea B eb C ec := by
  have := fx_nonneg (A := A) (B := B) ha hb hc
  unfold fe; positivity

/-- The argument of an FMA on operands within `ea`, `eb`, `ec` of `A`, `B`, `C`. -/
theorem fx_spec {a b c : ℝ} {A B C ea eb ec : ℝ} (hea : |a - A| ≤ ea) (heb : |b - B| ≤ eb)
    (hec : |c - C| ≤ ec) : |a * b + c - (A * B + C)| ≤ fx A ea B eb ec := by
  have haA : |a| ≤ |A| + ea := by
    have := abs_sub_abs_le_abs_sub a A; linarith only [this, hea]
  have e : a * b + c - (A * B + C) = a * (b - B) + (a - A) * B + (c - C) := by ring
  rw [e]
  unfold fx
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hec)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul haA heb (abs_nonneg _) ((abs_nonneg _).trans haA))
    (mul_le_mul_of_nonneg_right hea (abs_nonneg _))

/-- **One FMA**, on operands within `ea`, `eb`, `ec` of `A`, `B`, `C`. -/
theorem fma_step {a b c : Binary32} {A B C ea eb ec : ℝ} (ha : Fin32 a) (hb : Fin32 b)
    (hc : Fin32 c) (hea : |val a - A| ≤ ea) (heb : |val b - B| ≤ eb) (hec : |val c - C| ≤ ec)
    (hs : |A * B + C| + fx A ea B eb ec ≤ 2 ^ (127 : ℤ)) :
    Fin32 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (A * B + C)| ≤ fe A ea B eb C ec := by
  have hD := fx_spec hea heb hec
  have hz : |val a * val b + val c| ≤ |A * B + C| + fx A ea B eb ec := by
    have := abs_sub_abs_le_abs_sub (val a * val b + val c) (A * B + C); linarith only [this, hD]
  have hfin := fma_fin ha hb hc (hz.trans hs)
  refine ⟨hfin, ?_⟩
  have herr := fma_err hfin
  have hu : (0 : ℝ) ≤ u := by positivity
  have := mul_le_mul_of_nonneg_left hz hu
  unfold fe
  calc |val (ExecFloat.Binary.fma a b c) - (A * B + C)|
      ≤ |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| +
          |val a * val b + val c - (A * B + C)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [herr, hD, this]

/-- **One product**, as an FMA with `C = 0`. -/
theorem mul_step {a b : Binary32} {A B ea eb : ℝ} (ha : Fin32 a) (hb : Fin32 b)
    (hea : |val a - A| ≤ ea) (heb : |val b - B| ≤ eb)
    (hs : |A * B + 0| + fx A ea B eb 0 ≤ 2 ^ (127 : ℤ)) :
    Fin32 (a * b) ∧ |val (a * b) - A * B| ≤ fe A ea B eb 0 0 := by
  have hD : |val a * val b + 0 - (A * B + 0)| ≤ fx A ea B eb 0 :=
    fx_spec hea heb (by rw [sub_self, abs_zero])
  simp only [add_zero] at hD hs ⊢
  have hz : |val a * val b| ≤ |A * B| + fx A ea B eb 0 := by
    have := abs_sub_abs_le_abs_sub (val a * val b) (A * B); linarith only [this, hD]
  have hfin := mul_fin ha hb (hz.trans hs)
  refine ⟨hfin, ?_⟩
  have herr := mul_err hfin
  have hu : (0 : ℝ) ≤ u := by positivity
  have := mul_le_mul_of_nonneg_left hz hu
  unfold fe
  rw [add_zero]
  calc |val (a * b) - A * B|
      ≤ |val (a * b) - val a * val b| + |val a * val b - A * B| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [herr, hD, this]

/-- **One sum**, as an FMA with `B = 1`. -/
theorem add_step {a c : Binary32} {A C ea ec : ℝ} (ha : Fin32 a) (hc : Fin32 c)
    (hea : |val a - A| ≤ ea) (hec : |val c - C| ≤ ec)
    (hs : |A * 1 + C| + fx A ea 1 0 ec ≤ 2 ^ (127 : ℤ)) :
    Fin32 (a + c) ∧ |val (a + c) - (A + C)| ≤ fe A ea 1 0 C ec := by
  have hD : |val a * 1 + val c - (A * 1 + C)| ≤ fx A ea 1 0 ec :=
    fx_spec hea (by rw [sub_self, abs_zero]) hec
  simp only [mul_one] at hD hs ⊢
  have hz : |val a + val c| ≤ |A + C| + fx A ea 1 0 ec := by
    have := abs_sub_abs_le_abs_sub (val a + val c) (A + C); linarith only [this, hD]
  have hfin := add_fin ha hc (hz.trans hs)
  refine ⟨hfin, ?_⟩
  have herr : |val (a + c) - (val a + val c)| ≤ u * |val a + val c| + η := by
    rw [add_val hfin]; exact round_err _
  have hu : (0 : ℝ) ≤ u := by positivity
  have := mul_le_mul_of_nonneg_left hz hu
  unfold fe
  rw [mul_one]
  calc |val (a + c) - (A + C)|
      ≤ |val (a + c) - (val a + val c)| + |val a + val c - (A + C)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [herr, hD, this]

/-- **One difference**, `C - A` as an FMA with `B = -1`. -/
theorem sub_step {a c : Binary32} {A C ea ec : ℝ} (ha : Fin32 a) (hc : Fin32 c)
    (hea : |val a - A| ≤ ea) (hec : |val c - C| ≤ ec)
    (hs : |A * (-1) + C| + fx A ea (-1) 0 ec ≤ 2 ^ (127 : ℤ)) :
    Fin32 (c - a) ∧ |val (c - a) - (C - A)| ≤ fe A ea (-1) 0 C ec := by
  have hD : |val a * (-1) + val c - (A * (-1) + C)| ≤ fx A ea (-1) 0 ec :=
    fx_spec hea (by rw [sub_self, abs_zero]) hec
  have e1 : ∀ p q : ℝ, p * (-1) + q = q - p := fun p q => by ring
  rw [e1, e1] at hD
  rw [e1] at hs
  have hz : |val c - val a| ≤ |C - A| + fx A ea (-1) 0 ec := by
    have := abs_sub_abs_le_abs_sub (val c - val a) (C - A); linarith only [this, hD]
  have hfin := sub_fin hc ha (hz.trans hs)
  refine ⟨hfin, ?_⟩
  have herr : |val (c - a) - (val c - val a)| ≤ u * |val c - val a| + η := by
    rw [sub_val hfin]; exact round_err _
  have hu : (0 : ℝ) ≤ u := by positivity
  have := mul_le_mul_of_nonneg_left hz hu
  unfold fe
  rw [e1]
  calc |val (c - a) - (C - A)|
      ≤ |val (c - a) - (val c - val a)| + |val c - val a - (C - A)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [herr, hD, this]

/-- An exact operand. -/
theorem exact_le {a : Binary32} {A : ℝ} (h : val a = A) : |val a - A| ≤ 0 := by
  rw [h, sub_self, abs_zero]

/-- `fx` below its value on bounds of the operands. -/
theorem fx_mono {A ea B eb ec a b x y z : ℝ} (hA : |A| ≤ a) (hB : |B| ≤ b) (h1 : ea ≤ x)
    (h2 : eb ≤ y) (h3 : ec ≤ z) (h1' : 0 ≤ ea) (h2' : 0 ≤ eb) :
    fx A ea B eb ec ≤ (a + x) * y + x * b + z := by
  unfold fx
  have hb0 := (abs_nonneg B).trans hB
  have k1 : (|A| + ea) * eb ≤ (a + x) * y :=
    mul_le_mul (add_le_add hA h1) h2 h2' (by linarith only [hA, h1, abs_nonneg A, h1'])
  have k2 : ea * |B| ≤ x * b := mul_le_mul h1 hB (abs_nonneg _) (h1'.trans h1)
  linarith only [k1, k2, h3]

/-- The argument's bound, on bounds of the operands. -/
theorem fs_mono {A ea B eb C ec a b c x y z : ℝ} (hA : |A| ≤ a) (hB : |B| ≤ b) (hC : |C| ≤ c)
    (h1 : ea ≤ x) (h2 : eb ≤ y) (h3 : ec ≤ z) (h1' : 0 ≤ ea) (h2' : 0 ≤ eb) :
    |A * B + C| + fx A ea B eb ec ≤ a * b + c + ((a + x) * y + x * b + z) := by
  have k := fx_mono hA hB h1 h2 h3 h1' h2'
  have k0 : |A * B| ≤ a * b := by
    rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)
  have := abs_add_le (A * B) C
  linarith only [k, k0, this, hC]

/-- `fe` below its value on bounds of the operands. -/
theorem fe_mono {A ea B eb C ec a b c x y z : ℝ} (hA : |A| ≤ a) (hB : |B| ≤ b) (hC : |C| ≤ c)
    (h1 : ea ≤ x) (h2 : eb ≤ y) (h3 : ec ≤ z) (h1' : 0 ≤ ea) (h2' : 0 ≤ eb) :
    fe A ea B eb C ec ≤ u * (a * b + c + ((a + x) * y + x * b + z)) + η +
      ((a + x) * y + x * b + z) := by
  have k := fx_mono hA hB h1 h2 h3 h1' h2'
  have ks := fs_mono hA hB hC h1 h2 h3 h1' h2'
  unfold fe
  have hu : (0 : ℝ) ≤ u := by positivity
  have := mul_le_mul_of_nonneg_left ks hu
  linarith only [this, k]

/-- One level of crude bounds: operands of magnitude at most `4` within `L` give a result within
`16·L`, and a finite one. -/
theorem fe_lvl {A ea B eb C ec L : ℝ} (hA : |A| ≤ 4) (hB : |B| ≤ 4) (hC : |C| ≤ 4)
    (h1 : ea ≤ L) (h2 : eb ≤ L) (h3 : ec ≤ L) (h1' : 0 ≤ ea) (h2' : 0 ≤ eb)
    (hL0 : 1 / 2 ^ 20 ≤ L) (hL1 : L ≤ 1 / 16) :
    fe A ea B eb C ec ≤ 16 * L ∧ |A * B + C| + fx A ea B eb ec ≤ 2 ^ (127 : ℤ) := by
  have k := fe_mono hA hB hC h1 h2 h3 h1' h2'
  have ks := fs_mono hA hB hC h1 h2 h3 h1' h2'
  have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
  have hη : η ≤ 1 / 2 ^ 100 := by rw [η_eq]; norm_num
  rw [hu] at k
  have hLL : L * L ≤ L / 16 := by nlinarith only [hL1, hL0]
  constructor
  · nlinarith only [k, hη, hL0, hL1, hLL]
  · refine ks.trans ?_
    have : (4 : ℝ) * 4 + 4 + ((4 + L) * L + L * 4 + L) ≤ 30 := by nlinarith only [hL1, hL0]
    exact this.trans (by norm_num)

end Mathri.Sinh
