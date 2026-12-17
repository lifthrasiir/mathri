/-
Horner's scheme on binary64 words, in any rounding mode: the program (`hornerIR`), its model
(`hornerM`), the real polynomial (`hornerR`), and a bound on the difference (`hornerM_err`):
`|hornerM - hornerR| ≤ hornerE R cs` for `|r| ≤ R ≤ 1/2` and coefficients up to 8 in magnitude,
with every operation rounding within `2u·|z| + 2η` (`Mathri.F64.roundAtM_err`).

Nothing here is particular to `exp10m1`: a move candidate for `Mathri.F64`.
-/
module

public import Mathri.F64.Mode
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- Horner's scheme on binary64 words in the mode `m`: `c₀ + r·(c₁ + r·(… + r·cₙ))`. -/
def hornerM (m : Mode) (r : Binary64) : List Nat → Binary64
  | [] => f64w 0
  | [c] => f64w c
  | c :: d :: cs => add64M m (f64w c) (mul64M m r (hornerM m r (d :: cs)))

/-- The MathriIR of `hornerM`. -/
def hornerIR {Γ : List Ty} (r : Exp Γ .f64) : List Nat → Exp Γ .f64
  | [] => .f64 0
  | [c] => .f64 c
  | c :: d :: cs => .add64 (.f64 c) (.mul64 r (hornerIR r (d :: cs)))

theorem hornerIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64)
    (ρ : Env Γ) : ∀ cs : List Nat, (hornerIR r cs).evalM m pool ρ = hornerM m (r.evalM m pool ρ) cs
  | [] => rfl
  | [_] => rfl
  | c :: d :: cs => by
    simp only [hornerIR, hornerM, Exp.evalM, hornerIR_evalM m pool r ρ (d :: cs)]

/-- `hornerIR` under `Exp.evalP` is `hornerM` in round-to-nearest. -/
theorem hornerIR_evalP (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64) (ρ : Env Γ) :
    ∀ cs : List Nat, (hornerIR r cs).evalP pool ρ = hornerM .nearest (r.evalP pool ρ) cs
  | [] => rfl
  | [_] => rfl
  | c :: d :: cs => by
    simp only [hornerIR, hornerM, Exp.evalP, hornerIR_evalP pool r ρ (d :: cs)]
    rfl

/-- The real polynomial. -/
noncomputable def hornerR (r : ℝ) : List ℚ → ℝ
  | [] => 0
  | [c] => c
  | c :: d :: cs => c + r * hornerR r (d :: cs)

/-- A bound on `|hornerR r cs|` for `|r| ≤ R`. -/
def hornerB (R : ℚ) : List ℚ → ℚ
  | [] => 0
  | [c] => |c|
  | c :: d :: cs => |c| + R * hornerB R (d :: cs)

/-- The rounding of one product and one sum, `2u = 2^-52`, `2η = 2^-1074`. -/
def hU : ℚ := 1 / 2 ^ 52
def hH : ℚ := 1 / 2 ^ 1074

/-- The error bound of `hornerM` against `hornerR` for `|r| ≤ R`. -/
def hornerE (R : ℚ) : List ℚ → ℚ
  | [] => 0
  | [_] => 0
  | c :: d :: cs =>
    let e := hornerE R (d :: cs)
    let B := hornerB R (d :: cs)
    let p := R * e + hU * (R * (B + e)) + hH
    p + hU * (|c| + R * B + p) + hH

theorem hornerB_nonneg (R : ℚ) (hR : 0 ≤ R) : ∀ cs, 0 ≤ hornerB R cs
  | [] => le_rfl
  | [_] => abs_nonneg _
  | c :: d :: cs => by
    simp only [hornerB]
    have := hornerB_nonneg R hR (d :: cs)
    positivity

theorem hornerE_nonneg (R : ℚ) (hR : 0 ≤ R) : ∀ cs, 0 ≤ hornerE R cs
  | [] => le_rfl
  | [_] => le_rfl
  | c :: d :: cs => by
    simp only [hornerE]
    have := hornerE_nonneg R hR (d :: cs)
    have := hornerB_nonneg R hR (d :: cs)
    unfold hU hH
    positivity

/-- `|hornerR r cs| ≤ hornerB R cs` for `|r| ≤ R`. -/
theorem hornerR_le {R : ℚ} (hR : 0 ≤ R) {r : ℝ} (hrR : |r| ≤ R) :
    ∀ cs : List ℚ, |hornerR r cs| ≤ hornerB R cs
  | [] => by simp [hornerR, hornerB]
  | [c] => by simp [hornerR, hornerB]
  | c :: d :: cs => by
    simp only [hornerR, hornerB]
    have ih := hornerR_le hR hrR (d :: cs)
    push_cast
    calc |(c : ℝ) + r * hornerR r (d :: cs)| ≤ |(c : ℝ)| + |r| * |hornerR r (d :: cs)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(c : ℝ)| + R * hornerB R (d :: cs) := by
          have hR0 : (0 : ℝ) ≤ R := by exact_mod_cast hR
          gcongr

private theorem hU_eq : ((hU : ℚ) : ℝ) = 2 * u := by unfold hU u; push_cast; norm_num
private theorem hH_eq : ((hH : ℚ) : ℝ) = 2 * η := by
  unfold hH η; push_cast; norm_num

/-- `hornerB ≤ 16` and `hornerE ≤ 1` when `R ≤ 1/2` and every `|c| ≤ 8`. -/
theorem hornerBE_le (R : ℚ) (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2) :
    ∀ cs : List ℚ, (∀ c ∈ cs, |c| ≤ 8) → hornerB R cs ≤ 16 ∧ hornerE R cs ≤ 1
  | [], _ => by simp [hornerB, hornerE]
  | [c], h => by
    simp only [hornerB, hornerE]
    exact ⟨(h c (by simp)).trans (by norm_num), by norm_num⟩
  | c :: d :: cs, h => by
    obtain ⟨hB, hE⟩ := hornerBE_le R hR hR2 (d :: cs) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc := h c (by simp)
    have hB0 := hornerB_nonneg R hR (d :: cs)
    have hE0 := hornerE_nonneg R hR (d :: cs)
    simp only [hornerB, hornerE]
    unfold hU hH
    constructor
    · nlinarith
    · have h1 : R * hornerE R (d :: cs) ≤ 1 / 2 := by nlinarith
      have h2 : R * (hornerB R (d :: cs) + hornerE R (d :: cs)) ≤ 17 / 2 := by nlinarith
      have h3 : R * hornerB R (d :: cs) ≤ 8 := by nlinarith
      have h4 : (1 / 2 ^ 52 : ℚ) * (R * (hornerB R (d :: cs) + hornerE R (d :: cs))) ≤
          1 / 2 ^ 52 * (17 / 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      have h5 : |c| + R * hornerB R (d :: cs) + (R * hornerE R (d :: cs) +
          1 / 2 ^ 52 * (R * (hornerB R (d :: cs) + hornerE R (d :: cs))) + 1 / 2 ^ 1074) ≤ 18 := by
        linarith only [hc, h4]
      have h6 : (1 / 2 ^ 52 : ℚ) * (|c| + R * hornerB R (d :: cs) + (R * hornerE R (d :: cs) +
          1 / 2 ^ 52 * (R * (hornerB R (d :: cs) + hornerE R (d :: cs))) + 1 / 2 ^ 1074)) ≤
          1 / 2 ^ 52 * 18 := mul_le_mul_of_nonneg_left h5 (by norm_num)
      linarith only [h1, h4, h6]

/-- **Horner's scheme in any mode**: for words `ws` that decode to `cs`, every `|c| ≤ 8`, and a
finite `r` with `|r| ≤ R ≤ 1/2`, `hornerM` is finite and within `hornerE R cs` of `hornerR`. -/
theorem hornerM_err (m : Mode) {R : ℚ} (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2) {r : Binary64}
    (hr : Fin64 r) (hrR : |val r| ≤ R) :
    ∀ {ws : List Nat} {cs : List ℚ}, List.Forall₂ (fun w c => decodes w c = true) ws cs →
      (∀ c ∈ cs, |c| ≤ 8) → cs ≠ [] →
      Fin64 (hornerM m r ws) ∧ |val (hornerM m r ws) - hornerR (val r) cs| ≤ hornerE R cs
  | [], [], _, _, hne => absurd rfl hne
  | [w], [c], .cons hwc .nil, _, _ => by
    obtain ⟨hf, hv⟩ := of_decodes hwc
    refine ⟨hf, ?_⟩
    simp only [hornerM, hornerR, hornerE, hv, sub_self, abs_zero]; norm_num
  | w :: w' :: ws, c :: c' :: cs, .cons hwc (.cons hwc' hrest), hb, _ => by
    obtain ⟨hf0, hv0⟩ := of_decodes hwc
    have hb' : ∀ c ∈ c' :: cs, |c| ≤ 8 := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    obtain ⟨hfa, hea⟩ := hornerM_err m hR hR2 hr hrR (ws := w' :: ws) (cs := c' :: cs)
      (.cons hwc' hrest) hb' (by simp)
    obtain ⟨hBq, hEq⟩ := hornerBE_le R hR hR2 (c' :: cs) hb'
    set a := hornerM m r (w' :: ws) with had
    set A := hornerR (val r) (c' :: cs) with hAd
    set B : ℚ := hornerB R (c' :: cs) with hBd
    set e : ℚ := hornerE R (c' :: cs) with hed
    have hB0 : (0 : ℝ) ≤ B := by exact_mod_cast hornerB_nonneg R hR (c' :: cs)
    have he0 : (0 : ℝ) ≤ e := by exact_mod_cast hornerE_nonneg R hR (c' :: cs)
    have hBq' : (B : ℝ) ≤ 16 := by exact_mod_cast hBq
    have hEq' : (e : ℝ) ≤ 1 := by exact_mod_cast hEq
    have hR' : ((R : ℚ) : ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).2 hR2; push_cast at this; exact this
    have hR0 : (0 : ℝ) ≤ R := by exact_mod_cast hR
    -- |A| ≤ B
    have hAB : |A| ≤ B := hornerR_le hR hrR (c' :: cs)
    have haA : |val a| ≤ B + e := by
      have := abs_sub_abs_le_abs_sub (val a) A
      linarith only [hea, hAB, this]
    -- p = r·a
    obtain ⟨hfp, hep, -⟩ := rm_mul m hr hfa hrR haA (by nlinarith)
    set p := mul64M m r a with hpd
    have hp1 : |val r * val a| ≤ R * (B + e) := by
      rw [abs_mul]; exact mul_le_mul hrR haA (abs_nonneg _) hR0
    have hp2 : |val r * val a - val r * A| ≤ R * e := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul hrR hea (abs_nonneg _) hR0
    have hpE : |val p - val r * A| ≤ R * e + hU * (R * (B + e)) + hH := by
      rw [hU_eq, hH_eq]
      have h1 : 2 * u * |val r * val a| ≤ 2 * u * (R * (B + e)) :=
        mul_le_mul_of_nonneg_left hp1 (by norm_num)
      calc |val p - val r * A| ≤ |val p - val r * val a| + |val r * val a - val r * A| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith only [hep, hp2, h1]
    have hpa : |val p| ≤ R * B + (R * e + hU * (R * (B + e)) + hH) := by
      have : |val r * A| ≤ R * B := by
        rw [abs_mul]; exact mul_le_mul hrR hAB (abs_nonneg _) hR0
      have := abs_sub_abs_le_abs_sub (val p) (val r * A)
      linarith
    have hc8 : |(c : ℝ)| ≤ 8 := by exact_mod_cast hb c (by simp)
    have hcv : |val (f64w w)| ≤ 8 := by rw [hv0]; exact hc8
    have hU0 : (0 : ℝ) ≤ hU := by unfold hU; norm_num
    have hpsmall : (R : ℝ) * B + (R * e + hU * (R * (B + e)) + hH) ≤ 20 := by
      have : (hU : ℝ) ≤ 1 := by unfold hU; norm_num
      have : (hH : ℝ) ≤ 1 := by unfold hH; norm_num
      have h1 : (R : ℝ) * B ≤ 8 := by nlinarith
      have h2 : (R : ℝ) * e ≤ 1 := by nlinarith
      have h3 : (R : ℝ) * (B + e) ≤ 9 := by nlinarith
      have h4 : (hU : ℝ) * (R * (B + e)) ≤ 9 := by
        have : (0 : ℝ) ≤ R * (B + e) := by positivity
        nlinarith
      linarith only [this, h3, h4]
    obtain ⟨hfs, hes, -⟩ := rm_add m hf0 hfp hcv hpa (by linarith only [hpsmall])
    refine ⟨hfs, ?_⟩
    have hsum : |(c : ℝ) + val p| ≤ |(c : ℝ)| + R * B + (R * e + hU * (R * (B + e)) + hH) := by
      refine (abs_add_le _ _).trans ?_
      linarith only [hpa]
    have hes' : |val (add64M m (f64w w) p) - ((c : ℝ) + val p)| ≤
        hU * |(c : ℝ) + val p| + hH := by
      rw [hU_eq, hH_eq, ← hv0]; exact hes
    have h1 : (hU : ℝ) * |(c : ℝ) + val p| ≤
        hU * (|(c : ℝ)| + R * B + (R * e + hU * (R * (B + e)) + hH)) :=
      mul_le_mul_of_nonneg_left hsum hU0
    have key : |val (add64M m (f64w w) p) - ((c : ℝ) + val r * A)| ≤
        (((R * e + hU * (R * (B + e)) + hH) + hU * (|c| + R * B + (R * e + hU * (R * (B + e)) + hH))
          + hH : ℚ) : ℝ) := by
      push_cast
      have e1 : val (add64M m (f64w w) p) - ((c : ℝ) + val r * A) =
          (val (add64M m (f64w w) p) - (c + val p)) + (val p - val r * A) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      linarith only [hpE, hes', h1]
    exact key

end Mathri.Exp10m1
