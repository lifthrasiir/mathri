/-
Horner's scheme on binary32 words in round-to-nearest, with one `fma` per step or a product and a
sum per step (`hornerW`), and a bound on the difference to the real polynomial
(`hornerW_err`): `|hornerW - hornerR| ≤ hornerE32 R cs` for an exact argument `|r| ≤ R ≤ 1/2` and
coefficients up to 8 in magnitude. The bound is a rational the kernel computes, so that the cells
of the binary32 `erf` tiers (`Mathri.Erf.F32.PnCell`) check it by `decide`.

`Mathri.Exp10m1.hornerR` and `hornerB` do not depend on the format.
-/
module

public import Mathri.F32.Ops
public import Mathri.F32.Decode
public import Mathri.F32.EFT
public import Mathri.Exp10m1.Horner

@[expose] public section

namespace Mathri.Erf

open Mathri.F32 FloatLib.Floats
open Mathri.Exp10m1 (hornerR hornerB hornerB_nonneg hornerR_le)

/-- Horner's scheme on binary32 words: `c₀ + r·(c₁ + r·(… + r·cₙ))`, each step one `fma` (`fm`)
or a product and a sum. -/
def hornerW (fm : Bool) (r : Binary32) : List Nat → Binary32
  | [] => ExecFloat.Binary.ofNatBits 0
  | [c] => ExecFloat.Binary.ofNatBits c
  | c :: d :: cs =>
    if fm then ExecFloat.Binary.fma r (hornerW fm r (d :: cs)) (ExecFloat.Binary.ofNatBits c)
    else ExecFloat.Binary.ofNatBits c + r * hornerW fm r (d :: cs)

/-- The unit roundoff and half the subnormal spacing, as rationals. -/
def fU : ℚ := 1 / 2 ^ 24
def fH : ℚ := 1 / 2 ^ 150

/-- The error bound of `hornerW fm` against `hornerR` for `|r| ≤ R`. -/
def hornerE32 (fm : Bool) (R : ℚ) : List ℚ → ℚ
  | [] => 0
  | [_] => 0
  | c :: d :: cs =>
    let e := hornerE32 fm R (d :: cs)
    let B := hornerB R (d :: cs)
    let p := if fm then R * e else R * e + fU * (R * (B + e)) + fH
    p + fU * (|c| + R * B + p) + fH

theorem fU_eq : ((fU : ℚ) : ℝ) = u := by unfold fU; rw [u_eq]; push_cast; norm_num
theorem fH_eq : ((fH : ℚ) : ℝ) = η := by unfold fH; rw [η_eq]; push_cast; norm_num

theorem hornerE32_nonneg (fm : Bool) (R : ℚ) (hR : 0 ≤ R) : ∀ cs, 0 ≤ hornerE32 fm R cs
  | [] => le_rfl
  | [_] => le_rfl
  | c :: d :: cs => by
    have h1 := hornerE32_nonneg fm R hR (d :: cs)
    have h2 := hornerB_nonneg R hR (d :: cs)
    simp only [hornerE32]
    unfold fU fH
    cases fm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity

/-- `hornerB ≤ 16` and `hornerE32 ≤ 1` when `R ≤ 1/2` and every `|c| ≤ 8`. -/
theorem hornerBE32_le (fm : Bool) (R : ℚ) (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2) :
    ∀ cs : List ℚ, (∀ c ∈ cs, |c| ≤ 8) → hornerB R cs ≤ 16 ∧ hornerE32 fm R cs ≤ 1
  | [], _ => by simp [hornerB, hornerE32]
  | [c], h => by
    simp only [hornerB, hornerE32]
    exact ⟨(h c (by simp)).trans (by norm_num), by norm_num⟩
  | c :: d :: cs, h => by
    obtain ⟨hB, hE⟩ := hornerBE32_le fm R hR hR2 (d :: cs)
      (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc := h c (by simp)
    have hB0 := hornerB_nonneg R hR (d :: cs)
    have hE0 := hornerE32_nonneg fm R hR (d :: cs)
    simp only [hornerB, hornerE32]
    generalize hornerB R (d :: cs) = B at hB hB0 ⊢
    generalize hornerE32 fm R (d :: cs) = E at hE hE0 ⊢
    have h1 : R * E ≤ 1 / 2 := by nlinarith only [hR, hR2, hE, hE0]
    have h3 : R * B ≤ 8 := by nlinarith only [hR, hR2, hB, hB0]
    have h2 : R * (B + E) ≤ 17 / 2 := by nlinarith only [hR, hR2, hB, hB0, hE, hE0]
    have hU : fU ≤ 1 / 1000 := by unfold fU; norm_num
    have hU0 : 0 ≤ fU := by unfold fU; norm_num
    have hH : fH ≤ 1 / 1000 := by unfold fH; norm_num
    have hH0 : 0 ≤ fH := by unfold fH; norm_num
    have h4 : fU * (R * (B + E)) ≤ 1 / 1000 * (17 / 2) :=
      mul_le_mul hU h2 (by positivity) (by norm_num)
    have h4' : 0 ≤ fU * (R * (B + E)) := by positivity
    have hp : (if fm then R * E else R * E + fU * (R * (B + E)) + fH) ≤ 6 / 10 := by
      cases fm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith only [h1, h4, hH]
    have hp0 : 0 ≤ (if fm then R * E else R * E + fU * (R * (B + E)) + fH) := by
      cases fm <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
    generalize (if fm then R * E else R * E + fU * (R * (B + E)) + fH) = p at hp hp0 ⊢
    have h5 : fU * (|c| + R * B + p) ≤ 1 / 1000 * 17 :=
      mul_le_mul hU (by linarith only [hc, h3, hp]) (by positivity) (by norm_num)
    constructor
    · linarith only [hc, h3, hB0, hB]
    · linarith only [hp, h5, hH]

/-! ## One step, on real numbers -/

/-- A step with one `fma`: `s` within `U·|r·a + c| + H` of `r·a + c`, `a` within `e` of `A`. -/
theorem step_fma {r a A c s R B e U H : ℝ} (hU : 0 ≤ U) (hR0 : 0 ≤ R) (hr : |r| ≤ R)
    (hAB : |A| ≤ B) (hea : |a - A| ≤ e) (hs : |s - (r * a + c)| ≤ U * |r * a + c| + H) :
    |s - (c + r * A)| ≤ R * e + U * (|c| + R * B + R * e) + H := by
  have hp2 : |r * a - r * A| ≤ R * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hr hea (abs_nonneg _) hR0
  have h3 : |r * A| ≤ R * B := by
    rw [abs_mul]; exact mul_le_mul hr hAB (abs_nonneg _) hR0
  have h4 : |r * a| ≤ |r * A| + R * e := by
    have := abs_sub_abs_le_abs_sub (r * a) (r * A)
    linarith only [this, hp2]
  have hsum : |r * a + c| ≤ |c| + R * B + R * e := by
    calc |r * a + c| ≤ |r * a| + |c| := abs_add_le _ _
      _ ≤ _ := by linarith only [h3, h4]
  have h5 := mul_le_mul_of_nonneg_left hsum hU
  have e1 : s - (c + r * A) = (s - (r * a + c)) + (r * a - r * A) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  linarith only [hs, hp2, h5]

/-- A step with a product and a sum: `m` within `U·|r·a| + H` of `r·a`, `s` within
`U·|c + m| + H` of `c + m`. -/
theorem step_prod {r a A c m s R B e U H : ℝ} (hU : 0 ≤ U) (hR0 : 0 ≤ R)
    (hr : |r| ≤ R) (hAB : |A| ≤ B) (hea : |a - A| ≤ e) (hm : |m - r * a| ≤ U * |r * a| + H)
    (hs : |s - (c + m)| ≤ U * |c + m| + H) :
    |s - (c + r * A)| ≤ (R * e + U * (R * (B + e)) + H) +
      U * (|c| + R * B + (R * e + U * (R * (B + e)) + H)) + H := by
  have hp2 : |r * a - r * A| ≤ R * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hr hea (abs_nonneg _) hR0
  have h3 : |r * A| ≤ R * B := by
    rw [abs_mul]; exact mul_le_mul hr hAB (abs_nonneg _) hR0
  have haA : |a| ≤ B + e := by
    have := abs_sub_abs_le_abs_sub a A
    linarith only [hea, hAB, this]
  have hp1 : |r * a| ≤ R * (B + e) := by
    rw [abs_mul]; exact mul_le_mul hr haA (abs_nonneg _) hR0
  have h1 : U * |r * a| ≤ U * (R * (B + e)) := mul_le_mul_of_nonneg_left hp1 hU
  have hpE : |m - r * A| ≤ R * e + U * (R * (B + e)) + H := by
    have := abs_sub_le m (r * a) (r * A)
    linarith only [this, hm, hp2, h1]
  have hpa : |m| ≤ R * B + (R * e + U * (R * (B + e)) + H) := by
    have h5 := abs_sub_abs_le_abs_sub m (r * A)
    linarith only [h5, hpE, h3]
  have hsum : |c + m| ≤ |c| + R * B + (R * e + U * (R * (B + e)) + H) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hpa]
  have h5 := mul_le_mul_of_nonneg_left hsum hU
  have e1 : s - (c + r * A) = (s - (c + m)) + (m - r * A) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  linarith only [hs, hpE, h5]

/-- **Horner's scheme in round-to-nearest**: for words `ws` that decode to `cs`, every `|c| ≤ 8`,
and a finite `r` with `|r| ≤ R ≤ 1/2`, `hornerW` is finite and within `hornerE32 R cs` of
`hornerR`. -/
theorem hornerW_err (fm : Bool) {R : ℚ} (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2) {r : Binary32}
    (hr : Fin32 r) (hrR : |val r| ≤ R) :
    ∀ {ws : List Nat} {cs : List ℚ}, List.Forall₂ (fun w c => decodes w c = true) ws cs →
      (∀ c ∈ cs, |c| ≤ 8) → cs ≠ [] →
      Fin32 (hornerW fm r ws) ∧ |val (hornerW fm r ws) - hornerR (val r) cs| ≤ hornerE32 fm R cs
  | [], [], _, _, hne => absurd rfl hne
  | [w], [c], .cons hwc .nil, _, _ => by
    obtain ⟨hf, hv⟩ := of_decodes hwc
    refine ⟨hf, ?_⟩
    simp only [hornerW, hornerR, hornerE32, hv, sub_self, abs_zero]; norm_num
  | w :: w' :: ws, c :: c' :: cs, .cons hwc (.cons hwc' hrest), hb, _ => by
    obtain ⟨hf0, hv0⟩ := of_decodes hwc
    have hb' : ∀ c ∈ c' :: cs, |c| ≤ 8 := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    obtain ⟨hfa, hea⟩ := hornerW_err fm hR hR2 hr hrR (ws := w' :: ws) (cs := c' :: cs)
      (.cons hwc' hrest) hb' (by simp)
    obtain ⟨hBq, hEq⟩ := hornerBE32_le fm R hR hR2 (c' :: cs) hb'
    have hB0 : (0 : ℝ) ≤ hornerB R (c' :: cs) := by
      exact_mod_cast hornerB_nonneg R hR (c' :: cs)
    have he0 : (0 : ℝ) ≤ hornerE32 fm R (c' :: cs) := by
      exact_mod_cast hornerE32_nonneg fm R hR (c' :: cs)
    have hBq' : ((hornerB R (c' :: cs) : ℚ) : ℝ) ≤ 16 := by exact_mod_cast hBq
    have hEq' : ((hornerE32 fm R (c' :: cs) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hEq
    have hR' : ((R : ℚ) : ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).2 hR2; push_cast at this; exact this
    have hR0 : (0 : ℝ) ≤ R := by exact_mod_cast hR
    have hAB : |hornerR (val r) (c' :: cs)| ≤ hornerB R (c' :: cs) := hornerR_le hR hrR (c' :: cs)
    have hc8 : |(c : ℝ)| ≤ 8 := by exact_mod_cast hb c (by simp)
    have hu0 : (0 : ℝ) ≤ u := by positivity
    have hη0 : (0 : ℝ) ≤ η := by positivity
    have h127 : (30 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [two_127]; norm_num
    have haA : |val (hornerW fm r (w' :: ws))| ≤
        hornerB R (c' :: cs) + hornerE32 fm R (c' :: cs) := by
      have := abs_sub_abs_le_abs_sub (val (hornerW fm r (w' :: ws)))
        (hornerR (val r) (c' :: cs))
      linarith only [hea, hAB, this]
    have hRB : (R : ℝ) * (hornerB R (c' :: cs) + hornerE32 fm R (c' :: cs)) ≤ 9 := by
      nlinarith only [hR', hR0, hBq', hEq', hB0, he0]
    have hp1 : |val r * val (hornerW fm r (w' :: ws))| ≤
        R * (hornerB R (c' :: cs) + hornerE32 fm R (c' :: cs)) := by
      rw [abs_mul]; exact mul_le_mul hrR haA (abs_nonneg _) hR0
    have hcv : |val (ExecFloat.Binary.ofNatBits w : Binary32)| ≤ 8 := by rw [hv0]; exact hc8
    cases fm
    · -- a product and a sum
      simp only [hornerW, Bool.false_eq_true, ↓reduceIte, hornerE32, hornerR]
      have fmu := mul_fin hr hfa (hp1.trans (hRB.trans (by linarith only [h127])))
      have em := mul_err fmu
      have hpE : |val (r * hornerW false r (w' :: ws)) -
          val r * val (hornerW false r (w' :: ws))| ≤
          u * |val r * val (hornerW false r (w' :: ws))| + η := em
      have hBe : (R : ℝ) * hornerB R (c' :: cs) ≤ 8 := by
        nlinarith only [hR', hR0, hBq', hB0]
      have hRe : (R : ℝ) * hornerE32 false R (c' :: cs) ≤ 1 := by
        nlinarith only [hR', hR0, hEq', he0]
      have hpa : |val (r * hornerW false r (w' :: ws))| ≤ 20 := by
        have h1 := abs_sub_abs_le_abs_sub (val (r * hornerW false r (w' :: ws)))
          (val r * val (hornerW false r (w' :: ws)))
        have h2 := mul_le_mul_of_nonneg_left hp1 hu0
        have hu1 : u ≤ 1 := by rw [u_eq]; norm_num
        have h6 : u * (R * (hornerB R (c' :: cs) + hornerE32 false R (c' :: cs)) : ℝ) ≤ 9 := by
          nlinarith only [hRB, hu1, hu0]
        have hη1 : η ≤ 1 := by rw [η_eq]; norm_num
        linarith only [h1, hpE, hp1, hRB, h2, h6, hη1]
      have fs := add_fin hf0 fmu (by
        refine (abs_add_le _ _).trans ?_
        linarith only [hcv, hpa, h127])
      refine ⟨fs, ?_⟩
      have es : |val (ExecFloat.Binary.ofNatBits w + r * hornerW false r (w' :: ws)) -
          (val (ExecFloat.Binary.ofNatBits w : Binary32) +
            val (r * hornerW false r (w' :: ws)))| ≤
          u * |val (ExecFloat.Binary.ofNatBits w : Binary32) +
            val (r * hornerW false r (w' :: ws))| + η := by
        rw [add_val fs]; exact round_err _
      have key := step_prod (r := val r) (a := val (hornerW false r (w' :: ws)))
        (A := hornerR (val r) (c' :: cs)) (c := val (ExecFloat.Binary.ofNatBits w : Binary32))
        (m := val (r * hornerW false r (w' :: ws)))
        (s := val (ExecFloat.Binary.ofNatBits w + r * hornerW false r (w' :: ws)))
        (R := R) (B := hornerB R (c' :: cs)) (e := hornerE32 false R (c' :: cs)) (U := u)
        (H := η) hu0 hR0 hrR hAB hea hpE es
      rw [hv0] at key
      push_cast
      rw [fU_eq, fH_eq]
      exact key
    · -- one fma
      simp only [hornerW, ↓reduceIte, hornerE32, hornerR]
      have hbig : |val r * val (hornerW true r (w' :: ws)) +
          val (ExecFloat.Binary.ofNatBits w : Binary32)| ≤ 2 ^ (127 : ℤ) := by
        refine (abs_add_le _ _).trans ?_
        linarith only [hp1, hRB, hcv, h127]
      have fs := fma_fin hr hfa hf0 hbig
      refine ⟨fs, ?_⟩
      have es := fma_err fs
      have key := step_fma (r := val r) (a := val (hornerW true r (w' :: ws)))
        (A := hornerR (val r) (c' :: cs)) (c := val (ExecFloat.Binary.ofNatBits w : Binary32))
        (s := val (ExecFloat.Binary.fma r (hornerW true r (w' :: ws))
          (ExecFloat.Binary.ofNatBits w)))
        (R := R) (B := hornerB R (c' :: cs)) (e := hornerE32 true R (c' :: cs)) (U := u)
        (H := η) hu0 hR0 hrR hAB hea es
      rw [hv0] at key
      push_cast
      rw [fU_eq, fH_eq]
      exact key

end Mathri.Erf
