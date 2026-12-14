/-
The kernel of the binary32 `exp2f_p1` by Estrin's scheme, in binary32 with FMA:

    s = r·r
    a = fma(r, c2, c1),  b = fma(r, c4, c3),  c = fma(r, c6, c5)
    q = fma(s, fma(s, c, b), a)
    p = fma(r, q, 1)

the polynomial `1 + r·(c1 + r·(c2 + …))` of `e2pK` in another order: a chain of a product and four
FMAs where Horner's scheme has six FMAs. Each FMA is within `u·|z| + η` of its exact argument `z`,
given its operands' errors (`fma_step`); the last one within half an ulp of `z < 2`, `u`, and of
`0 < z ≤ 1` when `r ≤ 0`, `u/2` (`halfUlp_lt_pow`). The errors add up to `esEPos` and, for `r ≤ 0`, `esENeg`:
explicit functions of `r` that an instance checks with `interval` (`e2pE_rel`), as `e2pK_rel`.
-/
module

public import Mathri.Exp2.F32.P1.Poly

@[expose] public section

namespace Mathri.Exp2

open Mathri.F32 Mathri.Kernel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## Half an ulp below a power of two -/

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
private theorem ulp_lt_pow_ne {v : ℝ} {e : ℤ} (he : -125 ≤ e) (hv : v ≠ 0) (h : |v| < 2 ^ e) :
    Mathri.F32.ulp v ≤ 2 ^ (e - 24) := by
  have hM := magnitude_le_of_abs_lt_bpow binaryRadix v e hv (by
    simpa [bpow, binaryRadix, Radix.toReal] using h)
  unfold Mathri.F32.ulp Model.ulpAt
  rw [ulp.of_ne_zero _ _ _ hv]
  unfold cexp Model.fexpOf fltExp
  simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub]
  push_cast
  simp only [binaryRadix] at hM
  exact zpow_le_zpow_right₀ (by norm_num) (max_le (by omega) (by omega))

/-- Below `2^e` in magnitude (`e ≥ -125`), half an ulp is at most `2^(e-25)`. -/
theorem halfUlp_lt_pow {v : ℝ} {e : ℤ} (he : -125 ≤ e) (h : |v| < 2 ^ e) :
    Model.halfUlpAt fmt v ≤ u / 2 * 2 ^ e := by
  have hu : Mathri.F32.ulp v ≤ 2 ^ (e - 24) := by
    by_cases hv : v = 0
    · subst hv
      have h0 : (2 : ℝ) ^ (e - 1) ≠ 0 := by positivity
      have h1 : |(2 : ℝ) ^ (e - 1)| < 2 ^ e := by
        rw [abs_of_pos (by positivity), zpow_sub₀ (by norm_num), zpow_one]
        linarith only [show (0 : ℝ) < 2 ^ e by positivity]
      exact (Model.ulpAt_mono fmt (by rw [abs_zero]; exact abs_nonneg _ :
          |(0 : ℝ)| ≤ |(2 : ℝ) ^ (e - 1)|)).trans (ulp_lt_pow_ne he h0 h1)
    · exact ulp_lt_pow_ne he hv h
  unfold Model.halfUlpAt; unfold Mathri.F32.ulp at hu
  rw [show (2 : ℝ) ^ (e - 24) = 2 ^ (-24 : ℤ) * 2 ^ e by
    rw [← zpow_add₀ (by norm_num)]; ring_nf] at hu
  rw [show u = 2 ^ (-24 : ℤ) from rfl]
  exact (div_le_div_of_nonneg_right hu (by norm_num)).trans_eq (by ring)

/-! ## The kernel -/

/-- `p ≈ 2^r` by Estrin's scheme on `cs = [c1, …, c6]`. -/
noncomputable def e2pE : List Binary32 → Binary32 → Binary32
  | [c1, c2, c3, c4, c5, c6], r =>
    ExecFloat.Binary.fma r (ExecFloat.Binary.fma (r * r)
      (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma r c6 c5) (ExecFloat.Binary.fma r c4 c3))
      (ExecFloat.Binary.fma r c2 c1)) e2ONE
  | _, r => r

/-! ## The error allowances, functions of `r` -/

section
variable (c1 c2 c3 c4 c5 c6 R : ℝ)

/-- Of `s = r·r`. -/
noncomputable def esES : ℝ := u * |R * R| + η
/-- Of `a`. -/
noncomputable def esEa : ℝ := u * |R * c2 + c1| + η
/-- Of `b`. -/
noncomputable def esEb : ℝ := u * |R * c4 + c3| + η
/-- Of `c`. -/
noncomputable def esEc : ℝ := u * |R * c6 + c5| + η
/-- `s·c + b` in exact arithmetic. -/
def esd : ℝ := R * R * (R * c6 + c5) + (R * c4 + c3)
/-- The distance of the argument of `fma(s, c, b)` to `esd`. -/
noncomputable def esXd : ℝ :=
  (|R * R| + esES R) * esEc c5 c6 R + esES R * |R * c6 + c5| + esEb c3 c4 R
/-- Of `fma(s, c, b)`. -/
noncomputable def esEd : ℝ :=
  u * (|esd c3 c4 c5 c6 R| + esXd c3 c4 c5 c6 R) + η + esXd c3 c4 c5 c6 R
/-- `q` in exact arithmetic. -/
def esq : ℝ := R * R * esd c3 c4 c5 c6 R + (R * c2 + c1)
/-- The distance of the argument of `q`'s FMA to `esq`. -/
noncomputable def esXq : ℝ :=
  (|R * R| + esES R) * esEd c3 c4 c5 c6 R + esES R * |esd c3 c4 c5 c6 R| + esEa c1 c2 R
/-- Of `q`. -/
noncomputable def esEq : ℝ :=
  u * (|esq c1 c2 c3 c4 c5 c6 R| + esXq c1 c2 c3 c4 c5 c6 R) + η + esXq c1 c2 c3 c4 c5 c6 R
/-- Of `p`. -/
noncomputable def esEPos : ℝ := u + |R| * esEq c1 c2 c3 c4 c5 c6 R
/-- Of `p`, for `r ≤ 0`. -/
noncomputable def esENeg : ℝ := u / 2 + |R| * esEq c1 c2 c3 c4 c5 c6 R

end

/-! ## The rounding errors -/

/-- One FMA on operands within `ea`, `eb`, `ec` of `A`, `B`, `C`. -/
private theorem fma_step {a b c : Binary32} {A B C ea eb ec : ℝ} (ha : Fin32 a) (hb : Fin32 b)
    (hc : Fin32 c) (hea : |val a - A| ≤ ea) (heb : |val b - B| ≤ eb) (hec : |val c - C| ≤ ec)
    (hs : |A * B + C| + ((|A| + ea) * eb + ea * |B| + ec) ≤ 2 ^ (127 : ℤ)) :
    Fin32 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (A * B + C)| ≤
        u * (|A * B + C| + ((|A| + ea) * eb + ea * |B| + ec)) + η +
          ((|A| + ea) * eb + ea * |B| + ec) := by
  set X := (|A| + ea) * eb + ea * |B| + ec with hX
  have haA : |val a| ≤ |A| + ea := by
    have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, hea]
  have hD : |val a * val b + val c - (A * B + C)| ≤ X := by
    have e : val a * val b + val c - (A * B + C) =
        val a * (val b - B) + (val a - A) * B + (val c - C) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hec)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul haA heb (abs_nonneg _) ((abs_nonneg _).trans haA))
      (mul_le_mul_of_nonneg_right hea (abs_nonneg _))
  have hz : |val a * val b + val c| ≤ |A * B + C| + X := by
    have := abs_sub_abs_le_abs_sub (val a * val b + val c) (A * B + C); linarith only [this, hD]
  have hfin := fma_fin ha hb hc (hz.trans hs)
  refine ⟨hfin, ?_⟩
  have herr := fma_err hfin
  have hu : (0 : ℝ) ≤ u := by positivity
  have := mul_le_mul_of_nonneg_left hz hu
  calc |val (ExecFloat.Binary.fma a b c) - (A * B + C)|
      ≤ |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| +
          |val a * val b + val c - (A * B + C)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [herr, hD, this]

/-- `r·c + d` for `|r| ≤ 1/2` and coefficients of magnitude at most `1`. -/
private theorem lin_le {R c d : ℝ} (hR : |R| ≤ 1 / 2) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |R * c + d| ≤ 2 := by
  have : |R * c| ≤ 1 / 2 * 1 := by rw [abs_mul]; exact mul_le_mul hR hc (abs_nonneg _) (by norm_num)
  linarith only [this, hd, abs_add_le (R * c) d]

/-- An FMA on exact operands, `r·c + d`. -/
private theorem fma_lin {r c d : Binary32} (hr : Fin32 r) (hc : Fin32 c) (hd : Fin32 d)
    (hR : |val r| ≤ 1 / 2) (hc1 : |val c| ≤ 1) (hd1 : |val d| ≤ 1) :
    Fin32 (ExecFloat.Binary.fma r c d) ∧
      |val (ExecFloat.Binary.fma r c d) - (val r * val c + val d)| ≤
        u * |val r * val c + val d| + η := by
  have hf := fma_fin hr hc hd ((lin_le hR hc1 hd1).trans (by norm_num))
  exact ⟨hf, fma_err hf⟩

theorem esEq_ge (c1 c2 c3 c4 c5 c6 R : ℝ) :
    esXq c1 c2 c3 c4 c5 c6 R ≤ esEq c1 c2 c3 c4 c5 c6 R := by
  unfold esEq
  have : (0 : ℝ) ≤ u * (|esq c1 c2 c3 c4 c5 c6 R| + esXq c1 c2 c3 c4 c5 c6 R) + η := by
    have hX : 0 ≤ esXq c1 c2 c3 c4 c5 c6 R := by
      unfold esXq esEd esXd esES esEa esEb esEc; positivity
    positivity
  linarith only [this]

/-- **The kernel's rounding error**, given that `q` stays within `(0, 2)` and `fma(s, c, b)`
below `4` at `r`. -/
theorem e2pE_spec {c1 c2 c3 c4 c5 c6 r : Binary32} (f1 : Fin32 c1) (f2 : Fin32 c2) (f3 : Fin32 c3)
    (f4 : Fin32 c4) (f5 : Fin32 c5) (f6 : Fin32 c6) (b1 : |val c1| ≤ 1) (b2 : |val c2| ≤ 1)
    (b3 : |val c3| ≤ 1) (b4 : |val c4| ≤ 1) (b5 : |val c5| ≤ 1) (b6 : |val c6| ≤ 1)
    (hr : Fin32 r) (hR : |val r| ≤ 1 / 2)
    (hD : |esd (val c3) (val c4) (val c5) (val c6) (val r)| +
      esXd (val c3) (val c4) (val c5) (val c6) (val r) ≤ 4)
    (hQ0 : esEq (val c1) (val c2) (val c3) (val c4) (val c5) (val c6) (val r) <
      esq (val c1) (val c2) (val c3) (val c4) (val c5) (val c6) (val r))
    (hQ2 : esq (val c1) (val c2) (val c3) (val c4) (val c5) (val c6) (val r) +
      esEq (val c1) (val c2) (val c3) (val c4) (val c5) (val c6) (val r) < 2) :
    Fin32 (e2pE [c1, c2, c3, c4, c5, c6] r) ∧
      |val (e2pE [c1, c2, c3, c4, c5, c6] r) -
        (val r * esq (val c1) (val c2) (val c3) (val c4) (val c5) (val c6) (val r) + 1)| ≤
        esEPos (val c1) (val c2) (val c3) (val c4) (val c5) (val c6) (val r) ∧
      (val r ≤ 0 → |val (e2pE [c1, c2, c3, c4, c5, c6] r) -
        (val r * esq (val c1) (val c2) (val c3) (val c4) (val c5) (val c6) (val r) + 1)| ≤
        esENeg (val c1) (val c2) (val c3) (val c4) (val c5) (val c6) (val r)) := by
  -- `s`
  have hRR : |(val r) * (val r)| ≤ 1 / 4 := by
    rw [abs_mul]; nlinarith only [hR, abs_nonneg (val r)]
  have hsf : Fin32 (r * r) := mul_fin hr hr (hRR.trans (by norm_num))
  have hse : |val (r * r) - (val r) * (val r)| ≤ esES (val r) := mul_err hsf
  -- `a`, `b`, `c`
  obtain ⟨haf, hae⟩ := fma_lin hr f2 f1 hR b2 b1
  obtain ⟨hbf, hbe⟩ := fma_lin hr f4 f3 hR b4 b3
  obtain ⟨hcf, hce⟩ := fma_lin hr f6 f5 hR b6 b5
  -- `fma(s, c, b)`
  set C3 := val c3; set C4 := val c4; set C5 := val c5; set C6 := val c6
  set C1 := val c1; set C2 := val c2
  obtain ⟨hdf, hde⟩ := fma_step (A := (val r) * (val r)) (B := (val r) * C6 + C5) (C := (val r) * C4 + C3) (ea := esES (val r))
    (eb := esEc C5 C6 (val r)) (ec := esEb C3 C4 (val r)) hsf hcf hbf hse hce hbe
    (show |esd C3 C4 C5 C6 (val r)| + esXd C3 C4 C5 C6 (val r) ≤ _ from hD.trans (by norm_num))
  have hde' : |val (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma r c6 c5)
      (ExecFloat.Binary.fma r c4 c3)) - esd C3 C4 C5 C6 (val r)| ≤ esEd C3 C4 C5 C6 (val r) := hde
  -- `q`
  have hXq := esEq_ge C1 C2 C3 C4 C5 C6 (val r)
  have hX0 : 0 ≤ esXq C1 C2 C3 C4 C5 C6 (val r) := by
    unfold esXq esEd esXd esES esEa esEb esEc; positivity
  have hq0 : 0 ≤ esq C1 C2 C3 C4 C5 C6 (val r) := by linarith only [hQ0, hXq, hX0]
  obtain ⟨hqf, hqe⟩ := fma_step (A := (val r) * (val r)) (B := esd C3 C4 C5 C6 (val r)) (C := (val r) * C2 + C1)
    (ea := esES (val r)) (eb := esEd C3 C4 C5 C6 (val r)) (ec := esEa C1 C2 (val r)) hsf hdf haf hse hde' hae
    (show |esq C1 C2 C3 C4 C5 C6 (val r)| + esXq C1 C2 C3 C4 C5 C6 (val r) ≤ _ by
      rw [abs_of_nonneg hq0]
      exact le_trans (by linarith only [hQ2, hXq]) (show (2 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num))
  set Q := ExecFloat.Binary.fma (r * r)
      (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma r c6 c5) (ExecFloat.Binary.fma r c4 c3))
      (ExecFloat.Binary.fma r c2 c1) with hQd
  set q := esq C1 C2 C3 C4 C5 C6 (val r) with hqd
  set EQ := esEq C1 C2 C3 C4 C5 C6 (val r) with hEQd
  have hqe' : |val Q - q| ≤ EQ := hqe
  have hQ := abs_le.1 hqe'
  have hQlo : 0 < val Q := by linarith only [hQ.1, hQ0]
  have hQhi : val Q < 2 := by linarith only [hQ.2, hQ2]
  -- `p`
  obtain ⟨hONE, hONEv⟩ := e2ONE_dec
  have hz : |(val r) * val Q + 1| ≤ 2 := by
    have : |(val r) * val Q| ≤ 1 / 2 * 2 := by
      rw [abs_mul, abs_of_pos hQlo]; exact mul_le_mul hR hQhi.le hQlo.le (by norm_num)
    linarith only [this, abs_add_le ((val r) * val Q) 1, abs_one (α := ℝ)]
  have hpf : Fin32 (ExecFloat.Binary.fma r Q e2ONE) :=
    fma_fin hr hqf hONE (by rw [hONEv]; exact hz.trans (by norm_num))
  have hzP : |(val r) * val Q + 1 - ((val r) * q + 1)| ≤ |(val r)| * EQ := by
    rw [show (val r) * val Q + 1 - ((val r) * q + 1) = (val r) * (val Q - q) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hqe' (abs_nonneg _)
  have he : e2pE [c1, c2, c3, c4, c5, c6] r = ExecFloat.Binary.fma r Q e2ONE := rfl
  rw [he]
  have hRQ : |(val r) * val Q| < 1 := by
    rw [abs_mul, abs_of_pos hQlo]
    calc |val r| * val Q ≤ 1 / 2 * val Q := mul_le_mul_of_nonneg_right hR hQlo.le
      _ < 1 := by linarith only [hQhi]
  have hh : |val (ExecFloat.Binary.fma r Q e2ONE) - ((val r) * val Q + 1)| ≤
      Model.halfUlpAt fmt ((val r) * val Q + 1) := by
    have h : |val (ExecFloat.Binary.fma r Q e2ONE) - (val r * val Q + val e2ONE)| ≤
        Model.halfUlpAt fmt (val r * val Q + val e2ONE) :=
      ExecFloat.Binary.abs_toReal_fma_sub_le hpf
    rwa [hONEv] at h
  have hsplit : ∀ E : ℝ, |val (ExecFloat.Binary.fma r Q e2ONE) - ((val r) * val Q + 1)| ≤ E →
      |val (ExecFloat.Binary.fma r Q e2ONE) - ((val r) * q + 1)| ≤ E + |(val r)| * EQ := by
    intro E hE
    calc |val (ExecFloat.Binary.fma r Q e2ONE) - ((val r) * q + 1)|
        ≤ |val (ExecFloat.Binary.fma r Q e2ONE) - ((val r) * val Q + 1)| +
            |(val r) * val Q + 1 - ((val r) * q + 1)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [hE, hzP]
  refine ⟨hpf, ?_, fun hR0 => ?_⟩
  · -- the argument lies in `(0, 2)`
    have h2 : |(val r) * val Q + 1| < 2 ^ (1 : ℤ) := by
      have := abs_add_le ((val r) * val Q) 1
      rw [abs_one] at this
      rw [zpow_one]; linarith only [this, hRQ]
    have := hh.trans (halfUlp_lt_pow (by norm_num) h2)
    rw [zpow_one, show u / 2 * 2 = u by ring] at this
    exact hsplit _ this
  · -- below `0`, in `(0, 1]`
    have hround : |val (ExecFloat.Binary.fma r Q e2ONE) - ((val r) * val Q + 1)| ≤ u / 2 := by
      rcases hR0.lt_or_eq with hneg | h0
      · have h1 : |(val r) * val Q + 1| < 2 ^ (0 : ℤ) := by
          have hm : (val r) * val Q < 0 := mul_neg_of_neg_of_pos hneg hQlo
          rw [zpow_zero, abs_lt]
          constructor <;> linarith only [hm, neg_abs_le ((val r) * val Q), hRQ]
        have := hh.trans (halfUlp_lt_pow (by norm_num) h1)
        rwa [zpow_zero, mul_one] at this
      · have hz1 : (val r) * val Q + 1 = 1 := by rw [h0]; ring
        have hg : OnGrid (val r * val Q + val e2ONE) := by
          rw [hONEv, hz1]
          have := onGrid_of_int 1 0 (by norm_num) (by norm_num)
          simpa using this
        have hx := fma_exact hpf hg
        rw [hONEv] at hx
        rw [hx, sub_self, abs_zero]; positivity
    exact hsplit _ hround

/-- **The kernel's relative error**, from the inequalities in `r` that an instance checks with
`interval`, on the values `C1 … C6` of the coefficients. -/
theorem e2pE_rel {c1 c2 c3 c4 c5 c6 : Binary32} {C1 C2 C3 C4 C5 C6 : ℝ}
    (f1 : Fin32 c1 ∧ val c1 = C1) (f2 : Fin32 c2 ∧ val c2 = C2) (f3 : Fin32 c3 ∧ val c3 = C3)
    (f4 : Fin32 c4 ∧ val c4 = C4) (f5 : Fin32 c5 ∧ val c5 = C5) (f6 : Fin32 c6 ∧ val c6 = C6)
    (b1 : |C1| ≤ 1) (b2 : |C2| ≤ 1) (b3 : |C3| ≤ 1) (b4 : |C4| ≤ 1) (b5 : |C5| ≤ 1)
    (b6 : |C6| ≤ 1) {ε : ℝ}
    (hD : ∀ R ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |esd C3 C4 C5 C6 R| + esXd C3 C4 C5 C6 R ≤ 4)
    (hQ0 : ∀ R ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      esEq C1 C2 C3 C4 C5 C6 R + 1 / 8 ≤ esq C1 C2 C3 C4 C5 C6 R)
    (hQ2 : ∀ R ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      esq C1 C2 C3 C4 C5 C6 R + esEq C1 C2 C3 C4 C5 C6 R ≤ 3 / 2)
    (hneg : ∀ R ∈ Set.Icc (-1 / 2 : ℝ) 0, esENeg C1 C2 C3 C4 C5 C6 R +
      (|hornerR R 1 [C1, C2, C3, C4, C5, C6] - e2T 10 R| + 1 / 2 ^ 36) ≤ ε * (2 : ℝ) ^ R)
    (hpos : ∀ R ∈ Set.Icc (0 : ℝ) (1 / 2), esEPos C1 C2 C3 C4 C5 C6 R +
      (|hornerR R 1 [C1, C2, C3, C4, C5, C6] - e2T 10 R| + 1 / 2 ^ 36) ≤ ε * (2 : ℝ) ^ R)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 1 / 2) :
    Fin32 (e2pE [c1, c2, c3, c4, c5, c6] r) ∧
      |val (e2pE [c1, c2, c3, c4, c5, c6] r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r := by
  have hI : val r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith only [(abs_le.1 h).1], (abs_le.1 h).2⟩
  obtain ⟨hf, hpe, hne⟩ := e2pE_spec f1.1 f2.1 f3.1 f4.1 f5.1 f6.1 (f1.2 ▸ b1) (f2.2 ▸ b2)
    (f3.2 ▸ b3) (f4.2 ▸ b4) (f5.2 ▸ b5) (f6.2 ▸ b6) hr h
    (by rw [f3.2, f4.2, f5.2, f6.2]; exact hD _ hI)
    (by rw [f1.2, f2.2, f3.2, f4.2, f5.2, f6.2]; linarith only [hQ0 _ hI])
    (by rw [f1.2, f2.2, f3.2, f4.2, f5.2, f6.2]; linarith only [hQ2 _ hI])
  rw [f1.2, f2.2, f3.2, f4.2, f5.2, f6.2] at hpe hne
  refine ⟨hf, ?_⟩
  set R := val r
  have hH : R * esq C1 C2 C3 C4 C5 C6 R + 1 = hornerR R 1 [C1, C2, C3, C4, C5, C6] := by
    simp only [esq, esd, hornerR]; ring
  rw [hH] at hpe hne
  have hT := e2T_near h
  have key : ∀ E : ℝ, |val (e2pE [c1, c2, c3, c4, c5, c6] r) -
      hornerR R 1 [C1, C2, C3, C4, C5, C6]| ≤ E →
      E + (|hornerR R 1 [C1, C2, C3, C4, C5, C6] - e2T 10 R| + 1 / 2 ^ 36) ≤ ε * (2 : ℝ) ^ R →
      |val (e2pE [c1, c2, c3, c4, c5, c6] r) - (2 : ℝ) ^ R| ≤ ε * (2 : ℝ) ^ R := by
    intro E hE hn
    calc |val (e2pE [c1, c2, c3, c4, c5, c6] r) - (2 : ℝ) ^ R|
        ≤ |val (e2pE [c1, c2, c3, c4, c5, c6] r) - hornerR R 1 [C1, C2, C3, C4, C5, C6]| +
            (|hornerR R 1 [C1, C2, C3, C4, C5, C6] - e2T 10 R| + |(2 : ℝ) ^ R - e2T 10 R|) := by
          refine (abs_sub_le _ (hornerR R 1 [C1, C2, C3, C4, C5, C6]) _).trans
            (add_le_add le_rfl ?_)
          rw [abs_sub_comm ((2 : ℝ) ^ R)]
          exact abs_sub_le _ _ _
      _ ≤ ε * (2 : ℝ) ^ R := by linarith only [hE, hT, hn]
  rcases le_total R 0 with h0 | h0
  · exact key _ (hne h0) (hneg R ⟨hI.1, h0⟩)
  · exact key _ hpe (hpos R ⟨h0, hI.2⟩)

end Mathri.Exp2
