/-
The kernel of the accurate path of the correctly rounded binary64 `log2`
(`Mathri.Log2.F64.CR.Acc`): the checks of its data, and the error of `±M` against
`2^256·log2(1 + w)`.

`L64AccOK` checks the data against the fast path's table `R`, with `log 2` enclosed to `2^-299`
(`ln2_mem3`):

* `Rn[i] = R[i]·2^43`;
* `Λ[i]` is `2^256` at the interval of `1`, and elsewhere within `2^-250·2^256` of
  `(1 - log2 R[i])·2^256`, from the rational enclosure of `log R[i]` of degree 103;
* `C[j-1]` is within one unit of `γⱼ = 2^127/(j·log 2)`;
* Horner's partial sums stay below `horB C`, so that `cⱼ - a·H/2^128` never goes below `0` for
  `a ≤ 2^120`.

Horner's scheme in `x = ±a/2^128` with truncated products is then within `3` units of
`Σ γⱼ₊₁·xʲ` (`l64Hor_spec`), and `M = 2·a·H` within `2^132·|w|` units of `|log2(1 + w)|·2^256`
(`l64M_spec`): Horner's `3` units, scaled by `2^129·|w|`, and the series cut after `w^16`.
-/
module

public import Mathri.Log2.F64.CR.Acc
public import Mathri.Log2.F64.Fn
public import Mathri.Log2.Table
import Mathri.Exp2.F64.CR.AccKernel
public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## `log 2` to 300 bits -/

/-- A lower bound of `log 2`, `⌊log 2·2^300⌋` (or one below) over `2^300`. -/
def ln2L3 : ℚ :=
  1411965743695424507508857192728570223734551239724995589061361292466257174357546532574725854 / 2 ^ 300

/-- An upper bound of `log 2`, `2^-299` above `ln2L3`. -/
def ln2H3 : ℚ :=
  1411965743695424507508857192728570223734551239724995589061361292466257174357546532574725856 / 2 ^ 300

private theorem ln2Fixed_300 : FloatLib.Numerics.Enclosure.Constants.ln2Fixed 300 =
    1411965743695424507508857192728570223734551239724995589061361292466257174357546532574725854 := by
  decide +kernel

theorem ln2_mem3 : (ln2L3 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ln2H3 := by
  obtain ⟨h1, h2⟩ := FloatLib.Numerics.Enclosure.Constants.ln2Fixed_spec 300
  rw [ln2Fixed_300] at h1 h2
  push_cast at h1 h2
  constructor
  · unfold ln2L3; push_cast
    rw [div_le_iff₀ (by positivity)]; linarith only [h1]
  · unfold ln2H3; push_cast
    rw [le_div_iff₀ (by positivity)]; linarith only [h2]

theorem ln2L3_pos : (0 : ℝ) < ln2L3 := by unfold ln2L3; norm_num

/-- `q / L` for `L` in `[lo, hi]`, against the quotients at the ends. -/
private theorem div_L_bounds (q : ℝ) {lo hi L : ℝ} (h0 : 0 < lo) (h1 : lo ≤ L) (h2 : L ≤ hi) :
    min (q / lo) (q / hi) ≤ q / L ∧ q / L ≤ max (q / lo) (q / hi) := by
  have hL0 : 0 < L := h0.trans_le h1
  rcases le_or_gt 0 q with hq | hq
  · exact ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_left hq hL0 h2),
      (div_le_div_of_nonneg_left hq h0 h1).trans (le_max_left _ _)⟩
  · constructor
    · refine (min_le_left _ _).trans ?_
      rw [div_le_div_iff₀ h0 hL0]; nlinarith
    · refine le_trans ?_ (le_max_right _ _)
      have h3 : 0 < hi := hL0.trans_le h2
      rw [div_le_div_iff₀ hL0 h3]; nlinarith

/-- A lower bound of `-log r / log 2`. -/
def lamLo3 (d : ℕ) (r : ℚ) : ℚ := -max ((logE d r).hi / ln2L3) ((logE d r).hi / ln2H3)

/-- An upper bound of `-log r / log 2`. -/
def lamHi3 (d : ℕ) (r : ℚ) : ℚ := -min ((logE d r).lo / ln2L3) ((logE d r).lo / ln2H3)

/-- A rational within `ε` of both bounds is within `ε` of `-log r / log 2`. -/
theorem lam_close3 {d : ℕ} {r q ε : ℚ} (hr0 : 0 < r) (hm1 : |q - lamLo3 d r| ≤ ε)
    (hm2 : |q - lamHi3 d r| ≤ ε) : |(q : ℝ) - (-Real.log r / Real.log 2)| ≤ ε := by
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  obtain ⟨e1, e2⟩ := Mathri.Real.log_mem_logSeries r hr0 d
  obtain ⟨L1, L2⟩ := ln2_mem3
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨-, hu⟩ := div_L_bounds ((logE d r).hi : ℝ) ln2L3_pos L1 L2
  obtain ⟨hd, -⟩ := div_L_bounds ((logE d r).lo : ℝ) ln2L3_pos L1 L2
  have l1 : Real.log r / Real.log 2 ≤ (logE d r).hi / Real.log 2 :=
    div_le_div_of_nonneg_right e2 hL0.le
  have l2 : (logE d r).lo / Real.log 2 ≤ Real.log r / Real.log 2 :=
    div_le_div_of_nonneg_right e1 hL0.le
  have h1 := cast (abs_le.1 hm1).1
  have h2 := cast (abs_le.1 hm1).2
  have h3 := cast (abs_le.1 hm2).1
  have h4 := cast (abs_le.1 hm2).2
  simp only [lamLo3, lamHi3] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4
  rw [neg_div]
  refine abs_sub_le_of_between (a := (lamLo3 d r : ℝ)) (b := (lamHi3 d r : ℝ)) ?_ ?_ ?_ ?_
  · unfold lamLo3; push_cast; linarith only [hu, l1]
  · unfold lamHi3; push_cast; linarith only [hd, l2]
  · unfold lamLo3; push_cast; rw [abs_le]; constructor <;> linarith only [h1, h2]
  · unfold lamHi3; push_cast; rw [abs_le]; constructor <;> linarith only [h3, h4]

/-! ## The checks of the data -/

/-- The `i`-th entries `Rn[i]` and `Λ[i]` against the word `R[i]` of the fast path. -/
def l64AccEntryOK (i : ℕ) (rw : BitVec 64) (rn lam : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits rw.toNat : Binary64) with
  | none => false
  | some r => decide (0 < r) && decide ((rn : ℚ) = r * 2 ^ 43) &&
      (if i = iOne then lam == 2 ^ 256
       else decide (|(lam : ℚ) / 2 ^ 256 - 1 - lamLo3 103 r| ≤ 1 / 2 ^ 250) &&
         decide (|(lam : ℚ) / 2 ^ 256 - 1 - lamHi3 103 r| ≤ 1 / 2 ^ 250))

theorem l64AccEntry_spec {i : ℕ} {rw : BitVec 64} {rn lam : ℕ} (h : l64AccEntryOK i rw rn lam = true) :
    ∃ r : ℚ, val (ExecFloat.Binary.ofNatBits rw.toNat : Binary64) = r ∧ (rn : ℝ) = r * 2 ^ 43 ∧
      (i = iOne → lam = 2 ^ 256) ∧
      (i ≠ iOne → |(lam : ℝ) / 2 ^ 256 - 1 - (-Real.log r / Real.log 2)| ≤ 1 / 2 ^ 250) := by
  unfold l64AccEntryOK at h
  cases ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits rw.toNat : Binary64) with
  | none => rw [ha] at h; simp at h
  | some r =>
    rw [ha] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, hrn⟩, hl⟩ := h
    refine ⟨r, (of_toRat? ha).2, by exact_mod_cast hrn, fun hi => ?_, fun hi => ?_⟩
    · simp only [hi, ↓reduceIte, beq_iff_eq] at hl; exact hl
    · simp only [hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hl
      have := lam_close3 h0 hl.1 hl.2
      push_cast at this; exact this

/-- The coefficient `c` within one unit of `2^127/(j·L)` at both ends of the enclosure. -/
def l64CoefOK (j c : ℕ) : Bool :=
  decide (|(c : ℚ) - 2 ^ 127 / (j * ln2L3)| ≤ 1) && decide (|(c : ℚ) - 2 ^ 127 / (j * ln2H3)| ≤ 1)

theorem l64CoefOK_spec {j c : ℕ} (hj : 1 ≤ j) (h : l64CoefOK j c = true) :
    |(c : ℝ) - 2 ^ 127 / (j * Real.log 2)| ≤ 1 := by
  simp only [l64CoefOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨L1, L2⟩ := ln2_mem3
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a1 : (2 : ℝ) ^ 127 / (j * ln2H3) ≤ 2 ^ 127 / (j * Real.log 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left L2 hj0.le)
  have a2 : (2 : ℝ) ^ 127 / (j * Real.log 2) ≤ 2 ^ 127 / (j * ln2L3) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hj0 ln2L3_pos)
      (mul_le_mul_of_nonneg_left L1 hj0.le)
  have c1 : |(c : ℝ) - 2 ^ 127 / (j * ln2L3)| ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).2 h.1; push_cast at this; exact this
  have c2 : |(c : ℝ) - 2 ^ 127 / (j * ln2H3)| ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).2 h.2; push_cast at this; exact this
  exact abs_sub_le_of_between a1 a2 c2 c1

/-- A bound of Horner's partial sums for `a ≤ 2^120`. -/
def horB : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: c' :: cs => c + horB (c' :: cs) / 256

/-- Every coefficient is at least the bound of the rest over `256`. -/
def l64HorOK : List ℕ → Bool
  | [] => true
  | [_] => true
  | c :: c' :: cs => decide (horB (c' :: cs) ≤ 256 * c) && l64HorOK (c' :: cs)

/-- The data of the accurate path is right, against the fast path's `R`. -/
def L64AccOK (W : L64Words) (D : L64AccData) : Bool :=
  W.R.length == 128 && D.Rn.length == 128 && D.Lam.length == 128 && D.C.length == 16 &&
    (List.range 128).all (fun i => l64AccEntryOK i (W.R.getD i 0) (D.Rn.getD i 0) (D.Lam.getD i 0)) &&
    (List.range 16).all (fun j => l64CoefOK (j + 1) (D.C.getD j 0)) && l64HorOK D.C

theorem L64AccOK_spec {W : L64Words} {D : L64AccData} (h : L64AccOK W D = true) :
    W.R.length = 128 ∧ D.Rn.length = 128 ∧ D.Lam.length = 128 ∧ D.C.length = 16 ∧
      (∀ i < 128, l64AccEntryOK i (W.R.getD i 0) (D.Rn.getD i 0) (D.Lam.getD i 0) = true) ∧
      (∀ j < 16, l64CoefOK (j + 1) (D.C.getD j 0) = true) ∧ l64HorOK D.C = true := by
  simp only [L64AccOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ## Horner -/

/-- **Horner with truncated products**: for `a ≤ 2^120` and coefficients within one unit of `γ`,
the scheme is within `3` units of the polynomial in `x = ±a/2^128` (`+` for `neg`), and below
`horB`. -/
theorem l64Hor_spec (neg : Bool) {a : ℕ} (ha : a ≤ 2 ^ 120) (γ : ℕ → ℝ) :
    ∀ (cs : List ℕ) (j0 : ℕ), cs ≠ [] → l64HorOK cs = true →
      (∀ i < cs.length, |(cs.getD i 0 : ℝ) - γ (j0 + i)| ≤ 1) →
      l64Hor neg a cs ≤ horB cs ∧
        |(l64Hor neg a cs : ℝ) - ∑ i ∈ Finset.range cs.length,
          γ (j0 + i) * ((if neg then 1 else -1) * ((a : ℝ) / 2 ^ 128)) ^ i| ≤ 3
  | [], _, h, _, _ => absurd rfl h
  | [c], j0, _, _, hc => by
      have h0 := hc 0 (by simp)
      simp only [List.getD_cons_zero, add_zero] at h0
      refine ⟨le_rfl, ?_⟩
      rw [show l64Hor neg a [c] = c from rfl, List.length_singleton, Finset.sum_range_one, pow_zero,
        mul_one, add_zero]
      linarith only [h0]
  | c :: c' :: cs, j0, _, hok, hc => by
      simp only [l64HorOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hB, hok⟩ := hok
      obtain ⟨ih1, ih2⟩ := l64Hor_spec neg ha γ (c' :: cs) (j0 + 1) (by simp) hok (fun i hi => by
        have := hc (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getD_cons_succ, show j0 + (i + 1) = j0 + 1 + i by omega] using this)
      have h0 := hc 0 (by simp)
      simp only [List.getD_cons_zero, add_zero] at h0
      set t := c' :: cs with ht
      set H := l64Hor neg a t with hH
      have hm1 := a64Mul_le a H
      have hm2 := a64Mul_gt a H
      set m := a64Mul a H with hm
      set α : ℝ := (a : ℝ) / 2 ^ 128 with hα
      have hα0 : 0 ≤ α := by positivity
      have hα1 : α ≤ 1 / 256 := by
        have : (a : ℝ) ≤ 2 ^ 120 := by exact_mod_cast ha
        rw [hα, div_le_iff₀ (by positivity)]; linarith only [this]
      have e : (a : ℝ) * H / 2 ^ 128 = α * H := by rw [hα]; ring
      rw [e] at hm1 hm2
      have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
      have hm256 : m * 256 ≤ H := by
        have h1 : α * H ≤ 1 / 256 * H := mul_le_mul_of_nonneg_right hα1 hH0
        have : (m : ℝ) * 256 ≤ H := by linarith only [hm1, h1]
        exact_mod_cast this
      have hmB : m ≤ horB t / 256 := by rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
      have hmc : m ≤ c := by omega
      set x : ℝ := (if neg then 1 else -1) * α with hx
      have hsum : ∑ i ∈ Finset.range (c :: t).length, γ (j0 + i) * x ^ i =
          γ j0 + x * ∑ i ∈ Finset.range t.length, γ (j0 + 1 + i) * x ^ i := by
        rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_zero,
          add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show j0 + (i + 1) = j0 + 1 + i by omega, pow_succ]; ring
      rw [hsum]
      set S := ∑ i ∈ Finset.range t.length, γ (j0 + 1 + i) * x ^ i
      obtain ⟨d1, d2⟩ := abs_le.1 ih2
      have p1 := mul_le_mul_of_nonneg_left d1 hα0
      have p2 := mul_le_mul_of_nonneg_left d2 hα0
      obtain ⟨g1, g2⟩ := abs_le.1 h0
      cases neg with
      | true =>
        have hv : l64Hor true a (c :: t) = c + m := rfl
        have hx1 : x = α := by rw [hx]; simp
        refine ⟨?_, ?_⟩
        · rw [hv]; show c + m ≤ c + horB t / 256; omega
        · rw [hv, hx1]; push_cast
          rw [abs_le]; constructor <;> nlinarith
      | false =>
        have hv : l64Hor false a (c :: t) = c - m := rfl
        have hx1 : x = -α := by rw [hx]; simp
        refine ⟨?_, ?_⟩
        · rw [hv]; show c - m ≤ c + horB t / 256; omega
        · rw [hv, hx1, Nat.cast_sub hmc]
          rw [abs_le]; constructor <;> nlinarith

/-! ## The polynomial -/

/-- **`±M` against the logarithm**: for `|w| ≤ 1/256`, `a = |w|·2^128` and `neg` the sign of `w`,
`M = 2·a·H` with the sign of `w` is within `2^132·|w|` of `2^256·log2(1 + w)`. -/
theorem l64M_spec {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) {w : ℝ}
    (hw : |w| ≤ 1 / 256) {a : ℕ} (ha : (a : ℝ) = |w| * 2 ^ 128) (neg : Bool)
    (hneg : neg = true ↔ w < 0) :
    |(if neg then -((2 * (a * l64Hor neg a D.C) : ℕ) : ℝ) else ((2 * (a * l64Hor neg a D.C) : ℕ) : ℝ)) -
        2 ^ 256 * Real.logb 2 (1 + w)| ≤ |w| * 2 ^ 132 := by
  obtain ⟨-, -, -, hCl, -, hC, hH⟩ := L64AccOK_spec hD
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL1 : 69 / 100 ≤ L := by have := Mathri.Real.log2_gt; linarith only [this]
  have hw0 := abs_nonneg w
  have ha120 : a ≤ 2 ^ 120 := by
    have h1 : |w| * 2 ^ 128 ≤ 1 / 256 * 2 ^ 128 := mul_le_mul_of_nonneg_right hw (by positivity)
    have : (a : ℝ) ≤ 2 ^ 120 := by rw [ha]; linarith only [h1]
    exact_mod_cast this
  set γ : ℕ → ℝ := fun j => 2 ^ 127 / (j * L) with hγ
  have hCγ : ∀ i < D.C.length, |(D.C.getD i 0 : ℝ) - γ (1 + i)| ≤ 1 := by
    intro i hi
    rw [hCl] at hi
    have := l64CoefOK_spec (by omega) (hC i hi)
    simp only [hγ]; rw [show 1 + i = i + 1 by omega]; exact this
  obtain ⟨-, hHS⟩ := l64Hor_spec neg ha120 γ D.C 1 (by intro h; rw [h] at hCl; simp at hCl) hH hCγ
  rw [hCl] at hHS
  set H := l64Hor neg a D.C with hHd
  have hxw : (if neg then (1 : ℝ) else -1) * ((a : ℝ) / 2 ^ 128) = -w := by
    rw [ha]
    cases neg with
    | true =>
      have : w < 0 := hneg.1 rfl
      simp only [ite_true, one_mul]; rw [abs_of_neg this]; ring
    | false =>
      have : 0 ≤ w := by
        by_contra h; push Not at h; exact absurd (hneg.2 h) (by simp)
      simp only [Bool.false_eq_true, ite_false]; rw [abs_of_nonneg this]; ring
  rw [hxw] at hHS
  have hMs : (if neg then -((2 * (a * H) : ℕ) : ℝ) else ((2 * (a * H) : ℕ) : ℝ)) =
      -2 ^ 129 * ((if neg then (1 : ℝ) else -1) * ((a : ℝ) / 2 ^ 128)) * H := by
    push_cast; cases neg <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> ring
  rw [hMs, hxw]
  set S := ∑ i ∈ Finset.range 16, γ (1 + i) * (-w) ^ i with hS
  set T := ∑ i ∈ Finset.range 16, (-1) ^ i * w ^ (i + 1) / (i + 1) with hT
  have hST : -2 ^ 129 * -w * S = 2 ^ 256 / L * T := by
    rw [hS, hT, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hγ]
    push_cast
    have hi : (0 : ℝ) < 1 + i := by positivity
    have hi' : (0 : ℝ) < i + 1 := by positivity
    rw [neg_pow w i]
    field_simp
    ring
  have hTay := Mathri.Real.log_one_add_taylor (w := w) (by linarith only [hw]) 16
  have hR : |w| ^ 17 / (1 - |w|) ≤ |w| / 2 ^ 127 := by
    have h16 : |w| ^ 16 ≤ (1 / 256) ^ 16 := pow_le_pow_left₀ hw0 hw 16
    have hd : (255 / 256 : ℝ) ≤ 1 - |w| := by linarith only [hw]
    rw [div_le_div_iff₀ (by linarith only [hd]) (by norm_num)]
    have e : |w| ^ 17 = |w| * |w| ^ 16 := by ring
    rw [e]
    have h3 : |w| * |w| ^ 16 * 2 ^ 127 ≤ |w| * ((1 / 256) ^ 16 * 2 ^ 127) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hw0
    have h4 : |w| * ((1 / 256) ^ 16 * 2 ^ 127) ≤ |w| * (1 - |w|) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd]) hw0
    linarith only [h3, h4]
  have e : -2 ^ 129 * -w * H - 2 ^ 256 * Real.logb 2 (1 + w) =
      2 ^ 129 * w * (H - S) + 2 ^ 256 / L * (T - Real.log (1 + w)) := by
    rw [Mathri.Real.logb2_eq, ← hLd]
    have := hST
    field_simp
    field_simp at this
    linear_combination this
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 129),
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256 / L)]
  rw [abs_sub_comm] at hTay
  have t1 : 2 ^ 129 * |w| * |(H : ℝ) - S| ≤ 2 ^ 129 * |w| * 3 :=
    mul_le_mul_of_nonneg_left hHS (by positivity)
  have t2 : 2 ^ 256 / L * |T - Real.log (1 + w)| ≤ 2 ^ 256 / L * (|w| / 2 ^ 127) :=
    mul_le_mul_of_nonneg_left (hTay.trans hR) (by positivity)
  have t3 : 2 ^ 256 / L * (|w| / 2 ^ 127) ≤ 2 ^ 129 * |w| * (100 / 69) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
    have : 2 ^ 129 * |w| * (100 / 69) * (69 / 100) ≤ 2 ^ 129 * |w| * (100 / 69) * L :=
      mul_le_mul_of_nonneg_left hL1 (by positivity)
    nlinarith
  nlinarith

end Mathri.Log2
