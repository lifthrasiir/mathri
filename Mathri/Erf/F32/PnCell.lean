/-
The cells of the binary32 `erf` tiers (`mathri_erff_pN`): `erf a ≈ a·G(h)`, `h = a - j/8` exact,
`G` a polynomial in `h` evaluated by Horner's scheme in binary32 (`Mathri.Erf.hornerW`), one
polynomial per cell `j` (`|h| ≤ 1/16`; `j = 0` is `a < 1/16`, `h = a`).

A cell is checked by rational arithmetic that `decide +kernel` settles (`PCell.ok`):

* `j ≥ 1`: `(j/8 + h)·G(h)` against `erf` on `2^s` pieces of `[-1/16, 1/16]`, each by
  `Mathri.Real.abs_sub_erf_le_cellErr` about the piece's center, relative to `erf` at the piece's
  left end (`pieceOK`);
* `j = 0`: `G` has only even terms, `G(h) = Q(h²)`, against `erf a/a` by
  `Mathri.Real.abs_sub_erf_div_le` (`cell0OK`).

Both give `|a·G(h) - erf a| ≤ δ·erf a` and `Lg·a ≤ erf a`; with the error of Horner's scheme and the
product's rounding (`combine_rel`) the cell gives `|fl(a·ĝ) - erf a| ≤ ρ·erf a + η`
(`PCell.spec`).
-/
module

public import Mathri.Erf.F32.PnHorner
public import Mathri.Erf.F32.Poly

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F32 FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerR hornerB)

/-! ## The words -/

/-- The rational value of a binary32 word, `0` when it has none. -/
def fq (w : ℕ) : ℚ := (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32)).getD 0

/-- Whether a binary32 word is finite. -/
def isFin32W (w : ℕ) : Bool :=
  (ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32)).isSome

theorem decodes_fq {w : ℕ} (h : isFin32W w = true) : decodes w (fq w) = true := by
  unfold isFin32W at h; unfold decodes fq
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  rw [hq]; simp

theorem forall₂_fq : ∀ {ws : List ℕ}, ws.all isFin32W = true →
    List.Forall₂ (fun w c => decodes w c = true) ws (ws.map fq)
  | [], _ => .nil
  | w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .cons (decodes_fq h.1) (forall₂_fq h.2)

/-! ## From the two parts of a cell to its relative error -/

/-- **The relative error of `fl(a·ĝ)`**: `a·G` within `δ·erf a` of `erf a`, `Lg·a ≤ erf a`, `ĝ`
within `e` of `G` and the product rounded to nearest. -/
theorem combine_rel {a G g y E δ e Lg : ℝ} (ha : 0 < a) (hLg : 0 < Lg) (hLga : Lg * a ≤ E)
    (he : 0 ≤ e) (hG : |a * G - E| ≤ δ * E) (hg : |g - G| ≤ e)
    (hy : |y - a * g| ≤ u * |a * g| + η) :
    |y - E| ≤ (u * (1 + δ) + δ + (1 + u) * e / Lg) * E + η := by
  have hu : 0 ≤ u := by positivity
  have hE : 0 ≤ E := by nlinarith only [hLg, ha, hLga]
  have hae : a * e ≤ e / Lg * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLg]; nlinarith only [hLga, he]
  have h1 : |a * g - a * G| ≤ a * e := by
    rw [← mul_sub, abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left hg ha.le
  have h2 : |a * g| ≤ (1 + δ) * E + a * e := by
    have := abs_sub_abs_le_abs_sub (a * g) E
    have h3 := abs_sub_le (a * g) (a * G) E
    rw [abs_of_nonneg hE] at this
    linarith only [this, h3, h1, hG]
  have h4 : u * |a * g| ≤ u * ((1 + δ) * E + a * e) := mul_le_mul_of_nonneg_left h2 hu
  have h5 : |y - E| ≤ |y - a * g| + |a * g - a * G| + |a * G - E| := by
    have := abs_sub_le y (a * g) E
    have h6 := abs_sub_le (a * g) (a * G) E
    linarith only [this, h6]
  have h7 : (1 + u) * (a * e) ≤ (1 + u) * (e / Lg * E) :=
    mul_le_mul_of_nonneg_left hae (by linarith only [hu])
  have h8 : (u * (1 + δ) + δ + (1 + u) * e / Lg) * E =
      u * (1 + δ) * E + δ * E + (1 + u) * (e / Lg * E) := by ring
  rw [h8]
  generalize u = U at hy h4 h7 ⊢
  generalize η = H at hy ⊢
  linarith only [h5, hy, h1, hG, h4, h7]

/-! ## The pieces of a cell -/

/-- The radius of a piece of `[-1/16, 1/16]` cut into `2^s`. -/
def pieceR (s : ℕ) : ℚ := 1 / 16 / 2 ^ s

/-- The center of piece `i`. -/
def pieceD (s i : ℕ) : ℚ := -1 / 16 + (2 * i + 1) * pieceR s

/-- The check of piece `i` of the cell about `c`: the polynomial `(c + h)·G(h)` shifted to the
piece's center against `erf` (`erfCellErr`, relative to `erf` at the piece's left end), and the
bound of the whole step in `ρ`. -/
def pieceOK (fm : Bool) (c : ℚ) (qs : List ℚ) (M n m s : ℕ) (ρ : ℚ) (i : ℕ) : Bool :=
  let rs := pieceR s
  let cp := c + pieceD s i
  let Elo := (Enclosure.erf (cp - rs) n).lo
  let err := erfCellErr cp rs (pshift (pmul [c, 1] qs) (pieceD s i)) M n m
  decide (0 < M) && decide (0 < m) && decide (0 < Elo) && decide (pabs (erfU cp) rs ≤ 1) &&
    decide (fU * (1 + err / Elo) + err / Elo +
      (1 + fU) * hornerE32 fm (1 / 16) qs * (cp + rs) / Elo ≤ ρ)

/-- Some piece covers `h`. -/
theorem exists_piece (s : ℕ) {h : ℝ} (hh : |h| ≤ 1 / 16) :
    ∃ i < 2 ^ s, |h - pieceD s i| ≤ pieceR s := by
  have hrR : (pieceR s : ℝ) = 1 / 16 / 2 ^ s := by unfold pieceR; push_cast; ring
  have hr : (0 : ℝ) < pieceR s := by rw [hrR]; positivity
  set t : ℝ := (h + 1 / 16) / (2 * pieceR s) with ht
  have ht0 : 0 ≤ t :=
    div_nonneg (by linarith only [(abs_le.1 hh).1]) (by linarith only [hr])
  have h2s : (2 ^ s : ℝ) * (2 * pieceR s) = 1 / 8 := by
    rw [hrR]; field_simp; ring
  have htN : t ≤ 2 ^ s := by
    have := (abs_le.1 hh).2
    rw [ht, div_le_iff₀ (by positivity)]; nlinarith only [this, h2s]
  have hN : 0 < 2 ^ s := by positivity
  refine ⟨min ⌊t⌋₊ (2 ^ s - 1), ?_, ?_⟩
  · have : 2 ^ s - 1 < 2 ^ s := Nat.sub_lt hN one_pos
    omega
  · set i := min ⌊t⌋₊ (2 ^ s - 1) with hi
    have hi1 : (i : ℝ) ≤ t := by
      refine le_trans ?_ (Nat.floor_le ht0)
      exact_mod_cast Nat.min_le_left _ _
    have hi2 : t ≤ i + 1 := by
      rcases le_total ⌊t⌋₊ (2 ^ s - 1) with hle | hle
      · rw [hi, min_eq_left hle]; exact (Nat.lt_floor_add_one t).le
      · rw [hi, min_eq_right hle]
        have : ((2 ^ s - 1 : ℕ) : ℝ) = 2 ^ s - 1 := by
          rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
        rw [this]; linarith only [htN]
    have hpd : (pieceD s i : ℝ) = -1 / 16 + (2 * i + 1) * pieceR s := by
      unfold pieceD; push_cast; ring
    have hp2 : (2 : ℝ) * pieceR s * t = h + 1 / 16 := by
      rw [ht]; field_simp
    rw [hpd, abs_le]
    constructor <;> nlinarith only [hi1, hi2, hp2, hr]

/-- **A piece of a cell** about `c ≥ 1/8`: on it `(c + h)·G(h)` is within `δ·erf` of `erf`,
`Lg·(c + h) ≤ erf (c + h)`, and the step of `combine_rel` fits in `ρ`. -/
theorem piece_spec {fm : Bool} {c : ℚ} (hc : 1 / 8 ≤ c) {qs : List ℚ} {M n m s : ℕ} {ρ : ℚ}
    {i : ℕ} (hok : pieceOK fm c qs M n m s ρ i = true) {h : ℝ}
    (hh : |h - pieceD s i| ≤ pieceR s) :
    ∃ δ Lg : ℝ, 0 < Lg ∧ 0 < (c : ℝ) + h ∧ Lg * (c + h) ≤ erf (c + h) ∧
      |(c + h) * pv qs h - erf (c + h)| ≤ δ * erf (c + h) ∧
      u * (1 + δ) + δ + (1 + u) * (hornerE32 fm (1 / 16) qs : ℝ) / Lg ≤ ρ := by
  unfold pieceOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hM, hm⟩, hE⟩, hU⟩, hfin⟩ := hok
  have hr0 : (0 : ℚ) ≤ pieceR s := by unfold pieceR; positivity
  have hi0 : (0 : ℚ) ≤ (2 * (i : ℚ)) * pieceR s := by positivity
  set rs := pieceR s with hrs
  set d := pieceD s i with hd
  set cp := c + d with hcp
  set Elo := (Enclosure.erf (cp - rs) n).lo with hElo
  set err := erfCellErr cp rs (pshift (pmul [c, 1] qs) d) M n m with herr
  have hh' : |h - d| ≤ rs := hh
  have hcell := abs_sub_erf_le_cellErr (c := cp) (r := rs) (P := pshift (pmul [c, 1] qs) d) (n := n)
    hM hm hU hh'
  have hpv : pv (pshift (pmul [c, 1] qs) d) (h - d) = (c + h) * pv qs h := by
    rw [pv_pshift, pv_pmul]; simp only [pv_cons, pv_nil]; push_cast; ring_nf
  have hcpr : ((cp : ℚ) : ℝ) + (h - d) = c + h := by rw [hcp]; push_cast; ring
  rw [hpv, hcpr] at hcell
  have hlo := ((Enclosure.converges_erf (cp - rs)).contains n).1
  have hdr : (d : ℝ) - rs = -1 / 16 + 2 * i * rs := by
    rw [hd, hrs]; unfold pieceD; push_cast; ring
  have hi0r : (0 : ℝ) ≤ 2 * i * rs := by exact_mod_cast hi0
  have hlow : ((cp - rs : ℚ) : ℝ) ≤ c + h := by
    have := (abs_le.1 hh').1
    rw [hcp]; push_cast; linarith only [this, hdr, hi0r]
  have hhigh : (c : ℝ) + h ≤ ((cp + rs : ℚ) : ℝ) := by
    have := (abs_le.1 hh').2
    rw [hcp]; push_cast; linarith only [this]
  have hc' : (1 / 8 : ℝ) ≤ c := by
    have := (Rat.cast_le (K := ℝ)).2 hc; push_cast at this; exact this
  have hpos : 0 < (c : ℝ) + h := by
    have := (abs_le.1 hh').1
    have h16 : (d : ℝ) - rs = -1 / 16 + 2 * i * rs := hdr
    linarith only [this, h16, hi0r, hc']
  have hmono : erf ((cp - rs : ℚ) : ℝ) ≤ erf (c + h) := strictMono_erf.monotone hlow
  have hEl : (0 : ℝ) < Elo := by exact_mod_cast hE
  have hErf : (Elo : ℝ) ≤ erf (c + h) := hlo.trans hmono
  have hcr : (0 : ℝ) < ((cp + rs : ℚ) : ℝ) := hpos.trans_le hhigh
  have herr0 : (0 : ℝ) ≤ err := (abs_nonneg _).trans hcell
  refine ⟨((err / Elo : ℚ) : ℝ), (Elo : ℝ) / ((cp + rs : ℚ) : ℝ), div_pos hEl hcr, hpos, ?_, ?_, ?_⟩
  · calc (Elo : ℝ) / ((cp + rs : ℚ) : ℝ) * (c + h)
        ≤ Elo / ((cp + rs : ℚ) : ℝ) * ((cp + rs : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_left hhigh (div_nonneg hEl.le hcr.le)
      _ = Elo := by field_simp
      _ ≤ _ := hErf
  · push_cast
    have : (err : ℝ) / Elo * erf (c + h) ≥ err := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hEl]
      exact mul_le_mul_of_nonneg_left hErf herr0
    exact hcell.trans this
  · have hf : ((fU * (1 + err / Elo) + err / Elo +
        (1 + fU) * hornerE32 fm (1 / 16) qs * (cp + rs) / Elo : ℚ) : ℝ) ≤ ρ := by
      exact_mod_cast hfin
    refine le_trans (le_of_eq ?_) hf
    push_cast
    rw [fU_eq]
    field_simp

/-! ## The cell at zero -/

/-- The even-indexed coefficients: `G(h) = Q(h²)` when the others are zero. -/
def evens : List ℚ → List ℚ
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evens l

/-- Every odd-indexed coefficient is zero. -/
def oddsZero : List ℚ → Bool
  | [] => true
  | [_] => true
  | _ :: b :: l => decide (b = 0) && oddsZero l

theorem pv_evens (h : ℝ) : ∀ qs : List ℚ, oddsZero qs = true → pv qs h = pv (evens qs) (h ^ 2)
  | [], _ => by simp [evens]
  | [a], _ => by simp [evens]
  | a :: b :: l, hz => by
    simp only [oddsZero, Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨hb, hl⟩ := hz
    have := pv_evens h l hl
    simp only [evens, pv_cons, hb, Rat.cast_zero, zero_add]
    rw [this]; ring

/-- The check of the cell at zero (`a < 1/16`, `h = a`): `G(h) = Q(h²)` against `erf a/a`
(`erfSmallErr`), and the bound of the whole step in `ρ`. -/
def cell0OK (fm : Bool) (qs : List ℚ) (N n m : ℕ) (ρ : ℚ) : Bool :=
  let Q := evens qs
  let S0 := erfSmallErr Q (1 / 256) N n m
  let L0 := Q.headD 0 - 1 / 256 * pabs Q.tail (1 / 256) - S0
  oddsZero qs && decide (0 < m) && decide (0 < L0) &&
    decide (fU * (1 + S0 / L0) + S0 / L0 + (1 + fU) * hornerE32 fm (1 / 16) qs / L0 ≤ ρ)

/-- **The cell at zero**, as `piece_spec`, for `0 < a ≤ 1/16`. -/
theorem cell0_spec {fm : Bool} {qs : List ℚ} {N n m : ℕ} {ρ : ℚ}
    (hok : cell0OK fm qs N n m ρ = true) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 16) :
    ∃ δ Lg : ℝ, 0 < Lg ∧ Lg * a ≤ erf a ∧ |a * pv qs a - erf a| ≤ δ * erf a ∧
      u * (1 + δ) + δ + (1 + u) * (hornerE32 fm (1 / 16) qs : ℝ) / Lg ≤ ρ := by
  unfold cell0OK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hz, hm⟩, hL⟩, hfin⟩ := hok
  set Q := evens qs with hQ
  set S0 := erfSmallErr Q (1 / 256) N n m with hS0
  set L0 := Q.headD 0 - 1 / 256 * pabs Q.tail (1 / 256) - S0 with hL0
  have hW : a ^ 2 ≤ ((1 / 256 : ℚ) : ℝ) := by push_cast; nlinarith only [ha, ha1]
  have hsm := abs_sub_erf_div_le (qs := Q) (W := 1 / 256) (N := N) (n := n) hm ha hW
  have hqs := pv_evens a qs hz
  rw [← hQ] at hqs
  have hS0n : (0 : ℝ) ≤ S0 := (abs_nonneg _).trans hsm
  -- a lower bound of Q(a²)
  have hlow : ((Q.headD 0 - 1 / 256 * pabs Q.tail (1 / 256) : ℚ) : ℝ) ≤ pv Q (a ^ 2) := by
    cases Q with
    | nil => simp [pabs]
    | cons q0 t =>
      simp only [pv_cons, List.headD_cons, List.tail_cons]
      have hw : |a ^ 2| ≤ ((1 / 256 : ℚ) : ℝ) := by
        rw [abs_of_nonneg (sq_nonneg a)]; exact hW
      have h1 := abs_pv_le hw t
      have h2 : |a ^ 2 * pv t (a ^ 2)| ≤ ((1 / 256 : ℚ) : ℝ) * pabs t (1 / 256) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
        exact mul_le_mul hW h1 (abs_nonneg _) (by norm_num)
      push_cast
      linarith only [(abs_le.1 h2).1]
  have hL0r : (0 : ℝ) < L0 := by exact_mod_cast hL
  have hg : (L0 : ℝ) ≤ erf a / a := by
    have := (abs_le.1 hsm).2
    have h3 : (L0 : ℝ) = ((Q.headD 0 - 1 / 256 * pabs Q.tail (1 / 256) : ℚ) : ℝ) - S0 := by
      rw [hL0]; push_cast; ring
    linarith only [this, hlow, h3]
  have hLa : (L0 : ℝ) * a ≤ erf a := by
    rw [le_div_iff₀ ha] at hg; linarith only [hg]
  refine ⟨((S0 / L0 : ℚ) : ℝ), L0, hL0r, hLa, ?_, ?_⟩
  · rw [hqs]
    have h1 : |a * pv Q (a ^ 2) - erf a| ≤ a * S0 := by
      have : a * pv Q (a ^ 2) - erf a = a * (pv Q (a ^ 2) - erf a / a) := by
        field_simp
      rw [this, abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left hsm ha.le
    refine h1.trans ?_
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0r]
    nlinarith only [hLa, hS0n]
  · have hf : ((fU * (1 + S0 / L0) + S0 / L0 +
        (1 + fU) * hornerE32 fm (1 / 16) qs / L0 : ℚ) : ℝ) ≤ ρ := by
      exact_mod_cast hfin
    refine le_trans (le_of_eq ?_) hf
    push_cast
    rw [fU_eq]

/-! ## A cell -/

/-- A cell: its coefficient words (lowest degree first), the number `2^s` of pieces, and the
parameters of its check (`M` the degree of Taylor's polynomial, or the number of terms of the series
at zero, `n` the precision of the enclosures, `m` the pieces of the polynomial's bound). -/
structure PCell where
  ws : List ℕ
  s : ℕ
  M : ℕ
  n : ℕ
  m : ℕ

/-- The checks of the cell `j` (`j/8`, `|h| ≤ 1/16`), for the Horner scheme `fm` and the bound `ρ`
of `|fl(a·ĝ) - erf a|` relative to `erf a`. -/
def PCell.ok (fm : Bool) (ρ : ℚ) (j : ℕ) (e : PCell) : Bool :=
  e.ws.all isFin32W && decide (e.ws ≠ []) && (e.ws.map fq).all (fun q => decide (|q| ≤ 8)) &&
    (if j = 0 then cell0OK fm (e.ws.map fq) e.M e.n e.m ρ
    else (List.range (2 ^ e.s)).all (pieceOK fm ((j : ℚ) / 8) (e.ws.map fq) e.M e.n e.m e.s ρ))

/-- **A cell**: `a = j/8 + h` with `h` exact, `|h| ≤ 1/16`, `0 < a ≤ 4`: the product of `a` and
Horner's scheme at `h` is finite and within `ρ·erf a + η` of `erf a`. -/
theorem PCell.spec {fm : Bool} {ρ : ℚ} {j : ℕ} {e : PCell} (hok : e.ok fm ρ j = true)
    {a h : Binary32} (ha : Fin32 a) (hh : Fin32 h) (ha0 : 0 < val a) (ha4 : val a ≤ 4)
    (hj : val h = val a - j / 8) (hr : |val h| ≤ 1 / 16) :
    Fin32 (a * hornerW fm h e.ws) ∧
      |val (a * hornerW fm h e.ws) - erf (val a)| ≤ ρ * erf (val a) + η := by
  unfold PCell.ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hfin, hne⟩, h8⟩, hcell⟩ := hok
  have h8' : ∀ c ∈ e.ws.map fq, |c| ≤ 8 := fun c hc => by
    simpa using List.all_eq_true.1 h8 c hc
  have hne' : e.ws.map fq ≠ [] := by simpa using hne
  have hr' : |val h| ≤ ((1 / 16 : ℚ) : ℝ) := by push_cast; exact hr
  obtain ⟨hf, he⟩ := hornerW_err fm (R := 1 / 16) (by norm_num) (by norm_num) hh hr'
    (forall₂_fq hfin) h8' hne'
  rw [hornerR_eq_pv] at he
  have he0 : (0 : ℝ) ≤ hornerE32 fm (1 / 16) (e.ws.map fq) := by
    exact_mod_cast hornerE32_nonneg fm (1 / 16) (by norm_num) _
  obtain ⟨hB, hE⟩ := hornerBE32_le fm (1 / 16) (by norm_num) (by norm_num) _ h8'
  -- |ĝ| ≤ 17
  have hgb : |val (hornerW fm h e.ws)| ≤ 17 := by
    have h1 := Mathri.Exp10m1.hornerR_le (R := 1 / 16) (by norm_num) hr' (e.ws.map fq)
    rw [hornerR_eq_pv] at h1
    have hB' : ((hornerB (1 / 16) (e.ws.map fq) : ℚ) : ℝ) ≤ 16 := by exact_mod_cast hB
    have hE' : ((hornerE32 fm (1 / 16) (e.ws.map fq) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hE
    have := abs_sub_abs_le_abs_sub (val (hornerW fm h e.ws)) (pv (e.ws.map fq) (val h))
    linarith only [this, he, h1, hB', hE']
  have h127 : (68 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [two_127]; norm_num
  have hprod : |val a * val (hornerW fm h e.ws)| ≤ 2 ^ (127 : ℤ) := by
    rw [abs_mul, abs_of_pos ha0]
    nlinarith only [ha4, hgb, ha0, abs_nonneg (val (hornerW fm h e.ws)), h127]
  have fmu := mul_fin ha hf hprod
  refine ⟨fmu, ?_⟩
  have hy := mul_err fmu
  -- the cell's two parts
  obtain ⟨δ, Lg, hLg, hLga, hG, hρ⟩ :
      ∃ δ Lg : ℝ, 0 < Lg ∧ Lg * val a ≤ erf (val a) ∧
        |val a * pv (e.ws.map fq) (val h) - erf (val a)| ≤ δ * erf (val a) ∧
        u * (1 + δ) + δ + (1 + u) * (hornerE32 fm (1 / 16) (e.ws.map fq) : ℝ) / Lg ≤ ρ := by
    by_cases hj0 : j = 0
    · simp only [hj0, ite_true] at hcell
      subst hj0
      have hv : val h = val a := by simpa using hj
      obtain ⟨δ, Lg, h1, h2, h3, h4⟩ := cell0_spec hcell ha0 (by rw [← hv]; exact (abs_le.1 hr).2)
      exact ⟨δ, Lg, h1, h2, by rw [hv]; exact h3, h4⟩
    · simp only [hj0, ite_false, List.all_eq_true, List.mem_range] at hcell
      have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj0
      obtain ⟨i, hi, hid⟩ := exists_piece e.s hr
      obtain ⟨δ, Lg, h1, h2, h3, h4, h5⟩ := piece_spec (c := (j : ℚ) / 8)
        (by linarith only [hj1]) (hcell i hi) hid
      have hav : val a = ((j : ℚ) / 8 : ℚ) + val h := by rw [hj]; push_cast; ring
      exact ⟨δ, Lg, h1, by rw [hav]; exact h3, by rw [hav]; exact h4, h5⟩
  have hc := combine_rel (a := val a) (G := pv (e.ws.map fq) (val h))
    (g := val (hornerW fm h e.ws)) (y := val (a * hornerW fm h e.ws)) (E := erf (val a))
    (δ := δ) (e := hornerE32 fm (1 / 16) (e.ws.map fq)) (Lg := Lg) ha0 hLg hLga he0 hG he hy
  have hE0 : 0 ≤ erf (val a) := by nlinarith only [hLg, ha0, hLga]
  have hρ' := mul_le_mul_of_nonneg_right (hρ.trans' (le_refl _) : _ ≤ (ρ : ℝ)) hE0
  generalize η = H at hc ⊢
  linarith only [hc, hρ']

end Mathri.Erf
