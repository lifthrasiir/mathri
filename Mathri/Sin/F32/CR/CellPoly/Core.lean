/-
The tail of the CellPoly `sinf` and `cosf` (docs/cellpoly.md) against `sin(πU)`: from a reduced
argument `u` near `U`, the kernel's `q = rnd(u·P(rnd(u·u)))` lies within
`(2^-48 - 2^-60)·|sin(πU)| + 2η` of `sin(πU)` (`scpTail_err`).

The domain `[0, Smax]` of `S = u²` is cut at the points `bs`; on each piece `[s0, s1]` a rational
check (`scpPieceOK`) bounds Estrin's scheme (`scpEstChk`: `P(S) ≥ lo > 0`, the error `E`), and turns
the polynomial's accuracy (`|P(S) - T(S)| ≤ δ0 + δ1·S` with `T` the Taylor polynomial, proved by
an instance with `interval`) and the kernel's roundings into relative errors `d` and `k` against
`Y = u·P(u²)`; with the reduction's `r = 5·2^-52` (`scp_red_rel`), `scp_total` gives the bound.
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Poly
public import Mathri.Sin.F32.CR.CellPoly.Err
public import Mathri.Sin.F32.CR.CellPoly.Est
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- The bound on `|u|`. -/
def scpB : ℚ := 50391 / 100000

/-- The parameters of the accuracy of `P`: the Taylor polynomial `scpTaylor p N`, `|π - p| ≤ ep`,
and `|P(S) - T(S)| ≤ d0 + d1·S` on `[0, scpB²]`. -/
structure ScpAcc where
  p : ℚ
  N : ℕ
  ep : ℚ
  d0 : ℚ
  d1 : ℚ

/-- The Taylor remainder of `ScpAcc` on `|u| ≤ scpB`. -/
def ScpAcc.rem (a : ScpAcc) : ℚ := |a.p| ^ (2 * a.N + 3) * scpB ^ (2 * a.N + 2) / (2 * a.N + 3).factorial

/-- The check of one piece `[s0, s1]`: Estrin's scheme stays below `2^60`, `P ≥ lo > 0`, and the
total relative error is below `2^-48 - 2^-60`. -/
def scpPieceOK (cq : List ℚ) (a : ScpAcc) (s0 s1 : ℚ) : Bool :=
  let c := scpEstChk s0 s1 cq
  let lo := c.1
  let E := c.2.2.1
  let k := E / lo + scpE * (1 + E / lo)
  let D := a.d0 + max (a.d1 * s0) (a.d1 * s1) + a.rem + a.ep
  let d := D / lo
  let r : ℚ := 5 / 2 ^ 52
  c.2.2.2 && decide (0 ≤ s0) && decide (0 < lo) && decide (c.2.1 + E ≤ 2 ^ 60) && decide (0 ≤ D) && decide (d < 1) &&
    decide (r + (d + k) * (1 + r) / (1 - d) ≤ 1 / 2 ^ 48 - 1 / 2 ^ 60)

/-- Every piece between consecutive points passes. -/
def scpPiecesOK (cq : List ℚ) (a : ScpAcc) : List ℚ → Bool
  | s0 :: s1 :: rest => scpPieceOK cq a s0 s1 && scpPiecesOK cq a (s1 :: rest)
  | _ => true

/-- A point of `[b, last]` lies in a piece. -/
theorem scpPieces_find (cq : List ℚ) (a : ScpAcc) :
    ∀ (b : ℚ) (rest : List ℚ), rest ≠ [] → scpPiecesOK cq a (b :: rest) = true →
      ∀ S : ℝ, (b : ℝ) ≤ S → S ≤ (((b :: rest).getLast (by simp)) : ℝ) →
        ∃ s0 s1 : ℚ, scpPieceOK cq a s0 s1 = true ∧ (s0 : ℝ) ≤ S ∧ S ≤ s1
  | _, [], h, _, _, _, _ => absurd rfl h
  | b, s1 :: rest, _, hok, S, h0, h1 => by
    simp only [scpPiecesOK, Bool.and_eq_true] at hok
    by_cases hS : S ≤ s1
    · exact ⟨b, s1, hok.1, h0, hS⟩
    · cases rest with
      | nil => simp at h1; exact absurd h1 hS
      | cons s2 rest =>
        refine scpPieces_find cq a s1 (s2 :: rest) (by simp) hok.2 S (le_of_not_ge hS) ?_
        simpa using h1

theorem div_lo {Y u P lo : ℝ} (hY : Y = u * P) (hlo : 0 < lo) (hP : lo ≤ P) :
    |u| ≤ |Y| / lo := by
  rw [le_div_iff₀ hlo, hY, abs_mul, abs_of_pos (hlo.trans_le hP)]
  exact mul_le_mul_of_nonneg_left hP (abs_nonneg u)

/-- The last product `q = rnd(u·P̃)` against `Y = u·P`, relative to `|Y|`. -/
theorem scp_k {q v Pt P Y E lo s e : ℝ} (hY : Y = v * P)
    (hqe : |q - v * Pt| ≤ s * |v * Pt| + e) (hPe : |Pt - P| ≤ E) (huY : |v| ≤ |Y| / lo)
    (hE0 : 0 ≤ E) (hs0 : 0 ≤ s) :
    |q - Y| ≤ (E / lo + s * (1 + E / lo)) * |Y| + e := by
  have e1 : q - Y = (q - v * Pt) + v * (Pt - P) := by rw [hY]; ring
  have e2 : |v * (Pt - P)| ≤ |v| * E := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hPe (abs_nonneg _)
  have e3 : |v * Pt| ≤ |Y| + |v| * E := by
    have : v * Pt = Y + v * (Pt - P) := by rw [hY]; ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add le_rfl e2)
  have e4 : |v| * E ≤ |Y| / lo * E := mul_le_mul_of_nonneg_right huY hE0
  have e5 : |Y| / lo * E = E / lo * |Y| := by ring
  have e6 : s * |v * Pt| ≤ s * (|Y| + E / lo * |Y|) := by
    apply mul_le_mul_of_nonneg_left _ hs0; linarith only [e3, e4, e5]
  rw [e1]
  have e7 := abs_add_le (q - v * Pt) (v * (Pt - P))
  have e8 : s * (|Y| + E / lo * |Y|) = s * (1 + E / lo) * |Y| := by ring
  have e9 : (E / lo + s * (1 + E / lo)) * |Y| = E / lo * |Y| + s * (1 + E / lo) * |Y| := by ring
  linarith only [e7, hqe, e2, e4, e5, e6, e8, e9]

/-- **The tail against `sin(πU)`.** -/
theorem scpTail_err (m : Mode) (ws : List Binary64) (cq : List ℚ)
    (hws : List.Forall₂ (fun (w : Binary64) (c : ℚ) => Fin64 w ∧ val w = (c : ℝ)) ws cq)
    (a : ScpAcc) (hp : |Real.pi - a.p| ≤ a.ep)
    (hpoly : ∀ S : ℝ, 0 ≤ S → S ≤ (scpB : ℝ) ^ 2 →
      |scpHornR S (cq.map (fun c : ℚ => (c : ℝ))) - scpTaylor a.p a.N S| ≤ a.d0 + a.d1 * S)
    (b : ℚ) (rest : List ℚ) (hrest : rest ≠ []) (hpcs : scpPiecesOK cq a (b :: rest) = true)
    (hb : b = 0) (hlast : scpB ^ 2 ≤ (b :: rest).getLast (by simp))
    {u : Binary64} (hu : Fin64 u) (hub : |val u| ≤ scpB) {U : ℝ}
    (hU : |U| ≤ 50391 / 100000) (hUlo : 1 / 2 ^ 30 ≤ Real.pi * |U|)
    (hred : |val u - U| ≤ (3 / 2 ^ 52 + 1 / 2 ^ 68) * |U| + 1 / 2 ^ 88) :
    Fin64 (ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m) ws) m) ∧
      |val (ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m) ws) m) -
        Real.sin (Real.pi * U)| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |Real.sin (Real.pi * U)| + 2 * η := by
  have hσ := two_u
  have hη := two_eta
  have hη0 : 0 ≤ 2 * η := by unfold η; positivity
  have hB : (scpB : ℝ) = 50391 / 100000 := by unfold scpB; push_cast; ring
  -- the piece of S = u²
  set S := val u ^ 2 with hSd
  have hS0 : 0 ≤ S := sq_nonneg _
  have hSB : S ≤ (scpB : ℝ) ^ 2 := by
    rw [hSd, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hub 2
  obtain ⟨s0, s1, hpc, h0, h1⟩ := scpPieces_find cq a b rest hrest hpcs S
    (by rw [hb]; push_cast; exact hS0)
    (hSB.trans (by exact_mod_cast hlast))
  unfold scpPieceOK at hpc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
  obtain ⟨⟨⟨⟨⟨⟨hok, hs00⟩, hlo0⟩, hhiE⟩, hD0⟩, hd1⟩, htot⟩ := hpc
  -- S̃ = rnd(u·u)
  have hu1 : |val u| ≤ 1 := hub.trans (by rw [hB]; norm_num)
  have huu : |val u * val u| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hu1 hu1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨hSf, hSe⟩ := mulM_err m hu hu (big64 (huu.trans (by norm_num)))
  have hSe' : |val (ExecFloat.Binary.mul u u m) - S| ≤ ((scpES s1 : ℚ) : ℝ) := by
    rw [hSd, sq, scpES]; push_cast
    rw [hσ] at hSe
    have huS : |val u * val u| = S := by rw [abs_mul_self, hSd, sq]
    have : (scpE : ℝ) * |val u * val u| ≤ scpE * s1 := by
      apply mul_le_mul_of_nonneg_left _ (by unfold scpE; positivity)
      rw [huS]; exact h1
    linarith only [this, hSe, hη]
  obtain ⟨hPf, hPlo, hPhi, hPe⟩ := scpEst_spec m h0 h1 hSf hSe' ws cq hws hok
  generalize hcq : scpEstChk s0 s1 cq = c at hPlo hPhi hPe hlo0 hhiE hd1 htot hok
  set P := scpHornR S (cq.map (fun c : ℚ => (c : ℝ))) with hP
  set Pt := scpEstM m (ExecFloat.Binary.mul u u m) ws
  -- the rational quantities
  have hloR : (0 : ℝ) < c.1 := by exact_mod_cast hlo0
  have hhiER : (c.2.1 : ℝ) + c.2.2.1 ≤ 2 ^ 60 := by exact_mod_cast hhiE
  have hP0 : 0 < P := hloR.trans_le hPlo
  have hPt : |val Pt| ≤ 2 ^ 60 := by
    have := abs_sub_abs_le_abs_sub (val Pt) P
    rw [abs_of_pos hP0] at this
    linarith only [this, hPe, hPhi, hhiER]
  -- q = rnd(u·P̃)
  obtain ⟨hqf, hqe⟩ := mulM_err m hu hPf (big64 (by
    rw [abs_mul]
    calc |val u| * |val Pt| ≤ 1 * 2 ^ 60 :=
          mul_le_mul hu1 hPt (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ 64 := by norm_num))
  refine ⟨hqf, ?_⟩
  set Y := val u * P with hY
  have huY := div_lo hY hloR hPlo
  set E : ℝ := (c.2.2.1 : ℝ)
  set lo : ℝ := (c.1 : ℝ)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hPe
  -- the kernel's error, relative to Y
  have hk : |val (ExecFloat.Binary.mul u Pt m) - Y| ≤
      (E / lo + (scpE : ℝ) * (1 + E / lo)) * |Y| + 2 * η := by
    rw [hσ] at hqe
    exact scp_k hY hqe hPe huY hE0 (by unfold scpE; positivity)
  -- the polynomial's error, relative to Y
  have hpe := scpPoly_err (cq.map (fun c : ℚ => (c : ℝ))) a.N (p := (a.p : ℝ)) (ep := a.ep)
    (B := scpB) (δ := a.d0 + a.d1 * S) hp hub (by rw [← hSd]; exact hpoly S hS0 hSB)
  rw [← hSd] at hpe
  have hrem : (|(a.p : ℝ)| ^ (2 * a.N + 3) * (scpB : ℝ) ^ (2 * a.N + 2) /
      ((2 * a.N + 3).factorial : ℝ)) = ((a.rem : ℚ) : ℝ) := by
    unfold ScpAcc.rem; push_cast; ring
  rw [hrem] at hpe
  have hδ : (a.d0 : ℝ) + a.d1 * S ≤ a.d0 + max ((a.d1 : ℝ) * s0) ((a.d1 : ℝ) * s1) := by
    have : (a.d1 : ℝ) * S ≤ max ((a.d1 : ℝ) * s0) ((a.d1 : ℝ) * s1) := by
      rcases le_total 0 (a.d1 : ℝ) with h | h
      · exact (mul_le_mul_of_nonneg_left h1 h).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left h0 h).trans (le_max_left _ _)
    linarith only [this]
  set D : ℝ := (a.d0 : ℝ) + max ((a.d1 : ℝ) * s0) ((a.d1 : ℝ) * s1) + a.rem + a.ep with hD
  have hD0R : 0 ≤ D := by rw [hD]; exact_mod_cast hD0
  have hpe' : |Y - Real.sin (Real.pi * val u)| ≤ D / lo * |Y| := by
    have k1 : |val u| * ((a.d0 : ℝ) + a.d1 * S + a.rem + a.ep) ≤ |val u| * D :=
      mul_le_mul_of_nonneg_left (by rw [hD]; linarith only [hδ]) (abs_nonneg _)
    have k2 : |val u| * D ≤ |Y| / lo * D := mul_le_mul_of_nonneg_right huY hD0R
    have k3 : |Y| / lo * D = D / lo * |Y| := by ring
    linarith only [hpe, k1, k2, k3]
  -- the reduction, and the total
  have hr := scp_red_rel hU hUlo hred
  have ht := scp_total (S := Real.sin (Real.pi * U)) (r := 5 / 2 ^ 52)
    (by have : ((D / lo : ℝ)) = (((a.d0 + max (a.d1 * s0) (a.d1 * s1) + a.rem + a.ep) / c.1 : ℚ) : ℝ) := by
          rw [hD]; push_cast; ring
        rw [this]; exact_mod_cast hd1)
    (div_nonneg hD0R hloR.le)
    (by have := (div_nonneg hE0 hloR.le); unfold scpE; positivity)
    hr hpe' hk
  have hX : (5 / 2 ^ 52 + (D / lo + (E / lo + (scpE : ℝ) * (1 + E / lo))) * (1 + 5 / 2 ^ 52) /
      (1 - D / lo) : ℝ) ≤ 1 / 2 ^ 48 - 1 / 2 ^ 60 := by
    have := (Rat.cast_le (K := ℝ)).2 htot
    push_cast at this
    rw [hD]
    exact this
  have := mul_le_mul_of_nonneg_right hX (abs_nonneg (Real.sin (Real.pi * U)))
  linarith only [ht, this]

end Mathri.Sin
