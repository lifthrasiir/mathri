/-
A cell of `mathri_tgammaf_cr` (`Mathri.Tgamma.F32.CR.Estrin.Check`) in any rounding mode: the check of its
polynomial is that of round-to-nearest (`gcellOK`), and `gcellMOK` adds the bounds of the scheme with a unit
of `2^-52` (`gcellM_spec`).
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.Check
public import Mathri.Erf.EstrinFmaM

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Real Mathri.F64 Mathri.Erf FloatLib.Floats
open Mathri.IR (Mode)

/-- A lower bound of `Γ(3 + t)` on the cell `i`. -/
def gcellL (G : TMod) (i : ℕ) : ℚ :=
  (pshift G.p (cellT i)).headD 0 - 1 / 16 * pabs (pshift G.p (cellT i)).tail (1 / 16) - G.e

/-- The bounds of the scheme on the cell `i` in any mode. -/
def gcellMOK (G : TMod) (ws : List ℕ) (i : ℕ) : Bool :=
  est14.okFM (-1 / 16) (1 / 16) (ws.map dq) && (est14.bndFM (-1 / 16) (1 / 16) (ws.map dq)).small &&
    decide ((est14.bndFM (-1 / 16) (1 / 16) (ws.map dq)).e *
      pabs (denP (cellT i) (denA (cellQ i))) (1 / 16) ≤ 19 / 2 ^ 53 * gcellL G i)

/-- A polynomial from its constant and a bound of the rest. -/
private theorem headD_sub_le {p : List ℚ} {r : ℚ} {h : ℝ} (hh : |h| ≤ r) :
    (p.headD 0 : ℝ) - r * pabs p.tail r ≤ pv p h := by
  cases p with
  | nil => simp [pabs]
  | cons a l =>
    have h1 := abs_pv_le hh l
    have h2 : |h * pv l h| ≤ r * pabs l r := by
      rw [abs_mul]; exact mul_le_mul hh h1 (abs_nonneg _) ((abs_nonneg _).trans hh)
    rw [pv_cons]
    simp only [List.headD_cons, List.tail_cons]
    linarith only [(abs_le.1 h2).1]

/-- **A cell** in any mode: relative accuracy `27/2^53`. -/
theorem gcellM_spec (m : Mode) {G : TMod} (hG : GammaWTM G) {ws : List ℕ} {i : ℕ} {C : PoleCell}
    (hok : gcellOK G ws i C = true) (hM : gcellMOK G ws i = true) (hi : i < 44) {h : Binary64} (hf : Fin64 h)
    (hr : |val h| ≤ 1 / 16) {x : ℝ} (hx : x = (((i : ℤ) - 19 : ℤ) : ℝ) / 8 + val h)
    (ht : |x - cellQ i| ≤ 9 / 16) (h0 : x - cellQ i ≠ 0) :
    Fin64 (est14.fltFM m h ws) ∧ |val (est14.fltFM m h ws)| ≤ 2 ^ 20 ∧ 1 / 2 ^ 9 ≤ |cellR (cellQ i) x| ∧
      |val (est14.fltFM m h ws) - cellR (cellQ i) x| ≤ 27 / 2 ^ 53 * |cellR (cellQ i) x| := by
  simp only [gcellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hfin, hl⟩, hs4⟩, hA⟩, hch⟩, hTok⟩, hsm⟩, hD8⟩, he⟩, hlow⟩ := hok
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have hq : ∀ i < 44, -2 ≤ cellQ i ∧ cellQ i ≤ 3 := by decide
  obtain ⟨q1, q2⟩ := hq i hi
  set q := cellQ i with hqd
  have htx : x - q = (cellT i : ℝ) + val h := by
    rw [hx]; unfold cellT; push_cast; ring
  -- the scheme
  simp only [gcellMOK, Bool.and_eq_true, decide_eq_true_eq] at hM
  obtain ⟨⟨hTokM, hsmM⟩, heM⟩ := hM
  have hold := Tr.specFM m hf (a := -1 / 16) (b := 1 / 16) (by push_cast; linarith only [h1])
    (by push_cast; exact h2) (getD_dq hfin) est14 hTokM
  have hy20 : |val (est14.fltFM m h ws)| ≤ 2 ^ 20 := by
    have h3 := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true hsmM)
    push_cast at h3; exact hold.abs_le.2.1.trans h3
  obtain ⟨yf, -, -, ye⟩ := hold
  rw [est14_real _ (by simpa using hl)] at ye
  refine ⟨yf, hy20, ?_⟩
  set P := pv (ws.map dq) (val h) with hP
  set R := cellR q x with hR
  set D := denR q (x - q) with hD
  have hRD : R * D = Real.Gamma (3 + (x - q)) := cellR_mul_den q1 q2 ht h0
  have hGL : (gcellL G i : ℝ) ≤ Real.Gamma (3 + (x - q)) := by
    have h3 := hG (x - q) (by push_cast; exact ht)
    simp only at h3
    have h4 := headD_sub_le (p := pshift G.p (cellT i)) (r := 1 / 16) (h := val h)
      (by push_cast; exact hr)
    rw [pv_pshift, ← htx] at h4
    unfold gcellL
    push_cast at h4 ⊢
    linarith only [h4, (abs_le.1 h3).1]
  have hG3 : 5 / 4 ≤ Real.Gamma (3 + (x - q)) := by
    have h5 := (Rat.cast_le (K := ℝ)).2 hlow
    refine le_trans ?_ hGL
    unfold gcellL
    push_cast at h5 ⊢
    linarith only [h5]
  have hDp : pv (denP (cellT i) (denA q)) (val h) = D := by
    rw [pv_denP, hD, denR, htx]
  -- the polynomial of the check
  obtain ⟨z1, z2⟩ := toZ_fix C.A
  obtain ⟨T, hT, t1, t2⟩ := cell_part hs4 hr
  have b1 := chebZOK_spec (e := 1 / 2 ^ 50) z1
    (by rw [z2]; exact List.all_eq_true.1 hch T (List.mem_range.2 hT)) t1 t2
  have b2 := abs_pv_le (r := 1 / 16) (s := val h) (by push_cast; exact hr)
    (padd (padd (pmul (ws.map dq) (denP (cellT i) (denA q)))
      (psmul (-1) (pshift G.p (cellT i)))) (psmul (-1) (C.A.map fun z : ℤ => (z : ℚ) / 2 ^ 160)))
  have b3 := hG (x - q) (by push_cast; exact ht)
  simp only at b3
  rw [pv_padd, pv_padd, pv_psmul, pv_psmul, pv_pmul, pv_pshift, hDp, ← htx, ← hP] at b2
  have hA' := (Rat.cast_le (K := ℝ)).2 hA
  push_cast at b1 b2 hA'
  set Z := pv (C.A.map fun z : ℤ => (z : ℚ) / 2 ^ 160) (val h)
  -- `P·Den` against `Γ(3 + t)`
  have hPD : |(P - R) * D| ≤ 1 / 2 ^ 50 + 1 / 2 ^ 56 := by
    have e : (P - R) * D = Z + (P * D + -1 * pv G.p (x - q) + -1 * Z) +
        -(Real.Gamma (3 + (x - q)) - pv G.p (x - q)) := by rw [sub_mul, hRD]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]; linarith only [b1, b2, b3, hA']
  have hRDa : 5 / 4 ≤ |R| * |D| := by
    rw [← abs_mul, hRD]; exact hG3.trans (le_abs_self _)
  have hD0 : 0 < |D| := by
    rcases (abs_nonneg D).eq_or_lt with h | h
    · rw [← h, mul_zero] at hRDa; norm_num at hRDa
    · exact h
  have hPR : |P - R| ≤ 2 / 2 ^ 51 * |R| := by
    refine le_of_mul_le_mul_right ?_ hD0
    rw [← abs_mul]
    calc |(P - R) * D| ≤ 1 / 2 ^ 50 + 1 / 2 ^ 56 := hPD
      _ ≤ 2 / 2 ^ 51 * (5 / 4) := by norm_num
      _ ≤ 2 / 2 ^ 51 * (|R| * |D|) := mul_le_mul_of_nonneg_left hRDa (by norm_num)
      _ = 2 / 2 ^ 51 * |R| * |D| := by ring
  -- the rounding errors
  have hDm : |D| ≤ pabs (denP (cellT i) (denA q)) (1 / 16) := by
    rw [← hDp]; exact abs_pv_le (by push_cast; exact hr) _
  have hD8' := (Rat.cast_le (K := ℝ)).2 hD8
  have he' := (Rat.cast_le (K := ℝ)).2 heM
  push_cast at he' ye hD8'
  have hRlo : 1 / 2 ^ 9 ≤ |R| := by
    have h3 : |R| * |D| ≤ |R| * 2 ^ 8 := mul_le_mul_of_nonneg_left (hDm.trans hD8') (abs_nonneg _)
    have h4 : (1 : ℝ) / 2 ^ 9 * 2 ^ 8 ≤ 5 / 4 := by norm_num
    exact le_of_mul_le_mul_right (h4.trans (hRDa.trans h3)) (by norm_num)
  refine ⟨hRlo, ?_⟩
  have hLR : (gcellL G i : ℝ) ≤ |R| * |D| := by
    rw [← abs_mul, hRD]; exact hGL.trans (le_abs_self _)
  have hyR : |val (est14.fltFM m h ws) - P| ≤ 19 / 2 ^ 53 * |R| := by
    refine le_of_mul_le_mul_right ?_ hD0
    calc |val (est14.fltFM m h ws) - P| * |D| ≤ _ * |D| := mul_le_mul_of_nonneg_right ye hD0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hDm ((abs_nonneg _).trans ye)
      _ ≤ 19 / 2 ^ 53 * (gcellL G i : ℝ) := he'
      _ ≤ 19 / 2 ^ 53 * (|R| * |D|) := mul_le_mul_of_nonneg_left hLR (by norm_num)
      _ = 19 / 2 ^ 53 * |R| * |D| := by ring
  have h3 := abs_sub_le (val (est14.fltFM m h ws)) P R
  have e5 : (27 : ℝ) / 2 ^ 53 * |R| = 19 / 2 ^ 53 * |R| + 2 / 2 ^ 51 * |R| := by ring
  rw [e5]; linarith only [h3, hPR, hyR]

end Mathri.Tgamma
