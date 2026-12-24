/-
A cell of `mathri_tgammaf_cr` (`Mathri.Tgamma.F32.CR.Estrin.Spec`): a polynomial of degree 13 by
Estrin's scheme with FMA against `R(q, x)` (`Mathri.Tgamma.cellR`). The check `gcellOK` bounds

    P(h)·Den(q, t₀ + h) - G(t₀ + h),   t₀ = (i - 19)/8 - q,

`G` the Taylor model of `Γ(3 + t)`: with `R·Den = Γ(3 + t) ≥ 5/4` that is an error relative to `R`
whatever `Den` is (`gcellOK_spec`).
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.Red
public import Mathri.Tgamma.F32.CR.Estrin.Wide
public import Mathri.Erf.Estrin
public import Mathri.Erf.ChebBnd

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Real Mathri.F64 Mathri.Erf FloatLib.Floats

/-- `h⁸`. -/
def h8 : Tr := .mul .h4 .h4

/-- Estrin's scheme of degree 13. -/
def est14 : Tr :=
  .fma h8 (.fma .h4 (.fma .h (.c 13) (.c 12)) (.quad 8)) (.fma .h4 (.quad 4) (.quad 0))

theorem est14_real (h : ℝ) {cs : List ℚ} (hl : cs.length = 14) : est14.real h cs = pv cs h := by
  match cs, hl with
  | [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], _ =>
    simp only [est14, h8, Tr.quad, Tr.h4, Tr.h2, Tr.real, pv_cons, pv_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    ring

/-- `Den(q, t₀ + h)` as a polynomial in `h`. -/
def denP (t₀ : ℚ) (l : List ℤ) : List ℚ := l.foldr (fun a p => pmul [t₀ + a, 1] p) [1]

theorem pv_denP (t₀ : ℚ) (h : ℝ) : ∀ l : List ℤ,
    pv (denP t₀ l) h = (l.map fun a : ℤ => (t₀ + h) + (a : ℝ)).prod
  | [] => by simp [denP]
  | a :: l => by
    have e : denP t₀ (a :: l) = pmul [t₀ + a, 1] (denP t₀ l) := rfl
    rw [e, pv_pmul, pv_denP t₀ h l, List.map_cons, List.prod_cons, pv_cons, pv_cons, pv_nil]
    push_cast; ring

/-- `t` at the center of the cell. -/
def cellT (i : ℕ) : ℚ := ((i : ℤ) - 19 : ℤ) / 8 - cellQ i

/-- The data of a check: the polynomial in multiples of `2^-160`, and the parts of width `2/2^s`. -/
structure GCell where
  s : ℕ
  A : List ℤ

/-- The check of the cell `i`. -/
def gcellOK (G : TMod) (ws : List ℕ) (i : ℕ) (C : GCell) : Bool :=
  ws.all isFinW && decide (ws.length = 14) && decide (4 ≤ C.s) &&
    decide (pabs (padd (padd (pmul (ws.map dq) (denP (cellT i) (denA (cellQ i))))
      (psmul (-1) (pshift G.p (cellT i)))) (psmul (-1) (C.A.map fun z : ℤ => (z : ℚ) / 2 ^ 160)))
        (1 / 16) + G.e ≤ 1 / 2 ^ 56) &&
    (List.range (2 ^ (C.s - 4))).all (chebZOK C.A 160 C.s (2 ^ (C.s - 4)) (1 / 2 ^ 50)) &&
    est14.ok (-1 / 16) (1 / 16) (ws.map dq) && (est14.bnd (-1 / 16) (1 / 16) (ws.map dq)).small &&
    decide (pabs (denP (cellT i) (denA (cellQ i))) (1 / 16) ≤ 2 ^ 8) &&
    decide ((est14.bnd (-1 / 16) (1 / 16) (ws.map dq)).e *
      pabs (denP (cellT i) (denA (cellQ i))) (1 / 16) ≤ 1 / 2 ^ 49 * (5 / 4)) &&
    decide (5 / 4 + G.e + pabs (pshift G.p (cellT i)).tail (1 / 16) / 16 ≤
      (pshift G.p (cellT i)).headD 0)

private theorem toZ_fix (A : List ℤ) :
    isZ 160 (A.map fun z : ℤ => (z : ℚ) / 2 ^ 160) = true ∧
      Erf.toZ 160 (A.map fun z : ℤ => (z : ℚ) / 2 ^ 160) = A := by
  have e : ∀ z : ℤ, (z : ℚ) / 2 ^ 160 * 2 ^ 160 = z := fun z => by field_simp
  constructor
  · unfold isZ; rw [List.all_eq_true]; intro q hq
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hq
    rw [e, Rat.den_intCast]; rfl
  · unfold Erf.toZ; rw [List.map_map]
    conv_rhs => rw [← List.map_id A]
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp_apply, e, Rat.num_intCast, id]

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

/-- **A cell**: relative accuracy `6/2^51`. -/
theorem gcellOK_spec {G : TMod} (hG : GammaWTM G) {ws : List ℕ} {i : ℕ} {C : GCell}
    (hok : gcellOK G ws i C = true) (hi : i < 44) {h : Binary64} (hf : Fin64 h)
    (hr : |val h| ≤ 1 / 16) {x : ℝ} (hx : x = (((i : ℤ) - 19 : ℤ) : ℝ) / 8 + val h)
    (ht : |x - cellQ i| ≤ 9 / 16) (h0 : x - cellQ i ≠ 0) :
    Fin64 (est14.flt h ws) ∧ |val (est14.flt h ws)| ≤ 2 ^ 20 ∧ 1 / 2 ^ 9 ≤ |cellR (cellQ i) x| ∧
      |val (est14.flt h ws) - cellR (cellQ i) x| ≤ 6 / 2 ^ 51 * |cellR (cellQ i) x| := by
  simp only [gcellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hfin, hl⟩, hs4⟩, hA⟩, hch⟩, hTok⟩, hsm⟩, hD8⟩, he⟩, hlow⟩ := hok
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have hq : ∀ i < 44, -2 ≤ cellQ i ∧ cellQ i ≤ 3 := by decide
  obtain ⟨q1, q2⟩ := hq i hi
  set q := cellQ i with hqd
  have htx : x - q = (cellT i : ℝ) + val h := by
    rw [hx]; unfold cellT; push_cast; ring
  -- the scheme
  have hold := Tr.spec hf (a := -1 / 16) (b := 1 / 16) (by push_cast; linarith only [h1])
    (by push_cast; exact h2) (getD_dq hfin) est14 hTok
  have hy20 : |val (est14.flt h ws)| ≤ 2 ^ 20 := by
    have h3 := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true hsm)
    push_cast at h3; exact hold.abs_le.2.1.trans h3
  obtain ⟨yf, -, -, ye⟩ := hold
  rw [est14_real _ (by simpa using hl)] at ye
  refine ⟨yf, hy20, ?_⟩
  set P := pv (ws.map dq) (val h) with hP
  set R := cellR q x with hR
  set D := denR q (x - q) with hD
  have hRD : R * D = Real.Gamma (3 + (x - q)) := cellR_mul_den q1 q2 ht h0
  have hG3 : 5 / 4 ≤ Real.Gamma (3 + (x - q)) := by
    have h3 := hG (x - q) (by push_cast; exact ht)
    simp only at h3
    have h4 := headD_sub_le (p := pshift G.p (cellT i)) (r := 1 / 16) (h := val h)
      (by push_cast; exact hr)
    rw [pv_pshift, ← htx] at h4
    have h5 := (Rat.cast_le (K := ℝ)).2 hlow
    push_cast at h4 h5
    linarith only [h4, h5, (abs_le.1 h3).1]
  have hDp : pv (denP (cellT i) (denA q)) (val h) = D := by
    rw [pv_denP, hD, denR, htx]
  -- the polynomial of the check
  obtain ⟨z1, z2⟩ := toZ_fix C.A
  obtain ⟨T, hT, t1, t2⟩ : ∃ T : ℕ, T < 2 ^ (C.s - 4) ∧ (2 * T - (2 ^ (C.s - 4) : ℕ) : ℝ) / 2 ^ C.s ≤ val h ∧
      val h ≤ (2 * T + 2 - (2 ^ (C.s - 4) : ℕ)) / 2 ^ C.s := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hs4
    rw [hd, Nat.add_sub_cancel_left]
    have hdp : (0 : ℝ) < 2 ^ d := by positivity
    have hN : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have hs0 : (0 : ℝ) < 2 ^ (4 + d) := by positivity
    have e : (2 : ℝ) ^ (4 + d) = 16 * 2 ^ d := by rw [pow_add]; norm_num
    have v1 : 0 ≤ (16 * val h + 1) * 2 ^ d := mul_nonneg (by linarith only [h1]) hdp.le
    rcases h2.eq_or_lt with h3 | h3
    · refine ⟨2 ^ d - 1, Nat.sub_lt (Nat.two_pow_pos d) one_pos, ?_, ?_⟩
      · rw [div_le_iff₀ hs0, h3, e]; push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := d))]
        linarith only
      · rw [le_div_iff₀ hs0, h3, e]; push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := d))]
        linarith only
    · have hv0 : 0 ≤ (16 * val h + 1) * 2 ^ d / 2 := by linarith only [v1]
      refine ⟨⌊(16 * val h + 1) * 2 ^ d / 2⌋₊, ?_, ?_, ?_⟩
      · rw [Nat.floor_lt hv0]; push_cast
        have := mul_lt_mul_of_pos_right (show 16 * val h + 1 < 2 by linarith only [h3]) hdp
        linarith only [this]
      · rw [div_le_iff₀ hs0, e]; push_cast; linarith only [Nat.floor_le hv0]
      · rw [le_div_iff₀ hs0, e]; push_cast
        linarith only [Nat.lt_floor_add_one ((16 * val h + 1) * 2 ^ d / 2)]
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
  have he' := (Rat.cast_le (K := ℝ)).2 he
  push_cast at he' ye hD8'
  have hRlo : 1 / 2 ^ 9 ≤ |R| := by
    have h3 : |R| * |D| ≤ |R| * 2 ^ 8 := mul_le_mul_of_nonneg_left (hDm.trans hD8') (abs_nonneg _)
    have h4 : (1 : ℝ) / 2 ^ 9 * 2 ^ 8 ≤ 5 / 4 := by norm_num
    exact le_of_mul_le_mul_right (h4.trans (hRDa.trans h3)) (by norm_num)
  refine ⟨hRlo, ?_⟩
  have hyR : |val (est14.flt h ws) - P| ≤ 1 / 2 ^ 49 * |R| := by
    refine le_of_mul_le_mul_right ?_ hD0
    calc |val (est14.flt h ws) - P| * |D| ≤ _ * |D| := mul_le_mul_of_nonneg_right ye hD0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hDm ((abs_nonneg _).trans ye)
      _ ≤ 1 / 2 ^ 49 * (5 / 4) := he'
      _ ≤ 1 / 2 ^ 49 * (|R| * |D|) := mul_le_mul_of_nonneg_left hRDa (by norm_num)
      _ = 1 / 2 ^ 49 * |R| * |D| := by ring
  have h3 := abs_sub_le (val (est14.flt h ws)) P R
  have e5 : (6 : ℝ) / 2 ^ 51 * |R| = 1 / 2 ^ 49 * |R| + 2 / 2 ^ 51 * |R| := by ring
  rw [e5]; linarith only [h3, hPR, hyR]

end Mathri.Tgamma
