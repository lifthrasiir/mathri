/-
A cell of the first stage of `erf_cr` and `erfc_cr` with FMA (docs/erf.md): an accepted result is
`κ + σ·erf (j/16 + z)` rounded, `|z| ≤ 1/32` (`rowOK_spec`), from two checks:

* `polyOK`: the row's polynomial is `erf (j/16 + z) - erf (j/16)` within `eP` (`Mathri.Erf.RowC.eP`,
  about `2^-65`). The two functions share it;
* `rowOK`: the rounding errors (`Mathri.Erf.rowKerOK`), the constant `h0 + h1`, a lower bound of the
  function's magnitude and the constant of the rounding test.
-/
module

public import Mathri.Erf.F64.CR.Row.Ker
public import Mathri.Erf.F32.CellEst
public import Mathri.Atan.F64.CR.ZTest
import Mathri.Erf.F64.CR.Row.Test
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf)

set_option exponentiation.threshold 2000

/-- The polynomial `z·(c1h + c1l) + z²·q(z)` of the row `ws`. -/
def rowPoly (ws : List ℕ) : List ℚ :=
  [0, dq (ws.getD 0 0) + dq (ws.getD 1 0), dq (ws.getD 2 0), dq (ws.getD 3 0), dq (ws.getD 4 0),
    dq (ws.getD 5 0), dq (ws.getD 6 0), dq (ws.getD 7 0), dq (ws.getD 8 0), dq (ws.getD 9 0)]

/-- Whether the words are finite. -/
def rowFin (ws : List ℕ) : Bool := (List.range 10).all fun n => isFinW (ws.getD n 0)

/-- What the check of a row's polynomial is given: Taylor's polynomial of `erf` around `j/16` in
multiples of `2^-100`, the difference in multiples of `2^-160`, and its bound in multiples of `2^-100`. -/
structure RowC where
  S : List ℤ
  A : List ℤ
  P : ℕ

/-- `erf (j/16)`, as the checks have it. -/
def RowC.s0 (C : RowC) : ℚ := C.S.headD 0 / 2 ^ 100

/-- The error of the row's polynomial. -/
def RowC.eP (C : RowC) : ℚ := C.P / 2 ^ 100 + 1 / 2 ^ 73

/-- The check of a row's polynomial. -/
def polyOK (j : ℕ) (ws : List ℕ) (C : RowC) : Bool :=
  rowFin ws && tayOK (j / 16) (1 / 32) 13 100 C.S (1 / 2 ^ 74) &&
    decide (pabs (padd (padd (rowPoly ws) (psmul (-1) (0 :: fixP C.S.tail)))
      (psmul (-1) (C.A.map fun z : ℤ => (z : ℚ) / 2 ^ 160))) (1 / 32) ≤ 1 / 2 ^ 74) &&
    chebZOK C.A 160 5 1 (C.P / 2 ^ 100) 0

/-- The check reads the first ten words only. -/
theorem polyOK_congr {j : ℕ} {ws ws' : List ℕ} {C : RowC} (h : ws.take 10 = ws'.take 10)
    (hp : polyOK j ws C = true) : polyOK j ws' C = true := by
  have hg : ∀ n < 10, ws'.getD n 0 = ws.getD n 0 := fun n hn => by
    have := congrArg (fun l => l.getD n 0) h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hn, ↓reduceIte] at this ⊢
    exact this.symm
  have h1 : rowPoly ws' = rowPoly ws := by
    unfold rowPoly
    rw [hg 0 (by norm_num), hg 1 (by norm_num), hg 2 (by norm_num), hg 3 (by norm_num),
      hg 4 (by norm_num), hg 5 (by norm_num), hg 6 (by norm_num), hg 7 (by norm_num),
      hg 8 (by norm_num), hg 9 (by norm_num)]
  have h2 : rowFin ws' = rowFin ws := by
    unfold rowFin
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun n hn => by rw [hg n (List.mem_range.1 hn)]
  unfold polyOK at hp ⊢
  rw [h1, h2]; exact hp

theorem wv_dq {w : ℕ} (h : isFinW w = true) : wv w = dq w :=
  (of_decodes (decodes_dq h)).2

theorem rowP_eq {ws : List ℕ} (h : rowFin ws = true) {z σ : ℝ} :
    rowP ws z (σ * z) = σ * pv (rowPoly ws) z := by
  have hw : ∀ n < 10, wv (ws.getD n 0) = dq (ws.getD n 0) := fun n hn =>
    wv_dq (List.all_eq_true.1 h n (List.mem_range.2 hn))
  unfold rowP rowPoly
  rw [hw 0 (by norm_num), hw 1 (by norm_num), hw 2 (by norm_num), hw 3 (by norm_num),
    hw 4 (by norm_num), hw 5 (by norm_num), hw 6 (by norm_num), hw 7 (by norm_num),
    hw 8 (by norm_num), hw 9 (by norm_num)]
  simp only [pv_cons, pv_nil]; push_cast; ring

/-- **The polynomial of a row.** -/
theorem polyOK_spec {j : ℕ} {ws : List ℕ} {C : RowC} (h : polyOK j ws C = true) {z : ℝ}
    (hz : |z| ≤ 1 / 32) : |pv (rowPoly ws) z - (erf (j / 16 + z) - C.s0)| ≤ C.eP := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, ht⟩, hA⟩, hc⟩ := h
  have t1 := tayOK_spec ht (h := z) (by push_cast; exact hz)
  obtain ⟨z1, z2⟩ := toZ_fix C.A
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have t2 := chebZOK_spec (e := C.P / 2 ^ 100) (s := 5) (n := 1) (t := 0) z1 (by rw [z2]; exact hc)
    (x := z) (by push_cast; linarith only [h1]) (by push_cast; linarith only [h2])
  have t3 := abs_pv_le (r := 1 / 32) (s := z) (by push_cast; exact hz) _ |>.trans
    ((Rat.cast_le (K := ℝ)).2 hA)
  rw [pv_padd, pv_padd, pv_psmul, pv_psmul] at t3
  have e0 : pv (0 :: fixP C.S.tail) z = pv (fixP C.S) z - C.s0 := by
    unfold RowC.s0 fixP
    cases C.S with
    | nil => simp [pv_cons, pv_nil]
    | cons a l => simp only [List.tail_cons, List.map_cons, pv_cons, List.headD_cons]; push_cast; ring
  rw [e0] at t3
  push_cast at t1 t2 t3
  set P := pv (rowPoly ws) z
  set Z := pv (C.A.map fun z : ℤ => (z : ℚ) / 2 ^ 160) z
  have e : P - (erf (j / 16 + z) - C.s0) = (P + -1 * (pv (fixP C.S) z - C.s0) + -1 * Z) + Z +
      (pv (fixP C.S) z - erf (j / 16 + z)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have : ((C.eP : ℚ) : ℝ) = 1 / 2 ^ 74 + C.P / 2 ^ 100 + 1 / 2 ^ 74 := by
    unfold RowC.eP; push_cast; ring
  rw [this]; linarith only [t1, t2, t3]

/-! ## The function -/

/-- What the check of a function's row is given: the bounds of the rounding errors in multiples of
`2^-256`, and the whole error and the lower bound in multiples of `2^-100`. -/
structure RowF where
  Er : ℕ
  Lm : ℕ
  E : ℕ
  lo : ℕ

/-- `ρ = 1`, and `z` a multiple of `2^-112` below `2^-5`. -/
def rowCfg : SL.Cfg := ⟨2 ^ 256, 0⟩
def rowZ : SL.AV := ⟨2 ^ 251, 0, 0, 0, 112⟩

/-- The check of a row of `κ + σ·erf`: `h0`, `h1` are its words `10`, `11`, `wc` is the constant of the
rounding test, `s0` is `erf (j/16)` and `eP` the error of the polynomial. -/
def rowOK (κ σ : ℚ) (ws : List ℕ) (wc : ℕ) (s0 eP : ℚ) (F : RowF) : Bool :=
  decide (ws.length = 12) && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) && isFinW wc &&
    rowKerOK rowCfg rowZ rowZ ws 0 F.Er F.Lm &&
    decide ((F.Er : ℚ) / 2 ^ 256 + |dq (ws.getD 10 0) + dq (ws.getD 11 0) - (κ + σ * s0)| +
      eP ≤ F.E / 2 ^ 100) &&
    decide ((F.lo : ℚ) / 2 ^ 100 + pabs (rowPoly ws) (1 / 32) + eP ≤ |κ + σ * s0|) &&
    decide (0 < F.lo) && decide ((F.Lm : ℚ) / 2 ^ 256 ≤ F.lo / 2 ^ 100 / 8) &&
    decide ((F.E : ℚ) / 2 ^ 100 ≤ F.lo / 2 ^ 100 / 2 ^ 40) && decide (1 ≤ dq wc) &&
    decide (dq wc ≤ 2) &&
    decide (2 ^ 54 * (1001 / 1000 * (F.E / 2 ^ 100)) * dq wc < (dq wc - 1) * (F.lo / 2 ^ 100))

theorem rowCfg_ok : rowCfg.Ok 1 :=
  ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold rowCfg; push_cast; norm_num, .inr (by simp [rowCfg])⟩

/-- The bounds of `z`. -/
theorem rowZ_good {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 32)
    (hg : ∃ k : ℤ, val z * 2 ^ 112 = k) : rowZ.Good 1 z (val z) := by
  refine ⟨fz, ?_, by simp [rowZ, mul_nonneg (abs_nonneg _) SL.S_pos.le], by simp [rowZ], fun _ => hg⟩
  rw [SL.S_eq]; unfold rowZ; push_cast
  have := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
  rw [pow_zero, mul_one]
  exact this.trans (le_of_eq (by norm_num))

/-- **A cell**: what the rounding test accepts is `κ + σ·erf (j/16 + z)` rounded. -/
theorem rowOK_spec {κ σ : ℚ} {ws : List ℕ} {wc j : ℕ} {C : RowC} {F : RowF}
    (hp : polyOK j ws C = true) (h : rowOK κ σ ws wc C.s0 C.eP F = true) (hσ : σ = 1 ∨ σ = -1)
    {z zs : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 32) (hg : ∃ k : ℤ, val z * 2 ^ 112 = k)
    (fzs : Fin64 zs) (hzs : val zs = σ * val z) {f : ℝ} (hf : f = κ + σ * erf (j / 16 + val z))
    (hf4 : |f| ≤ 4)
    (hacc : bits64 (ztT (rowKer ws z zs).1 (rowKer ws z zs).2 (f64w wc)) =
      bits64 (ztY (rowKer ws z zs).1 (rowKer ws z zs).2)) :
    Fin64 (ztY (rowKer ws z zs).1 (rowKer ws z zs).2) ∧
      val (ztY (rowKer ws z zs).1 (rowKer ws z zs).2) = Model.roundAt fmt f ∧
      val (ztY (rowKer ws z zs).1 (rowKer ws z zs).2) ≠ 0 ∧
      |val (ztY (rowKer ws z zs).1 (rowKer ws z zs).2)| ≤ 8 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, f0⟩, f1⟩, fc⟩, hk⟩, hE⟩, hlo⟩, hlo0⟩, hL⟩, hE2⟩, hc1⟩, hc2⟩, he⟩ := h
  have hfin : rowFin ws = true := by
    simp only [polyOK, Bool.and_eq_true] at hp; exact hp.1.1.1
  have hσr : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |(σ : ℝ)| = 1 := by rcases hσr with h | h <;> rw [h] <;> norm_num
  have hzsa : |val zs| ≤ 1 / 32 := by rw [hzs, abs_mul, hσa, one_mul]; exact hz
  have hgs : ∃ k : ℤ, val zs * 2 ^ 112 = k := by
    obtain ⟨k, hk⟩ := hg
    rcases hσr with h | h
    · exact ⟨k, by rw [hzs, h, one_mul]; exact hk⟩
    · exact ⟨-k, by rw [hzs, h]; push_cast; rw [← hk]; ring⟩
  obtain ⟨fs, fl, k1, k2⟩ := ker_close rowCfg_ok hl hk (rowZ_good fz hz hg) (rowZ_good fzs hzsa hgs)
  rw [pow_zero, mul_one] at k1 k2
  rw [wv_dq f0, wv_dq f1, hzs, rowP_eq hfin] at k1
  have hP := polyOK_spec hp hz
  have hPa := abs_pv_le (r := 1 / 32) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  obtain ⟨fw, vw⟩ := of_decodes (decodes_dq fc)
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
  have hL' := (Rat.cast_le (K := ℝ)).2 hL
  have hE2' := (Rat.cast_le (K := ℝ)).2 hE2
  have he' := (Rat.cast_lt (K := ℝ)).2 he
  push_cast at hE' hlo' hL' hE2' he'
  set P := pv (rowPoly ws) (val z)
  set H := (dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0)
  set e := erf (j / 16 + val z)
  set s0 := (C.s0 : ℝ)
  have hPσ : |(σ : ℝ) * P - σ * (e - s0)| ≤ C.eP := by
    rw [← mul_sub, abs_mul, hσa, one_mul]; exact hP
  have hlop : (0 : ℝ) < F.lo / 2 ^ 100 := by have : (0 : ℝ) < F.lo := by exact_mod_cast hlo0
                                             positivity
  have fin : ∀ {y r lo : ℝ} {b : Binary64}, 0 < lo → Fin64 b ∧ val b = r ∧ lo / 2 ≤ |val b| ∧ y ≤ 8 →
      Fin64 b ∧ val b = r ∧ val b ≠ 0 ∧ y ≤ 8 := fun hl h => ⟨h.1, h.2.1, fun e => by
    have := h.2.2.1; rw [e, abs_zero] at this; linarith only [this, hl], h.2.2.2⟩
  refine fin hlop (row_test (E := F.E / 2 ^ 100) (lo := F.lo / 2 ^ 100) fs fl fw ?_ ?_ ?_ hf4 (k2.trans hL') hE2'
    (by rw [vw]; exact_mod_cast hc1) (by rw [vw]; exact_mod_cast hc2)
    (by rw [vw]; exact he') hacc)
  · refine le_trans ?_ hE'
    have e1 : ∀ a b : ℝ, a + b - f = (a + b - (H + σ * P)) + (H - (κ + σ * s0)) +
        (σ * P - σ * (e - s0)) := fun a b => by rw [hf]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [k1, hPσ]
  · have : (1 : ℝ) ≤ F.lo := by exact_mod_cast hlo0
    refine le_trans ?_ (div_le_div_of_nonneg_right this (by positivity))
    norm_num
  · have e1 : (κ : ℝ) + σ * s0 = f + (σ * P - σ * (e - s0)) - σ * P := by rw [hf]; ring
    have h1 := (abs_sub (f + (σ * P - σ * (e - s0))) (σ * P)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    rw [← e1, abs_mul, hσa, one_mul] at h1
    linarith only [h1, hlo', hPσ, hPa]

end Mathri.Erf
