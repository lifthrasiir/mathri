/-
The kernel of the `pN` tiers of the binary64 `exp`, `exp10` and `exp2` against `e^(x·L)`, `L` one of
`1`, `log 10` and `log 2`: what a reduction gives (`PnLin`), the polynomial (`pnPolyOK`) and the table
make `t + t·q` a `PnKer` (`pnKer_lin`), and the shell around it (`pnShell_or`). `exp2`'s own reduction
is `pn2_lin`.
-/
module

public import Mathri.Exp2.F64.PnEnd
public import Mathri.Exp2.F64.PnFn
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickRed
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The polynomial of either degree -/

/-- The coefficient of `ζ⁴`, none in degree 3. -/
def pnC4 (d4 : Bool) (c4 : ℚ) : ℚ := if d4 then c4 else 0

/-- The check of the polynomial of either degree. -/
def pnPolyOK (d4 : Bool) (lo hi ρ B c1 c2 c3 c4 : ℚ) : Bool :=
  if d4 then quickPolyOK lo hi ρ B c1 c2 c3 c4 else pn3PolyOK lo hi ρ B c1 c2 c3

private theorem pnApprox {d4 : Bool} {lo hi ρ B c1 c2 c3 c4 : ℚ}
    (h : pnPolyOK d4 lo hi ρ B c1 c2 c3 c4 = true) {L : ℝ} (hL : L ∈ Set.Icc (lo : ℝ) hi) {z : ℝ}
    (hz : |z| ≤ ρ) :
    |z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2 + (pnC4 d4 c4 : ℚ) * z ^ 3) - (Real.exp (z * L) - 1)| ≤ (B : ℝ) := by
  cases d4
  · have := pn3Approx (by simpa [pnPolyOK] using h) hL hz
    simpa [pnC4] using this
  · have := quickApprox (by simpa [pnPolyOK] using h) hL hz
    simpa [pnC4] using this

private theorem pnQF_round (f d4 : Bool) {W : QuickWords} {c1 c2 c3 c4 : ℚ} {z s : Binary64}
    (hW : PnCoef W c1 c2 c3 c4) (fz : Fin64 z) (fs : Fin64 s) (hz : |val z| ≤ 1 / 1024)
    (hs : |val s| ≤ 9 / 10000) :
    Fin64 (pnQF f d4 W z s) ∧
      |val (pnQF f d4 W z s) - (val s + val z ^ 2 * (c2 + val z * (c3 + val z * (pnC4 d4 c4 : ℚ))))| ≤
        1 / 2 ^ 64 + 1 / 2 ^ 68 := by
  cases f <;> cases d4
  · simpa [pnQF, pnC4] using pn3nQ_round hW fz fs hz hs
  · simpa [pnQF, pnC4] using pn4nQ_round hW fz fs hz hs
  · simpa [pnQF, pnC4] using pn3Q_round hW fz fs hz hs
  · simpa [pnQF, pnC4] using pn4Q_round hW fz fs hz hs

/-! ## From the reduction to the kernel -/

/-- What the reduction of `X` gives: `n` read off the word `w`, `z` within `e` of `ζ = X - n·Λ`,
`|ζ| ≤ ρ`, and the linear term `l` within `σ` of `c1·ζ + R`. -/
def PnLin (X Λ : ℝ) (w : ℕ) (z l : Binary64) (c1 ρ e σ R : ℝ) : Prop :=
  ∃ n : ℤ, |(n : ℝ)| ≤ 518400 ∧ |X - n * Λ| ≤ ρ ∧ Fin64 z ∧ |val z - (X - n * Λ)| ≤ e ∧
    Fin64 l ∧ |val l - (c1 * (X - n * Λ) + R)| ≤ σ ∧
    (w : ℤ) % 4503599627370496 = 2251799813685248 + n

/-- The instance of a kernel: the table, the coefficients and the polynomial on `|ζ| ≤ ρ`. -/
structure PnInst (d4 : Bool) (W : QuickWords) (T : List (BitVec 64)) (lo hi ρ B c1 c2 c3 c4 : ℚ) :
    Prop where
  tab : quickTabOK (1 / 2 ^ 53) T = true
  tab' : pnTabOK T = true
  coef : PnCoef W c1 c2 c3 c4
  poly : pnPolyOK d4 lo hi ρ B c1 c2 c3 c4 = true

/-- **The kernel** against `e^(X·L)`. -/
theorem pnKer_lin (f : Bool) {d4 : Bool} {W : QuickWords} {T : List (BitVec 64)}
    {lo hi ρ B c1 c2 c3 c4 : ℚ} (hI : PnInst d4 W T lo hi ρ B c1 c2 c3 c4) {X Λ L e σ δ b K : ℝ} {w : ℕ}
    {z l : Binary64} (hL : L ∈ Set.Icc (lo : ℝ) hi) (hΛ : Λ * L = Real.log 2 / 512)
    (h : PnLin X Λ w z l c1 ρ e σ (b * val (quickTrF T (BitVec.ofNat 64 w)))) (hb : b = 0 ∨ b = 1)
    (htr : |val (quickTrF T (BitVec.ofNat 64 w))| ≤ 1 / 2 ^ 53)
    (hρ : (hi : ℝ) * ρ ≤ 67691 / 10 ^ 8) (hρe : (ρ : ℝ) + e ≤ 1 / 1024)
    (hl : |(c1 : ℝ)| * ρ + 1 / 2 ^ 53 + σ ≤ 9 / 10000)
    (hK : 2 * (ρ + e) * |(c2 : ℝ)| + 3 * (ρ + e) ^ 2 * |(c3 : ℝ)| +
      4 * (ρ + e) ^ 3 * |((pnC4 d4 c4 : ℚ) : ℝ)| ≤ K)
    (hδ : 1 / 2 ^ 64 + 1 / 2 ^ 68 + σ + e * K + B ≤ δ / 2 ^ 63) :
    PnKer (quickTF T (BitVec.ofNat 64 w)) (pnQF f d4 W z l) (Real.exp (X * L)) δ b := by
  obtain ⟨n, hn, hζ, fz, hze, fl, hlσ, hmod⟩ := h
  set tr := val (quickTrF T (BitVec.ofNat 64 w))
  set ζ := X - n * Λ with hζd
  have he0 : 0 ≤ e := (abs_nonneg _).trans hze
  have hz : |val z| ≤ ρ + e := by have := abs_le_of_sub hze; linarith only [this, hζ]
  have hnZ : |n| ≤ 518400 := by rw [← Int.cast_abs] at hn; exact_mod_cast hn
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  have hR : |b * tr| ≤ 1 / 2 ^ 53 := by
    rcases hb with rfl | rfl
    · rw [zero_mul, abs_zero]; positivity
    · rw [one_mul]; exact htr
  have hla : |val l| ≤ 9 / 10000 := by
    have h1 := abs_le_of_sub hlσ
    have h2 := abs_add_le ((c1 : ℝ) * ζ) (b * tr)
    have h3 := pm (le_refl |(c1 : ℝ)|) hζ
    linarith only [h1, h2, h3, hR, hl]
  obtain ⟨fq, hq⟩ := pnQF_round f d4 hI.coef fz fl (hz.trans hρe) hla
  have hE : |ζ * L| ≤ 67691 / 10 ^ 8 := by
    refine le_trans ?_ hρ
    have h0 : (0 : ℝ) ≤ ρ := (abs_nonneg _).trans hζ
    have hL0 : |L| ≤ hi := by
      have h1 := hI.poly
      have hlo : (0 : ℝ) ≤ lo := by
        have : 0 ≤ lo := by
          unfold pnPolyOK quickPolyOK pn3PolyOK at h1
          split_ifs at h1 <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 <;> exact h1.1.1.1
        exact_mod_cast this
      rw [abs_of_nonneg (hlo.trans hL.1)]; exact hL.2
    rw [mul_comm ζ]; exact pm hL0 hζ
  have hE' : |Real.exp (ζ * L) - 1| ≤ 678 / 1000000 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := ζ * L) (hE.trans (by norm_num))
    have h2 : (ζ * L) ^ 2 ≤ (67691 / 10 ^ 8) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [show Real.exp (ζ * L) - 1 = (Real.exp (ζ * L) - 1 - ζ * L) + ζ * L by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at h1 h2 hE ⊢; linarith only [h1, h2, hE]
  have hQ := pnQ_err hq hlσ hz (hζ.trans (by linarith only [he0])) hze hK (pnApprox hI.poly hL hζ)
  refine pnKer_of hI.tab hI.tab' w n (by omega) (by omega) hmod fq hE' ?_ (hQ.trans hδ)
  intro k j hnk
  have hxe : X * L = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 + ζ * L := by
    have h1 : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
    have h2 : (n : ℝ) * Λ * L = n * (Real.log 2 / 512) := by rw [mul_assoc, hΛ]
    rw [hζd, sub_mul, h2, h1]; ring
  rw [hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_add,
    Mathri.Real.two_rpow_int]; ring

/-- `y` in either form. -/
theorem pnYF_V (f : Bool) {t q : Binary64} {Y δ b : ℝ} (h : PnKer t q Y δ b) (hb : b = 0 ∨ b = 1)
    (hδ : δ ≤ 1000000) : PnV (pnYF f t q) Y δ b := by
  cases f
  · exact pnV_add h hb hδ
  · exact pnV_fma h hb hδ

/-- The tail read by any word is small. -/
theorem pnTr_le {T : List (BitVec 64)} (h : quickTabOK (1 / 2 ^ 53) T = true) (w : ℕ) (n : ℤ)
    (hn : |(n : ℝ)| ≤ 518400) (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    Fin64 (quickTrF T (BitVec.ofNat 64 w)) ∧ |val (quickTrF T (BitVec.ofNat 64 w))| ≤ 1 / 2 ^ 53 := by
  have hnZ : |n| ≤ 518400 := by rw [← Int.cast_abs] at hn; exact_mod_cast hn
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  obtain ⟨-, -, -, r, -, -, -, -, -, ft, -, vt, -, -, hr, -⟩ :=
    quickT_specW h w n (by omega) (by omega) hmod
  exact ⟨ft, by rw [vt]; exact hr⟩

/-! ## The shell -/

/-- Below the word `hi` the fast path runs, on a finite `|x| < H`; elsewhere `slow`. -/
theorem pnShell_or {hi : BitVec 64} {H : ℝ} (h2 : 2 ^ 52 ≤ hi.toNat) (h3 : hi.toNat < 2047 * 2 ^ 52)
    (hH : wordAbs hi.toNat = H) (fast slow : Binary64 → Binary64) (x : Binary64) :
    Fin64 x ∧ |val x| < H ∧ pnShellF hi fast slow x = fast x ∨ pnShellF hi fast slow x = slow x := by
  unfold pnShellF
  split_ifs with h
  · refine .inl ?_
    rw [word64_abs_toNat] at h
    have hw := toNatBits_lt64 x
    have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have := (word_cmp hf h2).1 h
    rw [hH] at this
    exact ⟨hf, this, rfl⟩
  · exact .inr rfl

/-- Outside the range, `slow`. -/
theorem pnShell_slow {hi : BitVec 64} {H : ℝ} (h2 : 2 ^ 52 ≤ hi.toNat) (h3 : hi.toNat < 2047 * 2 ^ 52)
    (hH : wordAbs hi.toNat = H) (fast slow : Binary64 → Binary64) {x : Binary64}
    (hx : Fin64 x → H ≤ |val x|) : pnShellF hi fast slow x = slow x :=
  (pnShell_or h2 h3 hH fast slow x).resolve_left fun h => absurd h.2.1 (not_lt.2 (hx h.1))

/-! ## `exp2` -/

/-- The linear term `z·C1`, for a `z` that is the whole reduced argument up to `e`. -/
theorem pnLinF_spec (f tl : Bool) {W : QuickWords} {c1 c2 c3 c4 : ℚ} (hW : PnCoef W c1 c2 c3 c4)
    {z tr : Binary64} (fz : Fin64 z) (ftr : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 53)
    (hz : |(c1 : ℝ)| * |val z| ≤ 7 / 10000) :
    Fin64 (pnLinF f tl W z tr) ∧
      |val (pnLinF f tl W z tr) - (c1 * val z + (if tl then 1 else 0) * val tr)| ≤
        1 / 2 ^ 63 + 1 / 2 ^ 199 := by
  obtain ⟨⟨f1, v1, -⟩, -⟩ := hW.vals
  have hm : |val z * val (d64 W.wC1)| ≤ 7 / 10000 := by
    rw [v1, mul_comm, abs_mul]; exact hz
  have h1023 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have fm : Fin64 (z * d64 W.wC1) := mul_fin fz f1 (hm.trans (by linarith only [h1023]))
  have em := rnd_lt 10 (by norm_num) (hm.trans (by norm_num))
  rw [← mul_val fm] at em
  cases tl
  · have e : pnLinF f false W z tr = z * d64 W.wC1 := by cases f <;> rfl
    rw [e]
    refine ⟨fm, ?_⟩
    rw [v1] at em
    simp only [Bool.false_eq_true, ite_false, zero_mul, add_zero]
    rw [mul_comm (c1 : ℝ)]
    exact em.trans (by norm_num)
  · simp only [ite_true, one_mul]
    cases f
    · change Fin64 (z * d64 W.wC1 + tr) ∧ |val (z * d64 W.wC1 + tr) - _| ≤ _
      have hs : |val (z * d64 W.wC1) + val tr| ≤ 1 / 2 ^ 10 := by
        have h1 := abs_le_of_sub em
        refine (abs_add_le _ _).trans ?_
        linarith only [h1, hm, htr]
      have fs := add_fin fm ftr (hs.trans (by linarith only [h1023]))
      have es := rnd_lt 10 (by norm_num) hs
      rw [← add_val fs] at es
      refine ⟨fs, ?_⟩
      rw [v1] at em
      rw [show val (z * d64 W.wC1 + tr) - ((c1 : ℝ) * val z + val tr) =
        (val (z * d64 W.wC1 + tr) - (val (z * d64 W.wC1) + val tr)) +
          (val (z * d64 W.wC1) - val z * c1) by ring]
      exact (abs_add_le _ _).trans ((add_le_add es em).trans (by norm_num))
    · change Fin64 (ExecFloat.Binary.fma z (d64 W.wC1) tr) ∧
        |val (ExecFloat.Binary.fma z (d64 W.wC1) tr) - _| ≤ _
      have hs : |val z * val (d64 W.wC1) + val tr| ≤ 1 / 2 ^ 10 :=
        (abs_add_le _ _).trans (by linarith only [hm, htr])
      have fs := fma_fin fz f1 ftr (hs.trans (by linarith only [h1023]))
      have es := rnd_lt 10 (by norm_num) hs
      rw [← fma_val fs, v1, mul_comm (val z)] at es
      exact ⟨fs, es.trans (by norm_num)⟩

/-- **The kernel of `exp2`** on `|x| < 1012`. -/
theorem pn2TQ_ker (f tl : Bool) {d4 : Bool} {W : QuickWords} {T : List (BitVec 64)} {lo hi B c1 c2 c3 c4 : ℚ}
    (hI : PnInst d4 W T lo hi (1 / 1024) B c1 c2 c3 c4)
    (hL : Real.log 2 ∈ Set.Icc (lo : ℝ) hi) (hhi : hi ≤ 6931472 / 10000000)
    (hc1 : |c1| ≤ 7 / 10) {δ : ℝ} (hδ : 2 / 2 ^ 63 + (B : ℝ) ≤ δ / 2 ^ 63)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    PnKer (pn2TQ f tl d4 W T x).1 (pn2TQ f tl d4 W T x).2 ((2 : ℝ) ^ val x) δ
      (if tl then 1 else 0) := by
  obtain ⟨n, hn1, hn2, hrf, hrv, hnX, hmod⟩ := quickRed hx hxa
  have hb : (if tl then (1 : ℝ) else 0) = 0 ∨ (if tl then (1 : ℝ) else 0) = 1 := by cases tl <;> simp
  have hn : |(n : ℝ)| ≤ 518400 := by
    rw [← Int.cast_abs]; exact_mod_cast abs_le.2 ⟨by omega, by omega⟩
  obtain ⟨ftr, htr⟩ := pnTr_le hI.tab _ n hn hmod
  have hc1' : |(c1 : ℝ)| ≤ 7 / 10 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have hhi' : (hi : ℝ) ≤ 6931472 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hhi; push_cast at this; exact this
  unfold pn2TQ
  dsimp only
  set z := x - (x + d64 wSH43 - d64 wSH43)
  set w := ExecFloat.Binary.toNatBits (x + d64 wSH43)
  obtain ⟨fl, hl⟩ := pnLinF_spec f tl hI.coef hrf ftr htr (by
    have := mul_le_mul hc1' (show |val z| ≤ 1 / 1024 by rw [hrv]; exact hnX) (abs_nonneg _) (by norm_num)
    linarith only [this])
  have hY : (2 : ℝ) ^ val x = Real.exp (val x * Real.log 2) := Mathri.Real.two_rpow_eq _
  rw [hY]
  refine pnKer_lin f hI (Λ := 1 / 512) (e := 0) (σ := 1 / 2 ^ 63 + 1 / 2 ^ 199)
    (K := 2 * (((1 / 1024 : ℚ) : ℝ) + 0) * |(c2 : ℝ)| + 3 * (((1 / 1024 : ℚ) : ℝ) + 0) ^ 2 * |(c3 : ℝ)| +
      4 * (((1 / 1024 : ℚ) : ℝ) + 0) ^ 3 * |((pnC4 d4 c4 : ℚ) : ℝ)|) hL (by ring) ?_ hb htr ?_ ?_ ?_ le_rfl
      ?_
  · refine ⟨n, hn, ?_, hrf, ?_, fl, ?_, hmod⟩
    · rw [mul_one_div]; push_cast; exact hnX
    · rw [mul_one_div, hrv, sub_self, abs_zero]
    · rw [mul_one_div, ← hrv]; exact hl
  · push_cast; linarith only [hhi']
  · push_cast; norm_num
  · push_cast; linarith only [hc1']
  · rw [zero_mul]
    refine le_trans ?_ hδ
    norm_num

/-- **The fast path of `exp2`** on `|x| < 1012`. -/
theorem pn2F_V (f tl : Bool) {d4 : Bool} {W : QuickWords} {T : List (BitVec 64)} {lo hi B c1 c2 c3 c4 : ℚ}
    (hI : PnInst d4 W T lo hi (1 / 1024) B c1 c2 c3 c4)
    (hL : Real.log 2 ∈ Set.Icc (lo : ℝ) hi) (hhi : hi ≤ 6931472 / 10000000)
    (hc1 : |c1| ≤ 7 / 10) {δ : ℝ} (hδ : 2 / 2 ^ 63 + (B : ℝ) ≤ δ / 2 ^ 63) (hδ' : δ ≤ 1000000)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    PnV (pn2F f tl d4 W T x) ((2 : ℝ) ^ val x) δ (if tl then 1 else 0) :=
  pnYF_V f (pn2TQ_ker f tl hI hL hhi hc1 hδ hx hxa) (by cases tl <;> simp) hδ'

end Mathri.Exp2
