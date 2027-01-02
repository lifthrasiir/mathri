/-
`i0f` and `i1f` (`Mathri.Special.BesselI.besF`) keep their promise within an ulp, given the checks `BesOK`
on the coefficients, the rows and the overflow threshold: below it the binary64 the program rounds is within
`(14 + 9/4·|x|)·2^-53 + 2^-e` of the function relatively, in every rounding mode (`besY_spec`, `besErr`),
and at most the largest finite binary32, so one rounding is faithful; from it on the function is at least
`2^128`.
-/
module

public import Mathri.Special.BesselI.F32.Quad
import Mathri.F32.LastRnd
import Mathri.F32.Class
import Mathri.F32.Ends
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathri.F64.Err
import Mathri.F64.ModeDD
public import Mathri.F32.Cmp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.Special.BesselI

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordAbs32 wordOf inf32 ninf32)

set_option exponentiation.threshold 3000

/-- `wordAbs32` as a rational. -/
def wq (a : ℕ) : ℚ := ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℚ) * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150)

theorem wq_cast (a : ℕ) : wordAbs32 a = (wq a : ℝ) := by
  unfold wordAbs32 wq; push_cast; rfl

theorem wq_nonneg (a : ℕ) : 0 ≤ wq a := by unfold wq; positivity

/-- `n + 1` terms on `t ≤ B`, against the term `m`: within `2^-e` of the series. -/
def termsOK (e ν n : ℕ) (c : ℕ × ℕ) : Bool := tailOK e ν c.2 c.1 n

/-- A row `(w, n)` with its witness `(m, B)`: `n + 1` terms suffice below the word `w`. -/
def rowOK (e ν N : ℕ) (r : BitVec 32 × ℕ) (c : ℕ × ℕ) : Bool :=
  decide (2 ^ 23 ≤ r.1.toNat) && decide (r.2 ≤ N) && decide ((wq r.1.toNat / 2) ^ 2 ≤ c.2) &&
    termsOK e ν r.2 c

/-- The rows with their witnesses. -/
def rowsOK (e ν N : ℕ) : List (BitVec 32 × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | r :: rs, c :: cs => rowOK e ν N r c && rowsOK e ν N rs cs
  | _ :: _, [] => false

/-- The checks of a program: `c = (m, B)` the witness of all the terms, up to `(|x|/2)² ≤ B`. -/
structure BesOK (e ν : ℕ) (T : BitVec 32) (w : ℕ) (ws : List ℕ) (S : List (BitVec 32 × ℕ))
    (C : List (ℕ × ℕ)) (c : ℕ × ℕ) : Prop where
  hT : 2 ^ 23 < T.toNat ∧ T.toNat < 0x7f800000
  hlen : ws.length ≤ 1000
  words : wordsOK ν 0 (w :: ws) = true
  rows : rowsOK e ν ws.length S C = true
  tail : termsOK e ν ws.length c = true
  hB : (wq (T.toNat - 1) / 2) ^ 2 ≤ c.2
  hQ : c.2 ≤ 2 ^ 40
  one : 2 ≤ wq (T.toNat - 1)
  lo : (wq (T.toNat - 1) / 2) ^ ν * serQ ν ((wq (T.toNat - 1) / 2) ^ 2) 0 ws.length ≤
    2 ^ 128 * (1 - 3 / 2 ^ 24) * (1 - 1 / 2 ^ e)
  hi : 2 ^ 128 ≤ (wq T.toNat / 2) ^ ν * serQ ν ((wq T.toNat / 2) ^ 2) 0 ws.length
  he : 30 ≤ e

/-- `(x/2)^ν·serF ν (x/2)²`: `I₀` and `I₁`. -/
noncomputable def besG (ν : ℕ) (v : ℝ) : ℝ := (v / 2) ^ ν * serF ν ((v / 2) ^ 2)

theorem i0R_besG (v : ℝ) : i0R v = besG 0 v := by rw [i0R_eq, besG, pow_zero, one_mul]
theorem i1R_besG (v : ℝ) : i1R v = besG 1 v := by rw [i1R_eq, besG, pow_one]

theorem serF_pos (ν : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < serF ν t :=
  (bC_pos ν 0).trans_le ((bC_le_serS ν ht 0 0).trans (serS_le ν ht 0 0))

theorem abs_besG (ν : ℕ) (v : ℝ) : |besG ν v| = besG ν |v| := by
  unfold besG
  rw [show (|v| / 2) ^ 2 = (v / 2) ^ 2 by rw [div_pow, sq_abs, ← div_pow], abs_mul, abs_pow, abs_div,
    abs_two, abs_of_pos (serF_pos ν (sq_nonneg (v / 2)))]

theorem besG_mono (ν : ℕ) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : besG ν a ≤ besG ν b := by
  have h0 : 0 ≤ a / 2 := by linarith only [ha]
  have h' : a / 2 ≤ b / 2 := by linarith only [h]
  exact mul_le_mul (pow_le_pow_left₀ h0 h' ν) (serF_mono ν (sq_nonneg _) (pow_le_pow_left₀ h0 h' 2))
    (serF_pos ν (sq_nonneg _)).le (pow_nonneg (h0.trans h') ν)

section

variable {e ν : ℕ} {T : BitVec 32} {w : ℕ} {ws : List ℕ} {S : List (BitVec 32 × ℕ)}
  {C : List (ℕ × ℕ)} {c : ℕ × ℕ}

theorem BesOK.big (ok : BesOK e ν T w ws S C c) {a : ℝ} (h : wordAbs32 T.toNat ≤ a) :
    2 ^ 128 ≤ besG ν a := by
  have h0 := wq_nonneg T.toNat
  rw [wq_cast] at h
  have h0' : (0 : ℝ) ≤ (wq T.toNat : ℝ) := by exact_mod_cast h0
  refine le_trans ?_ (besG_mono ν h0' h)
  have h1 := (Rat.cast_le (K := ℝ)).2 ok.hi
  push_cast at h1
  rw [← serQ_cast] at h1
  push_cast at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (serS_le ν (sq_nonneg _) _ _)
    (pow_nonneg (by linarith only [h0']) ν))

theorem BesOK.small (ok : BesOK e ν T w ws S C c) {a : ℝ} (ha : 0 ≤ a)
    (h : a ≤ wordAbs32 (T.toNat - 1)) : besG ν a ≤ 2 ^ 128 * (1 - 3 / 2 ^ 24) ∧ (a / 2) ^ 2 ≤ c.2 := by
  rw [wq_cast] at h
  have hB := (Rat.cast_le (K := ℝ)).2 ok.hB
  have h1 := (Rat.cast_le (K := ℝ)).2 ok.lo
  push_cast at hB h1
  rw [← serQ_cast] at h1
  push_cast at h1
  have h0' : (0 : ℝ) ≤ (wq (T.toNat - 1) : ℝ) := ha.trans h
  refine ⟨(besG_mono ν ha h).trans ?_, (pow_le_pow_left₀ (by linarith only [ha])
    (by linarith only [h] : a / 2 ≤ (wq (T.toNat - 1) : ℝ) / 2) 2).trans hB⟩
  have h2 := ser_tail ok.tail (sq_nonneg _) hB
  have h3 : (1 - 1 / 2 ^ e) * serF ν (((wq (T.toNat - 1) : ℝ) / 2) ^ 2) ≤
      serS ν (((wq (T.toNat - 1) : ℝ) / 2) ^ 2) 0 ws.length := by linarith only [h2]
  have h4 := (mul_le_mul_of_nonneg_left h3
    (pow_nonneg (by linarith only [h0'] : 0 ≤ (wq (T.toNat - 1) : ℝ) / 2) ν)).trans h1
  unfold besG
  generalize ((wq (T.toNat - 1) : ℝ) / 2) ^ ν = P at h4 ⊢
  generalize serF ν (((wq (T.toNat - 1) : ℝ) / 2) ^ 2) = Q at h4 ⊢
  have e' : P * ((1 - 1 / 2 ^ e) * Q) = (P * Q) * (1 - 1 / 2 ^ e) := by ring
  rw [e'] at h4
  refine le_of_mul_le_mul_right h4 ?_
  have : (1 : ℝ) / 2 ^ e ≤ 1 / 2 ^ 1 :=
    one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) (le_trans (by norm_num) ok.he))
  linarith only [this]

end

/-- `n + 1` terms on a range where they suffice, with the rounding error of either scheme. -/
theorem row_err {e ν n : ℕ} {r : ℝ} (r0 : 0 ≤ r) {c : ℕ × ℕ} (hB : r ^ 2 ≤ c.2)
    (ht : termsOK e ν n c = true) {p : Binary64} (ep : Est ν (r ^ 2) 11 0 n p) :
    Fin64 p ∧ |val p - serF ν (r ^ 2)| ≤ ((11 + 9 / 2 * r) / 2 ^ 53 + 1 / 2 ^ e) * serF ν (r ^ 2) := by
  have t0 : 0 ≤ r ^ 2 := sq_nonneg r
  have h1 := ser_tail ht t0 hB
  have h2 := serS_le ν t0 0 n
  have h3 := serW_le_sqrt ν n r0
  have h4 : |val p - serS ν (r ^ 2) 0 n| ≤ (11 + 9 / 2 * r) / 2 ^ 53 * serF ν (r ^ 2) := by
    refine ep.2.trans ?_
    have k : (0 : ℝ) ≤ 11 + 9 / 2 * r := by linarith only [r0]
    have := mul_le_mul_of_nonneg_left h2 k
    rw [div_mul_eq_mul_div (11 + 9 / 2 * r)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [this, h3]
  have h5 := abs_sub_le (val p) (serS ν (r ^ 2) 0 n) (serF ν (r ^ 2))
  rw [abs_sub_comm (serS ν (r ^ 2) 0 n), abs_of_nonneg (a := serF ν (r ^ 2) - serS ν (r ^ 2) 0 n)
    (by linarith only [h2])] at h5
  exact ⟨ep.1, by linarith only [h1, h4, h5]⟩

/-- `segF` is Horner's scheme on the terms up to `segN`. -/
theorem segF_eq (m : Mode) (fm : Bool) (ax : BitVec 32) (t : Binary64) (w : ℕ) (ws : List ℕ) :
    ∀ S : List (BitVec 32 × ℕ),
      segF m fm ax t w ws S = hornF m fm t w (ws.take (segN ax 0 ws.length S))
  | [] => by rw [segF, segN, List.take_length]
  | r :: rs => by
    rw [segF, segN, Nat.sub_zero]
    split_ifs
    · rw [List.take_eq_take_iff.2 (show min r.2 ws.length = min (min r.2 ws.length) ws.length by omega)]
    · exact segF_eq m fm ax t w ws rs

theorem segN_le (ax : BitVec 32) (L : ℕ) : ∀ S : List (BitVec 32 × ℕ), segN ax 0 L S ≤ L
  | [] => le_rfl
  | r :: rs => by
    have := segN_le ax L rs
    rw [segN]; split_ifs <;> omega

/-- With no row, all the terms. -/
theorem segN_none (ax : BitVec 32) (L : ℕ) :
    ∀ S : List (BitVec 32 × ℕ), (¬ ∃ r ∈ S, ax.toNat < r.1.toNat) → segN ax 0 L S = L
  | [], _ => rfl
  | r :: rs, h => by
    rw [segN, ite_eq_right fun h' => h ⟨r, by simp, h'⟩]
    exact segN_none ax L rs fun ⟨r', h1, h2⟩ => h ⟨r', by simp [h1], h2⟩

/-- The polynomial of either scheme, on the terms up to `segN`. -/
theorem poly_est (m : Mode) (q fm : Bool) {ν : ℕ} {t : Binary64} (ft : Fin64 t) (t0 : 0 ≤ val t)
    (ht : val t ≤ 2 ^ 40) (hF : serF ν (val t) ≤ 2 ^ 200) {w : ℕ} {ws : List ℕ}
    (hw : wordsOK ν 0 (w :: ws) = true) (hl : ws.length ≤ 1000) (ax : BitVec 32)
    (S : List (BitVec 32 × ℕ)) :
    Est ν (val t) 11 0 (segN ax 0 ws.length S) (polyF m q fm ax t w ws S) := by
  unfold polyF
  cases q with
  | true =>
    rw [ite_eq_left rfl]
    exact segGoQ_est m fm (powers m ft t0 ht) hF ax S w ws 0 hw hl
  | false =>
    rw [ite_eq_right (by decide), segF_eq]
    have hlt : (ws.take (segN ax 0 ws.length S)).length = segN ax 0 ws.length S := by
      rw [List.length_take]; exact Nat.min_eq_left (segN_le _ _ _)
    have hw' : wordsOK ν 0 (w :: ws.take (segN ax 0 ws.length S)) = true := by
      have := wordsOK_take (segN ax 0 ws.length S + 1) hw
      rwa [List.take_succ_cons] at this
    have := horn_est m fm ft t0 hF (a := 11) (by norm_num) le_rfl (ws.take (segN ax 0 ws.length S)) w 0
      hw' (by have := segN_le ax ws.length S; omega)
    rwa [hlt] at this

/-- The witness of the row that the program takes, of the first rows `S`. -/
theorem row_pick {e ν L : ℕ} {x : Binary32} (hx : F32.Fin32 x) (S' : List (BitVec 32 × ℕ)) :
    ∀ (S : List (BitVec 32 × ℕ)) (C : List (ℕ × ℕ)), rowsOK e ν L S C = true →
      (∃ r ∈ S, (wordOf x &&& 0x7fffffff#32).toNat < r.1.toNat) →
      ∃ c : ℕ × ℕ, (F32.val x / 2) ^ 2 ≤ c.2 ∧
        termsOK e ν (segN (wordOf x &&& 0x7fffffff#32) 0 L (S ++ S')) c = true
  | [], _, _, h => by obtain ⟨r, hr, -⟩ := h; exact absurd hr (by simp)
  | r :: rs, [], h, _ => absurd h (by simp [rowsOK])
  | r :: rs, c :: cs, h, hh => by
    rw [rowsOK, Bool.and_eq_true] at h
    rw [List.cons_append, segN]
    split_ifs with hr
    · have h1 := h.1
      simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h1
      rw [F32.ax_toNat] at hr
      have h2 := (F32.word_cmp32 hx k1).1 hr
      rw [wq_cast] at h2
      have h3 := (Rat.cast_le (K := ℝ)).2 k3
      push_cast at h3
      refine ⟨c, ?_, by rwa [Nat.sub_zero, Nat.min_eq_left k2]⟩
      rw [← sq_abs, abs_div, abs_two]
      have h2' : |F32.val x| / 2 ≤ (wq r.1.toNat : ℝ) / 2 := by linarith only [h2]
      exact (pow_le_pow_left₀ (by positivity) h2' 2).trans h3
    · refine row_pick hx S' rs cs h.2 ?_
      obtain ⟨r', hr', hr2⟩ := hh
      rcases List.mem_cons.1 hr' with h' | h'
      · exact absurd (h' ▸ hr2) hr
      · exact ⟨r', h', hr2⟩

/-- `x/2` in binary64, exact in every mode. -/
theorem half_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (halfF m x) ∧ val (halfF m x) = F32.val x / 2 := by
  obtain ⟨f, v⟩ := extM_spec m hx
  obtain ⟨fh, vh⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have hh : F32.val x * (1 / 2) = F32.val x / 2 := by ring
  have hr : |val (extM m x) * val (f64w 0x3fe0000000000000)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v, vh, hh, abs_div, abs_two]
    have := F32.abs_val_lt x hx
    have e : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h0 := abs_nonneg (F32.val x)
    norm_num at this e ⊢; linarith only [this, e, h0]
  have hg : OnGrid (val (extM m x) * val (f64w 0x3fe0000000000000)) := by
    obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
    have e2 : F32.val x * (1 / 2) = (n : ℝ) * 2 ^ (e - 1) := by
      rw [hv, zpow_sub_one₀ (by norm_num)]; ring
    rw [v, vh, e2]
    exact onGrid_of_int _ _ (hn.trans (by norm_num)) (by omega)
  obtain ⟨a, b⟩ := mulM_exact m f fh hr hg
  exact ⟨a, b.trans (by rw [v, vh, hh])⟩

/-- `(x/2)²` in binary64, exact in every mode. -/
theorem sq_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (mul64M m (halfF m x) (halfF m x)) ∧
      val (mul64M m (halfF m x) (halfF m x)) = (F32.val x / 2) ^ 2 := by
  obtain ⟨f, v⟩ := half_exact m hx
  have hb : |F32.val x / 2| ≤ (2 : ℝ) ^ (128 : ℤ) := by
    have h0 := abs_nonneg (F32.val x)
    have := F32.abs_val_lt x hx
    rw [abs_div, abs_two]; norm_num at this ⊢; linarith only [this, h0]
  have hr : |val (halfF m x) * val (halfF m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v, abs_mul]
    refine (mul_le_mul hb hb (abs_nonneg _) (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hg : OnGrid (val (halfF m x) * val (halfF m x)) := by
    obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
    have e2 : F32.val x / 2 * (F32.val x / 2) = ((n * n : ℤ) : ℝ) * 2 ^ (e - 1 + (e - 1)) := by
      rw [hv, zpow_add₀ (by norm_num), zpow_sub_one₀ (by norm_num)]; push_cast; ring
    have hnn : |n * n| < 2 ^ 53 := by
      rw [abs_mul]
      calc |n| * |n| ≤ 2 ^ 24 * 2 ^ 24 := mul_le_mul hn.le hn.le (abs_nonneg _) (by norm_num)
        _ < 2 ^ 53 := by norm_num
    rw [v, e2]
    exact onGrid_of_int _ _ hnn (by omega)
  obtain ⟨a, b⟩ := mulM_exact m f f hr hg
  exact ⟨a, b.trans (by rw [v, sq])⟩

/-- A nonzero binary32 is at least the smallest subnormal. -/
theorem abs_val_ge {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := by
  obtain ⟨n, e, hv, -, he⟩ := F32.onGrid_val hx
  have hn : n ≠ 0 := by rintro rfl; exact h0 (by rw [hv]; simp)
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  rw [hv, abs_mul, abs_of_pos h2]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left h2.le h1)

/-- **The binary64 the program rounds**, from an estimate of the polynomial. -/
theorem besY_of (m : Mode) (odd : Bool) {E : ℝ} (hE : E ≤ 1 / 2 ^ 29) {x : Binary32}
    (hx : F32.Fin32 x) (hs : |besG odd.toNat (F32.val x)| ≤ 2 ^ 128) (h0 : odd = true → F32.val x ≠ 0)
    {p : Binary64} (fp : Fin64 p) (ep : |val p - serF odd.toNat ((F32.val x / 2) ^ 2)| ≤
      E * serF odd.toNat ((F32.val x / 2) ^ 2)) :
    Fin64 (if odd then mul64M m (halfF m x) p else p) ∧
      |val (if odd then mul64M m (halfF m x) p else p) - besG odd.toNat (F32.val x)| ≤
        (E + 3 / 2 ^ 53) * |besG odd.toNat (F32.val x)| := by
  have hF0 := serF_pos odd.toNat (sq_nonneg (F32.val x / 2))
  unfold besG at *
  cases odd with
  | false =>
    rw [Bool.toNat_false] at hF0 ep ⊢
    rw [ite_eq_right (by decide), pow_zero, one_mul, abs_of_pos hF0]
    exact ⟨fp, ep.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hF0.le)⟩
  | true =>
    rw [ite_eq_left rfl]
    obtain ⟨fX, vX⟩ := half_exact m hx
    have hc : 1 ≤ serF 1 ((F32.val x / 2) ^ 2) := by
      refine le_trans (le_of_eq ?_) ((bC_le_serS 1 (sq_nonneg _) 0 0).trans (serS_le 1 (sq_nonneg _) 0 0))
      unfold bC bD; norm_num
    simp only [Bool.toNat_true, pow_one] at *
    have hv : (2 : ℝ) ^ (-149 : ℤ) / 2 ≤ |F32.val x / 2| := by
      have := abs_val_ge hx (h0 trivial)
      rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right this (by norm_num)
    have hv0 : 0 < |F32.val x / 2| := lt_of_lt_of_le (by positivity) hv
    generalize serF 1 ((F32.val x / 2) ^ 2) = Q at *
    generalize F32.val x / 2 = h at *
    have hvF : |h * Q| = |h| * Q := by rw [abs_mul, abs_of_pos hF0]
    rw [hvF] at hs ⊢
    have p0 : 0 < |h| * Q := mul_pos hv0 hF0
    have e1 : |h * val p - h * Q| ≤ E * (|h| * Q) := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul_of_nonneg_left ep hv0.le
      linarith only [this]
    have e1' : E * (|h| * Q) ≤ 1 / 2 ^ 29 * (|h| * Q) := mul_le_mul_of_nonneg_right hE p0.le
    have hη : η ≤ 1 / 2 ^ 60 * (|h| * Q) := by
      have k1 : (2 : ℝ) ^ (-149 : ℤ) / 2 * 1 ≤ |h| * Q := mul_le_mul hv hc (by norm_num) hv0.le
      have k2 : η ≤ (2 : ℝ) ^ (-210 : ℤ) := by
        unfold η; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have k3 : (2 : ℝ) ^ (-210 : ℤ) = 1 / 2 ^ 60 * (2 ^ (-149 : ℤ) / 2 * 1) := by norm_num
      rw [k3] at k2
      exact k2.trans (mul_le_mul_of_nonneg_left k1 (by norm_num))
    have e2 : |h * val p| ≤ (1 + 1 / 2 ^ 29) * (|h| * Q) := by
      have := abs_sub_abs_le_abs_sub (h * val p) (h * Q)
      rw [hvF] at this; linarith only [this, e1, e1']
    have hr : |val (halfF m x) * val p| ≤ 2 ^ (1023 : ℤ) := by
      rw [vX]
      refine (e2.trans (mul_le_mul_of_nonneg_left hs (by norm_num))).trans ?_
      exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (130 : ℤ) ≤ _)
    obtain ⟨fy, r⟩ := mulM_err m fX fp hr
    refine ⟨fy, ?_⟩
    have u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
    rw [vX, u2] at r
    change |val (mul64M m (halfF m x) p) - h * val p| ≤ _ at r
    have := abs_sub_le (val (mul64M m (halfF m x) p)) (h * val p) (h * Q)
    linarith only [this, r, e1, e2, hη, p0]

theorem BesOK.F_le {e : ℕ} {odd : Bool} {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {c : ℕ × ℕ} (ok : BesOK e odd.toNat T w ws S C c)
    {x : Binary32} (h : |F32.val x| ≤ wordAbs32 (T.toNat - 1)) :
    serF odd.toNat ((F32.val x / 2) ^ 2) ≤ 2 ^ 200 := by
  have h1 : (2 : ℝ) ≤ wordAbs32 (T.toNat - 1) := by rw [wq_cast]; exact_mod_cast ok.one
  have h2 := (ok.small (zero_le_two.trans h1) le_rfl).1
  have h3 := le_mul_of_one_le_left (serF_pos odd.toNat (sq_nonneg (wordAbs32 (T.toNat - 1) / 2))).le
    (one_le_pow₀ (by linarith only [h1] : 1 ≤ wordAbs32 (T.toNat - 1) / 2) (n := odd.toNat))
  rw [← sq_abs, abs_div, abs_two]
  refine (serF_mono _ (sq_nonneg _) (pow_le_pow_left₀ (by positivity)
    (by linarith only [h] : |F32.val x| / 2 ≤ wordAbs32 (T.toNat - 1) / 2) 2)).trans (h3.trans ?_)
  unfold besG at h2
  exact h2.trans (by norm_num)

/-- The relative error of the binary64 the program rounds, with `2^-e` of the rows. -/
noncomputable def besErr (e : ℕ) (v : ℝ) : ℝ := (14 + 9 / 4 * v) / 2 ^ 53 + 1 / 2 ^ e

/-- **The binary64 the program rounds**, below the overflow threshold, in any mode. -/
theorem besY_spec (m : Mode) (q fm odd : Bool) {e : ℕ} {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {c : ℕ × ℕ} (ok : BesOK e odd.toNat T w ws S C c)
    {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| ≤ wordAbs32 (T.toNat - 1))
    (h0 : odd = true → F32.val x ≠ 0) :
    Fin64 (besY m q fm odd w ws S x) ∧
      |val (besY m q fm odd w ws S x) - besG odd.toNat (F32.val x)| ≤
        besErr e |F32.val x| * |besG odd.toNat (F32.val x)| ∧ besErr e |F32.val x| ≤ 1 / 2 ^ 29 := by
  obtain ⟨hs, hB⟩ := ok.small (abs_nonneg _) h
  rw [← abs_besG] at hs
  obtain ⟨ft, vt⟩ := sq_exact m hx
  have hF := ok.F_le h
  rw [← vt] at hF
  set r := |F32.val x| / 2 with hr
  have r0 : 0 ≤ r := by positivity
  have er : (F32.val x / 2) ^ 2 = r ^ 2 := by rw [hr, div_pow, div_pow, sq_abs]
  have hQ : r ^ 2 ≤ 2 ^ 40 := hB.trans (by exact_mod_cast ok.hQ)
  have r1 : r ≤ 2 ^ 20 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hQ.trans_eq ?_)
    norm_num
  have t0 : 0 ≤ val (mul64M m (halfF m x) (halfF m x)) := by rw [vt]; exact sq_nonneg _
  have ht : val (mul64M m (halfF m x) (halfF m x)) ≤ 2 ^ 40 := by rw [vt, er]; exact hQ
  have hE0 : 0 ≤ (11 + 9 / 2 * r) / 2 ^ 53 + 1 / 2 ^ e := by positivity
  have hx2 : |F32.val x| = 2 * r := by rw [hr]; ring
  have he : (1 : ℝ) / 2 ^ e ≤ 1 / 2 ^ 30 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) ok.he)
  have hbe : besErr e |F32.val x| = (11 + 9 / 2 * r) / 2 ^ 53 + 1 / 2 ^ e + 3 / 2 ^ 53 := by
    rw [besErr, hx2]; ring
  have small : besErr e |F32.val x| ≤ 1 / 2 ^ 29 := by
    rw [hbe]; norm_num at r1 he ⊢; linarith only [r1, he]
  have key : Fin64 (polyF m q fm (wordOf x &&& 0x7fffffff#32) (mul64M m (halfF m x) (halfF m x)) w ws S) ∧
      |val (polyF m q fm (wordOf x &&& 0x7fffffff#32) (mul64M m (halfF m x) (halfF m x)) w ws S) -
        serF odd.toNat ((F32.val x / 2) ^ 2)| ≤
          ((11 + 9 / 2 * r) / 2 ^ 53 + 1 / 2 ^ e) * serF odd.toNat ((F32.val x / 2) ^ 2) := by
    have est := poly_est m q fm ft t0 ht hF ok.words ok.hlen (wordOf x &&& 0x7fffffff#32) S
    rw [vt, er] at est
    rw [er]
    by_cases hr : ∃ r ∈ S, (wordOf x &&& 0x7fffffff#32).toNat < r.1.toNat
    · obtain ⟨c', hB', hc'⟩ := row_pick hx [] S C ok.rows hr
      rw [List.append_nil] at hc'
      exact row_err r0 (by rw [← er]; exact hB') hc' est
    · rw [segN_none _ _ _ hr] at est
      exact row_err r0 hB ok.tail est
  have := besY_of m odd (E := (11 + 9 / 2 * r) / 2 ^ 53 + 1 / 2 ^ e) (by
      rw [hbe] at small; refine le_trans ?_ small; exact le_add_of_nonneg_right (by positivity))
    hx (hs.trans (by norm_num)) h0 key.1 key.2
  exact ⟨this.1, by rw [hbe]; exact this.2, small⟩

/-- **The programs keep their promise**, in terms of `besG`. -/
theorem besF_spec (q fm odd : Bool) {e : ℕ} {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {c : ℕ × ℕ}
    (ok : BesOK e odd.toNat T w ws S C c) {x : Binary32}
    (hx : F32.Fin32 x) :
    (|besG odd.toNat (F32.val x)| < 2 ^ 128 → F32.Fin32 (besF q fm odd T w ws S x) ∧
      |F32.val (besF q fm odd T w ws S x) - besG odd.toNat (F32.val x)| ≤
        2 ^ (0 : ℤ) * F32.ulp (besG odd.toNat (F32.val x))) ∧
    (2 ^ 128 ≤ |besG odd.toNat (F32.val x)| → besF q fm odd T w ws S x = infF odd (wordOf x)) := by
  have hT := ok.hT
  unfold besF
  rw [F32.ax_toNat]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < T.toNat
  · have hle := F32.word_lt_le32 hx hT.1 h1
    have hs := (ok.small (abs_nonneg _) hle).1
    rw [← abs_besG] at hs
    refine ⟨fun _ => ?_, fun h => absurd (h.trans hs) (by norm_num)⟩
    rw [ite_eq_left h1, zpow_zero, one_mul]
    by_cases h2 : odd = true ∧ wordOf x &&& 0x7fffffff#32 = 0#32
    · rw [ite_eq_left h2]
      have hz : F32.val x = 0 := by
        refine (F32.val_word_sign x hx).2.2.2 ?_
        rw [← F32.ax_toNat, h2.2]; rfl
      refine ⟨hx, ?_⟩
      have : besG odd.toNat (F32.val x) = 0 := by rw [h2.1, hz]; simp [besG]
      rw [this, hz, sub_zero, abs_zero]
      have := F32.ulp_ge 0
      rwa [abs_zero, mul_zero] at this
    · rw [ite_eq_right h2]
      obtain ⟨fy, ey, hE⟩ := besY_spec .nearest q fm odd ok hx hle fun ho hz => h2 ⟨ho, by
        apply BitVec.eq_of_toNat_eq
        rw [F32.ax_toNat, F32.word_zero hx hz]; rfl⟩
      generalize besY .nearest q fm odd w ws S x = y at *
      generalize besG odd.toNat (F32.val x) = G at *
      have h3 := abs_sub_abs_le_abs_sub (val y) G
      have h4 := abs_nonneg G
      replace ey := ey.trans (mul_le_mul_of_nonneg_right hE h4)
      refine F32.rndF_near.faithful fy ?_ (ey.trans ?_)
      · rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]
        linarith only [h3, h4, ey, hs]
      · rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
        linarith only [h4]
  · rw [ite_eq_right h1]
    have hf := F32.fin_ax hx
    rw [F32.ax_toNat] at hf
    rw [ite_eq_left hf]
    have hge : wordAbs32 T.toNat ≤ |F32.val x| := by
      obtain ⟨-, k2, k3⟩ := F32.word_cmp32 hx hT.1.le
      rcases Nat.lt_or_eq_of_le (not_lt.1 h1) with h' | h'
      · exact (k3 h').le
      · exact (k2 h'.symm).ge
    have := ok.big hge
    rw [← abs_besG] at this
    exact ⟨fun h => absurd this (not_le.2 h), fun _ => rfl⟩

/-- `∞` with the sign of `x`. -/
theorem infF_even (ux : BitVec 32) : infF false ux = inf32 := rfl

theorem infF_odd (x : Binary32) :
    infF true (wordOf x) = if ExecFloat.Binary.toNatBits x < 2 ^ 31 then inf32 else ninf32 := by
  unfold infF
  rw [ite_eq_left rfl, F32.sign_mask32 _ (F32.bits32_lt x)]
  split_ifs <;> rfl

/-- Past the finite numbers. -/
theorem besF_ends (q fm odd : Bool) {T : BitVec 32} (hT : T.toNat < 0x7f800000) (w : ℕ) (ws : List ℕ)
    (S : List (BitVec 32 × ℕ)) :
    besF q fm odd T w ws S inf32 = inf32 ∧
      besF q fm odd T w ws S ninf32 = (if odd then ninf32 else inf32) ∧
      ∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
        ExecFloat.Binary.isNaN (besF q fm odd T w ws S x) = true := by
  have e0 : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · have h1 : wordOf inf32 = 0x7f800000#32 := by decide
    have h2 : 0x7f800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold besF
    rw [h1, h2, ite_eq_right (by rw [e0]; omega), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    cases odd <;> decide
  · have h1 : wordOf ninf32 = 0xff800000#32 := by decide
    have h2 : 0xff800000#32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold besF
    rw [h1, h2, ite_eq_right (by rw [e0]; omega), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    cases odd <;> decide
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    unfold besF
    rw [ite_eq_right (by omega), ite_eq_right (by rw [e0]; omega),
      ite_eq_right (by intro h'; rw [h', e0] at h; omega)]
    exact F32.nan32_isNaN

/-- **`i0f` within an ulp.** -/
theorem i0_spec (name : String) (q fm : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {e : ℕ} {c : ℕ × ℕ} (ok : BesOK e 0 T w ws S C c) :
    I0Spec32 (IR.Fn1.mk name (besIR q fm false T w ws S)).run 0 := by
  rw [besIR_run]
  obtain ⟨e1, e2, e3⟩ := besF_ends q fm false ok.hT.2 w ws S
  have hp : ∀ v, |besG 0 v| = besG 0 v := fun v => abs_of_pos (by
    rw [besG, pow_zero, one_mul]; exact serF_pos 0 (sq_nonneg _))
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, e3, e1, e2⟩
  · rw [i0R_besG] at h ⊢
    exact (besF_spec q fm false ok hx).1 (by rw [Bool.toNat_false, hp]; exact h)
  · rw [i0R_besG] at h
    exact (besF_spec q fm false ok hx).2 (by rw [Bool.toNat_false, hp]; exact h)

/-- **`i1f` within an ulp.** -/
theorem i1_spec (name : String) (q fm : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {e : ℕ} {c : ℕ × ℕ} (ok : BesOK e 1 T w ws S C c) :
    I1Spec32 (IR.Fn1.mk name (besIR q fm true T w ws S)).run 0 := by
  rw [besIR_run]
  obtain ⟨e1, e2, e3⟩ := besF_ends q fm true ok.hT.2 w ws S
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, e3, e1, e2, fun x hx h0 => ?_⟩
  · rw [i1R_besG] at h ⊢
    exact (besF_spec q fm true ok hx).1 h
  · rw [i1R_besG] at h
    rw [(besF_spec q fm true ok hx).2 (h.trans (le_abs_self _)), infF_odd, ite_eq_left]
    by_contra hs
    have h1 := (F32.val_word_sign x hx).2.1 (not_lt.1 hs)
    have h2 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1] : F32.val x / 2 ≤ 0) (serF_pos 1 (sq_nonneg (F32.val x / 2))).le
    rw [besG, pow_one] at h
    exact absurd (h.trans h2) (by norm_num)
  · rw [i1R_besG] at h
    rw [(besF_spec q fm true ok hx).2 ((le_neg.1 h).trans (neg_le_abs _)), infF_odd, ite_eq_right]
    intro hs
    have h1 := (F32.val_word_sign x hx).1 hs
    have h2 := mul_nonneg (by linarith only [h1] : 0 ≤ F32.val x / 2) (serF_pos 1 (sq_nonneg (F32.val x / 2))).le
    rw [besG, pow_one] at h
    exact absurd (h2.trans h) (by norm_num)
  · have hz := F32.word_zero hx h0
    unfold besF
    rw [F32.ax_toNat, hz, ite_eq_left (by have := ok.hT.1; omega), ite_eq_left]
    refine ⟨rfl, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, hz]; rfl

end Mathri.Special.BesselI
