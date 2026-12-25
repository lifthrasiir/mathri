/-
`i0f` and `i1f` (`Mathri.Special.BesselI.besF`) keep their promise within an ulp, given the checks `besOK` on the
coefficients, the rows and the overflow threshold: below it the binary64 the program rounds is within
`(D + 9)·2^-56` of the function relatively (`besY_spec`) and at most the largest finite binary32, so one rounding is
faithful; from it on the function is at least `2^128`.
-/
module

public import Mathri.Special.BesselI.F32.Err
import Mathri.F32.LastRnd
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Ends
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathri.F64.Err
public import Mathri.F32.Cmp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.Special.BesselI

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordAbs32 wordOf inf32 ninf32)

set_option exponentiation.threshold 3000

/-- `wordAbs32` as a rational. -/
def wq (a : ℕ) : ℚ := ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℚ) * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150)

theorem wq_cast (a : ℕ) : wordAbs32 a = (wq a : ℝ) := by
  unfold wordAbs32 wq; push_cast; rfl

theorem wq_nonneg (a : ℕ) : 0 ≤ wq a := by unfold wq; positivity

/-- `n + 1` terms on `t ≤ B`, against the term `m`: within `D·2^-56` of the series. -/
def termsOK (e ν D n : ℕ) (c : ℕ × ℕ) : Bool :=
  tailOK e ν c.2 c.1 n && decide (e ≤ 56) && decide ((n + 1) * 17 + 2 ^ (56 - e) ≤ D)

/-- A row `(w, n)` with its witness `(m, B)`: `n + 1` terms suffice below the word `w`. -/
def rowOK (e ν D N : ℕ) (r : BitVec 32 × ℕ) (c : ℕ × ℕ) : Bool :=
  decide (2 ^ 23 ≤ r.1.toNat) && decide (r.2 ≤ N) && decide ((wq r.1.toNat / 2) ^ 2 ≤ c.2) &&
    termsOK e ν D r.2 c

/-- The rows with their witnesses. -/
def rowsOK (e ν D N : ℕ) : List (BitVec 32 × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | r :: rs, c :: cs => rowOK e ν D N r c && rowsOK e ν D N rs cs
  | _ :: _, [] => false

/-- The checks of a program: `c = (m, B)` the witness of all the terms, up to `(|x|/2)² ≤ B`. -/
structure BesOK (e ν D : ℕ) (T : BitVec 32) (w : ℕ) (ws : List ℕ) (S : List (BitVec 32 × ℕ))
    (C : List (ℕ × ℕ)) (c : ℕ × ℕ) : Prop where
  hT : 2 ^ 23 < T.toNat ∧ T.toNat < 0x7f800000
  hD : D ≤ 2 ^ 27 - 9
  hlen : ws.length ≤ 1000
  words : wordsOK ν 0 (w :: ws) = true
  rows : rowsOK e ν D ws.length S C = true
  tail : termsOK e ν D ws.length c = true
  hB : (wq (T.toNat - 1) / 2) ^ 2 ≤ c.2
  one : 2 ≤ wq (T.toNat - 1)
  lo : (wq (T.toNat - 1) / 2) ^ ν * serQ ν ((wq (T.toNat - 1) / 2) ^ 2) 0 ws.length ≤
    2 ^ 128 * (1 - 3 / 2 ^ 24) * (1 - 1 / 2 ^ e)
  hi : 2 ^ 128 ≤ (wq T.toNat / 2) ^ ν * serQ ν ((wq T.toNat / 2) ^ 2) 0 ws.length
  he : 1 ≤ e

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

variable {e ν D : ℕ} {T : BitVec 32} {w : ℕ} {ws : List ℕ} {S : List (BitVec 32 × ℕ)}
  {C : List (ℕ × ℕ)} {c : ℕ × ℕ}

theorem BesOK.big (ok : BesOK e ν D T w ws S C c) {a : ℝ} (h : wordAbs32 T.toNat ≤ a) :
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

theorem BesOK.small (ok : BesOK e ν D T w ws S C c) {a : ℝ} (ha : 0 ≤ a)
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
  have ht := ok.tail
  simp only [termsOK, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h2 := ser_tail ht.1.1 (sq_nonneg _) hB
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
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) ok.he)
  linarith only [this]

end

/-- `n + 1` terms on a range where they suffice. -/
theorem row_err (fm : Bool) {e ν D : ℕ} {t : Binary64} (ft : Fin64 t) (t0 : 0 ≤ val t)
    (hF : serF ν (val t) ≤ 2 ^ 200) {w : ℕ} {ws : List ℕ} (hw : wordsOK ν 0 (w :: ws) = true)
    (hl : ws.length ≤ 1000) {c : ℕ × ℕ} (hB : val t ≤ c.2) (ht : termsOK e ν D ws.length c = true) :
    Fin64 (hornF fm t w ws) ∧
      |val (hornF fm t w ws) - serF ν (val t)| ≤ D / 2 ^ 56 * serF ν (val t) := by
  simp only [termsOK, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨ht, he⟩, hD⟩ := ht
  obtain ⟨f, eh⟩ := horn_err fm ft t0 hF ws w 0 hw hl
  refine ⟨f, ?_⟩
  have h1 := ser_tail ht t0 hB
  have h2 := serS_le ν t0 0 ws.length
  have hn0 : (0 : ℝ) ≤ ((ws.length + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) := by positivity
  have h3 := eh.trans (mul_le_mul_of_nonneg_left h2 hn0)
  have h4 := abs_sub_le (val (hornF fm t w ws)) (serS ν (val t) 0 ws.length) (serF ν (val t))
  rw [abs_sub_comm (serS ν (val t) 0 ws.length),
    abs_of_nonneg (a := serF ν (val t) - serS ν (val t) 0 ws.length) (by linarith only [h2])] at h4
  have hD' : ((ws.length + 1 : ℕ) : ℝ) * 17 + 2 ^ (56 - e) ≤ D := by exact_mod_cast hD
  have e2 : (1 : ℝ) / 2 ^ e = 2 ^ (56 - e) / 2 ^ 56 := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]; congr 1; omega
  rw [e2] at h1
  have h5 := mul_le_mul_of_nonneg_right hD' (serF_pos ν t0).le
  have h6 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 56)
  linarith only [h1, h3, h4, h6]

/-- The polynomial the program chooses, in one of the first rows `S`. -/
theorem seg_err (fm : Bool) {e ν D : ℕ} {x : Binary32} (hx : F32.Fin32 x) {t : Binary64}
    (ft : Fin64 t) (vt : val t = (F32.val x / 2) ^ 2) (hF : serF ν (val t) ≤ 2 ^ 200) {w : ℕ}
    {ws : List ℕ} (hw : wordsOK ν 0 (w :: ws) = true) (hl : ws.length ≤ 1000)
    (S' : List (BitVec 32 × ℕ)) :
    ∀ (S : List (BitVec 32 × ℕ)) (C : List (ℕ × ℕ)), rowsOK e ν D ws.length S C = true →
      (∃ r ∈ S, (wordOf x &&& 0x7fffffff#32).toNat < r.1.toNat) →
      Fin64 (segF fm (wordOf x &&& 0x7fffffff#32) t w ws (S ++ S')) ∧
        |val (segF fm (wordOf x &&& 0x7fffffff#32) t w ws (S ++ S')) - serF ν (val t)| ≤
          D / 2 ^ 56 * serF ν (val t)
  | [], _, _, h => by obtain ⟨r, hr, -⟩ := h; exact absurd hr (by simp)
  | r :: rs, [], h, _ => absurd h (by simp [rowsOK])
  | r :: rs, c :: cs, h, hh => by
    rw [rowsOK, Bool.and_eq_true] at h
    rw [List.cons_append, segF]
    split_ifs with hr
    · have h1 := h.1
      simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h1
      have hlt : (ws.take r.2).length = r.2 := by rw [List.length_take]; omega
      rw [F32.ax_toNat] at hr
      have h2 := (F32.word_cmp32 hx k1).1 hr
      rw [wq_cast] at h2
      have h3 := (Rat.cast_le (K := ℝ)).2 k3
      push_cast at h3
      refine row_err fm ft (by rw [vt]; exact sq_nonneg _) hF ?_ (by omega) (c := c) ?_
        (by rw [hlt]; exact k4)
      · have := wordsOK_take (r.2 + 1) hw
        rwa [List.take_succ_cons] at this
      · rw [vt, ← sq_abs, abs_div, abs_two]
        have h2' : |F32.val x| / 2 ≤ (wq r.1.toNat : ℝ) / 2 := by linarith only [h2]
        exact (pow_le_pow_left₀ (by positivity) h2' 2).trans h3
    · refine seg_err fm hx ft vt hF hw hl S' rs cs h.2 ?_
      obtain ⟨r', hr', hr2⟩ := hh
      rcases List.mem_cons.1 hr' with h' | h'
      · exact absurd (h' ▸ hr2) hr
      · exact ⟨r', h', hr2⟩

/-- With no row, all the terms. -/
theorem segF_none (fm : Bool) (ax : BitVec 32) (t : Binary64) (w : ℕ) (ws : List ℕ) :
    ∀ S : List (BitVec 32 × ℕ), (¬ ∃ r ∈ S, ax.toNat < r.1.toNat) →
      segF fm ax t w ws S = hornF fm t w ws
  | [], _ => rfl
  | r :: rs, h => by
    rw [segF, ite_eq_right fun h' => h ⟨r, by simp, h'⟩]
    exact segF_none fm ax t w ws rs fun ⟨r', h1, h2⟩ => h ⟨r', by simp [h1], h2⟩

/-- `x/2` in binary64, exact. -/
theorem half_exact {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (halfF x) ∧ val (halfF x) = F32.val x / 2 := by
  obtain ⟨f, v⟩ := ext_spec hx
  obtain ⟨fh, vh⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have hb := F32.abs_val_lt x hx
  have hf : Fin64 (halfF x) := by
    refine mul_fin f fh ?_
    rw [v, vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h0 := abs_nonneg (F32.val x)
    norm_num at hb this ⊢
    linarith only [hb, this, h0]
  refine ⟨hf, ?_⟩
  obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
  have e2 : F32.val x * (1 / 2) = (n : ℝ) * 2 ^ (e - 1) := by
    rw [hv, zpow_sub_one₀ (by norm_num)]; ring
  unfold halfF at hf ⊢
  rw [mul_val hf, v, vh, roundAt_of_onGrid (by
    rw [e2]; exact onGrid_of_int _ _ (hn.trans (by norm_num)) (by omega))]
  ring

/-- `(x/2)²` in binary64, exact. -/
theorem sq_exact {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (halfF x * halfF x) ∧ val (halfF x * halfF x) = (F32.val x / 2) ^ 2 := by
  obtain ⟨f, v⟩ := half_exact hx
  have hb : |F32.val x / 2| ≤ (2 : ℝ) ^ (128 : ℤ) := by
    have h0 := abs_nonneg (F32.val x)
    have := F32.abs_val_lt x hx
    rw [abs_div, abs_two]; norm_num at this ⊢; linarith only [this, h0]
  have hf : Fin64 (halfF x * halfF x) := by
    refine mul_fin f f ?_
    rw [v, abs_mul]
    refine (mul_le_mul hb hb (abs_nonneg _) (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨hf, ?_⟩
  obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
  rw [mul_val hf, v]
  have e2 : F32.val x / 2 * (F32.val x / 2) = ((n * n : ℤ) : ℝ) * 2 ^ (e - 1 + (e - 1)) := by
    rw [hv, zpow_add₀ (by norm_num), zpow_sub_one₀ (by norm_num)]; push_cast; ring
  have hnn : |n * n| < 2 ^ 53 := by
    rw [abs_mul]
    calc |n| * |n| ≤ 2 ^ 24 * 2 ^ 24 := mul_le_mul hn.le hn.le (abs_nonneg _) (by norm_num)
      _ < 2 ^ 53 := by norm_num
  rw [roundAt_of_onGrid (by rw [e2]; exact onGrid_of_int _ _ hnn (by omega)), sq]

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
theorem besY_of (odd : Bool) {D : ℕ} (hD : D ≤ 2 ^ 27 - 9) {x : Binary32} (hx : F32.Fin32 x)
    (hs : |besG odd.toNat (F32.val x)| ≤ 2 ^ 128) (h0 : odd = true → F32.val x ≠ 0) {p : Binary64}
    (fp : Fin64 p) (ep : |val p - serF odd.toNat ((F32.val x / 2) ^ 2)| ≤
      D / 2 ^ 56 * serF odd.toNat ((F32.val x / 2) ^ 2)) :
    Fin64 (if odd then halfF x * p else p) ∧
      |val (if odd then halfF x * p else p) - besG odd.toNat (F32.val x)| ≤
        (D + 9) / 2 ^ 56 * |besG odd.toNat (F32.val x)| := by
  have hF0 := serF_pos odd.toNat (sq_nonneg (F32.val x / 2))
  have hD' : (D : ℝ) ≤ 2 ^ 27 := by exact_mod_cast hD.trans (by norm_num)
  unfold besG at *
  cases odd with
  | false =>
    rw [Bool.toNat_false] at hF0 ep ⊢
    rw [ite_eq_right (by decide), pow_zero, one_mul, abs_of_pos hF0]
    exact ⟨fp, ep.trans (by linarith only [hF0])⟩
  | true =>
    rw [ite_eq_left rfl]
    obtain ⟨fX, vX⟩ := half_exact hx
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
    have e1 : |h * val p - h * Q| ≤ D / 2 ^ 56 * (|h| * Q) := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul_of_nonneg_left ep hv0.le
      linarith only [this]
    have e1' : (D : ℝ) / 2 ^ 56 * (|h| * Q) ≤ 1 / 2 ^ 29 * (|h| * Q) :=
      mul_le_mul_of_nonneg_right (by linarith only [hD']) p0.le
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
    have fy : Fin64 (halfF x * p) := by
      refine mul_fin fX fp ?_
      rw [vX]
      refine (e2.trans (mul_le_mul_of_nonneg_left hs (by norm_num))).trans ?_
      exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (130 : ℤ) ≤ _)
    refine ⟨fy, ?_⟩
    rw [mul_val fy, vX]
    have r := roundAt_err (h * val p)
    rw [u_eq] at r
    have := abs_sub_le (Model.roundAt fmt (h * val p)) (h * val p) (h * Q)
    linarith only [this, r, e1, e2, hη, p0]

theorem BesOK.F_le {e : ℕ} {odd : Bool} {D : ℕ} {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {c : ℕ × ℕ} (ok : BesOK e odd.toNat D T w ws S C c)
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

/-- **The binary64 the program rounds**, below the overflow threshold. -/
theorem besY_spec (fm odd : Bool) {e D : ℕ} {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {c : ℕ × ℕ} (ok : BesOK e odd.toNat D T w ws S C c)
    {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| ≤ wordAbs32 (T.toNat - 1))
    (h0 : odd = true → F32.val x ≠ 0) :
    Fin64 (besY fm odd w ws S x) ∧
      |val (besY fm odd w ws S x) - besG odd.toNat (F32.val x)| ≤
        (D + 9) / 2 ^ 56 * |besG odd.toNat (F32.val x)| := by
  obtain ⟨hs, hB⟩ := ok.small (abs_nonneg _) h
  rw [div_pow, sq_abs, ← div_pow] at hB
  rw [← abs_besG] at hs
  obtain ⟨ft, vt⟩ := sq_exact hx
  have hF := ok.F_le h
  rw [← vt] at hF
  have key : Fin64 (segF fm (wordOf x &&& 0x7fffffff#32) (halfF x * halfF x) w ws S) ∧
      |val (segF fm (wordOf x &&& 0x7fffffff#32) (halfF x * halfF x) w ws S) -
        serF odd.toNat ((F32.val x / 2) ^ 2)| ≤
          D / 2 ^ 56 * serF odd.toNat ((F32.val x / 2) ^ 2) := by
    rw [← vt]
    by_cases hr : ∃ r ∈ S, (wordOf x &&& 0x7fffffff#32).toNat < r.1.toNat
    · have := seg_err fm hx ft vt hF ok.words ok.hlen [] S C ok.rows hr
      rwa [List.append_nil] at this
    · rw [segF_none _ _ _ _ _ _ hr]
      exact row_err fm ft (by rw [vt]; exact sq_nonneg _) hF ok.words ok.hlen (by rw [vt]; exact hB)
        ok.tail
  exact besY_of odd ok.hD hx (hs.trans (by norm_num)) h0 key.1 key.2

/-- **The programs keep their promise**, in terms of `besG`. -/
theorem besF_spec (fm odd : Bool) {e D : ℕ} {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {c : ℕ × ℕ} (ok : BesOK e odd.toNat D T w ws S C c) {x : Binary32}
    (hx : F32.Fin32 x) :
    (|besG odd.toNat (F32.val x)| < 2 ^ 128 → F32.Fin32 (besF fm odd T w ws S x) ∧
      |F32.val (besF fm odd T w ws S x) - besG odd.toNat (F32.val x)| ≤
        2 ^ (0 : ℤ) * F32.ulp (besG odd.toNat (F32.val x))) ∧
    (2 ^ 128 ≤ |besG odd.toNat (F32.val x)| → besF fm odd T w ws S x = infF odd (wordOf x)) := by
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
      obtain ⟨fy, ey⟩ := besY_spec fm odd ok hx hle fun ho hz => h2 ⟨ho, by
        apply BitVec.eq_of_toNat_eq
        rw [F32.ax_toNat, F32.word_zero hx hz]; rfl⟩
      generalize besY fm odd w ws S x = y at *
      generalize besG odd.toNat (F32.val x) = G at *
      have h3 := abs_sub_abs_le_abs_sub (val y) G
      have h4 := abs_nonneg G
      have h5 : (D : ℝ) + 9 ≤ 2 ^ 27 := by
        have := ok.hD; exact_mod_cast (by omega : D + 9 ≤ 2 ^ 27)
      replace ey := ey.trans (mul_le_mul_of_nonneg_right
        (by linarith only [h5] : ((D : ℝ) + 9) / 2 ^ 56 ≤ 1 / 2 ^ 29) h4)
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
theorem besF_ends (fm odd : Bool) {T : BitVec 32} (hT : T.toNat < 0x7f800000) (w : ℕ) (ws : List ℕ)
    (S : List (BitVec 32 × ℕ)) :
    besF fm odd T w ws S inf32 = inf32 ∧
      besF fm odd T w ws S ninf32 = (if odd then ninf32 else inf32) ∧
      ∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
        ExecFloat.Binary.isNaN (besF fm odd T w ws S x) = true := by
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
theorem i0_spec (name : String) (fm : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {e D : ℕ} {c : ℕ × ℕ} (ok : BesOK e 0 D T w ws S C c) :
    I0Spec32 (IR.Fn1.mk name (besIR fm false T w ws S)).run 0 := by
  rw [besIR_run]
  obtain ⟨e1, e2, e3⟩ := besF_ends fm false ok.hT.2 w ws S
  have hp : ∀ v, |besG 0 v| = besG 0 v := fun v => abs_of_pos (by
    rw [besG, pow_zero, one_mul]; exact serF_pos 0 (sq_nonneg _))
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, e3, e1, e2⟩
  · rw [i0R_besG] at h ⊢
    exact (besF_spec fm false ok hx).1 (by rw [Bool.toNat_false, hp]; exact h)
  · rw [i0R_besG] at h
    exact (besF_spec fm false ok hx).2 (by rw [Bool.toNat_false, hp]; exact h)

/-- **`i1f` within an ulp.** -/
theorem i1_spec (name : String) (fm : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {e D : ℕ} {c : ℕ × ℕ} (ok : BesOK e 1 D T w ws S C c) :
    I1Spec32 (IR.Fn1.mk name (besIR fm true T w ws S)).run 0 := by
  rw [besIR_run]
  obtain ⟨e1, e2, e3⟩ := besF_ends fm true ok.hT.2 w ws S
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, e3, e1, e2, fun x hx h0 => ?_⟩
  · rw [i1R_besG] at h ⊢
    exact (besF_spec fm true ok hx).1 h
  · rw [i1R_besG] at h
    rw [(besF_spec fm true ok hx).2 (h.trans (le_abs_self _)), infF_odd, ite_eq_left]
    by_contra hs
    have h1 := (F32.val_word_sign x hx).2.1 (not_lt.1 hs)
    have h2 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1] : F32.val x / 2 ≤ 0) (serF_pos 1 (sq_nonneg (F32.val x / 2))).le
    rw [besG, pow_one] at h
    exact absurd (h.trans h2) (by norm_num)
  · rw [i1R_besG] at h
    rw [(besF_spec fm true ok hx).2 ((le_neg.1 h).trans (neg_le_abs _)), infF_odd, ite_eq_right]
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
