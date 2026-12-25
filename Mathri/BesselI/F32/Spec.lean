/-
`i0f` and `i1f` (`Mathri.BesselI.besF`) keep their promise within an ulp, given the checks `besOK` on the
coefficients, the rows and the overflow threshold: below it the binary64 the program rounds is within
`2^-29` of the function relatively (`besY_spec`) and at most the largest finite binary32, so one rounding is
faithful; from it on the function is at least `2^128`.
-/
module

public import Mathri.BesselI.F32.Err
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

namespace Mathri.BesselI

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordAbs32 wordOf inf32 ninf32)

set_option exponentiation.threshold 3000

/-- `wordAbs32` as a rational. -/
def wq (a : ℕ) : ℚ := ((2 ^ 23 + a % 2 ^ 23 : ℕ) : ℚ) * 2 ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150)

theorem wq_cast (a : ℕ) : wordAbs32 a = (wq a : ℝ) := by
  unfold wordAbs32 wq; push_cast; rfl

theorem wq_nonneg (a : ℕ) : 0 ≤ wq a := by unfold wq; positivity

/-- A row `(w, n)` with its witnesses `(m, T)`: `n + 1` terms suffice below the word `w`. -/
def rowOK (ν N : ℕ) (r : BitVec 32 × ℕ) (c : ℕ × ℕ) : Bool :=
  decide (2 ^ 23 ≤ r.1.toNat) && decide (r.2 ≤ N) && decide (wq r.1.toNat ^ 2 ≤ c.2) &&
    tailOK ν c.2 c.1 r.2

/-- The rows with their witnesses. -/
def rowsOK (ν N : ℕ) : List (BitVec 32 × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | r :: rs, c :: cs => rowOK ν N r c && rowsOK ν N rs cs
  | _ :: _, [] => false

/-- The checks of a program: `(m, B)` the witness of all the terms, up to `|x| ≤ B^(1/2)`. -/
structure BesOK (ν : ℕ) (T : BitVec 32) (w : ℕ) (ws : List ℕ) (S : List (BitVec 32 × ℕ))
    (C : List (ℕ × ℕ)) (m B : ℕ) : Prop where
  hT : 2 ^ 23 < T.toNat ∧ T.toNat < 0x7f800000
  hlen : ws.length ≤ 1000
  words : wordsOK ν 0 (w :: ws) = true
  rows : rowsOK ν ws.length S C = true
  tail : tailOK ν B m ws.length = true
  hB : wq (T.toNat - 1) ^ 2 ≤ B
  one : 1 ≤ wq (T.toNat - 1)
  lo : wq (T.toNat - 1) ^ ν * serQ ν (wq (T.toNat - 1) ^ 2) 0 ws.length ≤
    2 ^ 128 * (1 - 3 / 2 ^ 24) * (1 - 1 / 2 ^ 30)
  hi : 2 ^ 128 ≤ wq T.toNat ^ ν * serQ ν (wq T.toNat ^ 2) 0 ws.length

/-- `x^ν·serF ν x²`: `I₀` and `I₁`. -/
noncomputable def besG (ν : ℕ) (v : ℝ) : ℝ := v ^ ν * serF ν (v ^ 2)

theorem i0R_besG (v : ℝ) : i0R v = besG 0 v := by rw [i0R_eq, besG, pow_zero, one_mul]
theorem i1R_besG (v : ℝ) : i1R v = besG 1 v := by rw [i1R_eq, besG, pow_one]

theorem serF_pos (ν : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < serF ν t :=
  (bC_pos ν 0).trans_le ((bC_le_serS ν ht 0 0).trans (serS_le ν ht 0 0))

theorem abs_besG (ν : ℕ) (v : ℝ) : |besG ν v| = besG ν |v| := by
  unfold besG
  rw [abs_mul, abs_pow, sq_abs, abs_of_pos (serF_pos ν (sq_nonneg v))]

theorem besG_mono (ν : ℕ) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : besG ν a ≤ besG ν b :=
  mul_le_mul (pow_le_pow_left₀ ha h ν) (serF_mono ν (sq_nonneg a) (pow_le_pow_left₀ ha h 2))
    (serF_pos ν (sq_nonneg a)).le (pow_nonneg (ha.trans h) ν)

section

variable {ν : ℕ} {T : BitVec 32} {w : ℕ} {ws : List ℕ} {S : List (BitVec 32 × ℕ)}
  {C : List (ℕ × ℕ)} {m B : ℕ}

theorem BesOK.big (ok : BesOK ν T w ws S C m B) {a : ℝ} (h : wordAbs32 T.toNat ≤ a) :
    2 ^ 128 ≤ besG ν a := by
  have h0 := wq_nonneg T.toNat
  rw [wq_cast] at h
  have h0' : (0 : ℝ) ≤ (wq T.toNat : ℝ) := by exact_mod_cast h0
  refine le_trans ?_ (besG_mono ν h0' h)
  have h1 := (Rat.cast_le (K := ℝ)).2 ok.hi
  push_cast at h1
  rw [← serQ_cast] at h1
  push_cast at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (serS_le ν (sq_nonneg _) _ _) (pow_nonneg h0' ν))

theorem BesOK.small (ok : BesOK ν T w ws S C m B) {a : ℝ} (ha : 0 ≤ a)
    (h : a ≤ wordAbs32 (T.toNat - 1)) : besG ν a ≤ 2 ^ 128 * (1 - 3 / 2 ^ 24) ∧ a ^ 2 ≤ B := by
  rw [wq_cast] at h
  have hB := (Rat.cast_le (K := ℝ)).2 ok.hB
  have h1 := (Rat.cast_le (K := ℝ)).2 ok.lo
  push_cast at hB h1
  rw [← serQ_cast] at h1
  push_cast at h1
  have h0' : (0 : ℝ) ≤ (wq (T.toNat - 1) : ℝ) := ha.trans h
  refine ⟨(besG_mono ν ha h).trans ?_, (pow_le_pow_left₀ ha h 2).trans hB⟩
  have h2 := ser_tail ok.tail (sq_nonneg _) hB
  have h3 : (1 - 1 / 2 ^ 30) * serF ν ((wq (T.toNat - 1) : ℝ) ^ 2) ≤
      serS ν ((wq (T.toNat - 1) : ℝ) ^ 2) 0 ws.length := by linarith only [h2]
  have h4 := (mul_le_mul_of_nonneg_left h3 (pow_nonneg h0' ν)).trans h1
  unfold besG
  generalize (wq (T.toNat - 1) : ℝ) ^ ν = P at h4 ⊢
  generalize serF ν ((wq (T.toNat - 1) : ℝ) ^ 2) = Q at h4 ⊢
  have e : P * ((1 - 1 / 2 ^ 30) * Q) = (P * Q) * (1 - 1 / 2 ^ 30) := by ring
  rw [e] at h4
  exact le_of_mul_le_mul_right h4 (by norm_num)

end

/-- `n + 1` terms on a range where they suffice. -/
theorem row_err (fm : Bool) {ν : ℕ} {t : Binary64} (ft : Fin64 t) (t0 : 0 ≤ val t)
    (hF : serF ν (val t) ≤ 2 ^ 200) {w : ℕ} {ws : List ℕ} (hw : wordsOK ν 0 (w :: ws) = true)
    (hl : ws.length ≤ 1000) {B m : ℕ} (hB : val t ≤ B) (ht : tailOK ν B m ws.length = true) :
    Fin64 (hornF fm t w ws) ∧
      |val (hornF fm t w ws) - serF ν (val t)| ≤ 3 / 2 ^ 31 * serF ν (val t) := by
  obtain ⟨f, e⟩ := horn_err fm ft t0 hF ws w 0 hw hl
  refine ⟨f, ?_⟩
  have h1 := ser_tail ht t0 hB
  have h2 := serS_le ν t0 0 ws.length
  have hp := (bC_pos ν 0).le.trans (bC_le_serS ν t0 ws.length 0)
  have hn : ((ws.length + 1 : ℕ) : ℝ) * (1 / 2 ^ 49) ≤ 1 / 2 ^ 31 := by
    have : ((ws.length + 1 : ℕ) : ℝ) ≤ 1001 := by exact_mod_cast Nat.succ_le_succ hl
    linarith only [this]
  have h3 := e.trans (mul_le_mul_of_nonneg_right hn hp)
  have h4 := abs_sub_le (val (hornF fm t w ws)) (serS ν (val t) 0 ws.length) (serF ν (val t))
  rw [abs_sub_comm (serS ν (val t) 0 ws.length), 
    abs_of_nonneg (a := serF ν (val t) - serS ν (val t) 0 ws.length) (by linarith only [h2])] at h4
  linarith only [h1, h2, h3, h4]

/-- The polynomial the program chooses. -/
theorem seg_err (fm : Bool) {ν : ℕ} {x : Binary32} (hx : F32.Fin32 x) {t : Binary64} (ft : Fin64 t)
    (vt : val t = F32.val x ^ 2) (hF : serF ν (val t) ≤ 2 ^ 200) {w : ℕ} {ws : List ℕ}
    (hw : wordsOK ν 0 (w :: ws) = true) (hl : ws.length ≤ 1000) {B m : ℕ} (hB : val t ≤ B)
    (ht : tailOK ν B m ws.length = true) :
    ∀ (S : List (BitVec 32 × ℕ)) (C : List (ℕ × ℕ)), rowsOK ν ws.length S C = true →
      Fin64 (segF fm (wordOf x &&& 0x7fffffff#32) t w ws S) ∧
        |val (segF fm (wordOf x &&& 0x7fffffff#32) t w ws S) - serF ν (val t)| ≤
          3 / 2 ^ 31 * serF ν (val t)
  | [], _, _ => row_err fm ft (by rw [vt]; exact sq_nonneg _) hF hw hl hB ht
  | r :: rs, [], h => absurd h (by simp [rowsOK])
  | r :: rs, c :: cs, h => by
    rw [rowsOK, Bool.and_eq_true] at h
    rw [segF]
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
      refine row_err fm ft (by rw [vt]; exact sq_nonneg _) hF ?_ (by omega) (B := c.2) (m := c.1) ?_
        (by rw [hlt]; exact k4)
      · have := wordsOK_take (r.2 + 1) hw
        rwa [List.take_succ_cons] at this
      · rw [vt, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) h2.le 2).trans h3
    · exact seg_err fm hx ft vt hF hw hl hB ht rs cs h.2

/-- `x²` in binary64, exact. -/
theorem sq_exact {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (extF x * extF x) ∧ val (extF x * extF x) = F32.val x ^ 2 := by
  obtain ⟨f, v⟩ := ext_spec hx
  have hb := F32.abs_val_lt x hx
  have hf : Fin64 (extF x * extF x) := by
    refine mul_fin f f ?_
    rw [v, abs_mul]
    have h1 := mul_le_mul hb.le hb.le (abs_nonneg _) (by positivity)
    refine h1.trans ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨hf, ?_⟩
  obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
  rw [mul_val hf, v]
  have e2 : F32.val x * F32.val x = ((n * n : ℤ) : ℝ) * 2 ^ (e + e) := by
    rw [hv, zpow_add₀ (by norm_num)]; push_cast; ring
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

/-- **The binary64 the program rounds**, below the overflow threshold. -/
theorem besY_spec (fm odd : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ} {S : List (BitVec 32 × ℕ)}
    {C : List (ℕ × ℕ)} {m B : ℕ} (ok : BesOK odd.toNat T w ws S C m B) {x : Binary32}
    (hx : F32.Fin32 x) (h : |F32.val x| ≤ wordAbs32 (T.toNat - 1))
    (h0 : odd = true → F32.val x ≠ 0) :
    Fin64 (besY fm odd w ws S x) ∧
      |val (besY fm odd w ws S x) - besG odd.toNat (F32.val x)| ≤
        1 / 2 ^ 29 * |besG odd.toNat (F32.val x)| := by
  obtain ⟨hs, hB⟩ := ok.small (abs_nonneg _) h
  rw [sq_abs] at hB
  obtain ⟨ft, vt⟩ := sq_exact hx
  have hF : serF odd.toNat (val (extF x * extF x)) ≤ 2 ^ 200 := by
    have h1 : (1 : ℝ) ≤ wordAbs32 (T.toNat - 1) := by rw [wq_cast]; exact_mod_cast ok.one
    have h2 := (ok.small (zero_le_one.trans h1) le_rfl).1
    have h3 := le_mul_of_one_le_left (serF_pos odd.toNat (sq_nonneg (wordAbs32 (T.toNat - 1)))).le
      (one_le_pow₀ h1 (n := odd.toNat))
    rw [vt, ← sq_abs]
    refine (serF_mono _ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) h 2)).trans (h3.trans ?_)
    unfold besG at h2
    exact h2.trans (by norm_num)
  obtain ⟨fp, ep⟩ := seg_err fm hx ft vt hF ok.words ok.hlen (by rw [vt]; exact hB) ok.tail S C
    ok.rows
  have hF0 := serF_pos odd.toNat (sq_nonneg (F32.val x))
  unfold besY besG at *
  dsimp only
  generalize segF fm (wordOf x &&& 0x7fffffff#32) (extF x * extF x) w ws S = p at *
  rw [vt] at ep
  cases odd with
  | false =>
    rw [Bool.toNat_false] at hF0 ep ⊢
    rw [ite_eq_right (by decide), pow_zero, one_mul, abs_of_pos hF0]
    exact ⟨fp, ep.trans (by linarith only [hF0])⟩
  | true =>
    rw [ite_eq_left rfl]
    obtain ⟨fX, vX⟩ := ext_spec hx
    have hc : 1 / 2 ≤ serF 1 (F32.val x ^ 2) := by
      refine le_trans (le_of_eq ?_) ((bC_le_serS 1 (sq_nonneg _) 0 0).trans (serS_le 1 (sq_nonneg _) 0 0))
      unfold bC bD; norm_num
    simp only [Bool.toNat_true, pow_one] at *
    have hv := abs_val_ge hx (h0 trivial)
    have hvF : |F32.val x * serF 1 (F32.val x ^ 2)| = |F32.val x| * serF 1 (F32.val x ^ 2) := by
      rw [abs_mul, abs_of_pos hF0]
    have e1 : |F32.val x * val p - F32.val x * serF 1 (F32.val x ^ 2)| ≤
        3 / 2 ^ 31 * (|F32.val x| * serF 1 (F32.val x ^ 2)) := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul_of_nonneg_left ep (abs_nonneg (F32.val x))
      linarith only [this]
    have hη : η ≤ 1 / 2 ^ 60 * (|F32.val x| * serF 1 (F32.val x ^ 2)) := by
      have k1 : (2 : ℝ) ^ (-149 : ℤ) * (1 / 2) ≤ |F32.val x| * serF 1 (F32.val x ^ 2) :=
        mul_le_mul hv hc (by norm_num) (abs_nonneg _)
      have k2 : η ≤ (2 : ℝ) ^ (-210 : ℤ) := by
        unfold η; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have k3 : (2 : ℝ) ^ (-210 : ℤ) = 1 / 2 ^ 60 * (2 ^ (-149 : ℤ) * (1 / 2)) := by norm_num
      rw [k3] at k2
      exact k2.trans (mul_le_mul_of_nonneg_left k1 (by norm_num))
    rw [hvF]
    have p0 : 0 < |F32.val x| * serF 1 (F32.val x ^ 2) := mul_pos (abs_pos.2 (h0 trivial)) hF0
    have e2 : |F32.val x * val p| ≤ 2 * (|F32.val x| * serF 1 (F32.val x ^ 2)) := by
      have := abs_sub_abs_le_abs_sub (F32.val x * val p) (F32.val x * serF 1 (F32.val x ^ 2))
      rw [hvF] at this; linarith only [this, e1, p0]
    have fy : Fin64 (extF x * p) := by
      refine mul_fin fX fp ?_
      rw [vX]
      rw [sq_abs] at hs
      refine (e2.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
      exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (130 : ℤ) ≤ _)
    refine ⟨fy, ?_⟩
    rw [mul_val fy, vX]
    have r := roundAt_err (F32.val x * val p)
    rw [u_eq] at r
    have := abs_sub_le (Model.roundAt fmt (F32.val x * val p)) (F32.val x * val p)
      (F32.val x * serF 1 (F32.val x ^ 2))
    linarith only [this, r, e1, e2, hη, p0]

/-- **The programs keep their promise**, in terms of `besG`. -/
theorem besF_spec (fm odd : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ} {S : List (BitVec 32 × ℕ)}
    {C : List (ℕ × ℕ)} {m B : ℕ} (ok : BesOK odd.toNat T w ws S C m B) {x : Binary32}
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
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {m B : ℕ} (ok : BesOK 0 T w ws S C m B) :
    I0Spec32 (IR.Fn1.mk name (besIR fm false T w ws S)).run 0 := by
  rw [besIR_run]
  obtain ⟨e1, e2, e3⟩ := besF_ends fm false ok.hT.2 w ws S
  have hp : ∀ v, |besG 0 v| = besG 0 v := fun v => abs_of_pos (by
    rw [besG, pow_zero, one_mul]; exact serF_pos 0 (sq_nonneg v))
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, e3, e1, e2⟩
  · rw [i0R_besG] at h ⊢
    exact (besF_spec fm false ok hx).1 (by rw [Bool.toNat_false, hp]; exact h)
  · rw [i0R_besG] at h
    exact (besF_spec fm false ok hx).2 (by rw [Bool.toNat_false, hp]; exact h)

/-- **`i1f` within an ulp.** -/
theorem i1_spec (name : String) (fm : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {m B : ℕ} (ok : BesOK 1 T w ws S C m B) :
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
    have h2 := mul_nonpos_of_nonpos_of_nonneg h1 (serF_pos 1 (sq_nonneg (F32.val x))).le
    rw [besG, pow_one] at h
    exact absurd (h.trans h2) (by norm_num)
  · rw [i1R_besG] at h
    rw [(besF_spec fm true ok hx).2 ((le_neg.1 h).trans (neg_le_abs _)), infF_odd, ite_eq_right]
    intro hs
    have h1 := (F32.val_word_sign x hx).1 hs
    have h2 := mul_nonneg h1 (serF_pos 1 (sq_nonneg (F32.val x))).le
    rw [besG, pow_one] at h
    exact absurd (h2.trans h) (by norm_num)
  · have hz := F32.word_zero hx h0
    unfold besF
    rw [F32.ax_toNat, hz, ite_eq_left (by have := ok.hT.1; omega), ite_eq_left]
    refine ⟨rfl, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, hz]; rfl

end Mathri.BesselI
