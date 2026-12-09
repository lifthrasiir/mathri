/-
The slow path of the `hypotf` kernel (`Mathri.Hypot.F32.CR.Kernel`): the exact steps.

- `f2s`: the error term of Fast2Sum, `small - (s - big) = big + small - s`, exactly, when `small` is
  nonnegative and at most `big` (or `big` is zero);
- `mm_exact`: `m·m - s = m² - s`, exactly, for a 25-bit `m` within an eighth of `√s`;
- `sign_test`: the two word tests on `RN(v)` read off the sign of `v`, when `v` is zero or at least
  `2^-300` in magnitude;
- `f2s_choice`: comparing the words of `P` and `Q` picks the larger as `big`;
- `mid_close`: the midpoint `m`, within `2^-50·r` of `r = RN(√s)`, is within `√s/8` of `√s`.
-/
import Mathri.F64.Cvt
import Mathri.F64.EFT
import Mathri.F64.Scale

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem onGrid_two_mul {v : ℝ} (h : OnGrid v) : OnGrid (2 * v) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨m, e + 1, by rw [zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩

theorem sterbenz {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h1 : u ≤ 2 * v) (h2 : v ≤ 2 * u) :
    Model.roundAt fmt (u - v) = u - v :=
  Model.roundAt_sub_eq_of_sterbenz fmt ((onGrid_iff _).2 hu) ((onGrid_iff _).2 hv) h1 h2

set_option maxRecDepth 8000 in
theorem pow1000 : (2 : ℝ) ^ (1001 : ℤ) = 2 * 2 ^ (1000 : ℤ) ∧
    4 * (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) ∧ OnGrid ((2 : ℝ) ^ (1001 : ℤ)) := by
  refine ⟨by rw [show (1001 : ℤ) = 1000 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring, ?_, ?_⟩
  · rw [show (1023 : ℤ) = 1000 + 23 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  · simpa using onGrid_of_int 1 1001 (by norm_num) (by norm_num)

set_option maxRecDepth 8000 in
/-- **Fast2Sum**, the error term: `small - (s - big)` with `s = RN(big + small)`. -/
theorem f2s {big small s : Binary64} (fb : Fin64 big) (fsm : Fin64 small) (fs : Fin64 s)
    (hs : val s = Model.roundAt fmt (val big + val small)) (h0 : 0 ≤ val small)
    (hle : val small ≤ val big ∨ val big = 0)
    (hB : val big ≤ 2 ^ (1000 : ℤ)) (hS : val small ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (small - (s - big)) ∧ val (small - (s - big)) = val big + val small - val s := by
  obtain ⟨e1, e2, g1⟩ := pow1000
  have T0 := two_zpow_pos (1000 : ℤ)
  generalize (2 : ℝ) ^ (1000 : ℤ) = T at hB hS e1 e2 T0
  have gb := onGrid_val fb
  have gs := onGrid_val fsm
  have hb0 : 0 ≤ val big := by
    rcases hle with h | h
    · exact h0.trans h
    · exact h.ge
  have hsb : val big ≤ val s :=
    calc val big = Model.roundAt fmt (val big) := (roundAt_of_onGrid gb).symm
      _ ≤ Model.roundAt fmt (val big + val small) := Model.roundAt_mono fmt (by linarith only [h0])
      _ = val s := hs.symm
  have hsu : val s ≤ 2 ^ (1001 : ℤ) :=
    calc val s = Model.roundAt fmt (val big + val small) := hs
      _ ≤ Model.roundAt fmt (2 ^ (1001 : ℤ)) := Model.roundAt_mono fmt (by
          rw [e1]; linarith only [hB, hS])
      _ = 2 ^ (1001 : ℤ) := roundAt_of_onGrid g1
  have hd1 : Model.roundAt fmt (val s - val big) = val s - val big := by
    rcases hle with hle | hz
    · refine sterbenz (onGrid_val fs) gb ?_ (by linarith only [hsb, hb0])
      calc val s = Model.roundAt fmt (val big + val small) := hs
        _ ≤ Model.roundAt fmt (2 * val big) := Model.roundAt_mono fmt (by linarith only [hle])
        _ = 2 * val big := roundAt_of_onGrid (onGrid_two_mul gb)
    · rw [hz, sub_zero]; exact roundAt_of_onGrid (onGrid_val fs)
  have f1 : Fin64 (s - big) := sub_fin fs fb (by
    rw [abs_of_nonneg (by linarith only [hsb])]
    rw [e1] at hsu; generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    linarith only [hsu, hb0, e2, T0])
  have v1 : val (s - big) = val s - val big := by rw [sub_val f1, hd1]
  have hg : OnGrid (val small - val (s - big)) := by
    rw [v1, show val small - (val s - val big) = val big + val small - val s by ring, hs]
    exact add_err_onGrid gb gs
  have f2 : Fin64 (small - (s - big)) := sub_fin fsm f1 (by
    rw [v1, abs_le]; rw [e1] at hsu; generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    constructor <;> linarith only [hsu, hsb, hb0, h0, hS, e2, T0])
  exact ⟨f2, by rw [sub_exact f2 hg, v1]; ring⟩

set_option maxRecDepth 8000 in
/-- `m·m - s`, exactly, for `m` a 25-bit value within an eighth of `√s`. -/
theorem mm_exact {m s : Binary64} (fm : Fin64 m) (fs : Fin64 s) {j f : ℤ}
    (hm : val m = j * 2 ^ f) (hj0 : 0 < j) (hj : j < 2 ^ 25) (hf : -150 ≤ f) (hs0 : 0 < val s)
    (hms : |val m - Real.sqrt (val s)| ≤ Real.sqrt (val s) / 8) (hB : val s ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (m * m - s) ∧ val (m * m - s) = val m ^ 2 - val s := by
  obtain ⟨-, e2, -⟩ := pow1000
  have T0 := two_zpow_pos (1000 : ℤ)
  generalize (2 : ℝ) ^ (1000 : ℤ) = T at hB e2 T0
  set q := Real.sqrt (val s) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqs : q ^ 2 = val s := Real.sq_sqrt hs0.le
  have hm' := abs_le.1 hms
  have hm1 : 7 / 8 * q ≤ val m := by linarith only [hm'.1]
  have hm2 : val m ≤ 9 / 8 * q := by linarith only [hm'.2]
  have hlo : 49 / 64 * val s ≤ val m ^ 2 := by
    rw [← hqs]; nlinarith only [hm1, hq0]
  have hhi : val m ^ 2 ≤ 81 / 64 * val s := by
    rw [← hqs]; nlinarith only [hm2, hm1, hq0]
  have hsq : val m * val m = val m ^ 2 := (sq _).symm
  have g2 : OnGrid (val m ^ 2) := by
    rw [hm, mul_pow, show ((2 : ℝ) ^ f) ^ 2 = 2 ^ (f * 2) by
      rw [← zpow_natCast, ← zpow_mul]; norm_num]
    have : ((j : ℝ)) ^ 2 = ((j * j : ℤ) : ℝ) := by push_cast; ring
    rw [this]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_of_pos (by positivity)]
    have : j * j < 2 ^ 25 * 2 ^ 25 := by nlinarith only [hj0, hj]
    omega
  have f1 : Fin64 (m * m) := mul_fin fm fm (by
    rw [hsq, abs_of_nonneg (sq_nonneg _)]; generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    linarith only [hhi, hB, e2, T0, hs0])
  have v1 : val (m * m) = val m ^ 2 := by rw [mul_exact f1 (hsq ▸ g2), hsq]
  have f2 : Fin64 (m * m - s) := sub_fin f1 fs (by
    rw [v1, abs_le]; generalize (2 : ℝ) ^ (1023 : ℤ) = C at e2 ⊢
    constructor <;> linarith only [hhi, hlo, hB, e2, T0, hs0])
  refine ⟨f2, ?_⟩
  rw [sub_val f2, v1, sterbenz g2 (onGrid_val fs) (by linarith only [hhi, hs0])
    (by linarith only [hlo, hs0])]

set_option maxRecDepth 8000 in
/-- The word tests of the kernel on `e = RN(v)`. -/
theorem sign_test {e : Binary64} (fe : Fin64 e) {v : ℝ} (hv : val e = Model.roundAt fmt v)
    (hgap : v = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |v|) :
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) &&& 0x7fffffffffffffff#64).toNat <
      (1#64).toNat) ↔ v = 0) ∧
    (v ≠ 0 → ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e)).toNat <
      (0x8000000000000000#64).toNat ↔ 0 < v)) := by
  have hw := toNatBits_lt64 e
  have c1 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  have c2 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have c3 : (1#64).toNat = 1 := rfl
  rw [BitVec.toNat_and, c1, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw, c2, c3]
  have g300 : OnGrid ((2 : ℝ) ^ (-300 : ℤ)) := by
    simpa using onGrid_of_int 1 (-300) (by norm_num) (by norm_num)
  -- `|RN(v)| ≥ 2^-300` away from zero
  have hbig : v ≠ 0 → (2 : ℝ) ^ (-300 : ℤ) ≤ |val e| ∧ (0 < v ↔ 0 < val e) := by
    intro hv0
    have hg := hgap.resolve_left hv0
    have hp := two_zpow_pos (-300)
    rcases le_or_gt 0 v with h | h
    · rw [abs_of_nonneg h] at hg
      have : (2 : ℝ) ^ (-300 : ℤ) ≤ val e := by
        rw [hv, ← roundAt_of_onGrid g300]; exact Model.roundAt_mono fmt hg
      refine ⟨this.trans (le_abs_self _), ⟨fun _ => hp.trans_le this, fun _ => ?_⟩⟩
      exact lt_of_le_of_ne h (Ne.symm hv0)
    · rw [abs_of_neg h] at hg
      have : val e ≤ -(2 : ℝ) ^ (-300 : ℤ) := by
        rw [hv, ← roundAt_of_onGrid (onGrid_neg g300)]; exact Model.roundAt_mono fmt (by linarith)
      refine ⟨?_, ⟨fun h' => absurd h' (not_lt.2 h.le), fun h' => by linarith only [h', this, hp]⟩⟩
      rw [abs_of_neg (by linarith only [this, hp])]; linarith only [this]
  have hnorm : v ≠ 0 → 2 ^ 52 ≤ ExecFloat.Binary.toNatBits e % 2 ^ 63 := fun hv0 => by
    by_contra hc
    have := abs_val_lt_of_word (x := e) (by omega)
    have h1 := (hbig hv0).1
    have : (2 : ℝ) ^ (-300 : ℤ) < 2 ^ (-1022 : ℤ) := h1.trans_lt this
    exact absurd this (not_lt.2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun hv0 => ?_⟩
  · by_contra hv0
    have := hnorm hv0
    omega
  · subst h
    have : val e = 0 := by rw [hv]; exact roundAt_of_onGrid onGrid_zero
    by_contra hc
    exact val_ne_zero_of_word fe (by omega) this
  · have hn := hnorm hv0
    have hs := sign_word fe hn
    rw [(hbig hv0).2]
    constructor
    · exact hs.1
    · intro hp
      by_contra hc
      have := hs.2 (by omega)
      linarith only [this, hp]

set_option maxRecDepth 8000 in
/-- The word of a positive normal binary64. -/
theorem pos_word {a : Binary64} (fa : Fin64 a) (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a) :
    ExecFloat.Binary.toNatBits a < 2 ^ 63 ∧ 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a ∧
      val a = wordAbs (ExecFloat.Binary.toNatBits a) := by
  have hpos : 0 < val a := lt_of_lt_of_le (two_zpow_pos _) ha
  have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := a) (by omega)
    rw [abs_of_pos hpos] at this
    exact absurd ha (not_le.2 this)
  have hs : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by
    by_contra h
    have := (sign_word fa h52).2 (by omega)
    linarith only [this, hpos]
  rw [Nat.mod_eq_of_lt hs] at h52
  refine ⟨hs, h52, ?_⟩
  have := (word_cmp fa h52).2.1 (Nat.mod_eq_of_lt hs)
  rwa [abs_of_pos hpos] at this

set_option maxRecDepth 8000 in
/-- Comparing the words of two nonnegative values, each zero or normal, picks the larger. -/
theorem f2s_choice {P Q : Binary64} (fP : Fin64 P) (fQ : Fin64 Q)
    (hP : val P = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ val P) (hQ : val Q = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ val Q) :
    (ExecFloat.Binary.toNatBits P < ExecFloat.Binary.toNatBits Q → val P ≤ val Q ∨ val Q = 0) ∧
    (¬ ExecFloat.Binary.toNatBits P < ExecFloat.Binary.toNatBits Q → val Q ≤ val P ∨ val P = 0) := by
  have hp := two_zpow_pos (-1022)
  constructor
  · intro hc
    rcases hQ with hQ | hQ
    · exact .inr hQ
    rcases hP with hP | hP
    · left; rw [hP]; linarith only [hQ, hp]
    obtain ⟨-, aP, vP⟩ := pos_word fP hP
    obtain ⟨-, -, vQ⟩ := pos_word fQ hQ
    left; rw [vP, vQ]; exact (wordAbs_lt aP hc).le
  · intro hc
    rcases hP with hP | hP
    · exact .inr hP
    rcases hQ with hQ | hQ
    · left; rw [hQ]; linarith only [hP, hp]
    obtain ⟨-, -, vP⟩ := pos_word fP hP
    obtain ⟨-, aQ, vQ⟩ := pos_word fQ hQ
    left; rw [vP, vQ]
    rcases eq_or_lt_of_le (not_lt.1 hc) with h | h
    · rw [h]
    · exact (wordAbs_lt aQ h).le

/-- The midpoint is within an eighth of `q = √s`. -/
theorem mid_close {m r q u η c : ℝ} (hq0 : 0 ≤ q) (hr0 : 0 ≤ r) (hu : u ≤ 1 / 2 ^ 50)
    (hr : |r - q| ≤ u * q + η) (hη : η ≤ r / 2 ^ 40) (hc : c ≤ 1 / 2 ^ 50) (hm : |m - r| ≤ c * r) :
    |m - q| ≤ q / 8 := by
  have hr' := abs_le.1 hr
  have huq : u * q ≤ q / 2 ^ 50 := by nlinarith only [hu, hq0]
  have hr2 : r ≤ 2 * q := by linarith only [hr'.2, huq, hη, hr0, hq0]
  have hcr : c * r ≤ 2 * q / 2 ^ 50 := by nlinarith only [hc, hr0, hr2]
  have hm' := abs_le.1 hm
  rw [abs_le]; constructor <;> linarith only [hm'.1, hm'.2, hr'.1, hr'.2, huq, hcr, hη, hr2, hq0]

end Mathri.Hypot.F32
