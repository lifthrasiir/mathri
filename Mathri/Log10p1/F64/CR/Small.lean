/-
The accurate path of the correctly rounded binary64 `log10p1` for `2^-53 ≤ |x| < 2^-26`: `log1p_cr`'s
series in integers (`Mathri.Log1p.lpSN`, `N ≈ |log1p x|·2^224` within `2^-161`), times
`⌊2^256/ln 10⌋` (`iC256`) and shifted by 256 bits: `N' ≈ |log10p1 x|·2^224` within `2^-160`, and
`c64Bits` rounds `N'/2^224` with the sign of `x` (`lgpSmall_spec`, axiom `Mathri.TMD.log10p1_tmd`).
-/
module

public import Mathri.Log1p.F64.CR.Small
public import Mathri.Log10p1.F64.CR.Consts
public import Mathri.Log10p1.F64.CR.TMD
import Mathri.Log1p.F64.CR.SmallSpec
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Log1p.Real
import Mathri.Log10p1.Real
import Mathri.F64.Exact
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Atan Mathri.Log1p FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `N' = ⌊N·⌊2^256/ln 10⌋/2^256⌋ ≈ |log10p1 x|·2^224`. -/
def lgpSN (w : ℕ) : ℕ := lpSN w * iC256 / 2 ^ 256

/-- **The accurate path for `2^-53 ≤ |x| < 2^-26`**: the word of `RN(log10p1 x)`. -/
def lgpSmall (w : ℕ) : ℕ := c64Bits (lgpSN w) (arcS w)

/-- A binary64 below `1` in magnitude is not the hard case. -/
theorem ne_hard_of_lt1 {x : Binary64} (h : |val x| < 1) :
    ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10p1HardX := by
  intro e
  obtain ⟨-, hv⟩ := val_ofNatBits_normal false 1452 0xe12d66744ff81 (by norm_num) (by norm_num)
    (by norm_num)
  have e0 : Mathri.TMD.log10p1HardX = (if false then 2 ^ 63 else 0) + 1452 * 2 ^ 52 + 0xe12d66744ff81 := by
    unfold Mathri.TMD.log10p1HardX; norm_num
  have hx : x = ExecFloat.Binary.ofNatBits Mathri.TMD.log10p1HardX := by
    rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx, e0, hv] at h
  norm_num at h

/-- `±RN(u)` with the sign as a factor. -/
theorem lgpS_roundAt_sgn (s : Bool) (u : ℝ) :
    (if s then -1 else 1) * Model.roundAt fmt u = Model.roundAt fmt ((if s then -1 else 1) * u) := by
  cases s
  · simp
  · simp only [ite_true, neg_one_mul, Model.roundAt_neg_nearest]

/-- `N` against `|log1p x|·2^224`, signed. -/
private theorem lpSN_err' {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 54 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) :
    |(if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * (lpSN (ExecFloat.Binary.toNatBits x) : ℝ) -
        Real.log (1 + val x) * 2 ^ 224| ≤ |Real.log (1 + val x)| * 2 ^ 224 / 2 ^ 161 := by
  obtain ⟨-, -, hu, hsg⟩ := lpS_word hx hlo hhi
  set w := ExecFloat.Binary.toNatBits x with hw
  set a := |val x| with had
  have ha : 0 ≤ a := abs_nonneg _
  set u := lpSu w with hud
  have h3 := lpSA_bd (k := 3) (by norm_num) hu ha
  have h4 := lpSA_bd (k := 4) (by norm_num) hu ha
  have h5 := lpSA_bd (k := 5) (by norm_num) hu ha
  have h6 := lpSA_bd (k := 6) (by norm_num) hu ha
  have h7 := lpSA_bd (k := 7) (by norm_num) hu ha
  simp only [Nat.cast_ofNat] at h3 h4 h5 h6 h7
  obtain ⟨sp, sn⟩ := lpS_series hlo hhi h3 h4 h5 h6 h7
  have hP : (lpSP u : ℝ) = a * 2 ^ 224 + lpSA u 3 + lpSA u 5 + lpSA u 7 := by
    unfold lpSP; push_cast; rw [hu]; ring
  have hQ : (lpSQ u : ℝ) = a ^ 2 * 2 ^ 223 + lpSA u 4 + lpSA u 6 := by
    unfold lpSQ; push_cast; rw [hu]; ring
  by_cases hs : arcS w
  · have hN : lpSN w = lpSP u + lpSQ u := by unfold lpSN; rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have hx' : val x = -a := by rw [hsg, hs]; simp
    rw [hs, ite_eq_left_of_eq_true _ _ (eq_true rfl), hN, hx']
    push_cast
    rw [hP, hQ, show -1 * (a * 2 ^ 224 + (lpSA u 3 : ℝ) + lpSA u 5 + lpSA u 7 +
        (a ^ 2 * 2 ^ 223 + lpSA u 4 + lpSA u 6)) - Real.log (1 + -a) * 2 ^ 224 =
        -(((a * 2 ^ 224 + (lpSA u 3 : ℝ) + lpSA u 5 + lpSA u 7) +
        (a ^ 2 * 2 ^ 223 + lpSA u 4 + lpSA u 6)) - -Real.log (1 + -a) * 2 ^ 224) by ring, abs_neg]
    exact sn
  · have hs' : arcS w = false := by simpa using hs
    have hx' : val x = a := by rw [hsg, hs']; simp
    obtain ⟨-, -, -, -, -, -, p2⟩ := lpS_pows ha hhi
    obtain ⟨p3, p4, p5, p6, -, -, -⟩ := lpS_pows ha hhi
    have hQP : (lpSQ u : ℝ) ≤ lpSP u := by
      rw [hP, hQ]
      have z3 : (0 : ℝ) ≤ lpSA u 3 := Nat.cast_nonneg _
      have z5 : (0 : ℝ) ≤ lpSA u 5 := Nat.cast_nonneg _
      have z7 : (0 : ℝ) ≤ lpSA u 7 := Nat.cast_nonneg _
      have q2 := mul_le_mul_of_nonneg_right p2 (by norm_num : (0 : ℝ) ≤ 2 ^ 223)
      have q4 := mul_le_mul_of_nonneg_right p4 (by norm_num : (0 : ℝ) ≤ 2 ^ 224 / 4)
      have q6 := mul_le_mul_of_nonneg_right p6 (by norm_num : (0 : ℝ) ≤ 2 ^ 224 / 6)
      have e4 : a ^ 4 * 2 ^ 224 / 4 = a ^ 4 * (2 ^ 224 / 4) := by ring
      have e6 : a ^ 6 * 2 ^ 224 / 6 = a ^ 6 * (2 ^ 224 / 6) := by ring
      have hs : a / 2 ^ 26 * 2 ^ 223 + a / 2 ^ 52 * (2 ^ 224 / 4) + a / 2 ^ 52 * (2 ^ 224 / 6) ≤
          a * 2 ^ 224 := by nlinarith only [ha]
      linarith only [z3, z5, z7, q2, q4, q6, h4.2, h6.2, e4, e6, hs]
    have hQP' : lpSQ u ≤ lpSP u := by exact_mod_cast hQP
    have hN : lpSN w = lpSP u - lpSQ u := by unfold lpSN; rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    rw [hs', hN, hx', Nat.cast_sub hQP', hP, hQ]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact sp

/-- **`N'` against `|log10p1 x|·2^224`**, signed, and its range. -/
theorem lgpSN_err {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 53 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) :
    |(if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * (lgpSN (ExecFloat.Binary.toNatBits x) : ℝ) -
        l10p1 (val x) * 2 ^ 224| ≤ |l10p1 (val x)| * 2 ^ 224 / 2 ^ 160 ∧
      2 ^ 162 ≤ lgpSN (ExecFloat.Binary.toNatBits x) ∧ lgpSN (ExecFloat.Binary.toNatBits x) < 2 ^ 225 := by
  have hlo' : 1 / 2 ^ 54 ≤ |val x| := le_trans (by norm_num) hlo
  have hE := lpSN_err' hx hlo' hhi
  obtain ⟨hN0, hN1⟩ := lpSN_range hx hlo' hhi
  set w := ExecFloat.Binary.toNatBits x with hw
  set L := Real.log (1 + val x) with hLd
  set N := lpSN w with hNd
  set σ : ℝ := if arcS w then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hc := c_mem
  set c := 1 / Real.log 10 with hcd
  have hF : l10p1 (val x) = L * c := l10p1_eq _
  have hc0 : 0 < c := by linarith only [hc.1]
  have hFa : |l10p1 (val x)| = |L| * c := by rw [hF, abs_mul, abs_of_pos hc0]
  -- `|L| ≥ 2^-54`
  have hL1 : |val x| / 2 ≤ |L| :=
    log1p_abs_ge (by have := neg_abs_le (val x); linarith only [this, hhi]) (abs_nonneg _) le_rfl
      (by linarith only [hhi])
  -- `N` against `|L|·2^224`
  have hNN : |(N : ℝ) - |L| * 2 ^ 224| ≤ |L| * 2 ^ 224 / 2 ^ 161 := by
    have k := abs_abs_sub_abs_le_abs_sub (σ * (N : ℝ)) (L * 2 ^ 224)
    rw [abs_mul, hσ1, one_mul, show |(N : ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 224)] at k
    exact k.trans hE
  -- `σ = sign L`
  have hσL : L = σ * |L| := by
    have hsg := (lpS_word hx hlo' hhi).2.2.2
    rw [← hw] at hsg
    have h1 : -1 < val x := by have := neg_abs_le (val x); linarith only [this, hhi]
    rcases lt_trichotomy (val x) 0 with hn | h0 | hp
    · have hL : L < 0 := Real.log_neg (by linarith only [h1]) (by linarith only [hn])
      have : arcS w = true := by
        by_contra hs; rw [Bool.not_eq_true] at hs; rw [hs] at hsg
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hsg
        have := abs_nonneg (val x); linarith only [hsg, hn, this]
      rw [hσ, this, abs_of_neg hL]; simp
    · rw [h0, abs_zero] at hlo; norm_num at hlo
    · have hL : 0 < L := Real.log_pos (by linarith only [hp])
      have : arcS w = false := by
        by_contra hs; rw [Bool.not_eq_false] at hs; rw [hs] at hsg
        simp only [↓reduceIte] at hsg
        have := abs_nonneg (val x); linarith only [hsg, hp, this]
      rw [hσ, this, abs_of_pos hL]; simp
  -- `N'`
  have hNlt : (N : ℝ) < 2 ^ 225 := by exact_mod_cast hN1
  have hT : |((N * iC256 / 2 ^ 256 : ℕ) : ℝ) - N * iC256 / 2 ^ 256| ≤ 1 := by
    have h1 : N * iC256 / 2 ^ 256 * 2 ^ 256 ≤ N * iC256 := Nat.div_mul_le_self _ _
    have h2 : N * iC256 < N * iC256 / 2 ^ 256 * 2 ^ 256 + 2 ^ 256 :=
      Nat.lt_div_mul_add (show 0 < 2 ^ 256 by positivity)
    have h1' : ((N * iC256 / 2 ^ 256 : ℕ) : ℝ) * 2 ^ 256 ≤ (N : ℝ) * iC256 := by exact_mod_cast h1
    have h2' : (N : ℝ) * iC256 < ((N * iC256 / 2 ^ 256 : ℕ) : ℝ) * 2 ^ 256 + 2 ^ 256 := by
      exact_mod_cast h2
    have a : ((N * iC256 / 2 ^ 256 : ℕ) : ℝ) ≤ N * iC256 / 2 ^ 256 := (le_div_iff₀ (by positivity)).2 h1'
    have b : (N : ℝ) * iC256 / 2 ^ 256 < ((N * iC256 / 2 ^ 256 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]; linarith only [h2']
    rw [abs_le]; constructor <;> linarith only [a, b]
  have hC := iC256_near
  rw [← hcd] at hC
  have hP1 : |(N : ℝ) * iC256 / 2 ^ 256 - N * c| ≤ 2 ^ 225 / 2 ^ 256 := by
    rw [show (N : ℝ) * iC256 / 2 ^ 256 - N * c = -(N * (c - iC256 / 2 ^ 256)) by ring, abs_neg,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    calc (N : ℝ) * |c - iC256 / 2 ^ 256| ≤ 2 ^ 225 * (1 / 2 ^ 256) :=
          mul_le_mul hNlt.le hC (abs_nonneg _) (by positivity)
      _ = 2 ^ 225 / 2 ^ 256 := by ring
  have hP2 : |(N : ℝ) * c - |L| * c * 2 ^ 224| ≤ |L| * c * 2 ^ 224 / 2 ^ 161 := by
    rw [show (N : ℝ) * c - |L| * c * 2 ^ 224 = c * ((N : ℝ) - |L| * 2 ^ 224) by ring, abs_mul,
      abs_of_pos hc0]
    calc c * |(N : ℝ) - |L| * 2 ^ 224| ≤ c * (|L| * 2 ^ 224 / 2 ^ 161) :=
          mul_le_mul_of_nonneg_left hNN hc0.le
      _ = _ := by ring
  have hFl : (1 : ℝ) / 2 ^ 56 * 2 ^ 224 ≤ |L| * c * 2 ^ 224 := by
    have : 1 / 2 ^ 56 ≤ |L| * c := by nlinarith only [hlo, hL1, hc.1]
    nlinarith only [this]
  have hD : |((N * iC256 / 2 ^ 256 : ℕ) : ℝ) - |L| * c * 2 ^ 224| ≤ |L| * c * 2 ^ 224 / 2 ^ 160 := by
    have h3 := abs_add_three (((N * iC256 / 2 ^ 256 : ℕ) : ℝ) - N * iC256 / 2 ^ 256)
      ((N : ℝ) * iC256 / 2 ^ 256 - N * c) ((N : ℝ) * c - |L| * c * 2 ^ 224)
    rw [show ((N * iC256 / 2 ^ 256 : ℕ) : ℝ) - N * iC256 / 2 ^ 256 + ((N : ℝ) * iC256 / 2 ^ 256 - N * c) +
      ((N : ℝ) * c - |L| * c * 2 ^ 224) = ((N * iC256 / 2 ^ 256 : ℕ) : ℝ) - |L| * c * 2 ^ 224 by ring]
      at h3
    have : (1 : ℝ) + 2 ^ 225 / 2 ^ 256 ≤ |L| * c * 2 ^ 224 / 2 ^ 161 := by
      have e : (1 : ℝ) + 2 ^ 225 / 2 ^ 256 ≤ 1 / 2 ^ 56 * 2 ^ 224 / 2 ^ 161 := by norm_num
      linarith only [e, hFl]
    linarith only [h3, hT, hP1, hP2, this]
  have hLc0 : 0 ≤ |L| * c * 2 ^ 224 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hFa, hF]
    unfold lgpSN
    rw [← hNd, show σ * ((N * iC256 / 2 ^ 256 : ℕ) : ℝ) - L * c * 2 ^ 224 =
      σ * (((N * iC256 / 2 ^ 256 : ℕ) : ℝ) - |L| * c * 2 ^ 224) by
        linear_combination (-c * 2 ^ 224) * hσL,
      abs_mul, hσ1, one_mul]
    exact hD
  · have : (2 : ℝ) ^ 162 ≤ ((N * iC256 / 2 ^ 256 : ℕ) : ℝ) := by
      have := (abs_le.1 hD).1
      have k : (2 : ℝ) ^ 162 ≤ 1 / 2 ^ 56 * 2 ^ 224 * (1 - 1 / 2 ^ 160) := by norm_num
      nlinarith only [this, k, hFl]
    unfold lgpSN; rw [← hNd]; exact_mod_cast this
  · unfold lgpSN; rw [← hNd]
    have : ((N * iC256 / 2 ^ 256 : ℕ) : ℝ) < 2 ^ 225 := by
      have := (abs_le.1 hD).2
      have hLc : |L| * c * 2 ^ 224 ≤ 2 ^ 224 := by
        have k1 : |L| ≤ 2 * |val x| := by
          have k := log1p_lin (x := val x) (by linarith only [hhi])
          have k2 : (val x) ^ 2 ≤ |val x| / 2 ^ 26 := by
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_left hhi.le (abs_nonneg _) |>.trans_eq (by ring)
          have := abs_sub_abs_le_abs_sub L (val x)
          linarith only [k, k2, this, abs_nonneg (val x)]
        have : |L| * c ≤ 1 := by nlinarith only [k1, hhi, hc.2, abs_nonneg L]
        nlinarith only [this]
      nlinarith only [this, hLc]
    exact_mod_cast this

/-- **The accurate path for `2^-53 ≤ |x| < 2^-26` is `RN(log10p1 x)`** (axiom
`Mathri.TMD.log10p1_tmd`). -/
theorem lgpSmall_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 53 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) :
    Fin64 (ExecFloat.Binary.ofNatBits (lgpSmall (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lgpSmall (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (l10p1 (val x)) := by
  obtain ⟨hE, hNlo, hNhi⟩ := lgpSN_err hx hlo hhi
  set w := ExecFloat.Binary.toNatBits x with hw
  set σ : ℝ := if arcS w then -1 else 1 with hσ
  obtain ⟨hf, hv⟩ := c64Bits_spec hNlo hNhi (arcS w)
  refine ⟨hf, ?_⟩
  unfold lgpSmall
  rw [hv, lgpS_roundAt_sgn]
  have h1 : -1 < val x := by have := neg_abs_le (val x); linarith only [this, hhi]
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.log10p1B; positivity)
    (Mathri.TMD.log10p1_tmd.1 x hx h1 (ne_hard_of_lt1 (by linarith only [hhi]))) ?_
  unfold Mathri.TMD.log10p1B
  rw [← hσ, show σ * ((lgpSN w : ℝ) / 2 ^ 224) - l10p1 (val x) =
    (σ * (lgpSN w : ℝ) - l10p1 (val x) * 2 ^ 224) / 2 ^ 224 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 224), div_le_iff₀ (by norm_num)]
  refine hE.trans ?_
  have := abs_nonneg (l10p1 (val x))
  have e : |l10p1 (val x)| * 2 ^ 224 / 2 ^ 160 = |l10p1 (val x)| / 2 ^ 118 * 2 ^ 224 / 2 ^ 42 := by ring
  rw [e]
  linarith only [this]

end Mathri.Log10p1
