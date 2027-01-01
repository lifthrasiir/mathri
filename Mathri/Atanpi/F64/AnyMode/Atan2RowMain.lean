/-
**The binary64 `atan2pi` of the directed modes on the rows**: `a2pFn` within an ulp on finite nonzero operands, or NaN
(`a2pFn_spec`), and `a2pLooseFn` within 16 ulp (`a2pLooseFn_spec`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.Atan2RowFn
public import Mathri.Atanpi.Atan2Spec
import Mathri.Atanpi.F64.AnyMode.Atan2FarSpec
import Mathri.Atanpi.F64.AnyMode.Atan2RowSpec
import Mathri.Atan2.F64.AnyMode.FarSpec
import Mathri.Atan2.F64.AnyMode.NoFma.Quot
import Mathri.Atan2.F64.CR.TinyRound
import Mathri.Atan2.Row.Shell64M
import Mathri.Atan2.F64.P0.RowEnd
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.Mul
import Mathri.F64.Scale
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.Atan2.Row Mathri.Atan2.F64.AnyMode Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real (atan2R)
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 4000

private theorem ipi : 0.318 ≤ 1 / Real.pi ∧ 1 / Real.pi ≤ 0.3185 := by
  constructor
  · rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_d4]
  · rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_d4]

private theorem ulp_low (z : ℝ) : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp z := by
  obtain ⟨k, hk, hu, -⟩ := ulp_spec z
  rw [hu]
  exact zpow_le_zpow_right₀ (by norm_num) hk

/-- The NaN of an undecided program. -/
abbrev a2pNaN : Binary64 := ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-! ## The far quotients -/

/-- **`a2pTight` is faithful**, or NaN, for words of finite operands with `a/b ≤ 2^-54` and `b` normal. -/
theorem a2pTight_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {wa wb : BitVec 64}
    (ha : wa.toNat < 0x7ff0000000000000) (hb : wb.toNat < 0x7ff0000000000000) (hb0 : 2 ^ 52 ≤ wb.toNat)
    (h54 : val (d64 wa.toNat) / val (d64 wb.toNat) ≤ 1 / 2 ^ 54) :
    a2pTight m (d64 wa.toNat) (d64 wb.toNat) = a2pNaN ∨
      (Fin64 (a2pTight m (d64 wa.toNat) (d64 wb.toNat)) ∧
        |val (a2pTight m (d64 wa.toNat) (d64 wb.toNat)) -
          Real.arctan (val (d64 wa.toNat) / val (d64 wb.toNat)) / Real.pi| ≤
          ulp (Real.arctan (val (d64 wa.toNat) / val (d64 wb.toNat)) / Real.pi)) := by
  unfold a2pTight
  dsimp only
  rw [bits_d64, bits_d64]
  by_cases hs : wa.toNat < (0x0010000000000000#64).toNat
  · rw [ite_eq_left hs]; exact .inl rfl
  rw [ite_eq_right hs]
  have ha0 : 2 ^ 52 ≤ wa.toNat := not_lt.1 hs
  have wv : ∀ w : BitVec 64, w.toNat < 0x7ff0000000000000 → val (d64 w.toNat) = wordVal w.toNat := by
    intro w hw
    have f : Fin64 (d64 w.toNat) := fin_of_word hw
    have e : ExecFloat.Binary.toNatBits (d64 w.toNat) = w.toNat := bits_lt64 w.toNat (by omega)
    rw [val_eq_wordVal f (by rw [e]; omega), e]
  have z0 : (0#64).toNat = 0 * 2 ^ 52 := rfl
  obtain ⟨fn, vn, n1, n2⟩ := nf_sig ha0 (k := 0) (by omega) z0
  obtain ⟨fd, vd, d1, d2⟩ := nf_sig hb0 (k := 0) (by omega) z0
  rw [BitVec.sub_zero, ← wv _ ha] at vn
  rw [BitVec.sub_zero, ← wv _ hb] at vd
  rw [BitVec.sub_zero] at fn n1 n2 fd d1 d2
  rw [pow_zero, mul_one] at n1 n2 d1 d2
  have eE : a2pE (d64 wa.toNat) (d64 wb.toNat) = nfExp wb - nfExp wa := by
    unfold a2pE; rw [bits_d64, bits_d64]
  have xa := nf_expm wa (by omega)
  have xb := nf_expm wb (by omega)
  have a0 : 0 < val (d64 wa.toNat) := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (two_zpow_pos ((1023 : ℤ) - (wa.toNat / 2 ^ 52 : ℕ) - (0 : ℕ))).le
    rw [← vn] at this; linarith only [this, n1]
  have b0 : 0 < val (d64 wb.toNat) := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (two_zpow_pos ((1023 : ℤ) - (wb.toNat / 2 ^ 52 : ℕ) - (0 : ℕ))).le
    rw [← vd] at this; linarith only [this, d1]
  generalize val (d64 wa.toNat) = a at *
  generalize val (d64 wb.toNat) = b at *
  have hQ0 : 0 < a / b := div_pos a0 b0
  obtain ⟨t1, t2⟩ := atan_tiny109 hQ0 h54
  -- the quotient of the significands
  have nd : val (d64 (nfSigW wa).toNat) / val (d64 (nfSigW wb).toNat) =
      a / b * 2 ^ (((wb.toNat / 2 ^ 52 : ℕ) : ℤ) - (wa.toNat / 2 ^ 52 : ℕ)) := by
    rw [vn, vd, mul_div_mul_comm, ← zpow_sub₀ (by norm_num)]; congr 2; push_cast; ring
  have dp : 0 < val (d64 (nfSigW wb).toNat) := by linarith only [d1]
  have nd1 : 1 / 2 ≤ val (d64 (nfSigW wa).toNat) / val (d64 (nfSigW wb).toNat) := by
    rw [le_div_iff₀ dp]; linarith only [n1, d2]
  have nd2 : val (d64 (nfSigW wa).toNat) / val (d64 (nfSigW wb).toNat) ≤ 2 := by
    rw [div_le_iff₀ dp]; linarith only [n2, d1]
  have hK : 53 ≤ ((wb.toNat / 2 ^ 52 : ℕ) : ℤ) - (wa.toNat / 2 ^ 52 : ℕ) := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (((wb.toNat / 2 ^ 52 : ℕ) : ℤ) - (wa.toNat / 2 ^ 52 : ℕ)) ≤ 2 ^ (52 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul h54 h1 (two_zpow_pos _).le (by norm_num)
    rw [← nd] at h2
    norm_num at h2
    linarith only [h2, nd1]
  obtain ⟨K, hKe⟩ : ∃ K : ℕ, wb.toNat / 2 ^ 52 = wa.toNat / 2 ^ 52 + K := ⟨wb.toNat / 2 ^ 52 - wa.toNat / 2 ^ 52, by omega⟩
  have eK : ((wb.toNat / 2 ^ 52 : ℕ) : ℤ) - (wa.toNat / 2 ^ 52 : ℕ) = (K : ℤ) := by rw [hKe]; push_cast; ring
  rw [eK] at nd
  have eN : (a2pE (d64 wa.toNat) (d64 wb.toNat)).toNat = K * 2 ^ 52 := by
    rw [eE, BitVec.toNat_sub, xa, xb]; omega
  have hmid : a2pMid (d64 wa.toNat) (d64 wb.toNat) = true ↔ (1019 ≤ K ∧ K ≤ 1077) := by
    unfold a2pMid
    rw [decide_eq_true_eq, BitVec.toNat_sub, eN]
    simp only [BitVec.toNat_ofNat]
    omega
  have hnear : a2pNear (d64 wa.toNat) (d64 wb.toNat) = true ↔ K ≤ 1018 := by
    unfold a2pNear
    rw [decide_eq_true_eq, eN]
    simp only [BitVec.toNat_ofNat]
    omega
  by_cases h1 : a2pMid (d64 wa.toNat) (d64 wb.toNat) = true
  · rw [ite_eq_left h1]; exact .inl rfl
  rw [ite_eq_right h1]
  rw [hmid] at h1
  right
  have v0 : 0 < Real.arctan (a / b) / Real.pi := div_pos (Real.arctan_pos.2 hQ0) Real.pi_pos
  by_cases h2 : a2pNear (d64 wa.toNat) (d64 wb.toNat) = true
  · rw [ite_eq_left h2, ite_eq_left h2]
    rw [hnear] at h2
    -- the scale
    have es : (0x3ff0000000000000#64 - a2pE (d64 wa.toNat) (d64 wb.toNat)).toNat = (1023 - K) * 2 ^ 52 + 0 := by
      rw [BitVec.toNat_sub, eN]; simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨fs, vs⟩ := nf_normal es (by norm_num) (by omega) (by omega)
    have vs' : val (d64 (0x3ff0000000000000#64 - a2pE (d64 wa.toNat) (d64 wb.toNat)).toNat) = 2 ^ (-(K : ℤ)) := by
      rw [vs, Nat.cast_zero, add_zero, show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      refine congrArg (fun e : ℤ => (2 : ℝ) ^ e) ?_
      clear * - h2
      omega
    generalize d64 (0x3ff0000000000000#64 - a2pE (d64 wa.toNat) (d64 wb.toNat)).toNat = sc at *
    have hp := two_zpow_pos (K : ℤ)
    obtain ⟨g1, g2, g3, g4⟩ := a2pSig_spec hm fn fd n1 n2.le d1 d2.le
      (v := Real.arctan (a / b) / Real.pi * 2 ^ (K : ℤ)) (by
        rw [nd, show 1 / Real.pi * (a / b * 2 ^ (K : ℤ)) - Real.arctan (a / b) / Real.pi * 2 ^ (K : ℤ) =
          1 / Real.pi * ((a / b - Real.arctan (a / b)) * 2 ^ (K : ℤ)) by ring, abs_mul,
          abs_of_nonneg (by linarith only [ipi.1] : 0 ≤ 1 / Real.pi), abs_of_nonneg
            (mul_nonneg (by linarith only [t1]) hp.le)]
        have h3 := mul_le_mul_of_nonneg_right (show a / b - Real.arctan (a / b) ≤ a / b / 2 ^ 109 by linarith only [t2]) hp.le
        rw [nd] at nd2
        have h4 := mul_le_mul ipi.2 h3 (mul_nonneg (by linarith only [t1]) hp.le) (by norm_num)
        refine h4.trans ?_
        linarith only [nd2, show (0.3185 : ℝ) * 2 / 2 ^ 109 ≤ 1 / 2 ^ 90 by norm_num])
    generalize a2pSig m (d64 (nfSigW wa).toNat) (d64 (nfSigW wb).toNat) = r at *
    obtain ⟨v, hv⟩ : ∃ v, v = Real.arctan (a / b) / Real.pi := ⟨_, rfl⟩
    rw [← hv] at g2 g3 g4 v0 ⊢
    have pK : (2 : ℝ) ^ (-1018 : ℤ) ≤ 2 ^ (-(K : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have pK1 : (2 : ℝ) ^ (-(K : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hinv : (2 : ℝ) ^ (K : ℤ) * 2 ^ (-(K : ℤ)) = 1 := by rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    have hv' : v * 2 ^ (K : ℤ) * 2 ^ (-(K : ℤ)) = v := by rw [mul_assoc, hinv, mul_one]
    have n8 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (K : ℤ)| := le_trans (by norm_num) g3
    have pq := two_zpow_pos (-(K : ℤ))
    have low : ∀ x : ℝ, 1 / 16 ≤ |x| → (2 : ℝ) ^ (-1022 : ℤ) ≤ |x * 2 ^ (-(K : ℤ))| := by
      intro x hx
      rw [abs_mul, abs_of_pos pq]
      have := mul_le_mul hx pK (two_zpow_pos _).le (abs_nonneg x)
      refine le_trans (le_of_eq ?_) this
      rw [show (1 : ℝ) / 16 = 2 ^ (-4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have hu := ulp_mul_two_zpow (v := v * 2 ^ (K : ℤ)) (-(K : ℤ)) n8 (low _ (le_trans (by norm_num) g3))
    rw [hv'] at hu
    have u1 : ulp (v * 2 ^ (K : ℤ)) ≤ 1 / 32 := by
      refine (ulp_le_of_lt (E := 1) (by rw [← abs_pos]; linarith only [g3]) (by norm_num)
        (lt_of_le_of_lt g4 (by norm_num))).trans (by norm_num)
    have r16 : 1 / 16 ≤ |val r| := by
      have := abs_sub_abs_le_abs_sub (v * 2 ^ (K : ℤ)) (val r)
      rw [abs_sub_comm] at this; linarith only [this, g2, g3, u1]
    have r2 : |val r| ≤ 2 := by have := abs_le_of_sub g2; linarith only [this, g4, u1]
    obtain ⟨fp, vp⟩ := mulM_spec m g1 fs (by
      rw [vs', abs_mul, abs_of_pos pq]
      refine (mul_le_mul r2 pK1 pq.le (by norm_num)).trans ?_
      rw [show (2 : ℝ) * 1 = 2 ^ (1 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [vs', roundAtM_mul_two_zpow m (-(K : ℤ)) (le_trans (by norm_num) r16) (low _ r16),
      roundAtM_of_onGrid m (onGrid_val g1)] at vp
    refine ⟨fp, ?_⟩
    rw [vp, hu]
    have e : val r * 2 ^ (-(K : ℤ)) - v = (val r - v * 2 ^ (K : ℤ)) * 2 ^ (-(K : ℤ)) := by
      rw [sub_mul, hv']
    rw [e, abs_mul, abs_of_pos pq]
    exact mul_le_mul_of_nonneg_right g2 pq.le
  · rw [ite_eq_right h2]
    rw [hnear] at h2
    obtain ⟨z0, z1⟩ : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
      have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; norm_num⟩
    refine ⟨z0, le_trans ?_ (ulp_low _)⟩
    rw [z1, zero_sub, abs_neg, abs_of_pos v0]
    have h3 : a / b ≤ 2 * 2 ^ (-(K : ℤ)) := by
      have := mul_le_mul_of_nonneg_right (nd ▸ nd2) (two_zpow_pos (-(K : ℤ))).le
      rwa [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at this
    have h4 : (2 : ℝ) ^ (-(K : ℤ)) ≤ 2 ^ (-1075 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h5 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
      rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [h5, div_eq_mul_one_div]
    have h6 := mul_le_mul t1.le ipi.2 (by linarith only [ipi.1]) hQ0.le
    have h7 := two_zpow_pos (-1075)
    generalize (2 : ℝ) ^ (-1075 : ℤ) = T at *
    linarith only [h3, h4, h6, h7, hQ0]

/-- **`a2pLoose` is within 16 ulp.** -/
theorem a2pLoose_spec (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a) (hb : 0 < val b)
    (h54 : val a / val b ≤ 1 / 2 ^ 54) :
    Fin64 (a2pLoose m a b) ∧ |val (a2pLoose m a b) - Real.arctan (val a / val b) / Real.pi| ≤
      16 * ulp (Real.arctan (val a / val b) / Real.pi) := by
  have hQ0 : 0 < val a / val b := div_pos ha hb
  obtain ⟨t1, t2⟩ := atan_tiny109 hQ0 h54
  obtain ⟨fK, vK⟩ := ipH_word
  obtain ⟨-, -, bK, bKl, hK⟩ := ap64_K
  have one : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have aQ : |val a / val b| = val a / val b := abs_of_pos hQ0
  obtain ⟨fq, eq⟩ := divM_err m fa fb hb.ne' (by rw [aQ]; exact h54.trans (le_trans (by norm_num) one))
  unfold a2pLoose
  generalize ExecFloat.Binary.div a b m = q at *
  rw [aQ] at eq
  generalize val a / val b = Q at *
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by unfold η; norm_num
  have bη : 2 * η ≤ 1 / 2 ^ 60 := by unfold η; norm_num
  rw [u_eq] at eq
  have bq : |val q| ≤ 1 := by
    have := abs_le_of_sub eq; rw [aQ] at this; linarith only [this, h54, bη]
  obtain ⟨fr, vr⟩ := mulM_spec m fq fK ((pm bq bK).trans (le_trans (by norm_num) one))
  have er := roundAtM_err m (val q * val (d64 wIPh))
  rw [← vr, u_eq] at er
  refine ⟨fr, ?_⟩
  generalize val (ExecFloat.Binary.mul q (d64 wIPh) m) = r at *
  have v0 := ulp_ge (Real.arctan Q / Real.pi)
  have v1 := ulp_low (Real.arctan Q / Real.pi)
  have i0 := ipi.1
  have i1 := ipi.2
  rw [div_eq_mul_one_div (Real.arctan Q)] at v0 v1 ⊢
  have vp : 0 < Real.arctan Q * (1 / Real.pi) := mul_pos (Real.arctan_pos.2 hQ0) (by linarith only [i0])
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos vp] at v0
  have low : 0.3 * Q ≤ Real.arctan Q * (1 / Real.pi) := by
    have := mul_le_mul t2 i0 (by norm_num) (Real.arctan_pos.2 hQ0).le
    linarith only [this, hQ0]
  have d1 : |Real.arctan Q * (1 / Real.pi) - Q * (1 / Real.pi)| ≤ Q / 2 ^ 109 := by
    rw [← sub_mul, abs_mul, abs_of_nonpos (by linarith only [t1]), abs_of_pos (by linarith only [i0])]
    have := mul_le_mul (show -(Real.arctan Q - Q) ≤ Q / 2 ^ 109 by linarith only [t2]) (i1.trans (by norm_num : _ ≤ (1 : ℝ)))
      (by linarith only [i0]) (by positivity)
    linarith only [this]
  have hKh : |val (d64 wIPh) - 1 / Real.pi| ≤ 1 / 2 ^ 53 := by
    have := abs_sub (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) (val (d64 wIPl))
    rw [show val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi - val (d64 wIPl) = val (d64 wIPh) - 1 / Real.pi by ring] at this
    linarith only [this, hK, bKl, show (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 54 ≤ 1 / 2 ^ 53 by norm_num]
  have d2 := pm (show |Q| ≤ Q from aQ.le) hKh
  have d3 := pm eq bK
  have d4 : |val q * val (d64 wIPh)| ≤ (Q * (1 + 1 / 2 ^ 50) + 2 * η) * (1 / 3) := by
    refine pm ?_ bK
    have := abs_le_of_sub eq; rw [aQ] at this; linarith only [this, hQ0]
  generalize Real.arctan Q * (1 / Real.pi) = V at *
  generalize ulp V = w at *
  rw [show r - V = (r - val q * val (d64 wIPh)) + (val q - Q) * val (d64 wIPh) + Q * (val (d64 wIPh) - 1 / Real.pi) +
    -(V - Q * (1 / Real.pi)) by ring]
  have k := abs_add4 (r - val q * val (d64 wIPh)) ((val q - Q) * val (d64 wIPh)) (Q * (val (d64 wIPh) - 1 / Real.pi))
    (-(V - Q * (1 / Real.pi)))
  rw [abs_neg] at k
  rw [← hη] at v1
  have η0 : 0 ≤ 2 * η := by unfold η; positivity
  have e1 : |r - val q * val (d64 wIPh)| ≤ 0.7 * (1 / 2 ^ 53 * Q) + 2 * (2 * η) := by linarith only [er, d4, hQ0, η0]
  have e3 : |(val q - Q) * val (d64 wIPh)| ≤ 0.7 * (1 / 2 ^ 53 * Q) + 2 * η := by linarith only [d3, hQ0, η0]
  have e4 : |V - Q * (1 / Real.pi)| ≤ 0.1 * (1 / 2 ^ 53 * Q) := by linarith only [d1, hQ0]
  have e5 : 1 / 2 ^ 53 * Q ≤ 3.4 * w := by linarith only [v0, low, hQ0]
  have e6 : |Q * (val (d64 wIPh) - 1 / Real.pi)| ≤ 1 / 2 ^ 53 * Q := by linarith only [d2]
  have w0 : 0 ≤ w := η0.trans v1
  refine k.trans ((add_le_add (add_le_add (add_le_add e1 e3) e6) e4).trans ?_)
  clear * - e5 v1 w0
  generalize 2 * η = h at *
  generalize 1 / 2 ^ 53 * Q = z at *
  linarith only [e5, v1, w0]

/-- **The far quotients of `atan2pi`** around a quotient `q` within `c` ulp, or NaN. -/
private theorem farM_atan2pi {c : ℝ} (hc : 1 ≤ c) {q : Binary64 → Binary64 → Binary64} {y x : Binary64}
    (hn : ¬ (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat)
    (hq : (bits64 x).toNat < (0x8000000000000000#64).toNat → Fin64 y → Fin64 x → 2 ^ (-1000 : ℤ) ≤ |val x| → 0 < |val y| →
      Fin64 (d64 (absW y).toNat) → Fin64 (d64 (absW x).toNat) → val (d64 (absW y).toNat) = |val y| →
      val (d64 (absW x).toNat) = |val x| → |val y| / |val x| ≤ 1 / 2 ^ 54 →
      q (d64 (absW y).toNat) (d64 (absW x).toNat) = a2pNaN ∨ (Fin64 (q (d64 (absW y).toNat) (d64 (absW x).toNat)) ∧
        |val (q (d64 (absW y).toNat) (d64 (absW x).toNat)) - Real.arctan (|val y| / |val x|) / Real.pi| ≤
          c * ulp (Real.arctan (|val y| / |val x|) / Real.pi))) :
    ExecFloat.Binary.isNaN (farM wHalf64 wOne64 q y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (farM wHalf64 wOne64 q y x) ∧
        |val (farM wHalf64 wOne64 q y x) - atan2piR (val y) (val x)| ≤ c * ulp (atan2piR (val y) (val x))) := by
  unfold farM
  by_cases h : (farMT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat
  swap
  · rw [ite_eq_right h]; exact .inl (by decide +kernel)
  rw [ite_eq_left h]
  obtain ⟨fy, fx, y0, x0, hmx, fa, fb, va, vb, rs, rn⟩ := farM_cases hn h
  have py : 0 < |val y| := abs_pos.2 y0
  have px : 0 < |val x| := abs_pos.2 x0
  obtain ⟨f5, v5⟩ : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := by
    have := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨f1, v1⟩ : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
    have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have small : ∀ {q : ℝ}, 0 < q → q ≤ 1 / 2 ^ 54 → 0 ≤ Real.arctan q / Real.pi ∧
      Real.arctan q / Real.pi ≤ 0.3185 / 2 ^ 54 := fun {q} h0 h1 => by
    have a := Real.arctan_nonneg.2 h0.le
    refine ⟨div_nonneg a Real.pi_pos.le, ?_⟩
    rw [div_eq_mul_one_div]
    have := mul_le_mul ((Real.arctan_le_self h0.le).trans h1) ipi.2 (by linarith only [ipi.1]) (by norm_num)
    linarith only [this]
  have hx : (bits64 x).toNat < (0x8000000000000000#64).toNat ↔ 0 < val x := by
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x fx
    rw [sp64_bits]
    change _ < 2 ^ 63 ↔ _
    exact ⟨fun h => lt_of_le_of_ne (s1 h) x0.symm, fun h => by
      by_contra hc; have := s2 (not_lt.1 hc); linarith only [this, h]⟩
  simp only [hx]
  -- the magnitude
  obtain ⟨M, hM, eM⟩ : ∃ M : ℝ, M = (if 0 < val x then Real.arctan (|val y| / |val x|)
      else Real.pi - Real.arctan (|val y| / |val x|)) / Real.pi ∧
      atan2piR (val y) (val x) = (if 0 < val y then 1 else -1) * M := by
    refine ⟨_, rfl, ?_⟩
    unfold atan2piR
    rw [Mathri.Real.atan2R_abs y0 x0, mul_div_assoc]
  have sgn : ∀ r : Binary64, Fin64 r → |val r - M| ≤ c * ulp M → Fin64 (a64Sgn r y) ∧
      |val (a64Sgn r y) - atan2piR (val y) (val x)| ≤ c * ulp (atan2piR (val y) (val x)) := by
    intro r fr hr
    obtain ⟨s1, s2, -, -⟩ := val_word_sign y fy
    rw [sp64_sgn, eM]
    by_cases hs : ExecFloat.Binary.toNatBits y < 2 ^ 63
    · rw [ite_eq_left hs, ite_eq_left (lt_of_le_of_ne (s1 hs) y0.symm), one_mul]
      exact ⟨fr, hr⟩
    · rw [ite_eq_right hs, ite_eq_right (not_lt.2 (s2 (not_lt.1 hs))), neg_one_mul, ulp_neg, val_neg fr,
        show -val r - -M = -(val r - M) by ring, abs_neg]
      exact ⟨neg_fin fr, hr⟩
  have big : ∀ {v : ℝ}, 0.49 ≤ v → 0.49 / 2 ^ 53 ≤ c * ulp v := fun {v} hv => by
    have h1 := ulp_ge v
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos (by linarith only [hv])] at h1
    have h2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ ulp v by linarith only [h1, hv])
    linarith only [h1, h2, hv]
  have inv : Real.arctan (|val y| / |val x|) = Real.pi / 2 - Real.arctan (|val x| / |val y|) := by
    rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos py px), one_div_div]
  have num : (0.3185 : ℝ) / 2 ^ 54 ≤ 0.01 := by norm_num
  by_cases c1 : (absW x).toNat < (absW y).toNat
  · right
    refine ⟨fy, fx, y0, x0, ?_⟩
    rw [ite_eq_left c1]
    refine sgn _ f5 ?_
    obtain ⟨t0, t1⟩ := small (div_pos px py) (rs c1)
    rw [v5]
    have e : M = 1 / 2 - Real.arctan (|val x| / |val y|) / Real.pi ∨
        M = 1 / 2 + Real.arctan (|val x| / |val y|) / Real.pi := by
      rw [hM, inv]
      split_ifs
      · left; field_simp
      · right; field_simp; ring
    rcases e with e | e <;> rw [e] <;>
      refine le_trans ?_ (big (by linarith only [t0, t1, num])) <;> rw [abs_le] <;> constructor <;> linarith only [t0, t1]
  · rw [ite_eq_right c1]
    have hmx' : 2 ^ (-1000 : ℤ) ≤ |val x| := by
      rcases le_max_iff.1 hmx with h | h
      · have := rn c1
        rw [div_le_iff₀ px] at this
        linarith only [this, h, px]
      · exact h
    by_cases c2 : 0 < val x
    · rw [ite_eq_left c2]
      have eM' : M = Real.arctan (|val y| / |val x|) / Real.pi := by rw [hM, ite_eq_left c2]
      rcases hq (hx.2 c2) fy fx hmx' py fa fb va vb (rn c1) with h | ⟨h1, h2⟩
      · left
        rw [h, sp64_sgn]
        split_ifs <;> decide +kernel
      · right
        rw [← eM'] at h2
        exact ⟨fy, fx, y0, x0, sgn _ h1 h2⟩
    · right
      refine ⟨fy, fx, y0, x0, ?_⟩
      rw [ite_eq_right c2]
      refine sgn _ f1 ?_
      obtain ⟨t0, t1⟩ := small (div_pos py px) (rn c1)
      have e : M = 1 - Real.arctan (|val y| / |val x|) / Real.pi := by
        rw [hM, ite_eq_right c2]; field_simp
      rw [v1, e]
      refine le_trans ?_ (big (by linarith only [t1, num]))
      rw [abs_le]; constructor <;> linarith only [t0, t1]

/-! ## The programs -/

/-- The program around the far quotients `q`. -/
private theorem a2pRow_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {c : ℝ} (hc : 1 ≤ c)
    {q : Exp (.f64 :: .f64 :: Flat) .f64} {qF : Binary64 → Binary64 → Binary64} (y x : Binary64)
    (he : ∀ a b, q.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons b (.cons a (flatEnv y x))) = qF a b)
    (hq : (bits64 x).toNat < (0x8000000000000000#64).toNat → Fin64 y → Fin64 x → 2 ^ (-1000 : ℤ) ≤ |val x| → 0 < |val y| →
      Fin64 (d64 (absW y).toNat) → Fin64 (d64 (absW x).toNat) → val (d64 (absW y).toNat) = |val y| →
      val (d64 (absW x).toNat) = |val x| → |val y| / |val x| ≤ 1 / 2 ^ 54 →
      qF (d64 (absW y).toNat) (d64 (absW x).toNat) = a2pNaN ∨ (Fin64 (qF (d64 (absW y).toNat) (d64 (absW x).toNat)) ∧
        |val (qF (d64 (absW y).toNat) (d64 (absW x).toNat)) - Real.arctan (|val y| / |val x|) / Real.pi| ≤
          c * ulp (Real.arctan (|val y| / |val x|) / Real.pi))) :
    ExecFloat.Binary.isNaN ((a2pRow q).runM m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 ((a2pRow q).runM m y x) ∧
        |val ((a2pRow q).runM m y x) - atan2piR (val y) (val x)| ≤ c * ulp (atan2piR (val y) (val x))) := by
  unfold a2pRow Fn2D.runM
  rcases rowNear_casesM Mathri.Atanpi.F32.CR.Atan2Row.tab (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (kmPiIR kcW) (farMIR wHalf64 wOne64 q) m (fun w => ExecFloat.Binary.ofNatBits w) y x with
    ⟨hn, e⟩ | ⟨fy, fx, y0, x0, H, A₀, C₀, i, j, a, b, ρ, hj, hq', hb1, hb2, A, e⟩
  · have e2 := e.trans (farMIR_evalM (by decide) (by decide) m (fun w => ExecFloat.Binary.ofNatBits w) (qF := qF) y x he)
    have f := farM_atan2pi hc hn hq
    rw [← e2] at f
    exact f
  · refine .inr ⟨fy, fx, y0, x0, ?_⟩
    rw [kmPiIR_evalM] at e
    have r := kmPiF_close A hm hq' hb1 hb2 kcW_polyM (by
      obtain ⟨n, h0, h1⟩ := oct_const Mathri.Atanpi.F32.CR.Atan2Row.octs Mathri.Atanpi.F32.CR.Atan2Row.h_close hj A
      rw [h1, h0, show 1 / Real.pi * (Real.pi / 2) = 1 / 2 by field_simp]
      unfold Mathri.Atanpi.F32.CR.Atan2Row.h
      norm_num)
    rw [← e, one_div_mul_eq_div] at r
    exact ⟨r.1, r.2.trans (le_mul_of_one_le_left ((abs_nonneg _).trans r.2) hc)⟩

/-- **`atan2pi` in a directed mode**: NaN, or within an ulp on finite nonzero `y`, `x`. -/
theorem a2pFn_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (y x : Binary64) :
    ExecFloat.Binary.isNaN (a2pFn.runM m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (a2pFn.runM m y x) ∧
        |val (a2pFn.runM m y x) - atan2piR (val y) (val x)| ≤ 1 * ulp (atan2piR (val y) (val x))) := by
  refine a2pRow_spec hm le_rfl y x (fun a b => a2pTightIR_evalM m _ a b y x) fun sx fy fx hx hy _ _ va vb h54 => ?_
  have hb0 : 2 ^ 52 ≤ (absW x).toNat := by
    by_contra hc
    rw [sp64_absW] at hc
    have h1 := abs_lt_of_word fx (T := 1) le_rfl (by omega)
    have h2 : (2 : ℝ) ^ (((1 : ℕ) : ℤ) - 1023) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, hx]
  have fin : ∀ u : Binary64, Fin64 u → (absW u).toNat < 0x7ff0000000000000 := by
    intro u fu
    rw [sp64_absW]; have := sp64_fin_lt fu; omega
  have r := a2pTight_spec hm (fin y fy) (fin x fx) hb0 (by rw [va, vb]; exact h54)
  rw [va, vb] at r
  rw [a2pTightX_eq m sx]
  rwa [one_mul]

/-- **The loose program**: NaN, or within 16 ulp. -/
theorem a2pLooseFn_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (y x : Binary64) :
    ExecFloat.Binary.isNaN (a2pLooseFn.runM m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (a2pLooseFn.runM m y x) ∧
        |val (a2pLooseFn.runM m y x) - atan2piR (val y) (val x)| ≤ 16 * ulp (atan2piR (val y) (val x))) := by
  refine a2pRow_spec hm (by norm_num) y x (qF := a2pLoose m) (fun a b => rfl) fun _ fy fx hx hy fa fb va vb h54 => ?_
  have r := a2pLoose_spec m fa fb (by rw [va]; exact hy) (by rw [vb]; exact (two_zpow_pos _).trans_le hx)
    (by rw [va, vb]; exact h54)
  rw [va, vb] at r
  exact .inr r

end Mathri.Atanpi.F64.AnyMode
