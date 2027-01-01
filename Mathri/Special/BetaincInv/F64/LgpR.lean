/-
`lgpT`: `log2(1 + H)` for a pair `H > -1/2`, to `2^-64` relatively (`lgp_near`); below, `log2` of the other pair (`lgp_far`).
-/
module

public import Mathri.Special.BetaincInv.F64.IrA
public import Mathri.Special.BetaincInv.F64.Lg1mR
import Mathri.Special.BetaincReg.F64.KerS
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.GammaIncInv.F64.StepOk
import Mathri.F64.Interval
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64
open Mathri.Special.GammaIncInv.F64 (absD absD_val)

/-- `|log2(1 + H)|` is not small beside `H`. -/
theorem lg_low {H : ℝ} (h : -1 < H) (h2 : H ≤ 1) : 1 / 2 * |H| ≤ |Real.logb 2 (1 + H)| := by
  have p : 0 < 1 + H := by linarith only [h]
  have L0 := Mathri.Real.log2_pos
  have L1 := Real.log_two_lt_d9
  have l1 := Real.log_le_sub_one_of_pos p
  have l2 := Real.log_le_sub_one_of_pos (inv_pos.2 p)
  rw [Real.log_inv] at l2
  rw [Real.logb, abs_div, abs_of_pos L0, le_div_iff₀ L0]
  have k : 1 / 2 * |H| * Real.log 2 ≤ 1 / 2 * |H| := by
    have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith only [L1]) (by positivity : 0 ≤ 1 / 2 * |H|)
    linarith only [this]
  refine k.trans ?_
  rcases le_or_gt H 0 with c | c
  · rw [abs_of_nonpos c]
    have := neg_abs_le (Real.log (1 + H))
    linarith only [this, l1, c]
  · rw [abs_of_pos c]
    have i : 1 / 2 * H ≤ 1 - (1 + H)⁻¹ := by
      rw [show 1 - (1 + H)⁻¹ = H / (1 + H) by field_simp; ring, le_div_iff₀ p]
      have := mul_le_mul_of_nonneg_left h2 c.le
      linarith only [this]
    exact (show 1 / 2 * H ≤ Real.log (1 + H) by linarith only [l2, i]).trans (le_abs_self _)

/-- `log2(1 + δ)` is small with `δ`. -/
theorem lg_up {δ : ℝ} (h : |δ| ≤ 1 / 8) : |Real.logb 2 (1 + δ)| ≤ 2 * |δ| := by
  have h' := abs_le.1 h
  have p : 0 < 1 + δ := by linarith only [h'.1]
  have L0 := Mathri.Real.log2_pos
  have L2 := Mathri.Real.log2_gt
  have d0 := abs_nonneg δ
  have l1 := Real.log_le_sub_one_of_pos p
  have l2 := Real.log_le_sub_one_of_pos (inv_pos.2 p)
  rw [Real.log_inv] at l2
  have i : |1 - (1 + δ)⁻¹| ≤ 8 / 7 * |δ| := by
    rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp; ring, abs_div, abs_of_pos p, div_le_iff₀ p]
    have := mul_le_mul_of_nonneg_left (show 7 / 8 ≤ 1 + δ by linarith only [h'.1]) d0
    linarith only [this]
  rw [Real.logb, abs_div, abs_of_pos L0, div_le_iff₀ L0]
  have k : 2 * |δ| * (6 / 10) ≤ 2 * |δ| * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith only [L2]) (by positivity)
  refine le_trans ?_ k
  exact abs_le.2 ⟨by linarith only [l2, (abs_le.1 i).1, d0], by linarith only [l1, le_abs_self δ, d0]⟩

private theorem ones : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 ∧ Fin64 (d64 0x0) ∧ val (d64 0x0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨g, w⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
  push_cast at v w
  exact ⟨f, v, g, w⟩

/-- `1 + H`. -/
theorem one_add {hh hl : Binary64} {H : ℝ} (hp : Dw 0 (hh, hl) H) (h0 : -(51 / 100) ≤ H) (h1 : H ≤ 2 ^ 880) :
    Dw 4 (pAd2 (d64 0x3ff0000000000000, d64 0x0) (hh, hl)) (1 + H) ∧ Nm (pAd2 (d64 0x3ff0000000000000, d64 0x0) (hh, hl)) := by
  obtain ⟨o1, o2, z1, z2⟩ := ones
  have o := (Dw.single o1 z1 z2).1
  rw [o2] at o
  have b : (1 : ℝ) ≤ 2 ^ 880 := one_le_pow₀ (by norm_num)
  have b2 : (2 : ℝ) ^ 880 * 2 ≤ 2 ^ 899 := by norm_num
  have aH : |H| ≤ 2 ^ 880 := abs_le.2 ⟨by linarith only [h0, b], h1⟩
  obtain ⟨g, n⟩ := Da.add o hp (by rw [abs_one]; linarith only [b, b2]) (by linarith only [aH, b2])
  have X0 : 0 < 1 + H := by linarith only [h0]
  have a2 : 1 + |H| ≤ 4 * (1 + H) := by
    rcases abs_cases H with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith only [h0]
  rw [abs_one, abs_of_pos X0] at n
  refine ⟨Da.mono g ?_, n (by linarith only [X0]) (by linarith only [a2, X0])⟩
  rw [abs_one, abs_of_pos X0]
  linarith only [a2]

/-- A pair as the program returns it. -/
theorem tP_pair (p : Pair) : ((tP p).1, (tP p).2.1) = p := rfl

private theorem lgn_t (f : Bool) (hh hl oh ol : Binary64) : lgnT f hh hl oh ol true = tP (lg1m f (-hh, -hl)) := by
  unfold lgnT
  dsimp only [bnd]
  simp only [ite_true]
private theorem lgn_f (f : Bool) (hh hl : Binary64) (o : Pair) : lgnT f hh hl o.1 o.2 false = tP (pNeg (lg1m f (pDivN f (hh, hl) o))) := by
  unfold lgnT
  dsimp only [bnd]
  simp only [Bool.false_eq_true, ite_false]
  rw [tP_pair]
  generalize lg1m f _ = P
  rfl

/-- The branch for a small `H`. -/
private theorem lgn_ok (f : Bool) {hh hl : Binary64} {H : ℝ} (hp : Dw 0 (hh, hl) H) (hs : |H| ≤ 17 / 16 / 2 ^ 21) (n : Bool) {o : Pair}
    (ho : Dw 4 o (1 + H)) :
    Da (1 / 2 ^ 65 * |H| + 1 / 2 ^ 850) ((lgnT f hh hl o.1 o.2 n).1, (lgnT f hh hl o.1 o.2 n).2.1) (Real.logb 2 (1 + H)) := by
  have H0 := abs_nonneg H
  have hs' := abs_le.1 hs
  cases n with
  | true =>
    rw [lgn_t, tP_pair]
    have hn := Dw.neg hp
    rw [show pNeg (hh, hl) = (-hh, -hl) from rfl] at hn
    have := lg1m_any f hn (by rw [abs_neg]; exact hs.trans (by norm_num))
    rw [abs_neg, sub_neg_eq_add] at this
    refine Da.mono this ?_
    linarith only [H0, show (1 : ℝ) / 2 ^ 860 ≤ 1 / 2 ^ 850 by norm_num]
  | false =>
    rw [lgn_f, tP_pair]
    have X0 : 0 < 1 + H := by linarith only [hs'.1]
    obtain ⟨O, hO⟩ : ∃ O, O = val o.1 + val o.2 := ⟨_, rfl⟩
    have eO := ho.err
    rw [← hO, abs_of_pos X0] at eO
    have eO' := abs_le.1 eO
    have O1 : 9 / 10 ≤ O := by linarith only [eO'.1, hs'.1]
    have O2 : O ≤ 2 := by linarith only [eO'.2, hs'.2]
    have O0 : 0 < O := by linarith only [O1]
    have aHO : |H / O| ≤ 10 / 9 * |H| := by
      rw [abs_div, abs_of_pos O0, div_le_iff₀ O0]
      have := mul_le_mul_of_nonneg_left O1 H0
      linarith only [this]
    have b : (2 : ℝ) ≤ 2 ^ 890 := by norm_num
    have g := pDivN_any f hp (Da.self ho) (M := 2) (by norm_num) (by norm_num) (by rw [← hO, abs_of_pos O0]; exact le_trans (by norm_num) O1)
      (by rw [← hO, abs_of_pos O0]; exact O2) (by rw [← hO]; linarith only [aHO, hs]) (by linarith only [hs, b])
    rw [← hO, abs_of_pos O0] at g
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = val (pDivN f (hh, hl) o).1 + val (pDivN f (hh, hl) o).2 := ⟨_, rfl⟩
    have eQ := g.err
    rw [← hQ] at eQ
    have t1 : (2 : ℝ) / 2 ^ 870 / O ≤ 3 / 2 ^ 870 := by
      rw [div_le_iff₀ O0]
      have := mul_le_mul_of_nonneg_left O1 (by positivity : (0 : ℝ) ≤ 3 / 2 ^ 870)
      linarith only [this, (by positivity : (0 : ℝ) < 1 / 2 ^ 870)]
    have n1 : (1 : ℝ) / 2 ^ 870 ≤ 1 / 2 ^ 100 := by norm_num
    -- against H/(1 + H)
    have d : |Q * (1 + H) - H| ≤ 1 / 2 ^ 96 * |H| + 4 / 2 ^ 870 := by
      have e1 : Q * (1 + H) - H = (Q - H / O) * (1 + H) + H / O * (1 + H - O) := by field_simp; ring
      rw [e1]
      have t := abs_add_le ((Q - H / O) * (1 + H)) (H / O * (1 + H - O))
      rw [abs_mul, abs_mul, abs_of_pos X0, abs_sub_comm (1 + H)] at t
      have X1 : 1 + H ≤ 101 / 100 := by linarith only [hs'.2]
      have m1 := mul_le_mul eQ X1 X0.le ((abs_nonneg _).trans eQ)
      have m2 := mul_le_mul aHO (eO.trans (show _ ≤ (5 : ℝ) / 2 ^ 100 by linarith only [X1])) (abs_nonneg _) (by positivity)
      linarith only [t, m1, m2, aHO, t1, H0, (by positivity : (0 : ℝ) < 1 / 2 ^ 870)]
    have aQ := abs_sub_abs_le_abs_sub Q (H / O)
    have p := lg1m_any f (Da.self g) (by rw [← hQ]; linarith only [aQ, eQ, t1, aHO, hs, n1, H0])
    rw [← hQ] at p
    have δs : |H - Q * (1 + H)| ≤ 1 / 8 := by rw [abs_sub_comm]; linarith only [d, hs, n1]
    have l := lg_up δs
    rw [abs_sub_comm] at l
    have Q1 : 0 < 1 - Q := by linarith only [le_abs_self Q, aQ, eQ, t1, aHO, hs, n1, H0]
    have e3 : Real.logb 2 (1 + (H - Q * (1 + H))) = Real.logb 2 (1 - Q) + Real.logb 2 (1 + H) := by
      rw [← Real.logb_mul Q1.ne' X0.ne']; congr 1; ring
    have q := Da.neg (Da.to p (Y := -Real.logb 2 (1 + H)) (F := 2 * (1 / 2 ^ 96 * |H| + 4 / 2 ^ 870)) (by
      rw [sub_neg_eq_add, ← e3]; linarith only [l, d]))
    rw [neg_neg] at q
    refine Da.mono q ?_
    linarith only [aQ, eQ, t1, aHO, H0, show (1 : ℝ) / 2 ^ 860 + 30 / 2 ^ 870 ≤ 1 / 2 ^ 850 by norm_num]

private theorem lgp_eq (f tb : Bool) (hh hl Th Tl : Binary64) : lgpT f hh hl tb Th Tl =
    if decide (absD hh < d64 0x3ea0000000000000) = true then lgnT f hh hl (pAd2 (d64 0x3ff0000000000000, d64 0x0) (hh, hl)).1
      (pAd2 (d64 0x3ff0000000000000, d64 0x0) (hh, hl)).2 (decide (hh < d64 0x0))
    else if decide (d64 0xbfe0000000000000 < hh) = true then tP (m300 false (lg2 f (pAd2 (d64 0x3ff0000000000000, d64 0x0) (hh, hl))))
    else tP (m300 tb (lg2 f (Th, Tl))) := by
  unfold lgpT
  dsimp only [bnd, tP]
  cases decide (absD hh < d64 0x3ea0000000000000) <;> cases decide (d64 0xbfe0000000000000 < hh) <;> rfl

/-- **Above `-1/2`.** -/
theorem lgp_near (f tb : Bool) {hh hl Th Tl : Binary64} {H : ℝ} (hp : Dw 0 (hh, hl) H) (h0 : -(1 / 2) < val hh) (h1 : H ≤ 2 ^ 880) :
    Da (1 / 2 ^ 64 * |Real.logb 2 (1 + H)| + 1 / 2 ^ 850) ((lgpT f hh hl tb Th Tl).1, (lgpT f hh hl tb Th Tl).2.1) (Real.logb 2 (1 + H)) := by
  obtain ⟨c1, v1⟩ : Fin64 (d64 0x3ea0000000000000) ∧ val (d64 0x3ea0000000000000) = 1 / 2 ^ 21 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ea0000000000000) (q := 1 / 2 ^ 21) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨c2, v2⟩ : Fin64 (d64 0xbfe0000000000000) ∧ val (d64 0xbfe0000000000000) = -(1 / 2) := by
    obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  have fa : Fin64 (absD hh) := (absD_val hp.fh).1
  have va : val (absD hh) = |val hh| := (absD_val hp.fh).2
  have eH : val hh + val hl = H := by
    have := hp.err
    rw [zero_div, zero_mul] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have sh := hp.sh
  dsimp only at sh
  have sh' := abs_le.1 sh
  have aH : |val hh| * (1 - 1 / 2 ^ 50) ≤ |H| ∧ |H| ≤ |val hh| * (1 + 1 / 2 ^ 50) := by
    have t1 := abs_add_le (val hh) (val hl)
    have t2 := abs_sub_abs_le_abs_sub (val hh) (-val hl)
    rw [sub_neg_eq_add, abs_neg] at t2
    rw [eH] at t1 t2
    constructor <;> linarith only [t1, t2, sh]
  have H1 : -(501 / 1000) ≤ H := by
    rcases le_or_gt (val hh) 0 with c | c
    · rw [abs_of_nonpos c] at sh'; linarith only [sh'.1, eH, h0]
    · rw [abs_of_pos c] at sh'; linarith only [sh'.1, eH, c]
  obtain ⟨o1, o2⟩ := one_add hp (by linarith only [H1]) h1
  have k : decide (d64 0xbfe0000000000000 < hh) = true := decide_eq_true ((lt_iff c2 hp.fh).2 (by rw [v2]; exact h0))
  rw [lgp_eq, k]
  cases c : decide (absD hh < d64 0x3ea0000000000000) with
  | true =>
    have := of_decide_eq_true c
    rw [lt_iff fa c1, va, v1] at this
    have hs : |H| ≤ 17 / 16 / 2 ^ 21 := by linarith only [aH.2, this]
    rw [ite_eq_left rfl]
    refine Da.mono (lgn_ok f hp hs _ o1) ?_
    have := lg_low (H := H) (by linarith only [H1]) (by linarith only [le_abs_self H, hs])
    linarith only [this]
  | false =>
    have := of_decide_eq_false c
    rw [lt_iff fa c1, va, v1, not_lt] at this
    rw [ite_eq_right (by decide), ite_eq_left rfl, tP_pair]
    have X0 : 0 < 1 + H := by linarith only [H1]
    have g := (lg300_spec f false (k := 4) (X := 1 + H) (by simp only [s300, Bool.false_eq_true, ite_false, mul_one]; exact o1) o2 X0
      (by
        simp only [s300, Bool.false_eq_true, ite_false, mul_one]
        have b : (1 : ℝ) / 2 ^ 890 ≤ 1 / 4 := by norm_num
        have b2 : (2 : ℝ) ^ 880 + 1 ≤ 2 ^ 890 := by norm_num
        exact ⟨by rw [abs_of_pos X0]; linarith only [H1, b], by rw [abs_of_pos X0]; linarith only [h1, b2]⟩) (by norm_num)).1
    simp only [Bool.false_eq_true, ite_false] at g
    refine Da.mono g ?_
    have low : 1 / 2 ^ 23 ≤ |Real.logb 2 (1 + H)| := by
      rcases le_or_gt H 1 with d | d
      · have := lg_low (H := H) (by linarith only [H1]) d
        linarith only [this, aH.1, ‹1 / 2 ^ 21 ≤ |val hh|›]
      · have : 1 ≤ Real.logb 2 (1 + H) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) X0, Real.rpow_one]; linarith only [d]
        linarith only [this, le_abs_self (Real.logb 2 (1 + H))]
    linarith only [low, (by positivity : (0 : ℝ) < 1 / 2 ^ 850)]

/-- **At or below `-1/2`.** -/
theorem lgp_far (f tb : Bool) {hh hl Th Tl : Binary64} (fh : Fin64 hh) (h0 : val hh ≤ -(1 / 2)) :
    lgpT f hh hl tb Th Tl = tP (m300 tb (lg2 f (Th, Tl))) := by
  obtain ⟨c1, v1⟩ : Fin64 (d64 0x3ea0000000000000) ∧ val (d64 0x3ea0000000000000) = 1 / 2 ^ 21 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ea0000000000000) (q := 1 / 2 ^ 21) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨c2, v2⟩ : Fin64 (d64 0xbfe0000000000000) ∧ val (d64 0xbfe0000000000000) = -(1 / 2) := by
    obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  have k1 : decide (absD hh < d64 0x3ea0000000000000) = false := decide_eq_false (by
    rw [lt_iff (absD_val fh).1 c1, (absD_val fh).2, v1, not_lt, abs_of_neg (by linarith only [h0])]
    linarith only [h0, show (1 : ℝ) / 2 ^ 21 ≤ 1 / 2 by norm_num])
  have k2 : decide (d64 0xbfe0000000000000 < hh) = false := decide_eq_false (by rw [lt_iff c2 fh, v2, not_lt]; exact h0)
  rw [lgp_eq, k1, k2]; rfl

end Mathri.Special.BetaincInv.F64
