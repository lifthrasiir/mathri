/-
**The programs of `x·g(y)` in binary64 are within 4 ulp** (`xlFn_spec`), around an `L` within
`(1 + 2^-20)·2^-52` relative of `g(y)` (`IsLog`), a logarithm within one ulp: 2 ulp of the result
from `L`, one from the product, and half of one in the subnormal range.
-/
module

public import Mathri.Special.F64.XLogFn
import Mathri.F64.Ovf
import Mathri.F64.Err
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.Special.F64.UlpRel

@[expose] public section

namespace Mathri.F64.XLog

open Mathri.F64 Mathri.F64.Pair FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem ulp_nonneg (v : ℝ) : 0 ≤ ulp v := by
  obtain ⟨c, -, hc, -⟩ := ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

private theorem max_eq : max64 = (Model.posMaxFinite fmt).toReal := by
  rw [max64_def, posMax_eq, show ((2 : ℝ) ^ (971 : ℤ)) = 2 ^ 971 from zpow_natCast 2 971]; norm_num

/-- The product of two magnitudes. -/
private theorem prod_pos {a b : Binary64} {G : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : 0 ≤ val b) (hG : 0 ≤ G) (h : |val b - G| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 52 * G) :
    (Fin64 (a * b) ∧ |val (a * b) - val a * G| ≤ 2 ^ (2 : ℤ) * ulp (val a * G)) ∨
      (a * b = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
        max64 < val a * G + 2 ^ (2 : ℤ) * ulp (val a * G)) := by
  have s0 : 0 ≤ val a * G := mul_nonneg ha.le hG
  have e1 : |val a * val b - val a * G| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 52 * (val a * G) := by
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    have := mul_le_mul_of_nonneg_left h ha.le
    linarith only [this]
  have hu := ulp_ge (val a * G)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_nonneg s0] at hu
  have hη : η ≤ ulp (val a * G) / 2 := by
    obtain ⟨c, hc, hu', -, -⟩ := ulp_spec (val a * G)
    have h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp (val a * G) := by
      rw [hu']; exact zpow_le_zpow_right₀ (by norm_num) hc
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
      rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    show (2 : ℝ) ^ (-1075 : ℤ) ≤ _
    rw [h2] at h1
    generalize (2 : ℝ) ^ (-1075 : ℤ) = q at *
    linarith only [h1]
  have p4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  rw [p4]
  obtain ⟨c1, c2⟩ := abs_le.1 e1
  have fin : Fin64 (a * b) → |val (a * b) - val a * G| ≤ 4 * ulp (val a * G) := fun f => by
    have r := roundAt_err (val a * val b)
    rw [← mul_val f, u_val, abs_of_nonneg (mul_nonneg ha.le hb)] at r
    obtain ⟨d1, d2⟩ := abs_le.1 r
    generalize η = e at *
    generalize ulp (val a * G) = U at *
    rw [abs_le]; constructor <;> linarith only [c1, c2, d1, d2, hu, hη, s0]
  rcases eq_or_lt_of_le hb with h0 | h0
  · have f : Fin64 (a * b) := mul_fin fa fb (by
      rw [← h0, mul_zero, abs_zero]; exact (two_zpow_pos _).le)
    exact .inl ⟨f, fin f⟩
  · rcases mul_ovf fa fb (mul_pos ha h0) with ⟨f, -⟩ | ⟨f, hm⟩
    · exact .inl ⟨f, fin f⟩
    · refine .inr ⟨f, ?_⟩
      rw [max_eq]
      linarith only [hm, c2, hu, s0]

private theorem inf_neg : -(ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) =
    ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by decide

/-- **The signed product**, from the product of the magnitudes. -/
theorem sprod_of {p : ℤ} {c : ℝ} (hp : (2 : ℝ) ^ p ≤ 4) (hc : c ≤ 1 / 2)
    (hP : ∀ {a b : Binary64} {G : ℝ}, Fin64 a → Fin64 b → 0 < val a → 0 ≤ val b → 0 ≤ G →
      |val b - G| ≤ c * G → (Fin64 (a * b) ∧ |val (a * b) - val a * G| ≤ 2 ^ p * ulp (val a * G)) ∨
        (a * b = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
          max64 < val a * G + 2 ^ p * ulp (val a * G)))
    {x L : Binary64} {G : ℝ} (fx : Fin64 x) (fL : Fin64 L) (hx : val x ≠ 0)
    (h : |val L - G| ≤ c * |G|) : Close64 (sprod x L) (val x * G) p := by
  have z : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
  -- the magnitudes
  obtain ⟨a, ha, fa, a0, va⟩ : ∃ a, a = (if decide (x < d64 0) then -x else x) ∧ Fin64 a ∧
      0 < val a ∧ val a = |val x| := by
    refine ⟨_, rfl, ?_⟩
    by_cases k : x < d64 0
    · have k' := (lt_iff fx z.1).1 k
      rw [z.2] at k'
      rw [ite_eq_left (decide_eq_true k), val_neg fx]
      exact ⟨neg_fin fx, by linarith only [k'], (abs_of_neg k').symm⟩
    · have k' := not_lt.1 (fun j => k ((lt_iff fx z.1).2 j))
      rw [z.2] at k'
      rw [ite_eq_right (fun j => k (of_decide_eq_true j))]
      exact ⟨fx, lt_of_le_of_ne k' hx.symm, (abs_of_nonneg k').symm⟩
  obtain ⟨b, hb, fb, b0, vb⟩ : ∃ b, b = (if decide (L < d64 0) then -L else L) ∧ Fin64 b ∧
      0 ≤ val b ∧ val b = |val L| := by
    refine ⟨_, rfl, ?_⟩
    by_cases k : L < d64 0
    · have k' := (lt_iff fL z.1).1 k
      rw [z.2] at k'
      rw [ite_eq_left (decide_eq_true k), val_neg fL]
      exact ⟨neg_fin fL, by linarith only [k'], (abs_of_neg k').symm⟩
    · have k' := not_lt.1 (fun j => k ((lt_iff fL z.1).2 j))
      rw [z.2] at k'
      rw [ite_eq_right (fun j => k (of_decide_eq_true j))]
      exact ⟨fL, k', (abs_of_nonneg k').symm⟩
  have hbG : |val b - abs G| ≤ c * |G| := by
    rw [vb]; exact (abs_abs_sub_abs_le _ _).trans h
  have key := hP fa fb a0 b0 (abs_nonneg G) hbG
  rw [va, ← abs_mul] at key
  have us : ulp |val x * G| = ulp (val x * G) := by
    rcases abs_cases (val x * G) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    exact ulp_neg _
  rw [us] at key
  -- the sign of `L` is that of `G`
  have sL : (L < d64 0 → G < 0) ∧ (¬ L < d64 0 → 0 ≤ G) := by
    have h' := h.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg G))
    obtain ⟨h1, h2⟩ := abs_le.1 h'
    constructor
    · intro k
      have k' := (lt_iff fL z.1).1 k
      rw [z.2] at k'
      by_contra hc
      rw [abs_of_nonneg (not_lt.1 hc)] at h1
      linarith only [h1, k', not_lt.1 hc]
    · intro k
      have k' := not_lt.1 (fun j => k ((lt_iff fL z.1).2 j))
      rw [z.2] at k'
      by_contra hc
      rw [abs_of_neg (not_le.1 hc)] at h2
      linarith only [h2, k', not_le.1 hc]
  have hs : sprod x L = if decide (x < d64 0) then (if decide (L < d64 0) then a * b else -(a * b))
      else if decide (L < d64 0) then -(a * b) else a * b := by rw [ha, hb]; rfl
  -- a product with the sign of a nonnegative, or of a negative, result
  have cp : 0 ≤ val x * G → Close64 (a * b) (val x * G) p := fun hp => by
    rw [abs_of_nonneg hp] at key
    rcases key with k | ⟨k1, k2⟩
    · exact .inl k
    · refine .inr ⟨?_, by rw [abs_of_nonneg hp]; exact k2⟩
      rw [k1, infOf64, ite_eq_right (not_lt.2 hp)]
  have cn : val x * G < 0 ∨ val x * G = 0 → Close64 (-(a * b)) (val x * G) p := fun hn => by
    have hn' : val x * G ≤ 0 := hn.elim le_of_lt le_of_eq
    rw [abs_of_nonpos hn'] at key
    rcases key with ⟨f, k⟩ | ⟨k1, k2⟩
    · refine .inl ⟨neg_fin f, ?_⟩
      rw [val_neg f, show -val (a * b) - val x * G = -(val (a * b) - -(val x * G)) by ring, abs_neg]
      exact k
    · rcases hn with hn | hn
      · refine .inr ⟨?_, by rw [abs_of_neg hn]; exact k2⟩
        rw [k1, infOf64, ite_eq_left hn, inf_neg]
      · rw [hn, neg_zero, zero_add] at k2
        exfalso
        have := ulp_le_add 0
        rw [abs_zero, mul_zero, zero_add] at this
        have m1 : (4 : ℝ) ≤ max64 := by
          rw [max_eq]
          refine le_trans ?_ big_le_posMax
          rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have t5 : (1 : ℝ) / 2 ^ 500 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        have k3 := mul_le_mul_of_nonneg_right hp (ulp_nonneg 0)
        linarith only [k2, k3, this, m1, t5]
  rw [hs]
  by_cases k : x < d64 0
  · have k' := (lt_iff fx z.1).1 k
    rw [z.2] at k'
    rw [ite_eq_left (decide_eq_true k)]
    by_cases j : L < d64 0
    · rw [ite_eq_left (decide_eq_true j)]
      exact cp (mul_nonneg_of_nonpos_of_nonpos k'.le (sL.1 j).le)
    · rw [ite_eq_right (fun i => j (of_decide_eq_true i))]
      exact cn (lt_or_eq_of_le (mul_nonpos_of_nonpos_of_nonneg k'.le (sL.2 j)))
  · have k' := not_lt.1 (fun j => k ((lt_iff fx z.1).2 j))
    rw [z.2] at k'
    rw [ite_eq_right (fun i => k (of_decide_eq_true i))]
    by_cases j : L < d64 0
    · rw [ite_eq_left (decide_eq_true j)]
      exact cn (lt_or_eq_of_le (mul_nonpos_of_nonneg_of_nonpos k' (sL.1 j).le))
    · rw [ite_eq_right (fun i => j (of_decide_eq_true i))]
      exact cp (mul_nonneg k' (sL.2 j))

/-- `sprod` around a logarithm within one ulp. -/
theorem sprod_spec {x L : Binary64} {G : ℝ} (fx : Fin64 x) (fL : Fin64 L) (hx : val x ≠ 0)
    (h : |val L - G| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 52 * |G|) : Close64 (sprod x L) (val x * G) 2 :=
  sprod_of (by norm_num) (by norm_num) prod_pos fx fL hx h

/-- `l` is `g` on the binary64 numbers above `lo`, within one ulp or so. -/
def IsLog (l : Binary64 → Binary64) (g : ℝ → ℝ) (lo : ℝ) : Prop :=
  ∀ y : Binary64, Fin64 y → lo < val y → Fin64 (l y) ∧
    |val (l y) - g (val y)| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 52 * |g (val y)|

/-! ## The special inputs -/

private theorem pos_word {x : Binary64} (h : Pos x) :
    (wd x).toNat < (0x8000000000000000#64).toNat := by
  rw [wd_toNat]
  rcases h with rfl | ⟨f, h⟩
  · decide
  · by_contra hc
    have := (val_word_sign x f).2.1 (not_lt.1 hc)
    linarith only [this, h]

private theorem neg_word {x : Binary64} (h : Neg x) :
    ¬ (wd x).toNat < (0x8000000000000000#64).toNat := by
  rw [wd_toNat]
  rcases h with rfl | ⟨f, h⟩
  · decide
  · intro hc
    have := (val_word_sign x f).1 hc
    linarith only [this, h]

private theorem sInf_pos {x : Binary64} (h : Pos x) : sInf x = inf64 := by
  unfold sInf; rw [ite_eq_left (decide_eq_true (pos_word h))]; rfl
private theorem sInf_neg {x : Binary64} (h : Neg x) : sInf x = ninf64 := by
  unfold sInf; rw [ite_eq_right (fun k => neg_word h (of_decide_eq_true k))]; rfl
private theorem nInf_pos {x : Binary64} (h : Pos x) : nInf x = ninf64 := by
  unfold nInf; rw [ite_eq_left (decide_eq_true (pos_word h))]; rfl
private theorem nInf_neg {x : Binary64} (h : Neg x) : nInf x = inf64 := by
  unfold nInf; rw [ite_eq_right (fun k => neg_word h (of_decide_eq_true k))]; rfl

private theorem not_nan {x : Binary64} (h : ExecFloat.Binary.isNaN x = false) :
    ¬ (0x7ff0000000000000#64).toNat < (wAbs x).toNat := fun k => by
  rw [(nan_iff_wAbs x).2 k] at h; exact Bool.noConfusion h

private theorem wAbs_zero_iff (x : Binary64) : wAbs x = 0#64 ↔ Fin64 x ∧ val x = 0 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [wAbs_toNat] at h1
    exact zero_of_magword h1
  · rintro ⟨f, h⟩
    apply BitVec.eq_of_toNat_eq
    rw [wAbs_toNat, word_zero f h]; rfl

private theorem pn_props {x : Binary64} (h : Pos x ∨ Neg x) :
    ExecFloat.Binary.isNaN x = false ∧ wAbs x ≠ 0#64 := by
  rcases h with (rfl | ⟨f, h⟩) | (rfl | ⟨f, h⟩)
  · exact ⟨by decide, by decide⟩
  · exact ⟨not_nan_of_fin f, fun k => h.ne' ((wAbs_zero_iff x).1 k).2⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨not_nan_of_fin f, fun k => h.ne ((wAbs_zero_iff x).1 k).2⟩

/-- The cold function on `x ≠ 0` and no NaN. -/
private theorem cold_eq {lo pt x y : Binary64} (hx : Pos x ∨ Neg x)
    (hy : ExecFloat.Binary.isNaN y = false) :
    cold lo pt x y = if y = inf64 then sInf x else if y = ninf64 then qnan else if y < lo then qnan
      else if y < pt then nInf x else if pt < y then sInf x else qnan := by
  obtain ⟨h1, h2⟩ := pn_props hx
  have e1 : wd inf64 = 0x7ff0000000000000#64 := by decide
  have e2 : wd ninf64 = 0xfff0000000000000#64 := by decide
  unfold cold
  rw [ite_eq_right (fun k => not_nan h1 (of_decide_eq_true k)),
    ite_eq_right (fun k => not_nan hy (of_decide_eq_true k)),
    ite_eq_right (fun k => h2 (of_decide_eq_true k)), ← e1, ← e2]
  simp only [decide_eq_true_eq, wd_eq_iff]

/-- The main path is on finite `x ≠ 0` and finite `y > lo` alone. -/
private theorem shell_cold {lo pt x y : Binary64} (kr : Binary64 → Binary64 → Binary64)
    (h : ¬ (Fin64 x ∧ val x ≠ 0 ∧ Fin64 y ∧ lo < y)) : shell lo pt kr x y = cold lo pt x y := by
  unfold shell
  split_ifs with h1 h2 h3
  · refine absurd ⟨?_, ?_, (fin_iff_wAbs y).2 (of_decide_eq_true h2), of_decide_eq_true h3⟩ h
    all_goals
      have h1' := of_decide_eq_true h1
      have e := wAbs_toNat x
      have lt := (wAbs x).isLt
      rw [BitVec.toNat_sub] at h1'
      simp only [BitVec.toNat_ofNat] at h1'
    · exact (fin_iff_wAbs x).2 (by omega)
    · intro k
      have := word_zero ((fin_iff_wAbs x).2 (by omega)) k
      omega
  all_goals rfl

theorem shell_main {lo pt x y : Binary64} (kr : Binary64 → Binary64 → Binary64) (fx : Fin64 x)
    (hx : val x ≠ 0) (fy : Fin64 y) (hy : lo < y) : shell lo pt kr x y = kr x y := by
  unfold shell
  have h0 : (wAbs y).toNat < (0x7ff0000000000000#64).toNat := (fin_iff_wAbs y).1 fy
  have h1 := (fin_iff_wAbs x).1 fx
  have h2 : (wAbs x).toNat ≠ 0 := by rw [wAbs_toNat]; exact word_nonzero fx hx
  have h3 : (wAbs x - 1#64).toNat < (0x7fefffffffffffff#64).toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [ite_eq_left (decide_eq_true h3), ite_eq_left (decide_eq_true h0),
    ite_eq_left (decide_eq_true hy)]

private theorem qnan_nan : ExecFloat.Binary.isNaN qnan = true := by decide

theorem shell_ends {lo pt : Binary64} (flo : Fin64 lo) (fpt : Fin64 pt) (hlp : val lo < val pt)
    (kr : Binary64 → Binary64 → Binary64) : Ends (val lo) (val pt) (shell lo pt kr) := by
  have infp : ∀ x : Binary64, x = inf64 ∨ x = ninf64 → (Pos x ∨ Neg x) ∧ ¬ Fin64 x := by
    rintro x (rfl | rfl)
    · exact ⟨.inl (.inl rfl), by decide⟩
    · exact ⟨.inr (.inl rfl), by decide⟩
  have fne : ∀ y : Binary64, Fin64 y → y ≠ inf64 ∧ y ≠ ninf64 := fun y f =>
    ⟨by rintro rfl; exact absurd f (by decide), by rintro rfl; exact absurd f (by decide)⟩
  refine ⟨fun x y h => ?_, fun x y fx hx hy => ?_, fun x y hx hy => ?_, fun x y hx fy hy => ?_,
    fun x y h hy => ?_, fun x y h => ?_⟩
  · rw [shell_cold kr (fun k => h.elim (fun h => nan_not_fin h k.1)
        (fun h => nan_not_fin h k.2.2.1))]
    unfold cold
    by_cases h1 : (0x7ff0000000000000#64).toNat < (wAbs x).toNat
    · rw [ite_eq_left (decide_eq_true h1)]; exact qnan_nan
    · have h2 : (0x7ff0000000000000#64).toNat < (wAbs y).toNat :=
        (nan_iff_wAbs y).1 (h.resolve_left fun h => h1 ((nan_iff_wAbs x).1 h))
      rw [ite_eq_right (fun k => h1 (of_decide_eq_true k)), ite_eq_left (decide_eq_true h2)]
      exact qnan_nan
  · rw [shell_cold kr (fun k => k.2.1 hx)]
    unfold cold
    rw [ite_eq_right (fun k => not_nan (not_nan_of_fin fx) (of_decide_eq_true k)),
      ite_eq_right (fun k => not_nan hy (of_decide_eq_true k)),
      ite_eq_left (decide_eq_true ((wAbs_zero_iff x).2 ⟨fx, hx⟩))]
    rfl
  · rcases hy with rfl | ⟨fy, hy⟩
    · rw [shell_cold kr (fun k => absurd k.2.2.1 (by decide)), cold_eq hx (by decide),
        ite_eq_right (by decide), ite_eq_left rfl]
      exact qnan_nan
    · have hy' := (lt_iff fy flo).2 hy
      rw [shell_cold kr (fun k => absurd ((lt_iff flo fy).1 k.2.2.2) (not_lt.2 hy.le)),
        cold_eq hx (not_nan_of_fin fy), ite_eq_right (fne y fy).1, ite_eq_right (fne y fy).2,
        ite_eq_left hy']
      exact qnan_nan
  · obtain ⟨p, nf⟩ := infp x hx
    have a1 : ¬ y < lo := fun k => by
      have := (lt_iff fy flo).1 k; rw [hy] at this; exact absurd this (not_lt.2 hlp.le)
    have a2 : ¬ y < pt := fun k => by
      have := (lt_iff fy fpt).1 k; rw [hy] at this; exact lt_irrefl _ this
    have a3 : ¬ pt < y := fun k => by
      have := (lt_iff fpt fy).1 k; rw [hy] at this; exact lt_irrefl _ this
    rw [shell_cold kr (fun k => nf k.1), cold_eq p (not_nan_of_fin fy), ite_eq_right (fne y fy).1,
      ite_eq_right (fne y fy).2, ite_eq_right a1, ite_eq_right a2, ite_eq_right a3]
    exact qnan_nan
  · have fy : Fin64 y := h.elim (·.2.1) (·.1)
    have hlo : val lo ≤ val y := h.elim (·.2.2.le) (·.2.ge)
    have a1 : ¬ y < lo := fun k => absurd ((lt_iff fy flo).1 k) (not_lt.2 hlo)
    have a2 := (lt_iff fy fpt).2 hy
    have key : Pos x ∨ Neg x → shell lo pt kr x y = nInf x := fun p => by
      rw [shell_cold kr (fun k => h.elim (fun h => (infp x h.1).2 k.1)
          (fun h => absurd ((lt_iff flo fy).1 k.2.2.2) (not_lt.2 h.2.le))),
        cold_eq p (not_nan_of_fin fy), ite_eq_right (fne y fy).1, ite_eq_right (fne y fy).2,
        ite_eq_right a1, ite_eq_left a2]
    exact ⟨fun p => by rw [key (.inl p), nInf_pos p], fun p => by rw [key (.inr p), nInf_neg p]⟩
  · have key : Pos x ∨ Neg x → shell lo pt kr x y = sInf x := fun p => by
      rcases h with rfl | ⟨h1, fy, hy⟩
      · rw [shell_cold kr (fun k => absurd k.2.2.1 (by decide)), cold_eq p (by decide),
          ite_eq_left rfl]
      · have a1 : ¬ y < lo := fun k => absurd ((lt_iff fy flo).1 k) (not_lt.2 (hlp.trans hy).le)
        have a2 : ¬ y < pt := fun k => absurd ((lt_iff fy fpt).1 k) (not_lt.2 hy.le)
        rw [shell_cold kr (fun k => (infp x h1).2 k.1), cold_eq p (not_nan_of_fin fy),
          ite_eq_right (fne y fy).1, ite_eq_right (fne y fy).2, ite_eq_right a1, ite_eq_right a2,
          ite_eq_left ((lt_iff fpt fy).2 hy)]
    exact ⟨fun p => by rw [key (.inl p), sInf_pos p], fun p => by rw [key (.inr p), sInf_neg p]⟩

/-- **The program is within 4 ulp.** -/
theorem xlFn_spec (nm sfx : String) {lo pt : Nat} {qlo qpt : ℝ}
    (hlo : Fin64 (ExecFloat.Binary.ofNatBits lo : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits lo : Binary64) = qlo)
    (hpt : Fin64 (ExecFloat.Binary.ofNatBits pt : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits pt : Binary64) = qpt) (hlp : qlo < qpt)
    {l : IR.Exp [.f64] .f64} {g : ℝ → ℝ} (hl : IsLog (fun y => l.eval (.cons y .nil)) g qlo)
    (name : String) : Spec64 g qlo qpt (xlFn nm sfx lo pt l name).run 2 := by
  have hr : (xlFn nm sfx lo pt l name).run = shell (ExecFloat.Binary.ofNatBits lo)
      (ExecFloat.Binary.ofNatBits pt) (fun x y => sprod x (l.eval (.cons y .nil))) :=
    funext₂ fun x y => xlFn_run nm sfx lo pt l name x y
  rw [hr]
  obtain ⟨flo, vlo⟩ := hlo
  obtain ⟨fpt, vpt⟩ := hpt
  have he := shell_ends flo fpt (by rw [vlo, vpt]; exact hlp)
    (fun x y => sprod x (l.eval (.cons y .nil)))
  rw [vlo, vpt] at he
  refine ⟨fun x y fx fy hy => ?_, he⟩
  by_cases h0 : val x = 0
  · rw [he.2.1 x y fx h0 (not_nan_of_fin fy), h0, zero_mul]
    refine .inl ⟨zero64_spec.1, ?_⟩
    rw [zero64_spec.2, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (ulp_nonneg 0)
  · rw [shell_main _ fx h0 fy ((lt_iff flo fy).2 (by rw [vlo]; exact hy))]
    obtain ⟨f, e⟩ := hl y fy hy
    exact sprod_spec fx f h0 e

end Mathri.F64.XLog
