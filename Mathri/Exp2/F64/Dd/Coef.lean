/-
**The pieces of `ddExp2`'s error** (`Mathri.Exp2.ddExp2_err`), first part: the coefficient words
that `ddQOK` certifies, one double-double step, and the exact series against `2^r`.
-/
module

public import Mathri.Exp2.F64.Dd.Fn
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Bits
import Mathri.Real.Exp2

public section

namespace Mathri.Exp2.DdExp


open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (DdWords ddQOK wq)

set_option exponentiation.threshold 2000

/-! ## The coefficient words -/

private theorem wq_fin {w : ℕ} (h : wq w ≠ 0) : Fin64 (d64 w) ∧ val (d64 w) = (wq w : ℝ) := by
  unfold wq at h ⊢
  cases hv : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64) with
  | none => rw [hv] at h; exact absurd rfl h
  | some q =>
    exact ⟨Model.Algebraic.isFinite_of_toRat?_eq_some
      (value := ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits w : Binary64)) hv,
      ExecFloat.Binary.toReal_of_toRat?_eq_some hv⟩

/-- The values of the words `2^r`'s series uses. -/
structure ECoef (Q : DdWords) (h1 l1 h2 l2 a3 a4 a5 a6 : ℝ) : Prop where
  f1h : Fin64 (d64 Q.e1h)
  v1h : val (d64 Q.e1h) = h1
  f1l : Fin64 (d64 Q.e1l)
  v1l : val (d64 Q.e1l) = l1
  f2h : Fin64 (d64 Q.e2h)
  v2h : val (d64 Q.e2h) = h2
  f2l : Fin64 (d64 Q.e2l)
  v2l : val (d64 Q.e2l) = l2
  f3 : Fin64 (d64 Q.e3)
  v3 : val (d64 Q.e3) = a3
  f4 : Fin64 (d64 Q.e4)
  v4 : val (d64 Q.e4) = a4
  f5 : Fin64 (d64 Q.e5)
  v5 : val (d64 Q.e5) = a5
  f6 : Fin64 (d64 Q.e6)
  v6 : val (d64 Q.e6) = a6
  s1 : |h1 + l1 - Real.log 2| ≤ 1 / 2 ^ 105
  s2 : |h2 + l2 - Real.log 2 ^ 2 / 2| ≤ 1 / 2 ^ 106
  b1 : |l1| ≤ |h1| / 2 ^ 52
  b2 : |l2| ≤ |h2| / 2 ^ 52
  e3 : |a3 - Real.log 2 ^ 3 / 6| ≤ (7 / 10) ^ 0 * (555042 / 10000000) / 2 ^ 50
  e4 : |a4 - Real.log 2 ^ 4 / 24| ≤ 1 / 2 ^ 50 / 100
  e5 : |a5 - Real.log 2 ^ 5 / 120| ≤ 1 / 2 ^ 50 / 500
  e6 : |a6 - Real.log 2 ^ 6 / 720| ≤ 1 / 2 ^ 50 / 5000

/-- A bound at both ends of the enclosure of `log 2` holds at `log 2`, for a monotone target. -/
private theorem between_ln2 {f : ℝ → ℝ} {a ε : ℝ} (hf : MonotoneOn f (Set.Ici 0))
    (h1 : |a - f (Mathri.Real.ln2Lo : ℝ)| ≤ ε) (h2 : |a - f (Mathri.Real.ln2Hi : ℝ)| ≤ ε) :
    |a - f (Real.log 2)| ≤ ε := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have h0 : (0 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have m1 := hf h0 (h0.trans l1) l1
  have m2 := hf (h0.trans l1) (h0.trans (l1.trans l2)) l2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, m1, m2]

private theorem mono_pow_div (n : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    MonotoneOn (fun x : ℝ => x ^ n / k) (Set.Ici 0) := fun _ hx _ _ h =>
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h n) hk

private theorem cast_le_abs {a b : ℚ} (h : |a| ≤ b) : |(a : ℝ)| ≤ (b : ℝ) := by
  exact_mod_cast h

theorem ecoef {Q : DdWords} (hQ : ddQOK Q = true) :
    ∃ h1 l1 h2 l2 a3 a4 a5 a6 : ℝ, ECoef Q h1 l1 h2 l2 a3 a4 a5 a6 := by
  unfold ddQOK at hQ
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    decide_eq_true_eq] at hQ
  obtain ⟨⟨⟨-, b1⟩, b2⟩, hlo, hhi⟩ := hQ
  obtain ⟨⟨s1lo, s2lo⟩, e3lo, e4lo, e5lo, e6lo⟩ := hlo
  obtain ⟨⟨s1hi, s2hi⟩, e3hi, e4hi, e5hi, e6hi⟩ := hhi
  have lo0 : (0 : ℚ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  -- no word is infinite
  have n1h : wq Q.e1h ≠ 0 := by
    intro h
    rw [h, abs_zero, zero_div, abs_nonpos_iff] at b1
    rw [h, b1, add_zero, zero_sub, abs_neg, abs_of_pos lo0] at s1lo
    revert s1lo; unfold Mathri.Real.ln2Lo; norm_num
  have n2h : wq Q.e2h ≠ 0 := by
    intro h
    rw [h, abs_zero, zero_div, abs_nonpos_iff] at b2
    rw [h, b2, add_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at s2lo
    revert s2lo; unfold Mathri.Real.ln2Lo; norm_num
  have ne : ∀ (w n : ℕ) (k : ℚ), 0 < k →
      |wq w - Mathri.Real.ln2Lo ^ n / k| ≤ Mathri.Real.ln2Lo ^ n / k / 2 ^ 50 → wq w ≠ 0 := by
    intro w n k hk h h0
    have hp : (0 : ℚ) < Mathri.Real.ln2Lo ^ n / k := div_pos (pow_pos lo0 n) hk
    rw [h0, zero_sub, abs_neg, abs_of_pos hp] at h
    linarith only [h, hp]
  have n3 := ne Q.e3 3 _ (by positivity) e3lo
  have n4 := ne Q.e4 4 _ (by positivity) e4lo
  have n5 := ne Q.e5 5 _ (by positivity) e5lo
  have n6 := ne Q.e6 6 _ (by positivity) e6lo
  obtain ⟨f1h, v1h⟩ := wq_fin n1h
  obtain ⟨f2h, v2h⟩ := wq_fin n2h
  obtain ⟨f3, v3⟩ := wq_fin n3
  obtain ⟨f4, v4⟩ := wq_fin n4
  obtain ⟨f5, v5⟩ := wq_fin n5
  obtain ⟨f6, v6⟩ := wq_fin n6
  have c1lo := cast_le_abs s1lo
  have c1hi := cast_le_abs s1hi
  have c2lo := cast_le_abs s2lo
  have c2hi := cast_le_abs s2hi
  have c3lo := cast_le_abs e3lo
  have c3hi := cast_le_abs e3hi
  have c4lo := cast_le_abs e4lo
  have c4hi := cast_le_abs e4hi
  have c5lo := cast_le_abs e5lo
  have c5hi := cast_le_abs e5hi
  have c6lo := cast_le_abs e6lo
  have c6hi := cast_le_abs e6hi
  push_cast [Nat.factorial] at c1lo c1hi c2lo c2hi c3lo c3hi c4lo c4hi c5lo c5hi c6lo c6hi
  have s1 : |((wq Q.e1h : ℝ) + wq Q.e1l) - Real.log 2| ≤ 1 / 2 ^ 105 :=
    between_ln2 (f := fun x => x) (fun _ _ _ _ h => h) c1lo c1hi
  have s2 : |((wq Q.e2h : ℝ) + wq Q.e2l) - Real.log 2 ^ 2 / 2| ≤ 1 / 2 ^ 106 :=
    between_ln2 (f := fun x => x ^ 2 / 2) (mono_pow_div 2 2 (by norm_num)) c2lo c2hi
  have ek : ∀ (a : ℝ) (n : ℕ) (k ε : ℝ), 0 ≤ k →
      |a - (Mathri.Real.ln2Lo : ℝ) ^ n / k| ≤ ε → |a - (Mathri.Real.ln2Hi : ℝ) ^ n / k| ≤ ε →
      |a - Real.log 2 ^ n / k| ≤ ε := fun a n k ε hk h1 h2 =>
    between_ln2 (f := fun x => x ^ n / k) (mono_pow_div n k hk) h1 h2
  have up : ∀ (n : ℕ) (k ε : ℝ), 0 < k → (Mathri.Real.ln2Hi : ℝ) ^ n / k / 2 ^ 50 ≤ ε →
      (Mathri.Real.ln2Lo : ℝ) ^ n / k / 2 ^ 50 ≤ ε := by
    intro n k ε hk h
    refine le_trans ?_ h
    have l0 : (0 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
    have ll : (Mathri.Real.ln2Lo : ℝ) ≤ Mathri.Real.ln2Hi :=
      Mathri.Real.ln2_mem.1.trans Mathri.Real.ln2_mem.2
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ l0 ll n) hk.le) (by positivity)
  have u3 : (Mathri.Real.ln2Hi : ℝ) ^ 3 / 6 / 2 ^ 50 ≤ (555042 / 10000000) / 2 ^ 50 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have u4 : (Mathri.Real.ln2Hi : ℝ) ^ 4 / 24 / 2 ^ 50 ≤ 1 / 2 ^ 50 / 100 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have u5 : (Mathri.Real.ln2Hi : ℝ) ^ 5 / 120 / 2 ^ 50 ≤ 1 / 2 ^ 50 / 500 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have u6 : (Mathri.Real.ln2Hi : ℝ) ^ 6 / 720 / 2 ^ 50 ≤ 1 / 2 ^ 50 / 5000 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have d3 := ek (wq Q.e3) 3 6 ((555042 / 10000000) / 2 ^ 50) (by norm_num)
    (c3lo.trans (up 3 6 _ (by norm_num) u3)) (c3hi.trans u3)
  have d4 := ek (wq Q.e4) 4 24 (1 / 2 ^ 50 / 100) (by norm_num)
    (c4lo.trans (up 4 24 _ (by norm_num) u4)) (c4hi.trans u4)
  have d5 := ek (wq Q.e5) 5 120 (1 / 2 ^ 50 / 500) (by norm_num)
    (c5lo.trans (up 5 120 _ (by norm_num) u5)) (c5hi.trans u5)
  have d6 := ek (wq Q.e6) 6 720 (1 / 2 ^ 50 / 5000) (by norm_num)
    (c6lo.trans (up 6 720 _ (by norm_num) u6)) (c6hi.trans u6)
  have bb1 := cast_le_abs b1
  have bb2 := cast_le_abs b2
  push_cast at bb1 bb2
  -- the low words are finite too, as the sums are off by less than half an ulp otherwise
  have n1l : wq Q.e1l ≠ 0 := by
    intro h
    rw [h, add_zero] at s1lo
    have h0 := cast_le_abs s1lo
    have hb : (1 / 2 : ℝ) ≤ |val (d64 Q.e1h)| := by
      rw [v1h]
      push_cast at h0
      have := (abs_le.1 h0).1
      have l : (69 / 100 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
      exact le_trans (by linarith only [this, l]) (le_abs_self _)
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val f1h) (-1) (by
      rw [zpow_neg_one]; linarith only [hb])
    have e : (wq Q.e1h : ℚ) = m / 2 ^ 53 := by
      have : (wq Q.e1h : ℝ) = (m : ℝ) / 2 ^ 53 := by
        rw [← v1h, hm]; norm_num [zpow_neg]; ring
      exact_mod_cast this
    rw [e] at s1lo
    have h1 := (abs_le.1 s1lo)
    unfold Mathri.Real.ln2Lo at h1
    have a : (6243314768165359 : ℤ) < m := by
      have : (6243314768165359 : ℚ) < m := by
        have := h1.1; norm_num at this ⊢; linarith only [this]
      exact_mod_cast this
    have b : m < (6243314768165360 : ℤ) := by
      have : (m : ℚ) < 6243314768165360 := by
        have := h1.2; norm_num at this ⊢; linarith only [this]
      exact_mod_cast this
    omega
  have n2l : wq Q.e2l ≠ 0 := by
    intro h
    rw [h, add_zero] at s2lo
    have h0 := cast_le_abs s2lo
    have hb : (1 / 8 : ℝ) ≤ |val (d64 Q.e2h)| := by
      rw [v2h]
      push_cast at h0
      have := (abs_le.1 h0).1
      have l : (23 / 100 : ℝ) ≤ (Mathri.Real.ln2Lo : ℝ) ^ 2 / 2 := by
        unfold Mathri.Real.ln2Lo; norm_num
      exact le_trans (by linarith only [this, l]) (le_abs_self _)
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val f2h) (-3) (by
      rw [show (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 by norm_num]; exact hb)
    have e : (wq Q.e2h : ℚ) = m / 2 ^ 55 := by
      have : (wq Q.e2h : ℝ) = (m : ℝ) / 2 ^ 55 := by
        rw [← v2h, hm]; norm_num [zpow_neg]; ring
      exact_mod_cast this
    rw [e] at s2lo
    have h1 := (abs_le.1 s2lo)
    unfold Mathri.Real.ln2Lo at h1
    have a : (8655072057804174 : ℤ) < m := by
      have : (8655072057804174 : ℚ) < m := by
        have := h1.1; norm_num at this ⊢; linarith only [this]
      exact_mod_cast this
    have b : m < (8655072057804175 : ℤ) := by
      have : (m : ℚ) < 8655072057804175 := by
        have := h1.2; norm_num at this ⊢; linarith only [this]
      exact_mod_cast this
    omega
  obtain ⟨f1l, v1l⟩ := wq_fin n1l
  obtain ⟨f2l, v2l⟩ := wq_fin n2l
  exact ⟨_, _, _, _, _, _, _, _, ⟨f1h, v1h, f1l, v1l, f2h, v2h, f2l, v2l, f3, v3, f4, v4, f5, v5,
    f6, v6, s1, s2, bb1, bb2, by rw [pow_zero, one_mul]; exact d3, d4, d5, d6⟩⟩

theorem d64One : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-! ## A double-double step -/

theorem rn_bound (z : ℝ) {B : ℝ} (h : |z| ≤ B) :
    |Model.roundAt fmt z - z| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have := weaken_η (roundAt_err z)
  linarith only [this, h]

theorem abs_rn (z : ℝ) {B : ℝ} (h : |z| ≤ B) :
    |Model.roundAt fmt z| ≤ B + B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have h1 := rn_bound z h
  have := abs_le_of_sub h1
  linarith only [this, h]

theorem fin8 {v : ℝ} (h : |v| ≤ 8) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_of_eq_of_le (by norm_num : (8 : ℝ) = 2 ^ (3 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- **`ddStep`**: `sh + sl` is within `2^-101` of `ch + cl + z·(h + l)`. -/
theorem dd_step {ch cl z h l : Binary64} (fch : Fin64 ch) (fcl : Fin64 cl) (fz : Fin64 z)
    (fh : Fin64 h) (fl : Fin64 l) (c1 : 1 / 5 ≤ val ch) (c2 : val ch ≤ 1)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hz : |val z| ≤ 1 / 2 ^ 12) (hh : |val h| ≤ 1 / 4)
    (hl : |val l| ≤ 1 / 2 ^ 50) :
    Fin64 (ddStep ch cl z h l).1 ∧ Fin64 (ddStep ch cl z h l).2 ∧
      |val (ddStep ch cl z h l).1 + val (ddStep ch cl z h l).2 -
        (val ch + val cl + val z * (val h + val l))| ≤ 1 / 2 ^ 101 ∧
      |val (ddStep ch cl z h l).1 - val ch| ≤ 1 / 2 ^ 13 ∧
      |val (ddStep ch cl z h l).2| ≤ 1 / 2 ^ 50 := by
  unfold ddStep
  simp only
  have hzh : |val z * val h| ≤ 1 / 2 ^ 14 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hz hh (abs_nonneg _) (by norm_num)) (by norm_num)
  have hzl : |val z * val l| ≤ 1 / 2 ^ 62 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hz hl (abs_nonneg _) (by norm_num)) (by norm_num)
  have fph : Fin64 (z * h) := mul_fin fz fh (fin8 (hzh.trans (by norm_num)))
  have vph := mul_val fph
  have eph := rn_bound _ hzh
  rw [← vph] at eph
  have aph : |val (z * h)| ≤ 1 / 2 ^ 13 := by
    have := abs_le_of_sub eph; linarith only [this, hzh]
  set ph := z * h with hph
  have fnph : Fin64 (-ph) := neg_fin fph
  have hz8 : |val z| ≤ 8 := hz.trans (by norm_num)
  have hh8 : |val h| ≤ 8 := hh.trans (by norm_num)
  have fpl : Fin64 (ExecFloat.Binary.fma z h (-ph)) := fma_fin fz fh fnph (fin8 (by
    rw [val_neg fph]
    have := abs_sub (val z * val h) (val ph)
    rw [← sub_eq_add_neg]; linarith only [this, hzh, aph]))
  have vpl := fma_val fpl
  rw [val_neg fph, ← sub_eq_add_neg] at vpl
  have e0 : |val z * val h - val ph| ≤ 1 / 2 ^ 66 := by
    rw [abs_sub_comm]; exact eph.trans (by norm_num)
  have epl := rn_bound _ e0
  rw [← vpl] at epl
  have apl : |val (ExecFloat.Binary.fma z h (-ph))| ≤ 1 / 2 ^ 65 := by
    have := abs_le_of_sub epl; linarith only [this, e0]
  set pl := ExecFloat.Binary.fma z h (-ph) with hpl
  have s0 : |val z * val l + val pl| ≤ 1 / 2 ^ 61 :=
    (abs_add_le _ _).trans (by linarith only [hzl, apl])
  have fpl2 : Fin64 (ExecFloat.Binary.fma z l pl) :=
    fma_fin fz fl fpl (fin8 (s0.trans (by norm_num)))
  have vpl2 := fma_val fpl2
  have epl2 := rn_bound _ s0
  rw [← vpl2] at epl2
  have apl2 : |val (ExecFloat.Binary.fma z l pl)| ≤ 1 / 2 ^ 60 := by
    have := abs_le_of_sub epl2; linarith only [this, s0]
  set pl2 := ExecFloat.Binary.fma z l pl with hpl2
  have s1 : |val ch + val ph| ≤ 2 := by
    have h1 : |val ch| ≤ 1 := abs_le.2 ⟨by linarith only [c1], c2⟩
    exact (abs_add_le _ _).trans (by linarith only [h1, aph])
  have fsh : Fin64 (ch + ph) := add_fin fch fph (fin8 (s1.trans (by norm_num)))
  have vsh := add_val fsh
  have esh := rn_bound _ s1
  rw [← vsh] at esh
  set sh := ch + ph with hsh
  have bsh : |val sh - val ch| ≤ 1 / 2 ^ 13 + 1 / 2 ^ 50 := by
    have e : val sh - val ch = (val sh - (val ch + val ph)) + val ph := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [esh, aph]
  obtain ⟨b1, b2⟩ := abs_le.1 bsh
  have fd : Fin64 (ch - sh) := sub_fin fch fsh (fin8 (by
    rw [abs_sub_comm]; exact bsh.trans (by norm_num)))
  have vd : val (ch - sh) = val ch - val sh := by
    rw [sub_val fd]
    exact sterbenz (onGrid_val fch) (onGrid_val fsh) (by linarith only [b1, c1])
      (by linarith only [b2, c1])
  have s2 : |val (ch - sh) + val ph| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 199 := by
    rw [vd]
    have e : val ch - val sh + val ph = -(val sh - (val ch + val ph)) := by ring
    rw [e, abs_neg]; exact esh.trans (by norm_num)
  have fe : Fin64 (ch - sh + ph) := add_fin fd fph (fin8 (s2.trans (by norm_num)))
  have ve := add_val fe
  have ee := rn_bound _ s2
  rw [← ve] at ee
  have ae : |val (ch - sh + ph)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := by
    have := abs_le_of_sub ee; linarith only [this, s2]
  have s3 : |val cl + val pl2| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 60 :=
    (abs_add_le _ _).trans (by linarith only [hcl, apl2])
  have ff : Fin64 (cl + pl2) := add_fin fcl fpl2 (fin8 (s3.trans (by norm_num)))
  have vf := add_val ff
  have ef := rn_bound _ s3
  rw [← vf] at ef
  have af : |val (cl + pl2)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 59 := by
    have := abs_le_of_sub ef; linarith only [this, s3]
  have s4 : |val (ch - sh + ph) + val (cl + pl2)| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 58 :=
    (abs_add_le _ _).trans (by linarith only [ae, af])
  have fsl : Fin64 (ch - sh + ph + (cl + pl2)) := add_fin fe ff (fin8 (s4.trans (by norm_num)))
  have vsl := add_val fsl
  have esl := rn_bound _ s4
  rw [← vsl] at esl
  have asl : |val (ch - sh + ph + (cl + pl2))| ≤ 1 / 2 ^ 50 := by
    have := abs_le_of_sub esl; linarith only [this, s4]
  refine ⟨fsh, fsl, ?_, ?_, asl⟩
  · have e : val sh + val (ch - sh + ph + (cl + pl2)) -
        (val ch + val cl + val z * (val h + val l)) =
        (val (ch - sh + ph + (cl + pl2)) - (val (ch - sh + ph) + val (cl + pl2))) +
        (val (ch - sh + ph) - (val (ch - sh) + val ph)) +
        (val (cl + pl2) - (val cl + val pl2)) + (val pl2 - (val z * val l + val pl)) +
        (val pl - (val z * val h - val ph)) := by rw [vd]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add4 _ _ _ _) le_rfl).trans ?_)
    linarith only [esl, ee, ef, epl2, epl]
  · have e : val sh - val ch = (val sh - (val ch + val ph)) + val ph := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have aph' : |val ph| ≤ 1 / 2 ^ 14 + 1 / 2 ^ 50 := by
      have := abs_le_of_sub eph; linarith only [this, hzh]
    linarith only [esh, aph']

/-! ## The exact series against the exponential -/

private theorem exp7 {x : ℝ} (h : |x| ≤ 1 / 8192) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720)| ≤
      1 / 2 ^ 103 := by
  have hb := Real.exp_bound (x := x) (h.trans (by norm_num)) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  simp only [zero_add, pow_zero, pow_one] at hb
  norm_num at hb
  have h7 : |x| ^ 7 ≤ (1 / 8192) ^ 7 := pow_le_pow_left₀ (abs_nonneg _) h 7
  have h8 : |x| ^ 7 * (1 / 4410) ≤ (1 / 8192) ^ 7 * (1 / 4410) :=
    mul_le_mul_of_nonneg_right h7 (by norm_num)
  have h9 : (1 / 8192 : ℝ) ^ 7 * (1 / 4410) ≤ 1 / 2 ^ 103 := by norm_num
  linarith only [hb, h8, h9]

/-- The double-double `1 + zh·(c1 + zh·(c2 + zh·τ))` of the words against `2^r`. -/
theorem series_real {r h1 l1 h2 l2 a3 a4 a5 a6 : ℝ}
    (hr : |r| ≤ 1 / 8192 + 1 / 2 ^ 40)
    (s1 : |h1 + l1 - Real.log 2| ≤ 1 / 2 ^ 105)
    (s2 : |h2 + l2 - Real.log 2 ^ 2 / 2| ≤ 1 / 2 ^ 106)
    (e3 : |a3 - Real.log 2 ^ 3 / 6| ≤ (555042 / 10000000) / 2 ^ 50)
    (e4 : |a4 - Real.log 2 ^ 4 / 24| ≤ 1 / 2 ^ 50 / 100)
    (e5 : |a5 - Real.log 2 ^ 5 / 120| ≤ 1 / 2 ^ 50 / 500)
    (e6 : |a6 - Real.log 2 ^ 6 / 720| ≤ 1 / 2 ^ 50 / 5000) :
    |1 + r * (h1 + l1 + r * (h2 + l2 + r * (a3 + r * (a4 + r * (a5 + r * a6))))) -
      (2 : ℝ) ^ r| ≤ (8893 / 10000) / 2 ^ 93 := by
  have L0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L1 : Real.log 2 ≤ 6931472 / 10000000 := by
    have := Real.log_two_lt_d9; linarith only [this]
  set L := Real.log 2 with hL
  have hx : |r * L| ≤ 1 / 8192 := by
    rw [abs_mul, abs_of_pos L0]
    exact le_trans (mul_le_mul hr L1 L0.le (by norm_num)) (by norm_num)
  have hT := exp7 hx
  have e : 1 + r * (h1 + l1 + r * (h2 + l2 + r * (a3 + r * (a4 + r * (a5 + r * a6))))) -
      (2 : ℝ) ^ r =
      r * (h1 + l1 - L) + r ^ 2 * (h2 + l2 - L ^ 2 / 2) + r ^ 3 * (a3 - L ^ 3 / 6) +
      r ^ 4 * (a4 - L ^ 4 / 24) + r ^ 5 * (a5 - L ^ 5 / 120) + r ^ 6 * (a6 - L ^ 6 / 720) -
      (Real.exp (r * L) - (1 + r * L + (r * L) ^ 2 / 2 + (r * L) ^ 3 / 6 + (r * L) ^ 4 / 24 +
        (r * L) ^ 5 / 120 + (r * L) ^ 6 / 720)) := by
    rw [Mathri.Real.two_rpow_eq, ← hL]; ring
  rw [e]
  have term : ∀ (n : ℕ) (d ε : ℝ), |d| ≤ ε → |r ^ n * d| ≤ (1 / 8192 + 1 / 2 ^ 40) ^ n * ε := by
    intro n d ε h
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hr n) h (abs_nonneg _) (by positivity)
  have t1 := term 1 _ _ s1
  have t2 := term 2 _ _ s2
  have t3 := term 3 _ _ e3
  have t4 := term 4 _ _ e4
  have t5 := term 5 _ _ e5
  have t6 := term 6 _ _ e6
  simp only [pow_one] at t1
  have tri : ∀ a b c d f g h : ℝ, |a + b + c + d + f + g - h| ≤
      |a| + |b| + |c| + |d| + |f| + |g| + |h| := by
    intro a b c d f g h
    have h1 := abs_sub (a + b + c + d + f + g) h
    have h2 := abs_add4 (a + b + c) d f g
    have h3 := abs_add_le (a + b) c
    have h4 := abs_add_le a b
    linarith only [h1, h2, h3, h4]
  have := tri (r * (h1 + l1 - L)) (r ^ 2 * (h2 + l2 - L ^ 2 / 2)) (r ^ 3 * (a3 - L ^ 3 / 6))
    (r ^ 4 * (a4 - L ^ 4 / 24)) (r ^ 5 * (a5 - L ^ 5 / 120)) (r ^ 6 * (a6 - L ^ 6 / 720))
    (Real.exp (r * L) - (1 + r * L + (r * L) ^ 2 / 2 + (r * L) ^ 3 / 6 + (r * L) ^ 4 / 24 +
      (r * L) ^ 5 / 120 + (r * L) ^ 6 / 720))
  have sharp : |Real.exp (r * L) - (1 + r * L + (r * L) ^ 2 / 2 + (r * L) ^ 3 / 6 +
      (r * L) ^ 4 / 24 + (r * L) ^ 5 / 120 + (r * L) ^ 6 / 720)| ≤ 1 / 2 ^ 103 := hT
  have sum' : (1 / 8192 + 1 / 2 ^ 40) * (1 / 2 ^ 105 : ℝ) +
      (1 / 8192 + 1 / 2 ^ 40) ^ 2 * (1 / 2 ^ 106) +
      (1 / 8192 + 1 / 2 ^ 40) ^ 3 * ((555042 / 10000000) / 2 ^ 50) +
      (1 / 8192 + 1 / 2 ^ 40) ^ 4 * (1 / 2 ^ 50 / 100) +
      (1 / 8192 + 1 / 2 ^ 40) ^ 5 * (1 / 2 ^ 50 / 500) +
      (1 / 8192 + 1 / 2 ^ 40) ^ 6 * (1 / 2 ^ 50 / 5000) ≤ (8893 / 10000) / 2 ^ 93 -
        1 / 2 ^ 103 := by norm_num
  linarith only [this, t1, t2, t3, t4, t5, t6, sharp, sum']

end Mathri.Exp2.DdExp
