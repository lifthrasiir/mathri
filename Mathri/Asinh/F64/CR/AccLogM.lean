/-
The logarithm of `1 + w` in the accurate path of the binary64 `asinh_cr` (`Mathri.Asinh.asM`):
`log2`'s Horner scheme (`Mathri.Log2.l64Hor`) on `⌊|w|·2^128⌋`, multiplied by `wf = ⌊|w|·2^192⌋`.

* `asSf_lip`: the polynomial `Σ γᵢ₊₁·xⁱ` of `log2`'s kernel moves by at most `(3/4)·2^127·|x - y|`
  on `|x|, |y| ≤ 1/256`, so Horner on the truncated `|w|` costs under one unit more;
* `asM_spec`: `±M` is within `|w|·2^132 + 2^66` of `2^256·log2(1 + w)`. The truncation of `wf`
  costs `2^65` absolutely; every other term is relative to `w`.
-/
module

public import Mathri.Asinh.F64.CR.Acc
public import Mathri.Log2.F64.CR.AccKernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `log2`'s polynomial `Σ 2^127/((1 + i)·L)·xⁱ` is `(3/4)·2^127`-Lipschitz on `[-1/256, 1/256]`. -/
private theorem asSf_lip {L x y : ℝ} (hL : 69 / 100 ≤ L) (hx : |x| ≤ 1 / 256) (hy : |y| ≤ 1 / 256) :
    |∑ i ∈ Finset.range 16, 2 ^ 127 / (((1 + i : ℕ) : ℝ) * L) * x ^ i -
        ∑ i ∈ Finset.range 16, 2 ^ 127 / (((1 + i : ℕ) : ℝ) * L) * y ^ i| ≤
      3 / 4 * 2 ^ 127 * |x - y| := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hd := abs_nonneg (x - y)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hm : max |x| |y| ≤ 1 / 256 := max_le hx hy
  have key : ∀ i ∈ Finset.range 16, |2 ^ 127 / (((1 + i : ℕ) : ℝ) * L) * x ^ i -
      2 ^ 127 / (((1 + i : ℕ) : ℝ) * L) * y ^ i| ≤
      |x - y| * (2 ^ 127 / (69 / 100) * ((i : ℝ) / (1 + i) * (1 / 256) ^ (i - 1))) := by
    intro i _
    have hi : (0 : ℝ) < ((1 + i : ℕ) : ℝ) := by positivity
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have h1 := abs_pow_sub_pow_le (a := x) (b := y) (n := i)
    have h2 : max |x| |y| ^ (i - 1) ≤ (1 / 256) ^ (i - 1) :=
      pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg x)) hm _
    have h3 : |x ^ i - y ^ i| ≤ |x - y| * i * (1 / 256) ^ (i - 1) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 : 2 ^ 127 / (((1 + i : ℕ) : ℝ) * L) ≤ 2 ^ 127 / (((1 + i : ℕ) : ℝ) * (69 / 100)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hL hi.le)
    calc 2 ^ 127 / (((1 + i : ℕ) : ℝ) * L) * |x ^ i - y ^ i|
        ≤ 2 ^ 127 / (((1 + i : ℕ) : ℝ) * (69 / 100)) * (|x - y| * i * (1 / 256) ^ (i - 1)) :=
          mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
      _ = |x - y| * (2 ^ 127 / (69 / 100) * ((i : ℝ) / (1 + i) * (1 / 256) ^ (i - 1))) := by
          push_cast; field_simp
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- **`±M` against the logarithm**: for `|w| ≤ 1/256`, `wf = ⌊|w|·2^192⌋` and `neg` the sign of `w`,
`M` with the sign of `w` is within `|w|·2^132 + 2^66` of `2^256·log2(1 + w)`. -/
theorem asM_spec {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) {w : ℝ}
    (hw : |w| ≤ 1 / 256) {wf : ℕ} (hwf1 : (wf : ℝ) ≤ |w| * 2 ^ 192) (hwf2 : |w| * 2 ^ 192 < wf + 1)
    (neg : Bool) (hneg : neg = true ↔ w < 0) :
    |(if neg then -(asM D wf neg : ℝ) else (asM D wf neg : ℝ)) - 2 ^ 256 * Real.logb 2 (1 + w)| ≤
      |w| * 2 ^ 132 + 2 ^ 66 := by
  obtain ⟨-, -, -, hCl, -, hC, hH⟩ := L64AccOK_spec hD
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL1 : 69 / 100 ≤ L := by have := Mathri.Real.log2_gt; linarith only [this]
  have hw0 := abs_nonneg w
  -- `aw = ⌊wf/2^64⌋ = ⌊|w|·2^128⌋`
  set aw := wf / 2 ^ 64 with hawd
  have haw1 : (aw : ℝ) * 2 ^ 64 ≤ wf := by exact_mod_cast Nat.div_mul_le_self wf (2 ^ 64)
  have haw2 : (wf : ℝ) + 1 ≤ (aw + 1) * 2 ^ 64 := by
    have : wf < (aw + 1) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by positivity)
    have : wf + 1 ≤ (aw + 1) * 2 ^ 64 := this
    exact_mod_cast this
  have hx1 : (aw : ℝ) / 2 ^ 128 ≤ |w| := by
    rw [div_le_iff₀ (by positivity)]
    have e : |w| * 2 ^ 128 * 2 ^ 64 = |w| * 2 ^ 192 := by ring
    have : (aw : ℝ) * 2 ^ 64 ≤ |w| * 2 ^ 128 * 2 ^ 64 := by rw [e]; linarith only [haw1, hwf1]
    exact le_of_mul_le_mul_right this (by positivity)
  have hx2 : |w| - (aw : ℝ) / 2 ^ 128 ≤ 1 / 2 ^ 128 := by
    have e : |w| * 2 ^ 128 * 2 ^ 64 = |w| * 2 ^ 192 := by ring
    have h3 : |w| * 2 ^ 128 * 2 ^ 64 < ((aw : ℝ) + 1) * 2 ^ 64 := by
      rw [e]; linarith only [hwf2, haw2]
    have h4 : |w| * 2 ^ 128 < (aw : ℝ) + 1 := lt_of_mul_lt_mul_right h3 (by positivity)
    have h5 : |w| < ((aw : ℝ) + 1) / 2 ^ 128 := by rw [lt_div_iff₀ (by positivity)]; exact h4
    rw [add_div] at h5; linarith only [h5]
  have ha120 : aw ≤ 2 ^ 120 := by
    have h1 : |w| * 2 ^ 128 ≤ 1 / 256 * 2 ^ 128 := mul_le_mul_of_nonneg_right hw (by positivity)
    have : (aw : ℝ) ≤ 2 ^ 120 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 128)).1 hx1
      linarith only [this, h1]
    exact_mod_cast this
  -- Horner
  set γ : ℕ → ℝ := fun j => 2 ^ 127 / (j * L) with hγ
  have hCγ : ∀ i < D.C.length, |(D.C.getD i 0 : ℝ) - γ (1 + i)| ≤ 1 := by
    intro i hi
    rw [hCl] at hi
    have := l64CoefOK_spec (by omega) (hC i hi)
    simp only [hγ]; rw [show 1 + i = i + 1 by omega]; exact this
  obtain ⟨-, hHS⟩ := l64Hor_spec neg ha120 γ D.C 1 (by intro h; rw [h] at hCl; simp at hCl) hH hCγ
  rw [hCl] at hHS
  set H := l64Hor neg aw D.C with hHd
  -- the point `x` of Horner, against `-w`
  set x : ℝ := (if neg then (1 : ℝ) else -1) * ((aw : ℝ) / 2 ^ 128) with hxd
  have hxw : |x - -w| ≤ 1 / 2 ^ 128 ∧ |x| ≤ 1 / 256 := by
    have ha0 : (0 : ℝ) ≤ (aw : ℝ) / 2 ^ 128 := by positivity
    cases neg with
    | true =>
      have : w < 0 := hneg.1 rfl
      rw [abs_of_neg this] at hx1 hx2
      have hxv : x = (aw : ℝ) / 2 ^ 128 := by rw [hxd]; simp
      rw [hxv]
      have hc : (0 : ℝ) < 1 / 2 ^ 128 := by positivity
      have hw' := abs_of_neg this ▸ hw
      refine ⟨abs_le.2 ⟨by linarith only [hx1, hx2, hc], by linarith only [hx1, hx2, hc]⟩,
        abs_le.2 ⟨by linarith only [ha0, hx1, hw'], by linarith only [hx1, hw']⟩⟩
    | false =>
      have : 0 ≤ w := by
        by_contra h; push Not at h; exact absurd (hneg.2 h) (by simp)
      rw [abs_of_nonneg this] at hx1 hx2
      have hxv : x = -((aw : ℝ) / 2 ^ 128) := by rw [hxd]; simp
      rw [hxv]
      have hw' := abs_of_nonneg this ▸ hw
      have hc : (0 : ℝ) < 1 / 2 ^ 128 := by positivity
      refine ⟨abs_le.2 ⟨by linarith only [hx1, hx2, hc], by linarith only [hx1, hx2, hc]⟩,
        abs_le.2 ⟨by linarith only [hx1, hw'], by linarith only [ha0]⟩⟩
  set S := ∑ i ∈ Finset.range 16, γ (1 + i) * (-w) ^ i with hS
  have hlip : |H - S| ≤ 4 := by
    have hl := asSf_lip hL1 hxw.2 (by rwa [abs_neg])
    have e1 : ∀ z : ℝ, ∑ i ∈ Finset.range 16, γ (1 + i) * z ^ i =
        ∑ i ∈ Finset.range 16, 2 ^ 127 / (((1 + i : ℕ) : ℝ) * L) * z ^ i := fun z => rfl
    rw [← e1, ← e1, ← hS] at hl
    have h3 : 3 / 4 * 2 ^ 127 * |x - -w| ≤ 3 / 4 * 2 ^ 127 * (1 / 2 ^ 128) :=
      mul_le_mul_of_nonneg_left hxw.1 (by norm_num)
    have k := abs_sub_le (H : ℝ) (∑ i ∈ Finset.range 16, γ (1 + i) * x ^ i) S
    linarith only [k, hHS, hl, h3]
  -- the series against the logarithm (as in `l64M_spec`)
  set T := ∑ i ∈ Finset.range 16, (-1) ^ i * w ^ (i + 1) / (i + 1) with hT
  have hST : 2 ^ 129 * w * S = 2 ^ 256 / L * T := by
    rw [hS, hT, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hγ]
    push_cast
    have hi : (0 : ℝ) < 1 + i := by positivity
    have hi' : (0 : ℝ) < i + 1 := by positivity
    rw [neg_pow w i]
    field_simp
    ring
  have hTay := Mathri.Real.log_one_add_taylor (w := w) (by linarith only [hw]) 16
  have hR : |w| ^ 17 / (1 - |w|) ≤ |w| / 2 ^ 127 := by
    have h16 : |w| ^ 16 ≤ (1 / 256) ^ 16 := pow_le_pow_left₀ hw0 hw 16
    have hd : (255 / 256 : ℝ) ≤ 1 - |w| := by linarith only [hw]
    rw [div_le_div_iff₀ (by linarith only [hd]) (by norm_num)]
    have e : |w| ^ 17 = |w| * |w| ^ 16 := by ring
    rw [e]
    have h3 : |w| * |w| ^ 16 * 2 ^ 127 ≤ |w| * ((1 / 256) ^ 16 * 2 ^ 127) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16 (by positivity)) hw0
    have h4 : |w| * ((1 / 256) ^ 16 * 2 ^ 127) ≤ |w| * (1 - |w|) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd]) hw0
    linarith only [h3, h4]
  have hlog : |2 ^ 129 * w * S - 2 ^ 256 * Real.logb 2 (1 + w)| ≤ 2 ^ 129 * |w| * (100 / 69) := by
    rw [hST, Mathri.Real.logb2_eq, ← hLd,
      show 2 ^ 256 / L * T - 2 ^ 256 * (Real.log (1 + w) / L) = 2 ^ 256 / L * (T - Real.log (1 + w)) by
        ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256 / L)]
    rw [abs_sub_comm] at hTay
    have t2 : 2 ^ 256 / L * |T - Real.log (1 + w)| ≤ 2 ^ 256 / L * (|w| / 2 ^ 127) :=
      mul_le_mul_of_nonneg_left (hTay.trans hR) (by positivity)
    have t3 : 2 ^ 256 / L * (|w| / 2 ^ 127) ≤ 2 ^ 129 * |w| * (100 / 69) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
      have : 2 ^ 129 * |w| * (100 / 69) * (69 / 100) ≤ 2 ^ 129 * |w| * (100 / 69) * L :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      linarith only [this]
    linarith only [t2, t3]
  -- `M = 2·⌊wf·H/2^64⌋` against `2^129·|w|·H`
  have hHb : (H : ℝ) ≤ 2 ^ 128 := by
    have hS2 : |S| ≤ 2 ^ 127 * (100 / 69) * (256 / 255) := by
      rw [hS]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ Finset.range 16, |γ (1 + i) * (-w) ^ i| ≤ 2 ^ 127 * (100 / 69) * (1 / 256) ^ i := by
        intro i _
        rw [abs_mul, abs_pow, abs_neg]
        have hi : (1 : ℝ) ≤ ((1 + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 1 i
        have g1 : |γ (1 + i)| ≤ 2 ^ 127 * (100 / 69) := by
          simp only [hγ]
          rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
          have : (69 / 100 : ℝ) ≤ ((1 + i : ℕ) : ℝ) * L := by nlinarith only [hi, hL1]
          nlinarith only [this]
        have g2 : |w| ^ i ≤ (1 / 256) ^ i := pow_le_pow_left₀ hw0 hw i
        exact mul_le_mul g1 g2 (by positivity) (by positivity)
      refine (Finset.sum_le_sum this).trans ?_
      rw [← Finset.mul_sum]
      have : ∑ i ∈ Finset.range 16, (1 / 256 : ℝ) ^ i ≤ 256 / 255 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
      nlinarith only [this]
    have hS3 := abs_le.1 hS2
    have hl3 := abs_le.1 hlip
    have hc : (2 : ℝ) ^ 127 * (100 / 69) * (256 / 255) + 4 ≤ 2 ^ 128 := by norm_num
    linarith only [hS3.2, hl3.2, hc]
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  set Q := wf * H / 2 ^ 64 with hQd
  have hQ1 : (Q : ℝ) * 2 ^ 64 ≤ wf * H := by exact_mod_cast Nat.div_mul_le_self (wf * H) (2 ^ 64)
  have hQ2 : (wf : ℝ) * H < (Q + 1) * 2 ^ 64 := by
    have : wf * H < (Q + 1) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by positivity)
    exact_mod_cast this
  have hMv : (asM D wf neg : ℝ) = 2 * Q := by unfold asM; push_cast; rfl
  -- `|M - 2^129·|w|·H| ≤ 2^65 + 2`
  have hMH : |(asM D wf neg : ℝ) - 2 ^ 129 * |w| * H| ≤ 2 ^ 66 := by
    rw [hMv]
    have e1 : (2 : ℝ) * Q - 2 ^ 129 * |w| * H =
        2 * ((Q : ℝ) - wf * H / 2 ^ 64) + 2 * H * (((wf : ℝ) - |w| * 2 ^ 192) / 2 ^ 64) := by ring
    rw [e1]
    have b1 : |(Q : ℝ) - wf * H / 2 ^ 64| ≤ 1 := by
      have c1 : (Q : ℝ) ≤ wf * H / 2 ^ 64 := by rw [le_div_iff₀ (by positivity)]; exact hQ1
      have c2 : (wf : ℝ) * H / 2 ^ 64 < Q + 1 := by rw [div_lt_iff₀ (by positivity)]; exact hQ2
      rw [abs_le]; constructor <;> linarith only [c1, c2]
    have b2 : |((wf : ℝ) - |w| * 2 ^ 192) / 2 ^ 64| ≤ 1 / 2 ^ 64 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_le]; constructor <;> linarith only [hwf1, hwf2]
    have k := abs_add_le (2 * ((Q : ℝ) - wf * H / 2 ^ 64))
      (2 * H * (((wf : ℝ) - |w| * 2 ^ 192) / 2 ^ 64))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hH0] at k
    have k2 : 2 * (H : ℝ) * |((wf : ℝ) - |w| * 2 ^ 192) / 2 ^ 64| ≤ 2 * 2 ^ 128 * (1 / 2 ^ 64) :=
      mul_le_mul (by linarith only [hHb]) b2 (abs_nonneg _) (by positivity)
    have : (2 : ℝ) * 1 + 2 * 2 ^ 128 * (1 / 2 ^ 64) ≤ 2 ^ 66 := by norm_num
    linarith only [k, b1, k2, this]
  -- the sign
  have hsg : (if neg then -(asM D wf neg : ℝ) else (asM D wf neg : ℝ)) - 2 ^ 129 * w * S =
      (if neg then (-1 : ℝ) else 1) * (((asM D wf neg : ℝ) - 2 ^ 129 * |w| * H) +
        2 ^ 129 * |w| * (H - S)) := by
    cases neg with
    | true =>
      have : w < 0 := hneg.1 rfl
      simp only [ite_true]; rw [abs_of_neg this]; ring
    | false =>
      have : 0 ≤ w := by
        by_contra h; push Not at h; exact absurd (hneg.2 h) (by simp)
      simp only [Bool.false_eq_true, ite_false]; rw [abs_of_nonneg this]; ring
  have hsg1 : |(if neg then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have e2 : (if neg then -(asM D wf neg : ℝ) else (asM D wf neg : ℝ)) - 2 ^ 256 * Real.logb 2 (1 + w) =
      ((if neg then -(asM D wf neg : ℝ) else (asM D wf neg : ℝ)) - 2 ^ 129 * w * S) +
        (2 ^ 129 * w * S - 2 ^ 256 * Real.logb 2 (1 + w)) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [hsg, abs_mul, hsg1, one_mul]
  have k := abs_add_le ((asM D wf neg : ℝ) - 2 ^ 129 * |w| * H) (2 ^ 129 * |w| * (H - S))
  have k2 : |2 ^ 129 * |w| * ((H : ℝ) - S)| ≤ 2 ^ 129 * |w| * 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 129 * |w|)]
    exact mul_le_mul_of_nonneg_left hlip (by positivity)
  have : (2 : ℝ) ^ 129 * |w| * 4 + 2 ^ 129 * |w| * (100 / 69) ≤ |w| * 2 ^ 132 := by nlinarith only [hw0]
  have k3 := add_le_add (k.trans (add_le_add hMH k2)) hlog
  refine k3.trans ?_
  linarith only [this]

end Mathri.Asinh
