/-
**The binary64 `acsch_p0` is faithful** (`acschF_spec`), with no axiom, given the kernel data of the
binary64 `log2` (`Mathri.Log2.L64Inst`): in each branch `lnPN` gets `(X, c)` with `log X + c` within
`2^-60·ℓ` of `ℓ = arsinh(1/a)`, so its value before the last rounding is within `ℓ/2^54`
(`Mathri.Asinh.lnPN_spec`). In the middle branch `log X + c` is `arsinh t` to `2^-68`
(`asArgCR_spec`) and `e` the rest of `arsinh(1/a)` to about `2^-101` (`corr_spec`).
-/
module

public import Mathri.Special.Acsch.F64.P0.Fn
public import Mathri.Special.Acsch.Spec
import Mathri.Special.Acsch.F64.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.Special.F32.Via64
import Mathri.Special.Real.RecipArg
import Mathri.Real.Exp2
import Mathri.Asinh.F64.P0.NoFma.Spec
import Mathri.Asinh.F64.Spec
import Mathri.Asinh.F64.Core
import Mathri.Asinh.F64.CR.FastArg

@[expose] public section

namespace Mathri.Special.Acsch.P0

open Mathri.F64 Mathri.Log2 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := zero64_spec

private theorem w26 : Fin64 (d64 0x4190000000000000) ∧ val (d64 0x4190000000000000) = 2 ^ 26 := by
  have := of_decodes (w := 0x4190000000000000) (q := 2 ^ 26) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wm400 : Fin64 (d64 0x26f0000000000000) ∧ val (d64 0x26f0000000000000) = 2 ^ (-400 : ℤ) := by
  have := of_decodes (w := 0x26f0000000000000) (q := 1 / 2 ^ 400) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [this.2, zpow_neg, one_div]; push_cast; norm_cast

private theorem w56 : Fin64 (d64 0x4370000000000000) ∧ val (d64 0x4370000000000000) = 2 ^ (56 : ℤ) := by
  have := of_decodes (w := 0x4370000000000000) (q := 2 ^ 56) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wC : Fin64 (d64 0x4043c133ab16db99) ∧
    |val (d64 0x4043c133ab16db99) - 57 * Real.log 2| ≤ 3 / 2 ^ 53 := by
  have := of_decodes (w := 0x4043c133ab16db99) (q := 5560452215397273 / 2 ^ 47) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [this.2]
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 ⊢
  rw [abs_le]; constructor <;> linarith only [h1, h2]

private theorem z900 {k : ℤ} (h : -900 ≤ k) : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ k :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem le1023 {v : ℝ} {k : ℤ} (hk : k ≤ 1023) (h : |v| ≤ 2 ^ k) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) hk)

/-- `|t - arsinh t| ≤ arsinh t/2^54` for `0 ≤ t ≤ 2^-26`. -/
private theorem arsinh_tiny {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2 ^ 26) :
    |v - Real.arsinh v| ≤ |Real.arsinh v| / 2 ^ 54 := by
  set b := Real.arsinh v with hbd
  have hb0 : 0 ≤ b := Real.arsinh_nonneg_iff.2 hv0
  have hsb : Real.sinh b = v := Real.sinh_arsinh v
  have hbv : b ≤ v := by rw [← hsb]; exact Real.self_le_sinh_iff.2 hb0
  have hb1 : b ≤ 1 / 2 ^ 26 := hbv.trans hv1
  have k := Mathri.Real.sinh_taylor9 hb0 (hb1.trans (by norm_num))
  rw [hsb] at k
  have hb2 : b ^ 2 ≤ 1 / 2 ^ 52 := by
    have := pow_le_pow_left₀ hb0 hb1 2; rw [div_pow, ← pow_mul] at this; norm_num at this ⊢
    exact this
  have p3 : b ^ 3 ≤ b / 2 ^ 52 := by
    rw [show b ^ 3 = b * b ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hb2 hb0; linarith only [this]
  have hb3 : 0 ≤ b ^ 3 := by positivity
  have p5 : b ^ 5 ≤ b ^ 3 := by
    rw [show b ^ 5 = b ^ 3 * b ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hb2 hb3; linarith only [this, hb3]
  have hb5 : 0 ≤ b ^ 5 := by positivity
  have p7 : b ^ 7 ≤ b ^ 5 := by
    rw [show b ^ 7 = b ^ 5 * b ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hb2 hb5; linarith only [this, hb5]
  have hb7 : 0 ≤ b ^ 7 := by positivity
  have p9 : b ^ 9 ≤ b ^ 7 := by
    rw [show b ^ 9 = b ^ 7 * b ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hb2 hb7; linarith only [this, hb7]
  have hb9 : 0 ≤ b ^ 9 := by positivity
  have p11 : b ^ 11 ≤ b ^ 9 := by
    rw [show b ^ 11 = b ^ 9 * b ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hb2 hb9; linarith only [this, hb9]
  have hvb : v - b ≤ b / 2 ^ 54 := by
    have := (abs_le.1 k).2; linarith only [this, p3, p5, p7, p9, p11, hb3]
  rw [abs_of_nonneg hb0, abs_of_nonneg (by linarith only [hbv])]
  linarith only [hvb, hb0]

/-- The rounded reciprocal of `2^-1000 ≤ a < 2^26` and its residual. -/
private theorem recip {a : Binary64} (fa : Fin64 a) (h0 : 2 ^ (-1000 : ℤ) ≤ val a) (h1 : val a < 2 ^ 26) :
    Fin64 (d64 0x3ff0000000000000 / a) ∧ 1 / 2 ^ 26 ≤ val (d64 0x3ff0000000000000 / a) ∧
      val (d64 0x3ff0000000000000 / a) < 2 ^ 1022 ∧
      |1 - val (d64 0x3ff0000000000000 / a) * val a| ≤ 101 / 100 / 2 ^ 53 := by
  have ha : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hi : 0 < (val a)⁻¹ := inv_pos.2 ha
  have t0 : 1 / 2 ^ 26 ≤ (val a)⁻¹ := by rw [one_div]; exact inv_anti₀ ha h1.le
  have t1 : (val a)⁻¹ ≤ 2 ^ (1000 : ℤ) := by
    have := inv_anti₀ (by positivity) h0
    rwa [← zpow_neg, neg_neg] at this
  have f : Fin64 (d64 0x3ff0000000000000 / a) := div_fin w1.1 fa ha.ne' (by
    rw [w1.2, one_div]; exact le1023 (k := 1000) (by norm_num) (by rwa [abs_of_pos hi]))
  have v := div_val fa f
  rw [w1.2, one_div] at v
  have n := near_rn (z := (val a)⁻¹) (by
    rw [abs_of_pos hi]
    refine (z900 (k := -26) (by norm_num)).trans (le_trans (by norm_num) t0))
  rw [← v] at n
  set t := val (d64 0x3ff0000000000000 / a)
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [v]; exact rn_ge (onGrid_pow 26 (by norm_num)) t0
  · have := (abs_le.1 n).2
    rw [abs_of_pos hi] at this
    have h2 : (2 : ℝ) ^ (1000 : ℤ) * 2 < 2 ^ 1022 := by
      rw [← zpow_add_one₀ (by norm_num), ← zpow_natCast]
      exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    have h3 : (1 + 1 / 2 ^ 40) / 2 ^ 53 * (val a)⁻¹ ≤ 1 * (val a)⁻¹ :=
      mul_le_mul_of_nonneg_right (by norm_num) hi.le
    exact lt_of_le_of_lt (show t ≤ (val a)⁻¹ * 2 by linarith only [this, h3])
      ((mul_le_mul_of_nonneg_right t1 zero_le_two).trans_lt h2)
  · unfold NearU at n
    rw [abs_of_pos hi] at n
    have e : 1 - t * val a = -((t - (val a)⁻¹) * val a) := by
      rw [sub_mul, inv_mul_cancel₀ ha.ne']; ring
    rw [e, abs_neg, abs_mul, abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_right n ha.le).trans ?_
    rw [mul_assoc, inv_mul_cancel₀ ha.ne']; norm_num

/-- **The correction** from `2^-400` up: `r/√(1 + a²)` to `2^-100`. -/
private theorem corr_spec {t a : Binary64} (ft : Fin64 t) (fa : Fin64 a) (h0 : 2 ^ (-400 : ℤ) ≤ val a)
    (h1 : val a < 2 ^ 26) (ht0 : 1 / 2 ^ 26 ≤ val t) (hr : |1 - val t * val a| ≤ 101 / 100 / 2 ^ 53) :
    Fin64 (corr t a) ∧
      |val (corr t a) - (1 - val t * val a) / Real.sqrt (1 + val a ^ 2)| ≤ 1 / 2 ^ 100 := by
  have ha : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have ht : 0 < val t := lt_of_lt_of_le (by positivity) ht0
  unfold corr
  rw [ite_eq_right (by rw [lt_iff fa wm400.1, wm400.2]; exact not_lt.2 h0)]
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have h484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ (-400 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h26 : (2 : ℝ) ^ 26 ≤ 2 ^ (500 : ℤ) := by
    rw [show (2 : ℝ) ^ 26 = 2 ^ (26 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hta : val t * val a ≤ 2 := by linarith only [r1]
  have htu : val t ≤ 2 ^ (401 : ℤ) := by
    have := (mul_le_mul_of_nonneg_left h0 ht.le).trans hta
    have h2 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ (400 : ℤ))
    rw [mul_assoc, ← zpow_add₀ (by norm_num), show (-400 : ℤ) + 400 = 0 by norm_num, zpow_zero, mul_one,
      mul_comm (2 : ℝ), ← zpow_add_one₀ (by norm_num)] at h2
    exact h2
  obtain ⟨fR, vR⟩ := resN_spec true ft fa w1.1
    (by rw [abs_of_pos ht]
        refine le_trans ?_ ht0
        rw [show (1 : ℝ) / 2 ^ 26 = 2 ^ (-26 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    (by rw [abs_of_pos ht]; exact htu.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    (by rw [abs_of_pos ha]; exact h484.trans h0) (by rw [abs_of_pos ha]; exact h1.le.trans h26)
    (by rw [abs_of_pos (mul_pos ht ha)]
        refine hta.trans ((by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)).trans
          (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
    (by rw [w1.2, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
    (by rw [w1.2, abs_sub_comm]; exact hr.trans (by norm_num))
  rw [w1.2] at vR
  set R := val (resN true t a (d64 0x3ff0000000000000))
  set r := 1 - val t * val a with hrd
  have eR : |R - r| ≤ 1 / 2 ^ 104 := by
    have := rn_err r
    rw [← vR] at this
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have h3 : (1 : ℝ) / 2 ^ 53 * (101 / 100 / 2 ^ 53) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 104 := by norm_num
    linarith only [this, h2, h3]
  -- the root
  have a0 := sq_nonneg (val a)
  have a1 : val a ^ 2 ≤ 2 ^ 52 := by
    have := pow_le_pow_left₀ ha.le h1.le 2; rwa [← pow_mul] at this
  have fp : Fin64 (a * a) := mul_fin fa fa (by
    rw [← sq, abs_of_nonneg a0]
    refine le1023 (k := 52) (by norm_num) (by rw [abs_of_nonneg a0]; exact_mod_cast a1) |>.trans' ?_
    rw [abs_of_nonneg a0])
  have ep := rn_err (val a * val a)
  rw [← mul_val fp, ← sq, abs_of_nonneg a0] at ep
  obtain ⟨p1, p2⟩ := abs_le.1 ep
  have fs : Fin64 (d64 0x3ff0000000000000 + a * a) := add_fin w1.1 fp (by
    rw [w1.2]
    refine le1023 (k := 54) (by norm_num) ?_
    rw [abs_of_nonneg (by linarith only [p1, a0])]
    norm_num at a1 p2 ⊢; linarith only [p2, a1])
  have es := rn_err (1 + val (a * a))
  have sp : 0 < 1 + val (a * a) := by linarith only [p1, a0]
  rw [← w1.2, ← add_val fs, w1.2, abs_of_pos sp] at es
  have ns : NearU 3 (val (d64 0x3ff0000000000000 + a * a)) (1 + val a ^ 2) := by
    unfold NearU
    rw [abs_of_pos (show 0 < 1 + val a ^ 2 by linarith only [a0])]
    obtain ⟨s1, s2⟩ := abs_le.1 es
    rw [abs_le]; constructor <;> linarith only [s1, s2, p1, p2, a0]
  have hS : 0 ≤ val (d64 0x3ff0000000000000 + a * a) := by
    have := (abs_le.1 ns).1
    rw [abs_of_pos (show 0 < 1 + val a ^ 2 by linarith only [a0])] at this; linarith only [this, a0]
  have nq := ns.sqrt (by norm_num) (by norm_num) (by linarith only [a0])
  set w := Real.sqrt (1 + val a ^ 2)
  have hw1 : 1 ≤ w := Real.one_le_sqrt.2 (by linarith only [a0])
  have hq1 : 1 / 2 ≤ Real.sqrt (val (d64 0x3ff0000000000000 + a * a)) := by
    have := (abs_le.1 nq).1
    rw [abs_of_pos (by linarith only [hw1])] at this; linarith only [this, hw1]
  have nW : NearU 5 (val (ExecFloat.Binary.sqrt (d64 0x3ff0000000000000 + a * a))) w := by
    rw [sqrt_val fs hS]
    refine (nq.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) (near_rn ?_)).mono (by norm_num)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ((z900 (k := -1) (by norm_num)).trans (by norm_num)).trans hq1
  have fW := sqrt_fin fs hS
  set Q := val (ExecFloat.Binary.sqrt (d64 0x3ff0000000000000 + a * a))
  have hQ : 1 / 2 ≤ Q := by
    have := (abs_le.1 nW).1
    rw [abs_of_pos (by linarith only [hw1])] at this; linarith only [this, hw1]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have nI := nW.inv (by norm_num) (by norm_num)
  have wi0 : 0 < w⁻¹ := inv_pos.2 (by linarith only [hw1])
  have wi : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have eI : |Q⁻¹ - w⁻¹| ≤ 6 / 2 ^ 53 := by
    refine le_trans (show |Q⁻¹ - w⁻¹| ≤ _ from nI) ?_
    rw [abs_of_pos wi0]
    refine (mul_le_mul_of_nonneg_left wi (by positivity)).trans (by norm_num)
  have bQi : |Q⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.2 hQ0)]
    have := inv_anti₀ (by norm_num) hQ; norm_num at this ⊢; exact this
  have bR : |R| ≤ 2 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub R r
    have h3 : (1 : ℝ) / 2 ^ 104 + 101 / 100 / 2 ^ 53 ≤ 2 / 2 ^ 53 := by norm_num
    linarith only [this, eR, hr, h3]
  have bRQ : |R / Q| ≤ 4 / 2 ^ 53 := by
    rw [div_eq_mul_inv, abs_mul]
    refine (mul_le_mul bR bQi (abs_nonneg _) (by positivity)).trans (by norm_num)
  have fc : Fin64 (resN true t a (d64 0x3ff0000000000000) /
      ExecFloat.Binary.sqrt (d64 0x3ff0000000000000 + a * a)) := div_fin fR fW hQ0.ne'
    (le1023 (k := 0) (by norm_num) (bRQ.trans (by norm_num)))
  refine ⟨fc, ?_⟩
  have ec := rn_err (R / Q)
  rw [← div_val fW fc] at ec
  have e1 : |R / Q - r / w| ≤ 9 / 2 ^ 106 + 2 / 2 ^ 104 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, show R * Q⁻¹ - r * w⁻¹ = (R - r) * Q⁻¹ + r * (Q⁻¹ - w⁻¹) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have k1 := mul_le_mul eR bQi (abs_nonneg _) (by positivity)
    have k2 := mul_le_mul hr eI (abs_nonneg _) (by positivity)
    refine (add_le_add k1 k2).trans (by norm_num)
  have k := abs_add_le (val (resN true t a (d64 0x3ff0000000000000) /
      ExecFloat.Binary.sqrt (d64 0x3ff0000000000000 + a * a)) - R / Q) (R / Q - r / w)
  rw [sub_add_sub_cancel] at k
  have k3 := mul_le_mul_of_nonneg_left bRQ (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have k4 : (1 : ℝ) / 2 ^ 53 * (4 / 2 ^ 53) + 1 / 2 ^ 200 + (9 / 2 ^ 106 + 2 / 2 ^ 104) ≤ 1 / 2 ^ 100 := by
    norm_num
  linarith only [k, ec, e1, k3, k4]

/-- The arguments of `asinh t`, by value: `asArgCR_spec`. -/
private theorem args_spec {t : Binary64} (ft : Fin64 t) (h0 : 1 / 2 ^ 26 ≤ val t) (h1 : val t < 2 ^ 1022) :
    Fin64 (asArgCR true t).1 ∧ Fin64 (asArgCR true t).2 ∧ 2 ^ (-1022 : ℤ) ≤ val (asArgCR true t).2 ∧
      |Real.log (val (asArgCR true t).2) + val (asArgCR true t).1 - Real.arsinh (val t)| ≤
        Real.arsinh (val t) / 2 ^ 68 ∧
      |val (asArgCR true t).1| ≤ Real.arsinh (val t) / 2 ^ 20 := by
  have ht : 0 < val t := lt_of_lt_of_le (by positivity) h0
  have hb : (F64.bits64 t).toNat = ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    rw [sp64_bits, Nat.mod_eq_of_lt]
    by_contra hc
    exact absurd ((val_word_sign t ft).2.1 (by omega)) (not_le.2 ht)
  have hc : 2 ^ 52 ≤ wBig.toNat := by rw [wBig_toNat]; norm_num
  refine asArgCR_spec true ft h0 h1 (fun h => ?_) (fun h => ?_)
  · rw [hb] at h
    have := (word_cmp ft hc).1 h
    rw [wBig_toNat, wa_big, abs_of_pos ht] at this; exact this.le
  · rw [hb] at h
    have := word_ge ft hc h
    rw [wBig_toNat, wa_big, abs_of_pos ht] at this; exact this

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- The tiny branch, for any `ℓ` near `log(2/a)`. -/
theorem big_case (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {a : Binary64} (fa : Fin64 a)
    (h0 : 0 < val a) (h1 : val a < 2 ^ (-1000 : ℤ)) {ℓ : ℝ}
    (hF : |ℓ - Real.log (2 / val a)| ≤ 1 / 2 ^ 60) :
    Fin64 (lnPN W (d64 0x3ff0000000000000 / (a * d64 0x4370000000000000)) (d64 0x4043c133ab16db99)) ∧
      |val (lnPN W (d64 0x3ff0000000000000 / (a * d64 0x4370000000000000)) (d64 0x4043c133ab16db99)) -
        ℓ| ≤ ulp ℓ := by
  have hb1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ val a := by
    obtain ⟨m, e, hv, -, he⟩ := onGrid_val fa
    have hp : (0 : ℝ) < 2 ^ e := by positivity
    have hm : 0 < m := by
      rw [hv] at h0; exact_mod_cast (mul_pos_iff_of_pos_right hp).1 h0
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hv]
    exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left hp.le hm1)
  have ek : ∀ k : ℤ, (2 : ℝ) ^ k * 2 ^ (56 : ℤ) = 2 ^ (k + 56) := fun k =>
    (zpow_add₀ (by norm_num) _ _).symm
  have pk : (0 : ℝ) < 2 ^ (56 : ℤ) := by positivity
  have fb : Fin64 (a * d64 0x4370000000000000) := mul_fin fa w56.1 (by
    rw [w56.2]
    refine le1023 (k := -944) (by norm_num) ?_
    rw [abs_of_pos (mul_pos h0 pk), show (-944 : ℤ) = -1000 + 56 by norm_num, ← ek]
    exact mul_le_mul_of_nonneg_right h1.le pk.le)
  have vb : val (a * d64 0x4370000000000000) = val a * 2 ^ (56 : ℤ) := by
    rw [mul_exact fb ?_, w56.2]
    rw [w56.2]
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fa
    exact ⟨m, e + 56, by rw [hv, mul_assoc, ek], hm, by omega⟩
  set b := val a * 2 ^ (56 : ℤ) with hb
  have b0 : 0 < b := mul_pos h0 pk
  have b1 : (2 : ℝ) ^ (-1018 : ℤ) ≤ b := by
    have := mul_le_mul_of_nonneg_right hb1 pk.le; rwa [ek] at this
  have b2 : b ≤ 2 ^ (-944 : ℤ) := by
    have := mul_le_mul_of_nonneg_right h1.le pk.le; rwa [ek] at this
  have t1 : (2 : ℝ) ^ (944 : ℤ) ≤ b⁻¹ := by
    rw [show (944 : ℤ) = -(-944) by norm_num, zpow_neg]; exact inv_anti₀ b0 b2
  have t2 : b⁻¹ ≤ 2 ^ (1018 : ℤ) := by
    rw [show (1018 : ℤ) = -(-1018) by norm_num, zpow_neg]; exact inv_anti₀ (by positivity) b1
  have tp : 0 < b⁻¹ := inv_pos.2 b0
  have fX : Fin64 (d64 0x3ff0000000000000 / (a * d64 0x4370000000000000)) :=
    div_fin w1.1 fb (by rw [vb]; exact b0.ne') (by
      rw [w1.2, vb, one_div]; exact le1023 (k := 1018) (by norm_num) (by rwa [abs_of_pos tp]))
  have vX := div_val fb fX
  rw [w1.2, vb, one_div] at vX
  have nX := near_rn (z := b⁻¹) (by rw [abs_of_pos tp]; exact (z900 (by norm_num)).trans t1)
  rw [← vX] at nX
  set X := val (d64 0x3ff0000000000000 / (a * d64 0x4370000000000000))
  unfold NearU at nX
  rw [abs_of_pos tp] at nX
  obtain ⟨n1, n2⟩ := abs_le.1 nX
  have hXp : b⁻¹ / 2 ≤ X := by linarith only [n1, tp]
  have hX0 : 0 < X := by linarith only [hXp, tp]
  have eL : |Real.log X - Real.log b⁻¹| ≤ 101 / 100 / 2 ^ 53 :=
    abs_log_sub_le' hX0 tp (nX.trans (by linarith only [n1, tp])) (nX.trans (by linarith only [tp]))
  have l2 := Mathri.Real.log2_lt
  have l1 := Mathri.Real.log2_gt
  have hsplit : Real.log (2 / val a) = Real.log b⁻¹ + 57 * Real.log 2 := by
    have : 2 / val a = b⁻¹ * 2 ^ (57 : ℤ) := by
      rw [hb, show (57 : ℤ) = 56 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; field_simp
    rw [this, Real.log_mul tp.ne' (by positivity), Real.log_zpow]; norm_num
  have hlow : 693 ≤ Real.log (2 / val a) := by
    have h := Real.log_le_log (show (0 : ℝ) < 2 ^ (1001 : ℤ) by positivity) (show (2 : ℝ) ^ (1001 : ℤ) ≤ 2 / val a by
      rw [le_div_iff₀ h0]
      refine (mul_le_mul_of_nonneg_left h1.le (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num)]; norm_num)
    rw [Real.log_zpow] at h; push_cast at h; linarith only [h, l1]
  have hup : Real.log b⁻¹ ≤ 1018 * Real.log 2 := by
    have h := Real.log_le_log tp t2
    rwa [Real.log_zpow] at h
  obtain ⟨g1, g2⟩ := abs_le.1 hF
  obtain ⟨fC, hC⟩ := wC
  set C := val (d64 0x4043c133ab16db99)
  obtain ⟨c1, c2⟩ := abs_le.1 hC
  obtain ⟨d1, d2⟩ := abs_le.1 eL
  have hℓ : 692 ≤ ℓ := by linarith only [hlow, g1]
  obtain ⟨fy, v, hv, ev⟩ := lnPN_spec hI hP fX (by
      refine le_trans ?_ hXp
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (943 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      refine this.trans ?_
      rw [le_div_iff₀ two_pos, ← zpow_add_one₀ (by norm_num)]; exact t1) fC (ℓ := ℓ)
    (le_trans (by norm_num) hℓ) (by linarith only [g2, hsplit, hup, l2])
    (by rw [abs_le]; constructor <;> linarith only [c1, c2, l1, l2, hℓ])
    (by rw [abs_le]; constructor <;> linarith only [c1, c2, d1, d2, g1, g2, hsplit, hℓ])
  exact ⟨fy, by rw [hv]; exact rn_faithful (le_trans (by norm_num) hℓ) ev⟩

/-- The middle branch. -/
private theorem mid_case (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {a : Binary64} (fa : Fin64 a)
    (h0 : 2 ^ (-1000 : ℤ) ≤ val a) (h1 : val a < 2 ^ 26) :
    Fin64 (lnPN W (asArgCR true (d64 0x3ff0000000000000 / a)).2
      ((asArgCR true (d64 0x3ff0000000000000 / a)).1 + corr (d64 0x3ff0000000000000 / a) a)) ∧
      |val (lnPN W (asArgCR true (d64 0x3ff0000000000000 / a)).2
        ((asArgCR true (d64 0x3ff0000000000000 / a)).1 + corr (d64 0x3ff0000000000000 / a) a)) -
        Real.arsinh (val a)⁻¹| ≤ ulp (Real.arsinh (val a)⁻¹) := by
  have ha : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hi : 0 < (val a)⁻¹ := inv_pos.2 ha
  obtain ⟨ft, t0, t1, hr⟩ := recip fa h0 h1
  set t := d64 0x3ff0000000000000 / a
  obtain ⟨fc, fX, hlo, k1, k2⟩ := args_spec ft t0 t1
  set c := (asArgCR true t).1
  set X := (asArgCR true t).2
  have key := Mathri.Real.arsinh_recip ha (r := 1 - val t * val a) rfl (hr.trans (by norm_num))
  set r := 1 - val t * val a
  set w := Real.sqrt (1 + val a ^ 2)
  have hw : 1 ≤ w := Real.one_le_sqrt.2 (by linarith only [sq_nonneg (val a)])
  have hrw : |r / w| ≤ 101 / 100 / 2 ^ 53 := by
    rw [abs_div, abs_of_pos (by linarith only [hw] : 0 < w)]
    exact (div_le_self (abs_nonneg _) hw).trans hr
  set ℓ := Real.arsinh (val a)⁻¹
  set L := Real.arsinh (val t)
  have hL : 1 / 2 ^ 27 ≤ L := arsinh_ge t0
  have hℓ : 1 / 2 ^ 27 ≤ ℓ := arsinh_ge (by rw [one_div]; exact inv_anti₀ ha h1.le)
  -- the correction, in either branch: small, and right to `ℓ/2^61`
  have hcorr : Fin64 (corr t a) ∧ |val (corr t a)| ≤ 1 / 2 ^ 52 ∧
      |val (corr t a) - r / w| ≤ ℓ / 2 ^ 61 - |r| / 2 ^ 49 := by
    have hr49 : |r| / 2 ^ 49 ≤ 1 / 2 ^ 101 := by
      refine (div_le_div_of_nonneg_right hr (by positivity)).trans (by norm_num)
    by_cases h4 : val a < 2 ^ (-400 : ℤ)
    · have ec : corr t a = d64 0 := by
        unfold corr; rw [ite_eq_left ((lt_iff fa wm400.1).2 (by rw [wm400.2]; exact h4))]
      rw [ec, w0.2]
      refine ⟨w0.1, by rw [abs_zero]; positivity, ?_⟩
      rw [zero_sub, abs_neg]
      have hbig : 277 ≤ ℓ := by
        have g := (arsinh_log hi).1
        have h := Real.log_le_log (show (0 : ℝ) < 2 ^ (400 : ℤ) by positivity)
          (show (2 : ℝ) ^ (400 : ℤ) ≤ 2 * (val a)⁻¹ by
            have := inv_anti₀ ha h4.le
            rw [← zpow_neg, neg_neg] at this
            exact this.trans (le_mul_of_one_le_left hi.le one_le_two))
        rw [Real.log_zpow] at h
        push_cast at h
        linarith only [g, h, Mathri.Real.log2_gt]
      have : (101 : ℝ) / 100 / 2 ^ 53 ≤ 277 / 2 ^ 61 - 1 / 2 ^ 101 := by norm_num
      linarith only [hrw, hr49, hbig, this]
    · obtain ⟨f, e⟩ := corr_spec ft fa (not_lt.1 h4) h1 t0 hr
      have k := abs_sub_abs_le_abs_sub (val (corr t a)) (r / w)
      have k3 : (1 : ℝ) / 2 ^ 100 + 101 / 100 / 2 ^ 53 ≤ 1 / 2 ^ 52 := by norm_num
      have k4 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 27 / 2 ^ 61 - 1 / 2 ^ 101 := by norm_num
      exact ⟨f, by linarith only [k, e, hrw, k3], by linarith only [e, k4, hℓ, hr49]⟩
  obtain ⟨fe, be, ee⟩ := hcorr
  -- `L` against `ℓ`
  obtain ⟨m1, m2⟩ := abs_le.1 key
  obtain ⟨q1, q2⟩ := abs_le.1 hrw
  have hr49 : |r| / 2 ^ 49 ≤ 1 / 2 ^ 101 := by
    refine (div_le_div_of_nonneg_right hr (by positivity)).trans (by norm_num)
  have hLℓ : L ≤ 2 * ℓ := by linarith only [m1, m2, q1, q2, hr49, hℓ]
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hL1 : L ≤ 749 := by
    have h2 : val t ≤ 2 ^ (1001 : ℤ) := by
      have := (mul_le_mul_of_nonneg_left h0 (le_trans (by positivity) t0))
      have h3 : val t * 2 ^ (-1000 : ℤ) ≤ 2 := by
        have := (abs_le.1 hr).1
        linarith only [this, ‹val t * 2 ^ (-1000 : ℤ) ≤ val t * val a›]
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 ^ (1000 : ℤ))
      rw [mul_assoc, ← zpow_add₀ (by norm_num), show (-1000 : ℤ) + 1000 = 0 by norm_num, zpow_zero,
        mul_one, mul_comm (2 : ℝ), ← zpow_add_one₀ (by norm_num)] at h4
      exact h4
    have ht0 : 0 < val t := lt_of_lt_of_le (by positivity) t0
    have g := (arsinh_log ht0).2
    have h := Real.log_le_log (by linarith only [ht0] : 0 < 2 * val t)
      (show 2 * val t ≤ 2 ^ (1002 : ℤ) by
        rw [show (1002 : ℤ) = 1001 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; linarith only [h2])
    rw [Real.log_zpow] at h
    push_cast at h
    by_cases h5 : 1 ≤ val t
    · have : 1 / (2 * val t) ≤ 1 := by
        rw [div_le_one (by linarith only [ht0])]; linarith only [h5]
      linarith only [g, h, this, Mathri.Real.log2_lt]
    · have h6 := Mathri.Real.subHom_arsinh.mono ht0.le (not_le.1 h5).le
      have h7 := (arsinh_log one_pos).2
      norm_num at h7
      linarith only [h6, h7, Mathri.Real.log2_lt]
  -- the sum
  have hsum : |val c + val (corr t a)| ≤ L / 2 ^ 20 + 1 / 2 ^ 52 :=
    (abs_add_le _ _).trans (add_le_add k2 be)
  have fs : Fin64 (c + corr t a) := add_fin fc fe (le1023 (k := 1) (by norm_num) (by
    refine hsum.trans ?_
    norm_num; linarith only [hL1]))
  have es := rn_err (val c + val (corr t a))
  rw [← add_val fs] at es
  have es' : |val (c + corr t a) - (val c + val (corr t a))| ≤ ℓ / 2 ^ 65 := by
    refine es.trans ?_
    have : (1 : ℝ) / 2 ^ 52 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 27 / 2 ^ 66 := by norm_num
    linarith only [hsum, hLℓ, hℓ, this]
  obtain ⟨u1, u2⟩ := abs_le.1 es'
  obtain ⟨v1, v2⟩ := abs_le.1 k1
  obtain ⟨x1, x2⟩ := abs_le.1 ee
  obtain ⟨y1, y2⟩ := abs_le.1 hsum
  obtain ⟨fy, v, hv, ev⟩ := lnPN_spec hI hP fX hlo fs (ℓ := ℓ) (le_trans (by norm_num) hℓ)
    (by linarith only [m1, m2, q1, q2, hr49, hL1])
    (by
      have : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 27 / 2 ^ 20 := by norm_num
      rw [abs_le]; constructor <;> linarith only [u1, u2, y1, y2, hLℓ, hℓ, this])
    (by rw [abs_le]; constructor <;> linarith only [u1, u2, v1, v2, x1, x2, m1, m2, hLℓ, hℓ])
  exact ⟨fy, by rw [hv]; exact rn_faithful (le_trans (by positivity) hℓ) ev⟩

/-- **`acsch a`** for a finite `a > 0`. -/
theorem acschK_spec (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {a : Binary64} (fa : Fin64 a)
    (h0 : 0 < val a) :
    Fin64 (acschK W a) ∧ |val (acschK W a) - Real.arsinh (val a)⁻¹| ≤ ulp (Real.arsinh (val a)⁻¹) := by
  unfold acschK
  split_ifs with h h'
  · rw [lt_iff fa wm1000.1, wm1000.2] at h'
    refine big_case hI hP fa h0 h' ?_
    have hi : 0 < (val a)⁻¹ := inv_pos.2 h0
    obtain ⟨g1, g2⟩ := arsinh_log hi
    have e : 2 * (val a)⁻¹ = 2 / val a := by rw [div_eq_mul_inv]
    rw [e] at g1 g2
    have g3 : 1 / (2 / val a) ≤ 1 / 2 ^ 60 := by
      rw [one_div_div]
      have := h'.le.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ -60))
      rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at this
      linarith only [this, h0]
    rw [abs_le]; constructor <;> linarith only [g1, g2, g3, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)]
  · rw [lt_iff fa w26.1, w26.2] at h
    rw [lt_iff fa wm1000.1, wm1000.2, not_lt] at h'
    exact mid_case hI hP fa h' h
  · rw [lt_iff fa w26.1, w26.2, not_lt] at h
    have hi : 0 < (val a)⁻¹ := inv_pos.2 h0
    have ht : (val a)⁻¹ ≤ 1 / 2 ^ 26 := by rw [one_div]; exact inv_anti₀ (by positivity) h
    have f : Fin64 (d64 0x3ff0000000000000 / a) := div_fin w1.1 fa h0.ne' (by
      rw [w1.2, one_div]
      exact le1023 (k := 0) (by norm_num) (by rw [abs_of_pos hi]; exact ht.trans (by norm_num)))
    refine ⟨f, ?_⟩
    rw [div_val fa f, w1.2, one_div]
    exact faithful_rel (arsinh_tiny hi.le ht)

/-- **`acsch_p0` is faithful**, with no axiom. -/
theorem acschF_spec (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) : AcschSpec64 (acschF W) 0 := by
  refine ⟨fun x hx h1 => ?_, rfl, rfl, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨fa, va⟩ := absW_fin hx
    have hp := abs_pos.2 h1
    unfold acschF
    rw [ite_eq_left ((lt_iff w0.1 fa).2 (by rw [w0.2, va]; exact hp))]
    have k := acschK_spec hI hP fa (by rw [va]; exact hp)
    rw [va] at k
    exact odd_shell (g := acschR) acschR_neg hx k.1 (by rw [zpow_zero, one_mul]; exact k.2)
  · unfold acschF acschK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold acschF acschK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · have hn := absW_nan hx
    unfold acschF
    rw [ite_eq_right (lt_nan_right hn), ite_eq_right ?_]
    · exact sp64_isNaN_nan
    · intro h
      have e : d64 (absW x).toNat = d64 0 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (d64 (absW x).toNat), ← sp64_bits, h]; rfl
      rw [e] at hn; exact absurd w0.1 (nan_not_fin hn)

end

end Mathri.Special.Acsch.P0
