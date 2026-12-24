/-
**The error of `Mathri.Log2.ddLog2`**: within `|y|·2^-100 + 2^-94` of
`y = log2(ah + al) + 1024 - a`, its low part at most `2^-52` of its high part (`ddLog2_spec`).

The parts: the reduction (`ddl_red`), the argument `zh + zt` (`ddl_w`), the series (`ddl_poly`),
the products (`ddl_prod`, `ddl_low`) and the final sum (`ddl_sum`). The budget: the tables
`2^-96`, the two roundings of the low parts `2^-96` and `2^-95` (`|Ll| < 2^-43`), the rest below
`2^-98`.
-/
module

public import Mathri.Log2.F64.Dd.Fn
import Mathri.Log2.F64.Dd.Red
import Mathri.Log2.F64.Dd.W
import Mathri.Log2.F64.Dd.Poly
import Mathri.Log2.F64.Dd.Prod
import Mathri.Log2.F64.Dd.Sum
import Mathri.Real.Log2Red
import Mathri.F64.Dd.F2s
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.Real (ddl_y ddl_lip ddl_small ddl_away)

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The two values of `a`. -/
theorem ddl_a_spec {a : Binary64} (ha : a = d64 w1024 ∨ a = d64 w1076) :
    Fin64 a ∧ ∃ A : ℤ, val a = A ∧ (A = 1024 ∨ A = 1076) := by
  rcases ha with rfl | rfl
  · obtain ⟨f, v⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
    exact ⟨f, 1024, by rw [v]; norm_num, Or.inl rfl⟩
  · obtain ⟨f, v⟩ := of_decodes (w := w1076) (q := 1076) (by decide +kernel)
    exact ⟨f, 1076, by rw [v]; norm_num, Or.inr rfl⟩

/-- The final combination, on real numbers. -/
theorem ddl_combine {Y S tl pl3 HL : ℝ} (hm : |S + tl + pl3 - Y| ≤ 1 / 2 ^ 96 + 1 / 2 ^ 98)
    (htl : |tl| ≤ 1 / 2 ^ 43) (hpl3 : |pl3| ≤ 1 / 2 ^ 56)
    (hs : |HL - (S + tl + pl3)| ≤ 1 / 2 ^ 95 + 1 / 2 ^ 107 + |S| / 2 ^ 105) :
    |HL - Y| ≤ |Y| / 2 ^ 100 + 1 / 2 ^ 94 := by
  have h1 : |S| ≤ |Y| + 1 / 2 ^ 42 := by
    have e : S = (S + tl + pl3 - Y) + Y - tl - pl3 := by ring
    have := abs_sub (S + tl + pl3 - Y + Y - tl) pl3
    have h2 := abs_sub (S + tl + pl3 - Y + Y) tl
    have h3 := abs_add_le (S + tl + pl3 - Y) Y
    rw [← e] at this
    linarith only [this, h2, h3, hm, htl, hpl3]
  have h2 : |S| / 2 ^ 105 ≤ (|Y| + 1 / 2 ^ 42) / 2 ^ 105 :=
    div_le_div_of_nonneg_right h1 (by norm_num)
  have h3 : |Y| / 2 ^ 105 ≤ |Y| / 2 ^ 100 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
  have e : HL - Y = (HL - (S + tl + pl3)) + (S + tl + pl3 - Y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h4 : (1 : ℝ) / 2 ^ 95 + 1 / 2 ^ 107 + 1 / 2 ^ 42 / 2 ^ 105 + (1 / 2 ^ 96 + 1 / 2 ^ 98) ≤
      1 / 2 ^ 94 := by norm_num
  linarith only [hs, hm, h2, h3, h4]

/-- From the argument `zh + zt` to `y`, on real numbers. -/
theorem ddl_chain {ah al z r c1 c2 zh zt s1 s2 ph pl3 t tl : ℝ} {K A : ℤ} (hah : 0 < ah)
    (hal : |al| ≤ ah / 2 ^ 53) (hz : 0 < z) (hr : 0 < r) (hsc : ah * (c1 * c2) = z)
    (hK : (2 : ℝ) ^ ((1024 : ℤ) - (K + A)) = c1 * c2)
    (hWW : |zh + zt - (z * r - 1 + al * c1 * c2 * r)| ≤ 1 / 2 ^ 101)
    (hWb : |zh + zt| ≤ 1 / 256 + 1 / 2 ^ 49) (hzh : |zh| ≤ 1 / 255)
    (vzh : zh = Model.roundAt fmt (zh + zt))
    (hser : |zh * (s1 + s2) - Real.logb 2 (1 + zh)| ≤ 1 / 2 ^ 101)
    (hprod : |ph + pl3 - (zh * (s1 + s2) + zt / ((1 + zh) * Real.log 2))| ≤ 1 / 2 ^ 104)
    (htab : |t + tl - K + Real.log r / Real.log 2| ≤ 1 / 2 ^ 96) :
    |t + ph + tl + pl3 - (Real.logb 2 (ah + al) + 1024 - A)| ≤ 1 / 2 ^ 96 + 1 / 2 ^ 98 := by
  obtain ⟨hY, -⟩ := ddl_y (r := r) hah hal hz hr hsc hK
  rw [show al * (c1 * c2) * r = al * c1 * c2 * r by ring] at hY
  rw [hY]
  set W' := z * r - 1 + al * c1 * c2 * r with hW'
  have hzt : |zt| ≤ 1 / 2 ^ 59 := by
    have e := rn75 (zh + zt)
    rw [← vzh, show zh - (zh + zt) = -zt by ring, abs_neg] at e
    have h := mul_le_mul_of_nonneg_left hWb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 53 * (1 / 256 + 1 / 2 ^ 49) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 59 := by
      norm_num
    linarith only [e, h, h2]
  have lo := ddl_low hzh hzt
  have hW1 : 1 / 2 ≤ 1 + (zh + zt) := by linarith only [(abs_le.1 hWb).1]
  have hW2 : 1 / 2 ≤ 1 + W' := by
    linarith only [(abs_le.1 hWb).1, (abs_le.1 hWW).2]
  have lip := ddl_lip hW1 hW2
  rw [show 1 + (zh + zt) - (1 + W') = zh + zt - W' by ring] at lip
  have e : t + ph + tl + pl3 - (Real.logb 2 (1 + W') - Real.log r / Real.log 2 + K) =
      (t + tl - K + Real.log r / Real.log 2) +
      (ph + pl3 - (zh * (s1 + s2) + zt / ((1 + zh) * Real.log 2))) +
      (zh * (s1 + s2) - Real.logb 2 (1 + zh)) -
      (Real.logb 2 (1 + (zh + zt)) - (Real.logb 2 (1 + zh) + zt / ((1 + zh) * Real.log 2))) +
      (Real.logb 2 (1 + (zh + zt)) - Real.logb 2 (1 + W')) := by ring
  rw [e]
  have a1 := abs_add_le ((t + tl - K + Real.log r / Real.log 2) +
      (ph + pl3 - (zh * (s1 + s2) + zt / ((1 + zh) * Real.log 2))) +
      (zh * (s1 + s2) - Real.logb 2 (1 + zh)) -
      (Real.logb 2 (1 + (zh + zt)) - (Real.logb 2 (1 + zh) + zt / ((1 + zh) * Real.log 2))))
    (Real.logb 2 (1 + (zh + zt)) - Real.logb 2 (1 + W'))
  have a2 := abs_sub ((t + tl - K + Real.log r / Real.log 2) +
      (ph + pl3 - (zh * (s1 + s2) + zt / ((1 + zh) * Real.log 2))) +
      (zh * (s1 + s2) - Real.logb 2 (1 + zh)))
    (Real.logb 2 (1 + (zh + zt)) - (Real.logb 2 (1 + zh) + zt / ((1 + zh) * Real.log 2)))
  have a3 := abs_add_le ((t + tl - K + Real.log r / Real.log 2) +
      (ph + pl3 - (zh * (s1 + s2) + zt / ((1 + zh) * Real.log 2))))
    (zh * (s1 + s2) - Real.logb 2 (1 + zh))
  have a4 := abs_add_le (t + tl - K + Real.log r / Real.log 2)
      (ph + pl3 - (zh * (s1 + s2) + zt / ((1 + zh) * Real.log 2)))
  have h5 : (1 : ℝ) / 2 ^ 104 + 1 / 2 ^ 101 + 1 / 2 ^ 110 + 3 * (1 / 2 ^ 101) ≤ 1 / 2 ^ 98 := by
    norm_num
  linarith only [a1, a2, a3, a4, htab, hprod, hser, lo, lip, hWW, h5]

/-- `|y| ≥ 1/371` when the reduction's `K` is `0` and `z` is at least `1/512` from `1`. -/
theorem ddl_y_big {ah al z C : ℝ} {A : ℤ} (hah : 0 < ah) (hal : |al| ≤ ah / 2 ^ 53)
    (hz : 0 < z) (hsc : ah * C = z) (hK : (2 : ℝ) ^ ((1024 : ℤ) - (0 + A)) = C)
    (hz1 : 1 / 512 ≤ |z - 1|) : 1 / 371 ≤ |Real.logb 2 (ah + al) + 1024 - A| := by
  obtain ⟨-, hY⟩ := ddl_y (r := 1) hah hal hz one_pos hsc hK
  rw [hY, Int.cast_zero, zero_add]
  have h1 := ddl_away hz hz1
  have hd : |al / ah| ≤ 1 / 2 ^ 53 := by
    rw [abs_div, abs_of_pos hah, div_le_iff₀ hah]; linarith only [hal]
  have h2 := ddl_small hd
  have h3 := abs_sub_abs_le_abs_sub (Real.logb 2 z) (-Real.logb 2 (1 + al / ah))
  rw [sub_neg_eq_add, abs_neg] at h3
  linarith only [h1, h2, h3]

theorem ddl_t_bound {t : ℝ} {K : ℤ} (htK : |t - K| ≤ 52 / 100) (hKb : |(K : ℝ)| ≤ 1074) :
    |t| ≤ 1075 := by
  have := abs_le_of_sub htK
  linarith only [this, hKb]

theorem ddl_big_sum {Y t ph tl pl3 : ℝ} (hm : |t + ph + tl + pl3 - Y| ≤ 1 / 2 ^ 96 + 1 / 2 ^ 98)
    (htl : |tl| ≤ 1 / 2 ^ 43) (hpl3 : |pl3| ≤ 1 / 2 ^ 56) (hY : 1 / 371 ≤ |Y|) :
    1 / 1000 ≤ |t + ph| := by
  have e : Y = (t + ph) + tl + pl3 - (t + ph + tl + pl3 - Y) := by ring
  have h1 := abs_sub ((t + ph) + tl + pl3) (t + ph + tl + pl3 - Y)
  have h2 := abs_add_le ((t + ph) + tl) pl3
  have h3 := abs_add_le (t + ph) tl
  rw [← e] at h1
  linarith only [h1, h2, h3, hm, htl, hpl3, hY]

theorem ddl_big_K {t ph : ℝ} {K : ℤ} (hK : K ≠ 0) (htK : |t - K| ≤ 52 / 100)
    (hph : |ph| ≤ 1 / 150) : 1 / 1000 ≤ |t + ph| := by
  have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hK
  have h1 := abs_sub_abs_le_abs_sub (K : ℝ) (K - t)
  rw [sub_sub_cancel, abs_sub_comm] at h1
  have h2 := abs_sub_abs_le_abs_sub t (-ph)
  rw [sub_neg_eq_add, abs_neg] at h2
  linarith only [h1, h2, hK1, htK, hph]

set_option maxHeartbeats 1000000 in
/-- **`ddLog2`'s error**: within `|y|·2^-100 + 2^-94` of `y = log2(ah + al) + 1024 - a`, for `ah`
positive normal, `|al| ≤ ah·2^-53`, `a ∈ {1024, 1076}`, the instance of `log2`'s fast path with
its tables checked again at `2^-96`, and the coefficient words checked (`ddQOK`). -/
theorem ddLog2_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (_hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {ah al a : Binary64} (fah : Fin64 ah) (fal : Fin64 al)
    (hn : (2 : ℝ)⁻¹ ^ 1022 ≤ val ah) (hal : |val al| ≤ val ah / 2 ^ 53)
    (ha : a = d64 w1024 ∨ a = d64 w1076) :
    let y := Real.logb 2 (val ah + val al) + 1024 - val a
    Fin64 (ddLog2 L Q ah al a).1 ∧ Fin64 (ddLog2 L Q ah al a).2 ∧
      |val (ddLog2 L Q ah al a).2| ≤ |val (ddLog2 L Q ah al a).1| / 2 ^ 52 ∧
      |val (ddLog2 L Q ah al a).1 + val (ddLog2 L Q ah al a).2 - y| ≤
        |y| / 2 ^ 100 + 1 / 2 ^ 94 := by
  intro y
  obtain ⟨fa, A, hA, hA'⟩ := ddl_a_spec ha
  have hn' : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ah := by
    rw [show (2 : ℝ) ^ (-1022 : ℤ) = 2⁻¹ ^ 1022 by norm_num]; exact hn
  have hah : 0 < val ah := lt_of_lt_of_le (by positivity) hn'
  obtain ⟨K, fz, fr, ft, ftl, fc1, fc2, hz1, hz2, hr0, hr1, hzr, hsc, hK, c1p, hac1, c2p, hc2,
    hKb, htK, htl, htab', hcases⟩ := ddl_red htab fah hn' fa hA hA'
  -- the scaled `al`
  have ha1 : |val al * val (ofW64 ((0x5ff#64 - ((word64 ah + wAdd) >>> 52 >>> 1)) <<< 52))| ≤
      2 ^ 460 := by
    rw [abs_mul, abs_of_pos c1p]
    have := mul_le_mul_of_nonneg_right hal c1p.le
    have h3 : (2 : ℝ) ^ 513 / 2 ^ 53 = 2 ^ 460 := by norm_num
    linarith only [this, hac1, h3]
  set c1 := ofW64 ((0x5ff#64 - ((word64 ah + wAdd) >>> 52 >>> 1)) <<< 52) with hc1def
  set c2 := ofW64 ((0x5ff#64 + ((word64 ah + wAdd) >>> 52 >>> 1) - (word64 ah + wAdd) >>> 52)
    <<< 52) with hc2def
  set z := ofW64 (word64 ah - ((word64 ah + wAdd) >>> 52 <<< 52) + 0x4000000000000000#64)
    with hzdef
  have hC0 : 0 < val c1 * val c2 := mul_pos c1p c2p
  have ha2 : |val al * val c1 * val c2| ≤ 1 / 2 ^ 52 := by
    rw [mul_assoc, abs_mul, abs_of_pos hC0]
    have := mul_le_mul_of_nonneg_right hal hC0.le
    linarith only [this, hz2, hsc]
  obtain ⟨fzh, fzt, vzh, hWW, hWb, hzh⟩ :=
    ddl_w fz fr fal fc1 fc2 hz1 hz2 hr0 hr1 hzr c2p hc2 ha1 ha2
  obtain ⟨fs1, fs2, hs1, hs1', hs2, hser, fq1, hq1⟩ := ddl_poly hQ fzh hzh
  obtain ⟨fph, fpl3, aph, apl3, apl3t, hprod⟩ :=
    ddl_prod fzh fzt fs1 fs2 fq1 hzh vzh hs1 hs1' hs2 hq1
  have hm := ddl_chain hah hal (by linarith only [hz1]) hr0 hsc hK hWW hWb hzh vzh hser hprod htab'
  rw [← hA] at hm
  obtain ⟨fH, fL, hLH, hsum⟩ := ddl_sum ft ftl fph fpl3 (ddl_t_bound htK hKb) htl aph apl3 (by
    rcases hcases with ⟨-, -, t0, tl0⟩ | ⟨hK0, hz1', -⟩ | hK0
    · exact Or.inl ⟨t0, tl0, apl3t⟩
    · right
      rw [hK0] at hK
      have hy := ddl_y_big hah hal (by linarith only [hz1]) hsc hK hz1'
      rw [← hA] at hy
      exact ddl_big_sum hm htl apl3 hy
    · exact Or.inr (ddl_big_K hK0 htK aph))
  refine ⟨fH, fL, hLH, ?_⟩
  exact ddl_combine hm htl apl3 hsum

end Mathri.Log2
