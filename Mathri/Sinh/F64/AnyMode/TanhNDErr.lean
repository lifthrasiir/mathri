/-
The numerator and the denominator of the binary64 `tanh` program of every mode
(`Mathri.Sinh.thaND`) on real numbers, every operation within `2^-52·|v| + 2^-199` of its exact
result `v` (`Mathri.Exp2.weakM`), against `A = e^(-2a)/2 ≤ 0.3903`:

* `thaV_real`: `P = th·q` (exact) and `F ≈ fl·q`, `P + F` within `18·2^-65·A` of `A`;
* `thaPh_real`: `Ph = P + F` rounded and `Pl = F - (Ph - P)` (`Ph - P` exact), `Ph + Pl` within
  `2^-104` of `P + F`;
* `thaN_real`, `thaD_real`: `nh + nl` and `dh + dl` within `2^-102` of `1/2 ∓ (Ph + Pl)`
  (`1/2 - nh` and `dh - 1/2` exact, the other steps rounded);
* `thaRatio_real`: `N/D` within `2^-59` of `(1/2 - A)/(1/2 + A) = tanh a`.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

theorem thaV_real {th fl q K A F : ℝ} (h1 : 1 ≤ th) (hfl : |fl| ≤ th / 2 ^ 12)
    (hq : 0 < q) (hK : |th + fl - K| ≤ 13 * th / 2 ^ 65) (hA : K * q = A) (hA0 : 1 / 2 ^ 60 ≤ A)
    (hF : |F - fl * q| ≤ 1 / 4503599627370496 * |fl * q| + 1 / 2 ^ 199) :
    |th * q + F - A| ≤ 18 * A / 2 ^ 65 + 1 / 2 ^ 199 ∧ A / 2 ≤ th * q ∧ th * q ≤ 2 * A ∧
      |F| ≤ A / 2 ^ 10 := by
  have k1 : |th + fl - K| * q ≤ 13 * th / 2 ^ 65 * q := mul_le_mul_of_nonneg_right hK hq.le
  rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq] at k1
  have e1 : (th + fl - K) * q = th * q + fl * q - A := by rw [← hA]; ring
  rw [e1] at k1
  have k2 : |fl| * q ≤ th / 2 ^ 12 * q := mul_le_mul_of_nonneg_right hfl hq.le
  rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq] at k2
  have e2 : 13 * th / 2 ^ 65 * q = 13 * (th * q) / 2 ^ 65 := by ring
  have e3 : th / 2 ^ 12 * q = th * q / 2 ^ 12 := by ring
  rw [e2] at k1
  rw [e3] at k2
  have hP0 : 0 < th * q := mul_pos (by linarith only [h1]) hq
  have k1' := abs_le.1 k1
  have k2' := abs_le.1 k2
  have hPA1 : A / 2 ≤ th * q := by linarith only [k1'.1, k2'.2, hP0]
  have hPA2 : th * q ≤ 2 * A := by linarith only [k1'.2, k2'.1, hP0]
  have hPA3 : th * q ≤ A + 2 * A / 2 ^ 11 := by linarith only [k1'.2, k2'.1, hP0, hPA2]
  have hF' := abs_le.1 hF
  have k2'' := abs_nonneg (fl * q)
  refine ⟨?_, hPA1, hPA2, ?_⟩
  · rw [abs_le]; constructor <;>
      linarith only [k1'.1, k1'.2, hF'.1, hF'.2, k2, hPA2, hPA3, hA0, k2'']
  · rw [abs_le]; constructor <;> linarith only [hF'.1, hF'.2, k2, k2'.1, k2'.2, hPA2, hA0, k2'']

theorem thaPh_real {P F A Ph D Pl : ℝ} (hPF : |P + F - A| ≤ 18 * A / 2 ^ 65 + 1 / 2 ^ 199)
    (hA0 : 1 / 2 ^ 60 ≤ A) (hA1 : A ≤ 3903 / 10000)
    (hPh : |Ph - (P + F)| ≤ 1 / 4503599627370496 * |P + F| + 1 / 2 ^ 199) (hD : D = Ph - P)
    (hPl : |Pl - (F - D)| ≤ 1 / 4503599627370496 * |F - D| + 1 / 2 ^ 199) :
    |Ph + Pl - (P + F)| ≤ 1 / 2 ^ 104 ∧ 0 ≤ Ph ∧ Ph ≤ 41 / 100 ∧ |Pl| ≤ 1 / 2 ^ 52 := by
  have a := abs_le.1 hPF
  have hV0 : 0 < P + F := by linarith only [a.1, hA0, hA1]
  have hV1 : P + F ≤ 3904 / 10000 := by linarith only [a.2, hA1]
  rw [abs_of_pos hV0] at hPh
  have b := abs_le.1 hPh
  have hFD : |F - D| ≤ 1 / 2 ^ 53 := by
    rw [hD, show F - (Ph - P) = -(Ph - (P + F)) by ring, abs_neg]
    linarith only [hPh, hV1]
  have c := abs_le.1 hPl
  have c' := abs_le.1 hFD
  have e : Ph + Pl - (P + F) = (Pl - (F - D)) + (Ph - P - D) := by rw [hD]; ring
  have hPD : Ph - P - D = 0 := by rw [hD]; ring
  refine ⟨?_, by linarith only [b.1, hV0, hA0, a.1], by linarith only [b.2, hV1], ?_⟩
  · rw [e, hPD, add_zero, abs_le]; constructor <;> linarith only [c.1, c.2, hFD]
  · rw [abs_le]; constructor <;> linarith only [c.1, c.2, c'.1, c'.2, hFD]

theorem thaN_real {Ph Pl nh e2 nl : ℝ} (h0 : 0 ≤ Ph) (h1 : Ph ≤ 41 / 100) (hPl : |Pl| ≤ 1 / 2 ^ 52)
    (hn : |nh - (1 / 2 - Ph)| ≤ 1 / 4503599627370496 * |1 / 2 - Ph| + 1 / 2 ^ 199)
    (he : |e2 - (1 / 2 - nh - Ph)| ≤ 1 / 4503599627370496 * |1 / 2 - nh - Ph| + 1 / 2 ^ 199)
    (hl : |nl - (e2 - Pl)| ≤ 1 / 4503599627370496 * |e2 - Pl| + 1 / 2 ^ 199) :
    |nl| ≤ 1 / 2 ^ 50 ∧ |nh + nl - (1 / 2 - (Ph + Pl))| ≤ 1 / 2 ^ 102 := by
  rw [abs_of_nonneg (a := 1 / 2 - Ph) (by linarith only [h1])] at hn
  have a := abs_le.1 hn
  have r1 : |1 / 2 - nh - Ph| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 199 := by
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, h0]
  have b := abs_le.1 he
  have r1' := abs_le.1 r1
  have p := abs_le.1 hPl
  have r2 : |e2 - Pl| ≤ 1 / 2 ^ 51 := by
    rw [abs_le]; constructor <;> linarith only [b.1, b.2, r1, r1'.1, r1'.2, p.1, p.2]
  have c := abs_le.1 hl
  have r2' := abs_le.1 r2
  constructor
  · rw [abs_le]; constructor <;> linarith only [c.1, c.2, r2, r2'.1, r2'.2]
  · rw [abs_le]; constructor <;> linarith only [c.1, c.2, r2, b.1, b.2, r1]

theorem thaD_real {Ph Pl dh d1 dl : ℝ} (h0 : 0 ≤ Ph) (h1 : Ph ≤ 41 / 100) (hPl : |Pl| ≤ 1 / 2 ^ 52)
    (hd : |dh - (1 / 2 + Ph)| ≤ 1 / 4503599627370496 * |1 / 2 + Ph| + 1 / 2 ^ 199)
    (he : |d1 - (Ph - (dh - 1 / 2))| ≤ 1 / 4503599627370496 * |Ph - (dh - 1 / 2)| + 1 / 2 ^ 199)
    (hl : |dl - (d1 + Pl)| ≤ 1 / 4503599627370496 * |d1 + Pl| + 1 / 2 ^ 199) :
    |dl| ≤ 1 / 2 ^ 50 ∧ |dh + dl - (1 / 2 + (Ph + Pl))| ≤ 1 / 2 ^ 102 := by
  rw [abs_of_nonneg (a := 1 / 2 + Ph) (by linarith only [h0])] at hd
  have a := abs_le.1 hd
  have r1 : |Ph - (dh - 1 / 2)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 199 := by
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, h1]
  have b := abs_le.1 he
  have r1' := abs_le.1 r1
  have p := abs_le.1 hPl
  have r2 : |d1 + Pl| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 100 := by
    rw [abs_le]; constructor <;> linarith only [b.1, b.2, r1, r1'.1, r1'.2, p.1, p.2]
  have c := abs_le.1 hl
  have r2' := abs_le.1 r2
  constructor
  · rw [abs_le]; constructor <;> linarith only [c.1, c.2, r2, r2'.1, r2'.2]
  · rw [abs_le]; constructor <;> linarith only [c.1, c.2, r2, b.1, b.2, r1]

theorem thaRatio_real {N D A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 3903 / 10000)
    (hN : |N - (1 / 2 - A)| ≤ 18 * A / 2 ^ 65 + 1 / 2 ^ 100)
    (hD : |D - (1 / 2 + A)| ≤ 18 * A / 2 ^ 65 + 1 / 2 ^ 100) :
    |N / D - (1 / 2 - A) / (1 / 2 + A)| ≤ 1 / 2 ^ 59 := by
  have hD' := abs_le.1 hD
  have hS0 : 0 < 1 / 2 + A := by linarith only [hA0]
  have hD1 : 49 / 100 ≤ D := by linarith only [hD'.1, hA0, hA1]
  have hP : 6 / 25 ≤ D * (1 / 2 + A) := by
    have := mul_le_mul hD1 (show (1 : ℝ) / 2 ≤ 1 / 2 + A by linarith only [hA0]) (by norm_num)
      (by linarith only [hD1])
    linarith only [this]
  rw [div_sub_div _ _ (by linarith only [hD1]) hS0.ne', abs_div,
    abs_of_pos (by linarith only [hP] : (0 : ℝ) < D * (1 / 2 + A)),
    div_le_iff₀ (by linarith only [hP])]
  have e : N * (1 / 2 + A) - D * (1 / 2 - A) =
      (N - (1 / 2 - A)) * (1 / 2 + A) - (1 / 2 - A) * (D - (1 / 2 + A)) := by ring
  have k1 : |(N - (1 / 2 - A)) * (1 / 2 + A)| ≤ (18 * A / 2 ^ 65 + 1 / 2 ^ 100) * (1 / 2 + A) := by
    rw [abs_mul, abs_of_pos hS0]; exact mul_le_mul_of_nonneg_right hN hS0.le
  have k2 : |(1 / 2 - A) * (D - (1 / 2 + A))| ≤ (1 / 2 - A) * (18 * A / 2 ^ 65 + 1 / 2 ^ 100) := by
    have h12 : 0 ≤ 1 / 2 - A := by linarith only [hA1]
    rw [abs_mul, abs_of_nonneg h12]; exact mul_le_mul_of_nonneg_left hD h12
  have ksum : (18 * A / 2 ^ 65 + 1 / 2 ^ 100) * (1 / 2 + A) +
      (1 / 2 - A) * (18 * A / 2 ^ 65 + 1 / 2 ^ 100) = 18 * A / 2 ^ 65 + 1 / 2 ^ 100 := by ring
  rw [e]
  have := abs_sub (((N - (1 / 2 - A)) * (1 / 2 + A))) ((1 / 2 - A) * (D - (1 / 2 + A)))
  linarith only [this, k1, k2, ksum, hP, hA1]

end Mathri.Sinh
