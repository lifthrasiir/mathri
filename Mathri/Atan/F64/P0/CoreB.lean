/-
The table branch of the binary64 `atan` core (`Mathri.Atan.a64KerB`), on real numbers.

With `q = Q + ℓ`, the table point `t` within `2^-7·Q` of `Q`, `n = Q - t` exact and
`H = (q - t)/(1 + q·t)` (so `arctan q = arctan t + arctan H`):

* `h = RN(RN(n + ℓ)/RN(1 + RN(Q·t)))` is within `8u·|H|` of `H` (`a64_red`): `3.5u` from the
  roundings, `2^-51 = 4u` from `Q·t` in place of `q·t`;
* `y = RN(h + RN(h·RN(S·P)))`, `P` the polynomial to `h^7`, is within `1.5u·|h|` of `arctan h`
  (`a64_poly7`);
* `L = RN(Tl + y)` adds `u·|y|`, the table `2^-100·arctan t`;
* `|H| ≤ (33/32)·2^-7·arctan q` (`a64_Hbound`).

In all about `10.9·2^-60·arctan q`, within `2^-56·arctan q` (`Mathri.Atan.a64B_real`, in
`CoreBR`).
-/
module

public import Mathri.Atan.F64.CoreT
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **The reduced argument** `h` against `H = (q - t)/(1 + q·t)`. -/
theorem a64_red {Q l t z p d h : ℝ} (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hl : |l| ≤ Q / 2 ^ 50)
    (ez : |z - (Q - t + l)| ≤ u * |Q - t + l| + η)
    (ep : |p - Q * t| ≤ u * |Q * t| + η)
    (ed : |d - (1 + p)| ≤ u * |1 + p| + η)
    (eh : |h - z / d| ≤ u * |z / d| + η) :
    |h - (Q - t + l) / (1 + (Q + l) * t)| ≤
      8 / 2 ^ 53 * |(Q - t + l) / (1 + (Q + l) * t)| + 1 / 2 ^ 197 := by
  replace ep := weaken_η ep; replace ed := weaken_η ed
  replace ez := weaken_η ez; replace eh := weaken_η eh
  have hx0 : 0 ≤ Q * t := (mul_pos hQ0 ht0).le
  have hx1 : Q * t ≤ 1 := (mul_le_mul hQ1 ht1 ht0.le zero_le_one).trans_eq (one_mul 1)
  have hlt : |l * t| ≤ Q * t / 2 ^ 50 := by
    rw [abs_mul, abs_of_pos ht0]
    have := mul_le_mul_of_nonneg_right hl ht0.le
    linarith only [this]
  set x := Q * t with hx
  set n := Q - t + l with hn
  rw [abs_of_nonneg hx0] at ep
  have h1p : |1 + p| ≤ 1 + x + (1 / 9007199254740992 * x + 1 / 2 ^ 200) := by
    have e1 : |(1 + p) - (1 + x)| ≤ 1 / 9007199254740992 * x + 1 / 2 ^ 200 := by
      rw [show (1 + p) - (1 + x) = p - x by ring]; exact ep
    have := abs_le_of_sub e1
    rwa [abs_of_nonneg (show (0 : ℝ) ≤ 1 + x by linarith only [hx0])] at this
  have hdD : |d - (1 + x)| ≤ 1 / 9007199254740992 * (1 + 2 * x) + 1 / 2 ^ 105 := by
    have e : d - (1 + x) = (d - (1 + p)) + (p - x) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [ed, ep, h1p, hx0, hx1]
  obtain ⟨hdl, hdr⟩ := abs_le.1 hdD
  have hd0 : 1 / 2 ≤ d := by linarith only [hdl, hx0, hx1]
  have hd0' : 0 < d := by linarith only [hd0]
  set κ : ℝ := 3 / 2 * (1 / 9007199254740992) + 1 / 2 ^ 100 with hκ
  have hκd : |(1 + x) - d| ≤ κ * d := by
    rw [abs_sub_comm, hκ]; linarith only [hdD, hdl, hx0, hx1]
  have hD0 : 0 < 1 + x := by linarith only [hx0]
  set N0 := n / (1 + x) with hN0
  -- `n/d` against `N0`
  have e : n / d - N0 = N0 * ((1 + x) - d) / d := by
    rw [hN0]; field_simp
  have hnd : |n / d - N0| ≤ κ * |N0| := by
    rw [e, abs_div, abs_mul, abs_of_pos hd0', div_le_iff₀ hd0']
    calc |N0| * |(1 + x) - d| ≤ |N0| * (κ * d) := mul_le_mul_of_nonneg_left hκd (abs_nonneg _)
      _ = κ * |N0| * d := by ring
  have hnda := abs_le_of_sub hnd
  -- `z/d` against `n/d`
  have hzd : |z / d - n / d| ≤ 1 / 9007199254740992 * |n / d| + 1 / 2 ^ 199 := by
    rw [← sub_div, abs_div, abs_div, abs_of_pos hd0', div_le_iff₀ hd0', add_mul,
      mul_assoc, div_mul_cancel₀ _ hd0'.ne']
    have : 1 / 2 ^ 200 ≤ 1 / 2 ^ 199 * d := by linarith only [hd0]
    linarith only [ez, this]
  have hN0a := abs_nonneg N0
  have hzda : |z / d - N0| ≤ (κ + 1 / 9007199254740992 * (1 + κ)) * |N0| + 1 / 2 ^ 199 := by
    rw [show z / d - N0 = (z / d - n / d) + (n / d - N0) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [hκ] at hnda hnd ⊢
    linarith only [hzd, hnda, hnd, hN0a]
  have hzdA := abs_le_of_sub hzda
  have hhN : |h - N0| ≤ 7 / 2 * (1 / 9007199254740992) * (1 + 1 / 2 ^ 40) * |N0| +
      1 / 2 ^ 198 := by
    rw [show h - N0 = (h - z / d) + (z / d - N0) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [hκ] at hzda hzdA
    linarith only [eh, hzda, hzdA, hN0a]
  -- `N0` against `H`
  have hD1 : 0 < 1 + (Q + l) * t := by
    have h1 := neg_abs_le (l * t)
    have h2 : (Q + l) * t = x + l * t := by rw [hx]; ring
    rw [h2]; linarith only [h1, hlt, hx0, hx1]
  have eH : (1 + (Q + l) * t) = (1 + x) + l * t := by rw [hx]; ring
  set H := n / (1 + (Q + l) * t) with hH
  have hD1' : 1 + x + l * t ≠ 0 := by rw [← eH]; exact hD1.ne'
  have eN : N0 - H = H * (l * t / (1 + x)) := by
    rw [hN0, hH, eH]; field_simp; ring
  have hlx : |l * t / (1 + x)| ≤ 1 / 2 ^ 51 := by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    linarith only [hlt, hx1]
  have hNH : |N0 - H| ≤ |H| * (1 / 2 ^ 51) := by
    rw [eN, abs_mul]; exact mul_le_mul_of_nonneg_left hlx (abs_nonneg _)
  have hNa := abs_le_of_sub hNH
  have hHa := abs_nonneg H
  rw [show h - H = (h - N0) + (N0 - H) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [hhN, hNH, hNa, hHa]

/-- **The polynomial** `y = h + h·(S·P)`, `P = C3 + S·(C5 + S·C7)`: within `1.5u·|h|` of
`arctan h`. -/
theorem a64_poly7 {h S c3 c5 c7 b7 a5 b5 P m mm y : ℝ} (hh : |h| ≤ 1 / 127)
    (hc3 : |c3 - -1 / 3| ≤ 1 / 2 ^ 55) (hc5 : |c5 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc7 : |c7 - -1 / 7| ≤ 1 / 2 ^ 55)
    (eS : |S - h * h| ≤ u * |h * h| + η)
    (eb7 : |b7 - S * c7| ≤ u * |S * c7| + η)
    (ea5 : |a5 - (c5 + b7)| ≤ u * |c5 + b7| + η)
    (eb5 : |b5 - S * a5| ≤ u * |S * a5| + η)
    (eP : |P - (c3 + b5)| ≤ u * |c3 + b5| + η)
    (em : |m - S * P| ≤ u * |S * P| + η)
    (emm : |mm - h * m| ≤ u * |h * m| + η)
    (ey : |y - (h + mm)| ≤ u * |h + mm| + η) :
    |y - Real.arctan h| ≤ 3 / 2 * (1 / 2 ^ 53) * |h| + 1 / 2 ^ 198 := by
  have ha := abs_nonneg h
  set s := h * h with hs
  have hs0 : 0 ≤ s := mul_self_nonneg h
  have hs1 : s ≤ 1 / 16129 := by
    have := mul_le_mul hh hh ha (by norm_num)
    rw [abs_mul_abs_self] at this; linarith only [this]
  have hSs : |S - s| ≤ 1 / 2 ^ 60 := by
    have := weaken_η eS; rw [abs_of_nonneg hs0] at this; linarith only [this, hs1]
  have hs128 : |s| ≤ 1 / 128 := by rw [abs_of_nonneg hs0]; linarith only [hs1]
  obtain ⟨p5, q5⟩ := a64_hstep hSs hs128 (hc7.trans (by norm_num)) (by norm_num) hc5
    (by norm_num) eb7 ea5
  obtain ⟨p3, -⟩ := a64_hstep hSs hs128 p5 q5 hc3 (by norm_num) eb5 eP
  set E := -1 / 3 + s * (1 / 5 + s * (-1 / 7)) with hE
  have hEa : |E| ≤ 34 / 100 := by
    have hs1a : |s| ≤ 1 / 16129 := by rw [abs_of_nonneg hs0]; exact hs1
    have := pm hs1a q5
    have h3 : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
    refine (abs_add_le _ _).trans ?_
    linarith only [this, h3]
  replace em := weaken_η em; replace emm := weaken_η emm; replace ey := weaken_η ey
  have hPa : |P| ≤ 35 / 100 := by have := abs_le_of_sub p3; linarith only [this, hEa]
  -- `m ≈ s·E`, numerically
  have hSs' : |S - s| ≤ 1 / 2 ^ 66 := by
    have := weaken_η eS; rw [abs_of_nonneg hs0] at this; linarith only [this, hs1]
  have t1 : |(S - s) * P| ≤ 1 / 2 ^ 66 * (35 / 100) := pm hSs' hPa
  have t2 : |s * (P - E)| ≤ 1 / 16129 * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs1 p3 (abs_nonneg _) (by norm_num)
  have t3 : |s * E| ≤ 1 / 16129 * (34 / 100) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs1 hEa (abs_nonneg _) (by norm_num)
  have hSP : |S * P - s * E| ≤ 1 / 2 ^ 66 * (35 / 100) + 1 / 16129 * (1 / 2 ^ 52) := by
    rw [show S * P - s * E = (S - s) * P + s * (P - E) by ring]
    exact (abs_add_le _ _).trans (by linarith only [t1, t2])
  have hSPa := abs_le_of_sub hSP
  have hm : |m - s * E| ≤ 1 / 2 ^ 63 := by
    rw [show m - s * E = (m - S * P) + (S * P - s * E) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [em, hSP, hSPa, t3]
  have hma : |m| ≤ 1 / 40000 := by have := abs_le_of_sub hm; linarith only [this, t3]
  have hhm : |h * (m - s * E)| ≤ |h| * (1 / 2 ^ 63) := pm le_rfl hm
  have hhma : |h * m| ≤ |h| * (1 / 40000) := pm le_rfl hma
  have hmm : |mm - h * (s * E)| ≤ |h| * (1 / 2 ^ 62) + 1 / 2 ^ 200 := by
    rw [show mm - h * (s * E) = (mm - h * m) + h * (m - s * E) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [emm, hhm, hhma, ha]
  have hmma : |mm| ≤ |h| * (1 / 30000) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub emm; linarith only [this, hhma, ha]
  have hhmm : |h + mm| ≤ |h| + (|h| * (1 / 30000) + 1 / 2 ^ 200) :=
    (abs_add_le _ _).trans (by linarith only [hmma])
  -- the series
  have hser := Mathri.Real.atan_series7 (h := h) (by linarith only [hh])
  rw [abs_sub_comm] at hser
  have hh2 : h ^ 2 ≤ (1 / 127) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ ha hh 2
  have htail : |h| * (h ^ 2) ^ 4 / (1 - h ^ 2) ≤ |h| * (3 / 10 * (1 / 2 ^ 53)) := by
    calc |h| * (h ^ 2) ^ 4 / (1 - h ^ 2) ≤ |h| * ((1 / 127) ^ 2) ^ 4 / (1 - (1 / 127) ^ 2) := by
          gcongr
      _ = |h| * (((1 / 127) ^ 2) ^ 4 / (1 - (1 / 127) ^ 2)) := by ring
      _ ≤ |h| * (3 / 10 * (1 / 2 ^ 53)) := by gcongr; norm_num
  have e : y - Real.arctan h = (y - (h + mm)) + (mm - h * (s * E)) +
      ((h - h ^ 3 / 3 + h ^ 5 / 5 - h ^ 7 / 7) - Real.arctan h) := by rw [hE, hs]; ring
  rw [e]; refine (a64_add3 _ _ _).trans ?_
  linarith only [ey, hhmm, hmm, hser, htail, ha]

/-- `|H| ≤ (33/32)·2^-7·arctan q` and `|H| ≤ (2^-7 + 2^-49)·Q`. -/
theorem a64_Hbound {Q l t : ℝ} (hQ0 : 129 / 2048 ≤ Q) (hl : |l| ≤ Q / 2 ^ 50)
    (hQt : |Q - t| ≤ Q / 2 ^ 7) :
    |(Q - t + l) / (1 + (Q + l) * t)| ≤ 33 / 32 / 2 ^ 7 * Real.arctan (Q + l) ∧
      |(Q - t + l) / (1 + (Q + l) * t)| ≤ Q / 2 ^ 7 + Q / 2 ^ 49 := by
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  obtain ⟨ht1, ht2⟩ := abs_le.1 hQt
  set q := Q + l with hq
  have hq0 : 0 < q := by linarith only [hQ0, hl1]
  have ht0 : 0 < t := by linarith only [hQ0, ht2]
  -- `q·t ≥ (63/64)·q²`
  have htq : 63 / 64 * q ≤ t := by linarith only [ht2, hl2, hQ0, hq]
  have hqt : 63 / 64 * q ^ 2 ≤ q * t := by
    have := mul_le_mul_of_nonneg_left htq hq0.le; linarith only [this]
  have hn : |Q - t + l| ≤ q * ((1 + 1 / 2 ^ 40) / 2 ^ 7) := by
    have := abs_add_le (Q - t) l
    linarith only [this, hQt, hl, hl1, hq, hQ0]
  have hD : 0 < 1 + q * t := by positivity
  rw [abs_div, abs_of_pos hD]
  constructor
  · have hA := Mathri.Real.div_one_add_sq_le_arctan hq0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (by norm_num))
    rw [div_le_iff₀ hD, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ 1 + q ^ 2)
    have h2 : q * ((1 + 1 / 2 ^ 40) / 2 ^ 7) * (1 + q ^ 2) ≤ 33 / 32 / 2 ^ 7 * q * (1 + q * t) := by
      have := mul_le_mul_of_nonneg_left hqt hq0.le
      linarith only [this, hq0, pow_nonneg hq0.le 3]
    linarith only [h1, h2]
  · rw [div_le_iff₀ hD]
    have : 0 ≤ q * t := by positivity
    have h1 := abs_add_le (Q - t) l
    have h2 := mul_nonneg (show 0 ≤ Q / 2 ^ 7 + Q / 2 ^ 49 by positivity) this
    linarith only [h1, h2, hQt, hl, hQ0]

end Mathri.Atan
