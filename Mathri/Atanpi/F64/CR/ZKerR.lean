/-
The two-stage binary64 `atanpi` with FMA (`Mathri.Atanpi.ap64KZ`) on real numbers: `1/π` is folded
into the table, the coefficients and the last steps of `atan`'s first stage. With `Q`, `t`, `H`, `zh`,
`zl` as there (`Mathri.Atan.kz_real`) and `K + Kl ≈ 1/π`:

* `kp_real`: `s + e = Th + ph` exact, `ph = RN(zh·K)`, `pl = RN(zh·K - ph)`,
  `low = RN(RN(zh·Kl + Tl) + pl)`, `r1 = RN(RN(R·K)·res + low)`, `r2 = RN(T·P + r1)`,
  `L = RN(r2 + e)`: `s + L` is within `2^-68` of `arctan Q/π`, relative;
* `kp_real0`: below the table, `s = RN(Q·K)`, `L = RN(T·P + RN(Q·Kl + RN(Q·K - s)))`: within `2^-64`.
-/
module

public import Mathri.F64.Err
import Mathri.Real.Atan
import Mathri.Atan.F64.CR.XKerR

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan

set_option exponentiation.threshold 2000

/-- A rounding, relative to `A`. -/
private theorem kp_rnd {x z A b : ℝ} (h : |x - z| ≤ u * |z| + η) (hz : |z| ≤ A * b)
    (hA : 1 / 2 ^ 30 ≤ A) :
    |x - z| ≤ A * (b / 2 ^ 53 + 1 / 2 ^ 170) ∧ |x| ≤ A * (b * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 170) := by
  replace h := weaken_η h
  have := abs_le_of_sub h
  constructor <;> linarith only [h, hz, hA, this]

/-- The sizes of `zh` and of the table entry. -/
theorem kp_pre {κ Q t Th Tl zh : ℝ} (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000)
    (hQ0 : 129 / 32768 ≤ Q) (hQt : |Q - t| ≤ Q / 2 ^ 7)
    (hTab : |Th + Tl - Real.arctan t * κ| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52)
    (hz : |zh - (Q - t) / (1 + Q * t)| ≤ |(Q - t) / (1 + Q * t)| / 2 ^ 50 + 1 / 2 ^ 200) :
    1 / 2 ^ 100 ≤ Th ∧ Th ≤ 1 ∧ |zh| ≤ Th / 16 ∧ |zh| ≤ 1 / 127 ∧
      1 / 2 ^ 9 ≤ Real.arctan Q ∧ Real.arctan Q ≤ 8 / 5 := by
  have hq0 : 0 < Q := by linarith only [hQ0]
  obtain ⟨hHA, hH1⟩ := kx_Hb hq0 hQt
  have ht0 : 0 < t := by have := (abs_le.1 hQt).2; linarith only [hq0, this]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q) (t := t) (by nlinarith only [hq0, ht0])
  have hA0 : 1 / 2 ^ 9 ≤ Real.arctan Q := by
    refine le_trans ?_ (Real.arctan_strictMono.monotone hQ0)
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by norm_num))
    norm_num
  set H := (Q - t) / (1 + Q * t)
  set A := Real.arctan Q
  set θ := Real.arctan t
  have hpi := Real.pi_lt_d2
  have hA1 : A ≤ 8 / 5 := by
    have := Real.arctan_lt_pi_div_two Q; linarith only [this, hpi]
  have hθ1 : θ ≤ 8 / 5 := by
    have := Real.arctan_lt_pi_div_two t; linarith only [this, hpi]
  have hat := abs_le.1 (Mathri.Real.abs_arctan_le H)
  have hθA : A * (99 / 100) ≤ θ := by linarith only [hsub, hat.2, hHA, hA0]
  have hzh := abs_le_of_sub hz
  have k1 : θ * (318 / 1000) ≤ θ * κ :=
    mul_le_mul_of_nonneg_left hκ0 (by linarith only [hθA, hA0])
  have k2 : θ * κ ≤ θ * (319 / 1000) :=
    mul_le_mul_of_nonneg_left hκ1 (by linarith only [hθA, hA0])
  obtain ⟨h1, h2⟩ := abs_le.1 hTab
  obtain ⟨l1, l2⟩ := abs_le.1 hTl
  have hTh : A * (31 / 100) ≤ Th := by linarith only [h1, l2, k1, hθA, hA0]
  exact ⟨by linarith only [hTh, hA0], by linarith only [h2, l1, k2, hθ1, hTh, hA0],
    by linarith only [hzh, hHA, hTh, hA0], by linarith only [hzh, hH1], hA0, hA1⟩

/-- **The error of the first stage**, on real numbers, `κ = 1/π`: `A = θ + arctan H`, `Th + Tl ≈ θ·κ`,
`zh + R·res ≈ H`. -/
theorem kp_realH {κ K Kl A θ H Th Tl zh R res c ph pl S1 s2 l0 low rk r1 r2 L : ℝ}
    (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000) (hK : |K + Kl - κ| ≤ 1 / 2 ^ 100)
    (hKl : |Kl| ≤ 1 / 2 ^ 54) (hA0 : 1 / 2 ^ 9 ≤ A) (hHA : |H| ≤ 33 / 32 / 2 ^ 7 * A)
    (hH1 : |H| ≤ 51 / 100 / 2 ^ 7) (hsub : A - θ = Real.arctan H)
    (hTab : |Th + Tl - θ * κ| ≤ θ / 2 ^ 100) (hTl : |Tl| ≤ 1 / 2 ^ 52)
    (hz1 : |zh| ≤ 1 / 127)
    (hz : |zh - H| ≤ |H| / 2 ^ 50 + 1 / 2 ^ 200)
    (hzz : |zh + R * res - H| ≤
      |H| / 2 ^ 97 + 1 / 2 ^ 160) (hres : |res| ≤ 2 ^ 30)
    (hc : |c - κ * (Real.arctan zh - zh)| ≤ |zh| * (zh * zh) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |zh| * (zh * zh) * (3335 / 10000) + 1 / 2 ^ 190)
    (eph : |ph - zh * K| ≤ u * |zh * K| + η) (epl : |pl - (zh * K - ph)| ≤ u * |zh * K - ph| + η)
    (hs : S1 + s2 = Th + ph) (hs2 : |s2| ≤ 1 / 2 ^ 52)
    (e0 : |l0 - (zh * Kl + Tl)| ≤ u * |zh * Kl + Tl| + η)
    (el : |low - (l0 + pl)| ≤ u * |l0 + pl| + η) (ek : |rk - R * K| ≤ u * |R * K| + η)
    (e1 : |r1 - (rk * res + low)| ≤ u * |rk * res + low| + η)
    (e2 : |r2 - (c + r1)| ≤ u * |c + r1| + η) (e3 : |L - (r2 + s2)| ≤ u * |r2 + s2| + η) :
    |S1 + L - A * κ| ≤ 1 / 2 ^ 68 * (A * κ) ∧
      |L| ≤ A * κ / 2 ^ 15 := by
  have hA00 : 0 ≤ A := by linarith only [hA0]
  have hA30 : 1 / 2 ^ 30 ≤ A := by linarith only [hA0]
  have hHA' : |H| ≤ A * (33 / 4096) := by linarith only [hHA]
  have hzh : |zh| ≤ A * (34 / 4096) := by
    have := abs_le_of_sub hz; linarith only [this, hHA', hA0]
  have hz0 := abs_nonneg zh
  have hzz2 : zh * zh ≤ 1 / 127 * (1 / 127) := by
    rw [← abs_mul_abs_self]; exact mul_le_mul hz1 hz1 hz0 (by norm_num)
  have hz3 : |zh| * (zh * zh) ≤ A * (54 / 100 / 2 ^ 20) := by
    have k := mul_le_mul_of_nonneg_left hzz2 hz0
    linarith only [k, hzh, hA0]
  have hcA : |c| ≤ A * (1 / 2 ^ 22) := by linarith only [hcb, hz3, hA0]
  have hKb : |K| ≤ 1 / 3 := by
    have k1 := abs_le.1 hK; have k2 := abs_le.1 hKl
    rw [abs_le]; constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, hκ0, hκ1]
  -- the products with `K`, `Kl`
  have bzK : |zh * K| ≤ A * (1 / 2 ^ 8) := by
    have := mul_le_mul hzh hKb (abs_nonneg _) (by positivity)
    rw [abs_mul]; linarith only [this, hA00]
  obtain ⟨eph', -⟩ := kp_rnd eph bzK hA30
  obtain ⟨epl', bpl⟩ := kp_rnd (b := 1 / 2 ^ 60) epl
    (by rw [abs_sub_comm]; linarith only [eph', hA00]) hA30
  have bzKl : |zh * Kl| ≤ A * (1 / 2 ^ 60) := by
    have := mul_le_mul hzh hKl (abs_nonneg _) (by positivity)
    rw [abs_mul]; linarith only [this, hA00]
  have bTl : |Tl| ≤ A * (1 / 2 ^ 43) := by linarith only [hTl, hA0]
  obtain ⟨e0', b0⟩ := kp_rnd (b := 1 / 2 ^ 42) e0
    (by have := abs_add_le (zh * Kl) Tl; linarith only [this, bzKl, bTl, hA00]) hA30
  obtain ⟨el', bl⟩ := kp_rnd (b := 1 / 2 ^ 41) el
    (by have := abs_add_le l0 pl; linarith only [this, b0, bpl, hA00]) hA30
  -- `R·res` and `rk·res`
  have bRr : |R * res| ≤ A * (1 / 2 ^ 55) := by
    have k : R * res = (zh + R * res - H) - (zh - H) := by ring
    rw [k]
    have := abs_sub (zh + R * res - H) (zh - H)
    linarith only [this, hzz, hz, hHA', hA0]
  replace ek := weaken_η ek
  have bRK : |R * K * res| ≤ A * (1 / 2 ^ 55) := by
    rw [show R * K * res = R * res * K by ring, abs_mul]
    have := mul_le_mul bRr hKb (abs_nonneg _) (by positivity)
    linarith only [this, hA00]
  have ekr : |rk * res - R * K * res| ≤ A * (1 / 2 ^ 100) := by
    rw [← sub_mul, abs_mul]
    have k1 := mul_le_mul_of_nonneg_right ek (abs_nonneg res)
    have k2 : |R * K| * |res| ≤ A * (1 / 2 ^ 55) := by rw [← abs_mul]; exact bRK
    linarith only [k1, k2, hres, hA0]
  have brk : |rk * res| ≤ A * (1 / 2 ^ 54) := by
    have := abs_le_of_sub ekr; linarith only [this, bRK, hA00]
  obtain ⟨e1', b1⟩ := kp_rnd (b := 1 / 2 ^ 40) e1
    (by have := abs_add_le (rk * res) low; linarith only [this, brk, bl, hA00]) hA30
  obtain ⟨e2', b2⟩ := kp_rnd (b := 1 / 2 ^ 21) e2
    (by have := abs_add_le c r1; linarith only [this, hcA, b1, hA00]) hA30
  have bs2 : |s2| ≤ A * (1 / 2 ^ 42) := by linarith only [hs2, hA0]
  obtain ⟨e3', b3⟩ := kp_rnd (b := 1 / 2 ^ 20) e3
    (by have := abs_add_le r2 s2; linarith only [this, b2, bs2, hA00]) hA30
  have hAκ : A * (318 / 1000) ≤ A * κ := mul_le_mul_of_nonneg_left hκ0 hA00
  refine ⟨?_, by linarith only [b3, hAκ, hA00]⟩
  -- the perturbation of `arctan`
  have hzH : |zh - H| ≤ 1 / 2 ^ 40 := by linarith only [hz, hH1]
  have hX := kx_atan_pert hz1 (show |H| ≤ 1 / 250 by linarith only [hH1]) hzH
  have hθA' : θ ≤ 2 * A := by
    have k := abs_le.1 (Mathri.Real.abs_arctan_le H)
    linarith only [hsub, k.1, hHA', hA0]
  have hκa : |κ| ≤ 1 / 3 := by rw [abs_le]; constructor <;> linarith only [hκ0, hκ1]
  have x1 : |κ * (Real.arctan zh - Real.arctan H - (zh - H))| ≤ A * (1 / 2 ^ 72) := by
    have := pm hκa hX; linarith only [this, hz, hHA', hA0]
  have x2 : |κ * (zh + R * res - H)| ≤ A * (1 / 2 ^ 100) := by
    have := pm hκa hzz; linarith only [this, hHA', hA0]
  have x3 : |zh * (K + Kl - κ)| ≤ A * (34 / 4096) * (1 / 2 ^ 100) := pm hzh hK
  -- `rk·res` against `κ·R·res`
  have x4 : |rk * res - κ * (R * res)| ≤ A * (1 / 2 ^ 90) := by
    rw [show rk * res - κ * (R * res) = (rk * res - R * K * res) + R * res * (K + Kl - κ) -
      R * res * Kl by ring]
    have k1 := pm bRr hK
    have k2 := pm bRr hKl
    have k3 := abs_sub ((rk * res - R * K * res) + R * res * (K + Kl - κ)) (R * res * Kl)
    have k4 := abs_add_le (rk * res - R * K * res) (R * res * (K + Kl - κ))
    linarith only [k1, k2, k3, k4, ekr, hA00]
  have e : S1 + L - A * κ = ((L - (r2 + s2)) + (r2 - (c + r1)) + (r1 - (rk * res + low)) +
      (low - (l0 + pl))) + ((l0 - (zh * Kl + Tl)) + (pl - (zh * K - ph)) + (Th + Tl - θ * κ) +
      (c - κ * (Real.arctan zh - zh))) + (κ * (Real.arctan zh - Real.arctan H - (zh - H)) +
      κ * (zh + R * res - H) + zh * (K + Kl - κ) + (rk * res - κ * (R * res))) := by
    rw [show A = θ + Real.arctan H by rw [← hsub]; ring]; linear_combination hs
  rw [e]
  have k1 := abs_add4 (L - (r2 + s2)) (r2 - (c + r1)) (r1 - (rk * res + low)) (low - (l0 + pl))
  have k2 := abs_add4 (l0 - (zh * Kl + Tl)) (pl - (zh * K - ph)) (Th + Tl - θ * κ)
    (c - κ * (Real.arctan zh - zh))
  have k3 := abs_add4 (κ * (Real.arctan zh - Real.arctan H - (zh - H))) (κ * (zh + R * res - H))
    (zh * (K + Kl - κ)) (rk * res - κ * (R * res))
  refine (abs_add_three _ _ _).trans ?_
  linarith only [k1, k2, k3, e1', e2', e3', e0', el', epl', hTab, hc, hz3, x1, x2, x3, x4, hθA',
    hAκ, hA0]

/-- `kp_realH` for the reduction by a point `t` of the table. -/
theorem kp_real {κ K Kl Q t Th Tl zh R res c ph pl S1 s2 l0 low rk r1 r2 L : ℝ}
    (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000) (hK : |K + Kl - κ| ≤ 1 / 2 ^ 100)
    (hKl : |Kl| ≤ 1 / 2 ^ 54) (hQ0 : 129 / 32768 ≤ Q) (hQt : |Q - t| ≤ Q / 2 ^ 7)
    (hTab : |Th + Tl - Real.arctan t * κ| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ 1 / 2 ^ 52)
    (hz1 : |zh| ≤ 1 / 127)
    (hz : |zh - (Q - t) / (1 + Q * t)| ≤ |(Q - t) / (1 + Q * t)| / 2 ^ 50 + 1 / 2 ^ 200)
    (hzz : |zh + R * res - (Q - t) / (1 + Q * t)| ≤
      |(Q - t) / (1 + Q * t)| / 2 ^ 97 + 1 / 2 ^ 160) (hres : |res| ≤ 2 ^ 30)
    (hc : |c - κ * (Real.arctan zh - zh)| ≤ |zh| * (zh * zh) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |zh| * (zh * zh) * (3335 / 10000) + 1 / 2 ^ 190)
    (eph : |ph - zh * K| ≤ u * |zh * K| + η) (epl : |pl - (zh * K - ph)| ≤ u * |zh * K - ph| + η)
    (hs : S1 + s2 = Th + ph) (hs2 : |s2| ≤ 1 / 2 ^ 52)
    (e0 : |l0 - (zh * Kl + Tl)| ≤ u * |zh * Kl + Tl| + η)
    (el : |low - (l0 + pl)| ≤ u * |l0 + pl| + η) (ek : |rk - R * K| ≤ u * |R * K| + η)
    (e1 : |r1 - (rk * res + low)| ≤ u * |rk * res + low| + η)
    (e2 : |r2 - (c + r1)| ≤ u * |c + r1| + η) (e3 : |L - (r2 + s2)| ≤ u * |r2 + s2| + η) :
    |S1 + L - Real.arctan Q * κ| ≤ 1 / 2 ^ 68 * (Real.arctan Q * κ) ∧
      |L| ≤ Real.arctan Q * κ / 2 ^ 15 := by
  have hq0 : 0 < Q := by linarith only [hQ0]
  obtain ⟨hHA, hH1⟩ := kx_Hb hq0 hQt
  have ht0 : 0 < t := by have := (abs_le.1 hQt).2; linarith only [hq0, this]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q) (t := t) (by nlinarith only [hq0, ht0])
  have hA0 : 1 / 2 ^ 9 ≤ Real.arctan Q := by
    refine le_trans ?_ (Real.arctan_strictMono.monotone hQ0)
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by norm_num))
    norm_num
  exact kp_realH hκ0 hκ1 hK hKl hA0 hHA hH1 hsub hTab hTl hz1 hz hzz hres hc hcb eph epl hs hs2 e0 el ek e1 e2 e3

/-- A rounding, relative to an `A` that may be small. -/
private theorem kp_rnd0 {x z A b : ℝ} (h : |x - z| ≤ u * |z| + η) (hz : |z| ≤ A * b)
    (hA : 1 / 2 ^ 122 ≤ A) :
    |x - z| ≤ A * (b / 2 ^ 53 + 1 / 2 ^ 78) ∧ |x| ≤ A * (b * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 78) := by
  replace h := weaken_η h
  have := abs_le_of_sub h
  constructor <;> linarith only [h, hz, hA, this]

/-- **The error below the table**, `2^-122 ≤ Q ≤ 1/252`. -/
theorem kp_real0 {κ K Kl Q c s f1 low L : ℝ} (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000)
    (hK : |K + Kl - κ| ≤ 1 / 2 ^ 100) (hKl : |Kl| ≤ 1 / 2 ^ 54) (hQ0 : 1 / 2 ^ 122 ≤ Q)
    (hQ1 : Q ≤ 1 / 252)
    (hc : |c - κ * (Real.arctan Q - Q)| ≤ |Q| * (Q * Q) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |Q| * (Q * Q) * (3335 / 10000) + 1 / 2 ^ 190)
    (es : |s - Q * K| ≤ u * |Q * K| + η) (ef : |f1 - (Q * K - s)| ≤ u * |Q * K - s| + η)
    (el : |low - (Q * Kl + f1)| ≤ u * |Q * Kl + f1| + η)
    (e : |L - (c + low)| ≤ u * |c + low| + η) :
    |s + L - Real.arctan Q * κ| ≤ 1 / 2 ^ 64 * (Real.arctan Q * κ) ∧
      |L| ≤ Real.arctan Q * κ / 2 ^ 15 ∧ 1 / 2 ^ 124 ≤ Real.arctan Q * κ := by
  have hq0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ0
  rw [abs_of_pos hq0] at hc hcb
  have hqq : Q * Q ≤ 1 / 252 * (1 / 252) := mul_le_mul hQ1 hQ1 hq0.le (by norm_num)
  have h3 : Q * (Q * Q) ≤ Q * (1 / 252 * (1 / 252)) := mul_le_mul_of_nonneg_left hqq hq0.le
  have hA : Q * (99 / 100) ≤ Real.arctan Q := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hq0.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hqq, hq0]
  have hAκ : Q * (314 / 1000) ≤ Real.arctan Q * κ := by
    have := mul_le_mul hA hκ0 (by norm_num) (by linarith only [hA, hq0])
    linarith only [this, hq0]
  have hKb : |K| ≤ 1 / 3 := by
    have k1 := abs_le.1 hK; have k2 := abs_le.1 hKl
    rw [abs_le]; constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, hκ0, hκ1]
  have hQa : |Q| ≤ Q := (abs_of_pos hq0).le
  obtain ⟨es', -⟩ := kp_rnd0 (b := 1 / 3) es (pm hQa hKb) hQ0
  obtain ⟨ef', bf⟩ := kp_rnd0 (b := 1 / 2 ^ 54) ef
    (by rw [abs_sub_comm]; linarith only [es', hq0]) hQ0
  have x3 : |Q * (K + Kl - κ)| ≤ Q * (1 / 2 ^ 100) := pm hQa hK
  obtain ⟨el', bl⟩ := kp_rnd0 (b := 1 / 2 ^ 52) el (by
    have k1 := abs_add_le (Q * Kl) f1
    have k2 : |Q * Kl| ≤ Q * (1 / 2 ^ 54) := pm hQa hKl
    linarith only [k1, k2, bf, hq0]) hQ0
  obtain ⟨e', b⟩ := kp_rnd0 (b := 1 / 2 ^ 17) e (by
    have := abs_add_le c low; linarith only [this, hcb, h3, bl, hQ0]) hQ0
  refine ⟨?_, by linarith only [b, hAκ, hq0], by linarith only [hAκ, hQ0]⟩
  rw [show s + L - Real.arctan Q * κ = ((L - (c + low)) + (low - (Q * Kl + f1)) +
    (f1 - (Q * K - s)) + (c - κ * (Real.arctan Q - Q))) + Q * (K + Kl - κ) by ring]
  have k1 := abs_add4 (L - (c + low)) (low - (Q * Kl + f1)) (f1 - (Q * K - s))
    (c - κ * (Real.arctan Q - Q))
  refine (abs_add_le _ _).trans ?_
  linarith only [k1, e', el', ef', hc, h3, x3, hAκ, hQ0]

end Mathri.Atanpi
