/-
The error of the root step of the correctly rounded binary64 `hypot`, on reals. With `h = √S`,
`r + e` within `2^-104·S` of `S`, and

    a  = RN(√r)                 ρ = RN(a² - r)          d = RN(e - ρ)
    t  = RN(d / 2a)             ε = a·2^-101
    lo = a + RN(t - ε)          hi = a + RN(t + ε)      (before their last rounding)

`a + t` is within `10·2^-106·h` of `h` (`root_err`), and `lo ≤ h ≤ hi`, both within `45·2^-106·h`
of `h` (`lohi_err`). Each rounding is within its relative bound plus `η ≤ h/2^200`.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Hypot.F64

/-- `√r` near `h = √S` for `r` near `S`. -/
theorem sqrt_close {S r s h : ℝ} (hh : 0 < h) (hS : h ^ 2 = S) (hs : 0 ≤ s) (hs2 : s ^ 2 = r)
    (hr : |r - S| ≤ 21 / 10 / 2 ^ 53 * S) : |s - h| ≤ 106 / 100 / 2 ^ 53 * h := by
  have hr' := abs_le.1 hr
  have hc : (1 - 21 / 10 / 2 ^ 53 : ℝ) * h ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : s * s < ((1 - 21 / 10 / 2 ^ 53 : ℝ) * h) * ((1 - 21 / 10 / 2 ^ 53 : ℝ) * h) :=
      mul_self_lt_mul_self hs hlt
    have h2 : ((1 - 21 / 10 / 2 ^ 53 : ℝ) * h) * ((1 - 21 / 10 / 2 ^ 53 : ℝ) * h) ≤
        (1 - 21 / 10 / 2 ^ 53) * (h * h) := by
      have := mul_self_nonneg h
      nlinarith only [this]
    rw [sq] at hs2 hS
    linarith only [h1, h2, hs2, hS, hr'.1]
  have hsh : (s - h) * (s + h) = r - S := by rw [← hs2, ← hS]; ring
  have hpos : (2 - 21 / 10 / 2 ^ 53 : ℝ) * h ≤ s + h := by linarith only [hc]
  have key : |s - h| * ((2 - 21 / 10 / 2 ^ 53 : ℝ) * h) ≤ 21 / 10 / 2 ^ 53 * (h * h) := by
    calc |s - h| * ((2 - 21 / 10 / 2 ^ 53 : ℝ) * h) ≤ |s - h| * (s + h) :=
          mul_le_mul_of_nonneg_left hpos (abs_nonneg _)
      _ = |r - S| := by rw [← hsh, abs_mul, abs_of_nonneg (by linarith only [hs, hh] : 0 ≤ s + h)]
      _ ≤ 21 / 10 / 2 ^ 53 * (h * h) := by rw [← sq, hS]; exact hr
  have k2 : |s - h| * ((2 - 21 / 10 / 2 ^ 53 : ℝ) * h) ≥
      106 / 100 / 2 ^ 53 * h * ((2 - 21 / 10 / 2 ^ 53 : ℝ) * h) → False := by
    intro hge
    have : 106 / 100 / 2 ^ 53 * h * ((2 - 21 / 10 / 2 ^ 53 : ℝ) * h) > 21 / 10 / 2 ^ 53 * (h * h) := by
      have := mul_pos hh hh
      nlinarith only [this]
    linarith only [this, hge, key]
  by_contra hlt
  push Not at hlt
  exact k2 (mul_le_mul_of_nonneg_right hlt.le (by nlinarith only [hh]))

/-- Newton's step: `h - a - (S - a²)/2a = -(h - a)²/2a`, small. -/
private theorem newton {S h a : ℝ} (hh : 0 < h) (hS : h ^ 2 = S)
    (ha : |a - h| ≤ 207 / 100 / 2 ^ 53 * h) :
    |h - a - (S - a ^ 2) / (2 * a)| ≤ 22 / 10 / 2 ^ 106 * h := by
  have ha' := abs_le.1 ha
  have ha0 : 199 / 200 * h ≤ a := by linarith only [ha'.1, hh]
  have ha0' : 0 < a := by linarith only [ha0, hh]
  have hid : h - a - (S - a ^ 2) / (2 * a) = -((a - h) ^ 2 / (2 * a)) := by
    rw [← hS]; field_simp; ring
  rw [hid, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith only [ha0'])),
    div_le_iff₀ (by linarith only [ha0'])]
  have hsq : (a - h) ^ 2 ≤ (207 / 100 / 2 ^ 53 * h) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hh2 := mul_pos hh hh
  have : 22 / 10 / 2 ^ 106 * h * (2 * (199 / 200 * h)) ≤ 22 / 10 / 2 ^ 106 * h * (2 * a) :=
    mul_le_mul_of_nonneg_left (by linarith only [ha0]) (by linarith only [hh])
  nlinarith only [hsq, this, hh2]

/-- **The root step**: `a + t` within `10·2^-106·h` of `h`. -/
theorem root_err {S h r e s a ρ d t η : ℝ} (hh : 0 < h) (hS : h ^ 2 = S) (hs : 0 ≤ s)
    (hs2 : s ^ 2 = r) (hη : 0 ≤ η) (hηh : η ≤ h / 2 ^ 200)
    (hηS : η ≤ S / 2 ^ 110)
    (hr : |r - S| ≤ 21 / 10 / 2 ^ 53 * S) (hre : |r + e - S| ≤ S / 2 ^ 104)
    (ha : |a - s| ≤ 1 / 2 ^ 53 * s + η)
    (hρ : |ρ - (a ^ 2 - r)| ≤ 1 / 2 ^ 53 * |a ^ 2 - r| + η)
    (hd : |d - (e - ρ)| ≤ 1 / 2 ^ 53 * |e - ρ| + η)
    (ht : |t - d / (2 * a)| ≤ 1 / 2 ^ 53 * |d / (2 * a)| + η) :
    |a + t - h| ≤ 10 / 2 ^ 106 * h ∧ |t| ≤ 211 / 100 / 2 ^ 53 * h ∧
      |a - h| ≤ 207 / 100 / 2 ^ 53 * h := by
  have hsh := sqrt_close hh hS hs hs2 hr
  have hsh' := abs_le.1 hsh
  have ha' := abs_le.1 ha
  -- `a` near `h`
  have hah : |a - h| ≤ 207 / 100 / 2 ^ 53 * h := by
    rw [abs_le]; constructor <;> linarith only [hsh'.1, hsh'.2, ha'.1, ha'.2, hηh, hh]
  have hah' := abs_le.1 hah
  have ha0 : 199 / 200 * h ≤ a := by linarith only [hah'.1, hh]
  have ha1 : a ≤ 201 / 200 * h := by linarith only [hah'.2, hh]
  have ha0' : 0 < a := by linarith only [ha0, hh]
  have hhS : h * h = S := by rw [← sq, hS]
  have hηhS : η * h ≤ S / 2 ^ 200 := by
    rw [← hhS]
    have := mul_le_mul_of_nonneg_right hηh hh.le
    linarith only [this]
  -- `ρ₀ = a² - r = (a - s)(a + s)`
  have hρ0 : |a ^ 2 - r| ≤ 203 / 100 / 2 ^ 53 * S := by
    have e1 : a ^ 2 - r = (a - s) * (a + s) := by rw [← hs2]; ring
    have hs1 : s ≤ 1001 / 1000 * h := by linarith only [hsh'.2, hh]
    have ha2 : a ≤ 1001 / 1000 * h := by linarith only [hah'.2, hh]
    rw [e1, abs_mul, abs_of_nonneg (by linarith only [hs, ha0'] : 0 ≤ a + s)]
    have := mul_le_mul ha (show a + s ≤ 2002 / 1000 * h by linarith only [ha2, hs1]) (by
      linarith only [hs, ha0']) (by linarith only [hs, hη])
    have h2 : (1 / 2 ^ 53 * s + η) * (2002 / 1000 * h) ≤ (1 / 2 ^ 53 * (1001 / 1000 * h) + η) *
        (2002 / 1000 * h) := mul_le_mul_of_nonneg_right (by linarith only [hs1]) (by linarith only [hh])
    have h3 : (1 / 2 ^ 53 * (1001 / 1000 * h) + η) * (2002 / 1000 * h) =
        1 / 2 ^ 53 * (1001 / 1000 * 2002 / 1000) * (h * h) + 2002 / 1000 * (η * h) := by ring
    rw [hhS] at h3
    have hS0 : 0 ≤ S := by rw [← hhS]; exact (mul_pos hh hh).le
    linarith only [this, h2, h3, hηhS, hS0]
  have hS0 : 0 < S := by rw [← hhS]; exact mul_pos hh hh
  have hre' := abs_le.1 hre
  have hr' := abs_le.1 hr
  have hρ' := abs_le.1 hρ
  have hρ0' := abs_le.1 hρ0
  -- `e - ρ`
  have he : |e - ρ| ≤ 415 / 100 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;>
      linarith only [hre'.1, hre'.2, hr'.1, hr'.2, hρ'.1, hρ'.2, hρ0'.1, hρ0'.2, hρ0, hηhS, hηS, hS0,
        hη, hηh, hh, abs_nonneg (a ^ 2 - r)]
  have hd' := abs_le.1 hd
  have he' := abs_le.1 he
  -- `d - g`, with `g = S - a²`
  have hdg : |d - (S - a ^ 2)| ≤ 104 / 10 / 2 ^ 106 * S := by
    have hid : d - (S - a ^ 2) = (d - (e - ρ)) - (ρ - (a ^ 2 - r)) + (r + e - S) := by ring
    rw [hid, abs_le]; constructor <;>
      linarith only [hd'.1, hd'.2, hρ'.1, hρ'.2, hre'.1, hre'.2, he, hρ0, hηhS, hηS, hS0, hη, hηh, hh,
        abs_nonneg (e - ρ), abs_nonneg (a ^ 2 - r)]
  have hdg' := abs_le.1 hdg
  have hdb : |d| ≤ 416 / 100 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;>
      linarith only [hd'.1, hd'.2, he'.1, he'.2, he, hηhS, hηS, hS0, hη, hηh, hh, abs_nonneg (e - ρ)]
  -- divide by `2a ≥ 1.99·h`
  have h2a : 199 / 100 * h ≤ 2 * a := by linarith only [ha0]
  have hdiv : ∀ {x : ℝ} {c : ℝ}, 0 ≤ c → |x| ≤ c * S → |x / (2 * a)| ≤ c * 100 / 199 * h := by
    intro x c hc hx
    rw [abs_div, abs_of_pos (by linarith only [ha0'] : (0 : ℝ) < 2 * a), div_le_iff₀ (by
      linarith only [ha0'])]
    have := mul_le_mul_of_nonneg_left h2a (show 0 ≤ c * 100 / 199 * h by positivity)
    have h3 : c * 100 / 199 * h * (199 / 100 * h) = c * S := by rw [← hhS]; ring
    linarith only [hx, this, h3]
  have q1 := hdiv (by norm_num) hdg
  have q2 := hdiv (by norm_num) hdb
  have hnw := newton hh hS hah
  have ht' := abs_le.1 ht
  have q1' := abs_le.1 q1
  have q2' := abs_le.1 q2
  have hnw' := abs_le.1 hnw
  have hsplit : d / (2 * a) = (d - (S - a ^ 2)) / (2 * a) + (S - a ^ 2) / (2 * a) := by ring
  refine ⟨?_, ?_, hah⟩
  · rw [abs_le]; constructor <;>
      linarith only [ht'.1, ht'.2, q1'.1, q1'.2, q2, hnw'.1, hnw'.2, hsplit, hηh, hη, hh]
  · rw [abs_le]; constructor <;> linarith only [ht'.1, ht'.2, q2'.1, q2'.2, q2, hηh, hη, hh]

/-- **The interval**: `lo ≤ h ≤ hi`, both within `45·2^-106·h`. -/
theorem lohi_err {h a t ε tm tp η : ℝ} (hh : 0 < h) (hηh : η ≤ h / 2 ^ 200)
    (hat : |a + t - h| ≤ 10 / 2 ^ 106 * h) (ht : |t| ≤ 211 / 100 / 2 ^ 53 * h)
    (ha : |a - h| ≤ 207 / 100 / 2 ^ 53 * h) (hε : ε = a / 2 ^ 101)
    (htm : |tm - (t - ε)| ≤ 1 / 2 ^ 53 * |t - ε| + η)
    (htp : |tp - (t + ε)| ≤ 1 / 2 ^ 53 * |t + ε| + η) :
    a + tm ≤ h ∧ h ≤ a + tp ∧ h - 45 / 2 ^ 106 * h ≤ a + tm ∧ a + tp ≤ h + 45 / 2 ^ 106 * h := by
  have ha' := abs_le.1 ha
  have hat' := abs_le.1 hat
  have ht' := abs_le.1 ht
  have htm' := abs_le.1 htm
  have htp' := abs_le.1 htp
  have hε0 : 0 ≤ ε := by rw [hε]; linarith only [ha'.1, hh]
  have hε1 : 32 * 99 / 100 / 2 ^ 106 * h ≤ ε := by rw [hε]; linarith only [ha'.1, hh]
  have hε2 : ε ≤ 32 * 101 / 100 / 2 ^ 106 * h := by rw [hε]; linarith only [ha'.2, hh]
  have b1 : |t - ε| ≤ 212 / 100 / 2 ^ 53 * h := by
    rw [abs_le]; constructor <;> linarith only [ht'.1, ht'.2, hε0, hε2, hh]
  have b2 : |t + ε| ≤ 212 / 100 / 2 ^ 53 * h := by
    rw [abs_le]; constructor <;> linarith only [ht'.1, ht'.2, hε0, hε2, hh]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [hat'.1, hat'.2, htm'.1, htm'.2, htp'.1, htp'.2, b1, b2, hε1, hε2, hηh, hh]

end Mathri.Hypot.F64
