/-
The sum `T` of the accurate path of the correctly rounded binary64 `cosh` (`Mathri.Sinh.chT`)
against `2^X + 2^-X = 2·cosh a`: with `Y±` at most `2` below `(±X + 2048)·2^128` and
`c⁺ = 2^(ie⁺ - 128)`, `(2^128 + T)·c⁺` lies within `2^-124·(2^X + 2^-X) + c⁺` below
`2^X + 2^-X` (`chT_real`). The kernel brings each side within `2^-124` (`chKer_bounds`); the shift
of `N⁻` by `d = ie⁺ - ie⁻ ≥ 1` truncates less than `c⁺` (`chSh_eq`: it is `⌊N⁻/2^d⌋`), and
`T < 2^129` since `R⁺ < 2^128` and `⌊N⁻/2^d⌋ < 2^128`.
-/
module

public import Mathri.Sinh.F64.CR.AccKer
public import Mathri.Sinh.F64.CR.Acc

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The truncated product by `2^(160 - d)` is the shift by `d`. -/
theorem chSh_eq {N : ℕ} (d : ℕ) (h : N < 2 ^ 160) : N * 2 ^ (160 - d) / 2 ^ 160 = N / 2 ^ d := by
  by_cases hd : d ≤ 160
  · rw [show (2 : ℕ) ^ 160 = 2 ^ d * 2 ^ (160 - d) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mul_div_mul_right _ _ (by positivity)]
  · rw [show 160 - d = 0 by omega, Nat.pow_zero, Nat.mul_one, Nat.div_eq_of_lt h,
      Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **The sum `T`** against `2^X + 2^-X`. -/
theorem chT_real {D : A64Data} (hD : A64DataOK D = true) {Yp Yn : ℕ} {X : ℝ}
    (hp1 : (Yp : ℝ) ≤ (X + 2048) * 2 ^ 128) (hp2 : (X + 2048) * 2 ^ 128 ≤ (Yp : ℝ) + 2)
    (hn1 : (Yn : ℝ) ≤ (-X + 2048) * 2 ^ 128) (hn2 : (-X + 2048) * 2 ^ 128 ≤ (Yn : ℝ) + 2)
    (hX0 : 1 / 2 ^ 26 ≤ X) (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    2048 ≤ Yp / 2 ^ 128 ∧ Yp / 2 ^ 128 ≤ 3072 ∧ Yp < 2 ^ 140 ∧ Yn < 2 ^ 140 ∧ chT D Yp Yn < 2 ^ 129 ∧
      (2 : ℝ) ^ (((Yp / 2 ^ 128 : ℕ) : ℤ) - 2048 - 128) * 2 ^ 128 ≤ (2 : ℝ) ^ X ∧
      (2 ^ 128 + (chT D Yp Yn : ℝ)) * 2 ^ (((Yp / 2 ^ 128 : ℕ) : ℤ) - 2048 - 128) ≤
        (2 : ℝ) ^ X + (2 : ℝ) ^ (-X) ∧
      (2 : ℝ) ^ X + (2 : ℝ) ^ (-X) - ((2 : ℝ) ^ X + (2 : ℝ) ^ (-X)) / 2 ^ 124 -
          (2 : ℝ) ^ (((Yp / 2 ^ 128 : ℕ) : ℤ) - 2048 - 128) ≤
        (2 ^ 128 + (chT D Yp Yn : ℝ)) * 2 ^ (((Yp / 2 ^ 128 : ℕ) : ℤ) - 2048 - 128) := by
  obtain ⟨p1, p2, pR, p4, p5⟩ := chKer_bounds hD hp1 hp2
  obtain ⟨n1, n2, nR, n4, n5⟩ := chKer_bounds hD hn1 hn2
  set ip := Yp / 2 ^ 128 with hipd
  set jn := Yn / 2 ^ 128 with hjnd
  set Rp := (a64KerY D Yp).1
  set Rn := (a64KerY D Yn).1
  have hsmall : (0 : ℝ) < 1 / 2 ^ 26 - 1 / 2 ^ 127 := by norm_num
  have hip1 : 2048 ≤ ip := by
    have : (2047 : ℝ) < ip := by linarith only [p5, hX0, hsmall]
    have : 2047 < ip := by exact_mod_cast this
    omega
  have hip2 : ip ≤ 3072 := by
    have : (ip : ℝ) < 3073 := by linarith only [p4, hX1]
    have : ip < 3073 := by exact_mod_cast this
    omega
  have hjn : jn ≤ 2047 := by
    have : (jn : ℝ) < 2048 := by linarith only [n4, hX0]
    have : jn < 2048 := by exact_mod_cast this
    omega
  have hYp : Yp < 2 ^ 140 := by
    have : Yp / 2 ^ 128 < 3073 := by omega
    rw [Nat.div_lt_iff_lt_mul (by positivity)] at this
    omega
  have hYn : Yn < 2 ^ 140 := by
    have : Yn / 2 ^ 128 < 2048 := by omega
    rw [Nat.div_lt_iff_lt_mul (by positivity)] at this
    omega
  -- the shift
  set d := ip - jn with hdd
  have hd1 : 1 ≤ d := by omega
  have hNn : Rn + 2 ^ 128 < 2 ^ 129 := by omega
  have hT : chT D Yp Yn = Rp + (Rn + 2 ^ 128) / 2 ^ d := by
    unfold chT; rw [chSh_eq d (by omega)]
  set Sh := (Rn + 2 ^ 128) / 2 ^ d with hShd
  have hSh2 : Sh < 2 ^ 128 := by
    have : Sh ≤ (Rn + 2 ^ 128) / 2 := Nat.div_le_div_left (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1) (by norm_num)
    omega
  have hSh_le : (Sh : ℝ) * 2 ^ d ≤ (Rn : ℝ) + 2 ^ 128 := by
    have := Nat.div_mul_le_self (Rn + 2 ^ 128) (2 ^ d); exact_mod_cast this
  have hSh_gt : (Rn : ℝ) + 2 ^ 128 < ((Sh : ℝ) + 1) * 2 ^ d := by
    have := Nat.lt_div_mul_add (a := Rn + 2 ^ 128) (b := 2 ^ d) (by positivity)
    have : ((Rn + 2 ^ 128 : ℕ) : ℝ) < ((Sh * 2 ^ d + 2 ^ d : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith only [this]
  -- the scales
  set cn : ℝ := (2 : ℝ) ^ ((jn : ℤ) - 2048 - 128) with hcn
  set cp : ℝ := (2 : ℝ) ^ ((ip : ℤ) - 2048 - 128) with hcp
  have hcpn : cp = cn * 2 ^ d := by
    rw [hcp, hcn, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; rw [hdd]; push_cast [show jn ≤ ip by omega]; ring
  have hcn0 : 0 < cn := by positivity
  have hcp0 : 0 < cp := by positivity
  rw [hT]
  refine ⟨hip1, hip2, hYp, hYn, by omega, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ 128 * cp ≤ (2 ^ 128 + (Rp : ℝ)) * cp :=
      mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ Rp by positivity]) hcp0.le
    linarith only [this, p2]
  · have h1 : (Sh : ℝ) * cp ≤ ((Rn : ℝ) + 2 ^ 128) * cn := by
      rw [hcpn, mul_comm cn, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hSh_le hcn0.le
    push_cast
    have e : (2 ^ 128 + ((Rp : ℝ) + (Sh : ℝ))) * cp = (2 ^ 128 + (Rp : ℝ)) * cp + Sh * cp := by ring
    have e2 : ((Rn : ℝ) + 2 ^ 128) * cn = (2 ^ 128 + (Rn : ℝ)) * cn := by ring
    linarith only [e, e2, h1, p2, n2]
  · have h1 : ((Rn : ℝ) + 2 ^ 128) * cn - cp < (Sh : ℝ) * cp := by
      have := mul_lt_mul_of_pos_right hSh_gt hcn0
      rw [hcpn]; nlinarith only [this]
    push_cast
    have e : (2 ^ 128 + ((Rp : ℝ) + (Sh : ℝ))) * cp = (2 ^ 128 + (Rp : ℝ)) * cp + Sh * cp := by ring
    have e2 : ((Rn : ℝ) + 2 ^ 128) * cn = (2 ^ 128 + (Rn : ℝ)) * cn := by ring
    linarith only [e, e2, h1, p1, n1]

end Mathri.Sinh
