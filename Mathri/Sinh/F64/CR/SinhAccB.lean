/-
The accurate path of the correctly rounded binary64 `sinh` on `[1/16, ∞)`, as a model on natural
numbers, and its difference `D` against `2^X - 2^-X = 2·sinh a`.

As in `cosh` (`Mathri.Sinh.chT`), on `Y± ≈ (±X + 2048)·2^128` the kernel of `exp2` gives
`N± = 2^128 + R±`, and with `d = ie⁺ - ie⁻` and `c⁺ = 2^(ie⁺ - 128)`:

    D = N⁺ - ⌊N⁻·2^(160 - d)/2^160⌋     D·c⁺ ≈ 2^X - 2^-X

`D` lies in `[2^124, 2^129)` once `4^X ≥ 9/8` (`2^-X ≤ 8/9·2^X`), and `D·c⁺/2` within
`2^-118·sinh a` of `sinh a` (`shBD_real`). The output is `atan`'s on `D·2^61`, `RN(D/2^129)`, with
`ie⁺` added to the exponent field (`shAccBW`).
-/
module

public import Mathri.Sinh.F64.CR.AccT
public import Mathri.Atan.F64.CR.Acc
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `D`, from `Y⁺` and `Y⁻`. -/
def shBD (D : A64Data) (Yp Yn : ℕ) : ℕ :=
  2 ^ 128 + (a64KerY D Yp).1 -
    ((a64KerY D Yn).1 + 2 ^ 128) * 2 ^ (160 - (Yp / 2 ^ 128 - Yn / 2 ^ 128)) / 2 ^ 160

/-- **The accurate path on `[1/16, ∞)`**: the word of `RN(sinh a)` (`Mathri.Sinh.shAccB_spec`). -/
def shAccBW (D : A64Data) (Yp Yn : ℕ) : ℕ :=
  (Mathri.Atan.arcOut (shBD D Yp Yn * 2 ^ 61) false + (Yp / 2 ^ 128 - 2048) * 2 ^ 52) % 2 ^ 64

/-- **The difference `D`** against `2^X - 2^-X`. -/
theorem shBD_real {D : A64Data} (hD : A64DataOK D = true) {Yp Yn : ℕ} {X : ℝ}
    (hp1 : (Yp : ℝ) ≤ (X + 2048) * 2 ^ 128) (hp2 : (X + 2048) * 2 ^ 128 ≤ (Yp : ℝ) + 2)
    (hn1 : (Yn : ℝ) ≤ (-X + 2048) * 2 ^ 128) (hn2 : (-X + 2048) * 2 ^ 128 ≤ (Yn : ℝ) + 2)
    (hX0 : 1 / 2 ^ 26 ≤ X) (hX1 : X ≤ 1025 - 1 / 2 ^ 44) (hX2 : 9 / 8 ≤ (2 : ℝ) ^ X * (2 : ℝ) ^ X) :
    2048 ≤ Yp / 2 ^ 128 ∧ Yp / 2 ^ 128 ≤ 3072 ∧ Yp < 2 ^ 140 ∧ Yn < 2 ^ 140 ∧
      2 ^ 124 ≤ shBD D Yp Yn ∧ shBD D Yp Yn < 2 ^ 129 ∧
      |(shBD D Yp Yn : ℝ) * 2 ^ (((Yp / 2 ^ 128 : ℕ) : ℤ) - 2048 - 128) / 2 -
          ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2)| ≤
        ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) / 2 ^ 118 := by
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
  set Sh := (Rn + 2 ^ 128) / 2 ^ d with hShd
  have hDe : shBD D Yp Yn = 2 ^ 128 + Rp - Sh := by
    unfold shBD; rw [chSh_eq d (by omega)]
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
  have hDr : (shBD D Yp Yn : ℝ) = 2 ^ 128 + (Rp : ℝ) - Sh := by
    rw [hDe, Nat.cast_sub (by omega)]; push_cast; ring
  -- the scales
  set cn : ℝ := (2 : ℝ) ^ ((jn : ℤ) - 2048 - 128) with hcn
  set cp : ℝ := (2 : ℝ) ^ ((ip : ℤ) - 2048 - 128) with hcp
  have hcpn : cp = cn * 2 ^ d := by
    rw [hcp, hcn, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; rw [hdd]; push_cast [show jn ≤ ip by omega]; ring
  have hcn0 : 0 < cn := by positivity
  have hcp0 : 0 < cp := by positivity
  set E := (2 : ℝ) ^ X
  set F := (2 : ℝ) ^ (-X)
  have hE0 : 0 < E := Mathri.Real.two_rpow_pos X
  have hF0 : 0 < F := Mathri.Real.two_rpow_pos (-X)
  have hEF : E * F = 1 := by
    rw [← Mathri.Real.two_rpow_add, add_neg_cancel, Real.rpow_zero]
  have h9 : 9 * F ≤ 8 * E := by nlinarith only [hX2, hEF, hE0, hF0]
  -- `c⁺·2^128 ≤ 2^X`
  have hcpE : 2 ^ 128 * cp ≤ E := by
    have : (2 : ℝ) ^ 128 * cp ≤ (2 ^ 128 + (Rp : ℝ)) * cp :=
      mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ Rp by positivity]) hcp0.le
    linarith only [this, p2]
  -- `Sh·c⁺` against `N⁻·c⁻`
  have h1 : (Sh : ℝ) * cp ≤ ((Rn : ℝ) + 2 ^ 128) * cn := by
    rw [hcpn, mul_comm cn, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hSh_le hcn0.le
  have h2 : ((Rn : ℝ) + 2 ^ 128) * cn - cp < (Sh : ℝ) * cp := by
    have := mul_lt_mul_of_pos_right hSh_gt hcn0
    rw [hcpn]; nlinarith only [this]
  have e1 : ((Rn : ℝ) + 2 ^ 128) * cn = (2 ^ 128 + (Rn : ℝ)) * cn := by ring
  have hDc : (shBD D Yp Yn : ℝ) * cp = (2 ^ 128 + (Rp : ℝ)) * cp - Sh * cp := by rw [hDr]; ring
  have lo : E - E / 2 ^ 124 - F ≤ (shBD D Yp Yn : ℝ) * cp := by
    linarith only [hDc, h1, e1, p1, n2]
  have hi : (shBD D Yp Yn : ℝ) * cp ≤ E - F + F / 2 ^ 124 + cp := by
    linarith only [hDc, h2, e1, p2, n1]
  refine ⟨hip1, hip2, hYp, hYn, ?_, by rw [hDe]; exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega), ?_⟩
  · -- `D·c⁺ ≥ 2^X/10 ≥ 2^124·c⁺`
    have : (2 : ℝ) ^ 124 * cp < (shBD D Yp Yn : ℝ) * cp := by
      linarith only [lo, h9, hcpE, hE0]
    have h' : (2 : ℝ) ^ 124 < (shBD D Yp Yn : ℝ) := lt_of_mul_lt_mul_right this hcp0.le
    exact_mod_cast h'.le
  · have hs : E / 18 ≤ E / 2 - F / 2 := by linarith only [h9]
    rw [abs_le]; constructor
    · linarith only [lo, hs, hE0]
    · linarith only [hi, hs, hcpE, hE0, hF0, h9]

end Mathri.Sinh
