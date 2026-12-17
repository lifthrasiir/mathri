/-
The accurate path of the correctly rounded binary64 `expm1` on `[1/16, 1024·log 2)`, as a model on
natural numbers, and its rounding (`emAccP_spec`).

As `sinh`'s difference (`Mathri.Sinh.shBD`) with `1 = 2^0` in place of `2^-X`: on
`Y ≈ (X + 2048)·2^128` the kernel of `exp2` gives `N = 2^128 + R ≈ 2^(X - ie)·2^128` from below,
`ie = ⌊Y/2^128⌋ - 2048 ≥ 0`, and with `c = 2^(ie - 128)`

    D = N - ⌊2^128·2^(160 - ie)/2^160⌋ = N - ⌊2^(128 - ie)⌋      D·c ≈ 2^X - 1

within `2^-118·(2^X - 1)` once `2^X ≥ 17/16` (`emBD_real`). The output is `atan`'s on `D·2^62`,
`RN(D/2^128)`, with `ie` added to the exponent field (`emAccPW`).
-/
module

public import Mathri.Sinh.F64.CR.AccT
public import Mathri.Atan.F64.CR.Acc
import Mathri.Sinh.F64.CR.AccKer
import Mathri.Sinh.F64.CR.SinhFastBig
import Mathri.Sinh.F64.CR.SinhAccBSpec
import Mathri.Atan.F64.CR.AccOut
import Mathri.Atan.F64.CR.LinOut
import Mathri.Real.Exp2
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `D`, from `Y`. -/
def emBD (D : A64Data) (Y : ℕ) : ℕ :=
  2 ^ 128 + (a64KerY D Y).1 - 2 ^ 128 * 2 ^ (160 - (Y / 2 ^ 128 - 2048)) / 2 ^ 160

/-- **The accurate path on `[1/16, 1024·log 2)`**: the word of `RN(e^x - 1)` (`emAccP_spec`). -/
def emAccPW (D : A64Data) (Y : ℕ) : ℕ :=
  (Mathri.Atan.arcOut (emBD D Y * 2 ^ 62) false + (Y / 2 ^ 128 - 2048) * 2 ^ 52) % 2 ^ 64

/-- **The difference `D`** against `2^X - 1`. -/
theorem emBD_real {D : A64Data} (hD : A64DataOK D = true) {Y : ℕ} {X : ℝ}
    (hp1 : (Y : ℝ) ≤ (X + 2048) * 2 ^ 128) (hp2 : (X + 2048) * 2 ^ 128 ≤ (Y : ℝ) + 2)
    (hX0 : 1 / 2 ^ 26 ≤ X) (hX1 : X ≤ 1025 - 1 / 2 ^ 44) (hX2 : 17 / 16 ≤ (2 : ℝ) ^ X) :
    2048 ≤ Y / 2 ^ 128 ∧ Y / 2 ^ 128 ≤ 3072 ∧ Y < 2 ^ 140 ∧
      2 ^ 123 ≤ emBD D Y ∧ emBD D Y < 2 ^ 129 ∧
      |(emBD D Y : ℝ) * 2 ^ (((Y / 2 ^ 128 : ℕ) : ℤ) - 2048 - 128) - ((2 : ℝ) ^ X - 1)| ≤
        ((2 : ℝ) ^ X - 1) / 2 ^ 118 := by
  obtain ⟨p1, p2, pR, p4, p5⟩ := Mathri.Sinh.chKer_bounds hD hp1 hp2
  set ip := Y / 2 ^ 128 with hipd
  set R := (a64KerY D Y).1
  have hsmall : (0 : ℝ) < 1 / 2 ^ 26 - 1 / 2 ^ 127 := by norm_num
  have hip1 : 2048 ≤ ip := by
    have : (2047 : ℝ) < ip := by linarith only [p5, hX0, hsmall]
    have : 2047 < ip := by exact_mod_cast this
    omega
  have hip2 : ip ≤ 3072 := by
    have : (ip : ℝ) < 3073 := by linarith only [p4, hX1]
    have : ip < 3073 := by exact_mod_cast this
    omega
  have hY : Y < 2 ^ 140 := by
    have : Y / 2 ^ 128 < 3073 := by omega
    rw [Nat.div_lt_iff_lt_mul (by positivity)] at this
    omega
  -- the shift
  set d := ip - 2048 with hdd
  set Sh := 2 ^ 128 / 2 ^ d with hShd
  have hDe : emBD D Y = 2 ^ 128 + R - Sh := by
    unfold emBD; rw [Mathri.Sinh.chSh_eq d (by norm_num)]
  have hSh2 : Sh ≤ 2 ^ 128 := Nat.div_le_self _ _
  have hSh_le : (Sh : ℝ) * 2 ^ d ≤ 2 ^ 128 := by
    have := Nat.div_mul_le_self (2 ^ 128) (2 ^ d); exact_mod_cast this
  have hSh_gt : (2 : ℝ) ^ 128 < ((Sh : ℝ) + 1) * 2 ^ d := by
    have := Nat.lt_div_mul_add (a := 2 ^ 128) (b := 2 ^ d) (by positivity)
    have : ((2 ^ 128 : ℕ) : ℝ) < ((Sh * 2 ^ d + 2 ^ d : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith only [this]
  have hDr : (emBD D Y : ℝ) = 2 ^ 128 + (R : ℝ) - Sh := by
    rw [hDe, Nat.cast_sub (by omega)]; push_cast; ring
  -- the scale `c = 2^(ie - 128)`, with `2^128·c = 2^d`
  set cp : ℝ := (2 : ℝ) ^ ((ip : ℤ) - 2048 - 128) with hcp
  have hcd : (2 : ℝ) ^ 128 * cp = 2 ^ d := by
    rw [hcp, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; rw [hdd]; push_cast [hip1]; ring
  have hcp0 : 0 < cp := by positivity
  set E := (2 : ℝ) ^ X
  have hE0 : 0 < E := Mathri.Real.two_rpow_pos X
  -- `2^128·c ≤ 2^X`
  have hcpE : 2 ^ 128 * cp ≤ E := by
    have : (2 : ℝ) ^ 128 * cp ≤ (2 ^ 128 + (R : ℝ)) * cp :=
      mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ R by positivity]) hcp0.le
    linarith only [this, p2]
  -- `Sh·c` against `1`
  have h1 : (Sh : ℝ) * cp ≤ 1 := by
    have : (Sh : ℝ) * cp * 2 ^ 128 = (Sh : ℝ) * 2 ^ d := by rw [← hcd]; ring
    have h' : (Sh : ℝ) * cp * 2 ^ 128 ≤ 1 * 2 ^ 128 := by rw [this]; linarith only [hSh_le]
    exact le_of_mul_le_mul_right h' (by positivity)
  have h2 : 1 - cp < (Sh : ℝ) * cp := by
    have : ((Sh : ℝ) + 1) * cp * 2 ^ 128 = ((Sh : ℝ) + 1) * 2 ^ d := by rw [← hcd]; ring
    have h' : 1 * 2 ^ 128 < ((Sh : ℝ) + 1) * cp * 2 ^ 128 := by rw [this]; linarith only [hSh_gt]
    have := lt_of_mul_lt_mul_right h' (by positivity : (0 : ℝ) ≤ 2 ^ 128)
    linarith only [this]
  have hDc : (emBD D Y : ℝ) * cp = (2 ^ 128 + (R : ℝ)) * cp - Sh * cp := by rw [hDr]; ring
  have lo : E - E / 2 ^ 124 - 1 ≤ (emBD D Y : ℝ) * cp := by linarith only [hDc, h1, p1]
  have hi : (emBD D Y : ℝ) * cp ≤ E - 1 + cp := by linarith only [hDc, h2, p2]
  have hcpE' : cp ≤ E / 2 ^ 128 := by linarith only [hcpE]
  have hy : E / 17 ≤ E - 1 := by linarith only [hX2]
  refine ⟨hip1, hip2, hY, ?_, by rw [hDe]; exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega), ?_⟩
  · have : (2 : ℝ) ^ 123 * cp < (emBD D Y : ℝ) * cp := by
      linarith only [lo, hy, hcpE, hE0]
    have h' : (2 : ℝ) ^ 123 < (emBD D Y : ℝ) := lt_of_mul_lt_mul_right this hcp0.le
    exact_mod_cast h'.le
  · rw [abs_le]; constructor
    · linarith only [lo, hy, hE0]
    · linarith only [hi, hy, hcpE', hE0]

/-- **The accurate path on `[1/16, 1024·log 2)` rounds right.** -/
theorem emAccP_spec {D : A64Data} (hD : A64DataOK D = true) {Y : ℕ} {X : ℝ}
    (hp1 : (Y : ℝ) ≤ (X + 2048) * 2 ^ 128) (hp2 : (X + 2048) * 2 ^ 128 ≤ (Y : ℝ) + 2)
    (hX0 : 1 / 2 ^ 26 ≤ X) (hX1 : X ≤ 1024 - 1 / 2 ^ 45) (hX2 : 17 / 16 ≤ (2 : ℝ) ^ X)
    (htmd : Model.roundAt fmt ((2 : ℝ) ^ X - 1 - ((2 : ℝ) ^ X - 1) / 2 ^ 118) =
      Model.roundAt fmt ((2 : ℝ) ^ X - 1 + ((2 : ℝ) ^ X - 1) / 2 ^ 118)) :
    2048 ≤ Y / 2 ^ 128 ∧ Y / 2 ^ 128 ≤ 3072 ∧ Y < 2 ^ 140 ∧
      2 ^ 123 ≤ emBD D Y ∧ emBD D Y < 2 ^ 129 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (emAccPW D Y) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (emAccPW D Y) : Binary64) =
        Model.roundAt fmt ((2 : ℝ) ^ X - 1) := by
  obtain ⟨hip1, hip2, hY, hD1, hD2, herr⟩ :=
    emBD_real hD hp1 hp2 hX0 (by linarith only [hX1]) hX2
  refine ⟨hip1, hip2, hY, hD1, hD2, ?_⟩
  set ip := Y / 2 ^ 128 with hipd
  set Dv := emBD D Y with hDvd
  set s := (2 : ℝ) ^ X - 1 with hsd
  set c := (Dv : ℝ) * 2 ^ ((ip : ℤ) - 2048 - 128) with hcd
  have hV1 : 2 ^ 134 ≤ Dv * 2 ^ 62 := by
    calc 2 ^ 134 ≤ 2 ^ 123 * 2 ^ 62 := by norm_num
      _ ≤ Dv * 2 ^ 62 := Nat.mul_le_mul_right _ hD1
  have hV2 : Dv * 2 ^ 62 < 2 ^ 192 := by
    calc Dv * 2 ^ 62 < 2 ^ 129 * 2 ^ 62 := Nat.mul_lt_mul_of_pos_right hD2 (by positivity)
      _ ≤ 2 ^ 192 := by norm_num
  obtain ⟨flb, vlb⟩ := Mathri.Atan.arcOut_spec hV1 hV2 false
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at vlb
  rw [show ((Dv * 2 ^ 62 : ℕ) : ℝ) / 2 ^ 190 = (Dv : ℝ) / 2 ^ 128 by push_cast; field_simp; norm_num]
    at vlb
  have hT1 : 1 / 32 ≤ (Dv : ℝ) / 2 ^ 128 := by
    rw [le_div_iff₀ (by positivity)]
    have : ((2 ^ 123 : ℕ) : ℝ) ≤ Dv := by exact_mod_cast hD1
    push_cast at this; linarith only [this]
  have hk : (0 : ℤ) ≤ ((ip - 2048 : ℕ) : ℤ) := by positivity
  have hc : c = (Dv : ℝ) / 2 ^ 128 * 2 ^ (((ip - 2048 : ℕ) : ℤ)) := by
    rw [hcd, show ((ip : ℤ) - 2048 - 128) = ((ip - 2048 : ℕ) : ℤ) - 128 by push_cast [hip1]; ring,
      zpow_sub₀ (by norm_num)]
    norm_num; field_simp
  have hE0 : 0 < (2 : ℝ) ^ X := Mathri.Real.two_rpow_pos X
  have hs0 : 0 ≤ s := by rw [hsd]; linarith only [hX2]
  have hEhi := two_rpow_hi hX1
  have hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 53) := by
    have := (abs_le.1 herr).2
    have hs1 : s ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by rw [hsd]; linarith only [hEhi]
    have hz : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (1024 : ℤ) = K at hs1 hz ⊢
    linarith only [this, hs1, hs0, hz]
  obtain ⟨fr, vr⟩ := Mathri.Sinh.shCR_scaleRN flb vlb hT1 hk hc hc1
  rw [Mathri.Sinh.shAccB_word _ _ (Mathri.Atan.arcOut_lt hV1 hV2 false)] at fr vr
  have hw : emAccPW D Y = (Mathri.Atan.arcOut (Dv * 2 ^ 62) false + (ip - 2048) * 2 ^ 52) % 2 ^ 64 :=
    rfl
  rw [hw]
  exact ⟨fr, by rw [vr]; exact round_eq_of_tmd64 (by positivity) htmd herr⟩

end Mathri.Expm1
