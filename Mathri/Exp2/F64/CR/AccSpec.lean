/-
**The accurate path of the correctly rounded binary64 `exp2` rounds right** (axiom
`Mathri.TMD.exp2_tmd`): on a finite `x` with `-1075 < x < 1024` and `|x| ≥ 2^-56`, `a64Acc D w` is
the word of `RN(2^x)`, given data `D` that passes `A64DataOK`.

It is proved for any `Y` at most `2` below `(X + 2048)·2^128` (`a64AccY_spec`), as the binary64
`exp` needs: there `Y` is computed from `x/log 2` (`Mathri.Exp.ae64Red`); here it is exactly
`(x + 2048)·2^128` (`a64Red_spec`). With `ie = ⌊Y/2^128⌋ - 2048` and `f = (Y mod 2^128)/2^128`,
`X = ie + f + ε` with `0 ≤ ε ≤ 2^-127`. The kernel gives `N = 2^128 + R` within 11 units below
`2^128·2^f` (`a64KerY_spec`), so `z = N·2^(ie-128)` lies within `2^-124·2^X` below `2^X`; the output
rounds `z` half up on the binary64 grid (`a64Out_spec`), which is `RN(2^X)` by the axiom
(`rn_of_halfUp`; `2^X` may pass `2^(ie+1)` by `ε`). The word cannot overflow: with
`X ≤ 1024 - 2^-45`, `R ≤ 2^128 - 2^81`.
-/
module

public import Mathri.Exp2.F64.CR.AccKernel
import Mathri.Exp2.F64.CR.AccRed
import Mathri.Exp2.F64.CR.AccOut
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `2^(-2^-45) ≤ 1 - 2^-47`. -/
private theorem two_rpow_m45 : (2 : ℝ) ^ (-(1 / 2 ^ 45 : ℝ)) ≤ 1 - 1 / 2 ^ 47 := by
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := ln2_fixed.1
    push_cast at this
    linarith only [this]
  set a := 1 / 2 ^ 45 * Real.log 2 with ha
  have ha1 : 1 / 2 ^ 46 ≤ a := by rw [ha]; linarith only [hl]
  rw [Mathri.Real.two_rpow_eq, show -(1 / 2 ^ 45 : ℝ) * Real.log 2 = -a by rw [ha]; ring, Real.exp_neg,
    inv_le_comm₀ (Real.exp_pos a) (by norm_num)]
  have hE := Real.add_one_le_exp a
  have hc : ((1 : ℝ) - 1 / 2 ^ 47)⁻¹ ≤ 1 + 1 / 2 ^ 46 := by norm_num
  linarith only [hE, hc, ha1]

/-- `2^ε ≤ 1 + 2^-126` for `0 ≤ ε ≤ 2^-127`. -/
theorem two_rpow_eps {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2 ^ 127) : (2 : ℝ) ^ ε ≤ 1 + 1 / 2 ^ 126 := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith only [this]
  have ha : |ε * Real.log 2| ≤ ε := by
    rw [abs_of_nonneg (mul_nonneg h0 hl0.le)]; exact mul_le_of_le_one_right h0 hl1.le
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (x := ε * Real.log 2) (by linarith only [ha, h1])
  have := (abs_le.1 this).2
  linarith only [this, ha, h1]

/-- A binary64 in `[512, 1024)` is at most `1024 - 2^-43`. -/
private theorem le_1024 {x : Binary64} (hx : Fin64 x) (h1 : 512 ≤ val x) (h2 : val x < 1024) :
    val x ≤ 1024 - 1 / 2 ^ 43 := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) 9 (by
    rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [show (9 : ℤ) - 52 = -43 by norm_num] at hn
  have hc : (2 : ℝ) ^ (-43 : ℤ) = 1 / 2 ^ 43 := by norm_num
  rw [hc] at hn
  have hn1 : (n : ℝ) < 2 ^ 53 := by
    have : (n : ℝ) * (1 / 2 ^ 43) < 1024 := by rw [← hn]; exact h2
    rw [mul_one_div, div_lt_iff₀ (by positivity)] at this
    linarith only [this]
  have hn2 : n ≤ 2 ^ 53 - 1 := by
    have : n < 2 ^ 53 := by exact_mod_cast hn1
    omega
  have hn3 : (n : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast hn2
  rw [hn, mul_one_div, div_le_iff₀ (by positivity)]
  linarith only [hn3]

/-- **No overflow**: at `ie = 1023`, `2^128 + R ≤ 2^128·2^f` with `f ≤ 1 - 2^-45` leaves
`R + 2^75 < 2^128`. -/
private theorem a64_no_overflow {f : ℝ} {R : ℕ} (hf : f ≤ 1 - 1 / 2 ^ 45)
    (hK2 : 2 ^ 128 + (R : ℝ) ≤ 2 ^ 128 * 2 ^ f) :
    R + 2 ^ 75 < 2 ^ 128 := by
  have hPle : (2 : ℝ) ^ f ≤ 2 * (1 - 1 / 2 ^ 47) := by
    calc (2 : ℝ) ^ f ≤ (2 : ℝ) ^ ((1 : ℝ) + -(1 / 2 ^ 45)) := Mathri.Real.two_rpow_le (by linarith only [hf])
      _ = 2 * 2 ^ (-(1 / 2 ^ 45 : ℝ)) := by rw [Mathri.Real.two_rpow_add, Real.rpow_one]
      _ ≤ 2 * (1 - 1 / 2 ^ 47) := mul_le_mul_of_nonneg_left two_rpow_m45 (by norm_num)
  have h1 : (2 : ℝ) ^ 128 * 2 ^ f ≤ 2 ^ 128 * (2 * (1 - 1 / 2 ^ 47)) :=
    mul_le_mul_of_nonneg_left hPle (by positivity)
  have : (R : ℝ) + 2 ^ 75 < 2 ^ 128 := by norm_num at h1 ⊢; linarith only [h1, hK2]
  exact_mod_cast this

/-- **The accurate path on any `Y`**: if `Y` lies at most `2` below `(X + 2048)·2^128`, with
`ie' = ⌊Y/2^128⌋` in `[973, 3071]` and `X ≤ 1024 - 2^-45`, and `2^X ± 2^-118·2^X` round the same
way, the word `a64AccY D Y` is finite and holds `RN(2^X)`. -/
theorem a64AccY_spec {D : A64Data} (hD : A64DataOK D = true) {Y : ℕ} {X : ℝ}
    (hY1 : (Y : ℝ) ≤ (X + 2048) * 2 ^ 128) (hY2 : (X + 2048) * 2 ^ 128 ≤ (Y : ℝ) + 2)
    (hie1 : 973 ≤ Y / 2 ^ 128) (hie2 : Y / 2 ^ 128 ≤ 3071) (hhi : X ≤ 1024 - 1 / 2 ^ 45)
    (htmd : Model.roundAt fmt ((2 : ℝ) ^ X - (2 : ℝ) ^ X / 2 ^ 118) =
      Model.roundAt fmt ((2 : ℝ) ^ X + (2 : ℝ) ^ X / 2 ^ 118)) :
    a64AccY D Y < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (a64AccY D Y) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (a64AccY D Y) : Binary64) = Model.roundAt fmt ((2 : ℝ) ^ X) := by
  obtain ⟨hK1, hK2⟩ := a64KerY_spec hD Y
  unfold a64AccY
  set R := (a64KerY D Y).1
  set ie' := Y / 2 ^ 128
  set f : ℝ := ((Y % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128 with hf
  -- `X = ie + f + ε`, `0 ≤ f < 1`, `0 ≤ ε ≤ 2^-127`
  have hYd : (Y : ℝ) = (ie' : ℝ) * 2 ^ 128 + (Y % 2 ^ 128 : ℕ) := by
    exact_mod_cast (Nat.div_add_mod' Y (2 ^ 128)).symm
  have hS : (0 : ℝ) < 2 ^ 128 := by positivity
  have hf0 : 0 ≤ f := by positivity
  have hf1 : f < 1 := by
    rw [hf, div_lt_one hS]
    exact_mod_cast Nat.mod_lt Y (by positivity)
  set ie : ℤ := (ie' : ℤ) - 2048 with hiedef
  set ε : ℝ := X - ie - f with hεd
  have hε : ε * 2 ^ 128 = (X + 2048) * 2 ^ 128 - Y := by
    rw [hεd, hYd, hf, hiedef]; push_cast; field_simp; ring
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ ε * 2 ^ 128 := by rw [hε]; linarith only [hY1]
    exact nonneg_of_mul_nonneg_left this hS
  have hε1 : ε ≤ 1 / 2 ^ 127 := by
    have : ε * 2 ^ 128 ≤ 2 := by rw [hε]; linarith only [hY2]
    rw [show (1 : ℝ) / 2 ^ 127 = 2 / 2 ^ 128 by norm_num, le_div_iff₀ hS]; exact this
  have hxf : X = (ie : ℝ) + f + ε := by rw [hεd]; ring
  set P := (2 : ℝ) ^ f with hP
  have hP1 : 1 ≤ P := by
    have := Mathri.Real.two_rpow_le hf0; rwa [Real.rpow_zero] at this
  have hP2 : P < 2 := by
    have := Mathri.Real.two_rpow_lt hf1; rwa [Real.rpow_one] at this
  set Qe := (2 : ℝ) ^ ε with hQe
  have hQ1 : 1 ≤ Qe := by
    have := Mathri.Real.two_rpow_le hε0; rwa [Real.rpow_zero] at this
  have hQ2 : Qe ≤ 1 + 1 / 2 ^ 126 := two_rpow_eps hε0 hε1
  set c : ℝ := (2 : ℝ) ^ (ie - 128) with hc
  have hc0 : 0 < c := by positivity
  have hie2c : (2 : ℝ) ^ ie = 2 ^ 128 * c := by
    rw [hc, show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hs : (2 : ℝ) ^ X = 2 ^ 128 * c * P * Qe := by
    rw [hxf, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hie2c]
  set s := (2 : ℝ) ^ X
  have hcP : 0 < c * P := by positivity
  -- `R < 2^128`
  have hR : R < 2 ^ 128 := by
    have : (R : ℝ) < 2 ^ 128 := by
      have := mul_lt_mul_of_pos_left hP2 hS
      linarith only [this, hK2]
    exact_mod_cast this
  -- no overflow at `ie = 1023`
  have h3 : ie' = 3071 → R + 2 ^ 75 < 2 ^ 128 := by
    intro h
    have hie1023 : (ie : ℝ) = 1023 := by rw [hiedef, h]; norm_num
    exact a64_no_overflow (by linarith only [hxf, hie1023, hε0, hhi]) hK2
  obtain ⟨hw64, hfin, hval, hk1, hQ53, he, hcase⟩ := a64Out_spec hR hie1 hie2 h3
  refine ⟨hw64, hfin, ?_⟩
  rw [hval]
  set k : ℕ := if 1026 ≤ ie' then 76 else 1102 - ie'
  have hek : (k : ℤ) + ((ie' : ℤ) - 2048) - 128 - k = ie - 128 := by rw [hiedef]; ring
  set N := 2 ^ 128 + R with hN
  have hNc : (N : ℝ) * c = (N : ℝ) * 2 ^ ((k : ℤ) + ((ie' : ℤ) - 2048) - 128 - k) := by rw [hek]
  have hNr : (N : ℝ) = 2 ^ 128 + R := by rw [hN]; push_cast; ring
  have hz2 : (N : ℝ) * c ≤ s := by
    rw [hs]
    have h1 : (N : ℝ) * c ≤ (2 ^ 128 * P) * c := mul_le_mul_of_nonneg_right (by rw [hNr]; exact hK2) hc0.le
    have h2 : 2 ^ 128 * c * P ≤ 2 ^ 128 * c * P * Qe :=
      le_mul_of_one_le_right (by positivity) hQ1
    linarith only [h1, h2]
  have hz1 : s - s / 2 ^ 124 ≤ (N : ℝ) * c := by
    have h1 : (2 ^ 128 * P - 11) * c ≤ (N : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by rw [hNr]; linarith only [hK1]) hc0.le
    have h2 : s ≤ 2 ^ 128 * (c * P) + 4 * (c * P) := by
      rw [hs]
      have := mul_le_mul_of_nonneg_left hQ2 (show (0 : ℝ) ≤ 2 ^ 128 * c * P by positivity)
      linarith only [this]
    have h3 : 16 * (c * P) ≤ s / 2 ^ 124 := by
      rw [hs, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hQ1 (show (0 : ℝ) ≤ 2 ^ 128 * c * P by positivity)
      linarith only [this]
    have hcP1 : c ≤ c * P := le_mul_of_one_le_right hc0.le hP1
    have e1 : (2 ^ 128 * P - 11) * c = 2 ^ 128 * (c * P) - 11 * c := by ring
    linarith only [h1, h2, h3, hcP1, e1, hc0]
  have hsl : s < 4 * 2 ^ ie := by
    rw [hs, hie2c]
    have h1 : 2 ^ 128 * c * P * Qe ≤ 2 ^ 128 * c * P * (1 + 1 / 2 ^ 126) :=
      mul_le_mul_of_nonneg_left hQ2 (by positivity)
    have h2 := mul_lt_mul_of_pos_left hP2 (show (0 : ℝ) < 2 ^ 128 * c by positivity)
    nlinarith only [h1, h2, hcP]
  symm
  refine rn_of_halfUp (N := N) (k := k) (s := s) (by positivity) hk1 (by rwa [← hNc]) (by rwa [← hNc]) rfl
    hQ53 he ?_ ?_ htmd
  · rcases hcase with h | h
    · right
      rw [← hNc, h, show ie' - (2048 : ℤ) - 52 + 52 = ie by rw [hiedef]; ring, hie2c, hNr]
      have : (2 : ℝ) ^ 128 ≤ 2 ^ 128 + R := by linarith only [show (0 : ℝ) ≤ R by positivity]
      exact mul_le_mul_of_nonneg_right this hc0.le
    · exact Or.inl h.1
  · rcases hcase with h | h
    · rw [h, show ie' - (2048 : ℤ) - 52 + 54 = ie + 2 by rw [hiedef]; ring, zpow_add₀ (by norm_num)]
      norm_num
      linarith only [hsl]
    · rw [h.1]
      have : (4 : ℝ) * 2 ^ ie ≤ 2 ^ (-1074 + 54 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by rw [hiedef]; omega)
      linarith only [hsl, this]

/-- **The accurate path**: the word `a64Acc D w` of a finite `x` with `-1075 < x < 1024` and
`|x| ≥ 2^-56` is finite and holds `RN(2^x)`. -/
theorem a64Acc_spec {D : A64Data} (hD : A64DataOK D = true) {x : Binary64} (hx : Fin64 x)
    (hlo : -1075 < val x) (hhi : val x < 1024) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    a64Acc D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (a64Acc D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (a64Acc D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt ((2 : ℝ) ^ val x) := by
  obtain ⟨-, -, hY⟩ := a64Red_spec hx hlo hhi htiny
  obtain ⟨-, -, hie1, hie2⟩ := a64_domain (D := D) hx hlo hhi htiny
  have htmd := Mathri.TMD.exp2_tmd x hx hlo hhi htiny
  unfold Mathri.TMD.exp2B at htmd
  have hhi' : val x ≤ 1024 - 1 / 2 ^ 45 := by
    rcases le_or_gt 512 (val x) with h | h
    · have := le_1024 hx h hhi; linarith only [this]
    · linarith only [h]
  exact a64AccY_spec hD (le_of_eq hY) (by rw [hY]; linarith only) hie1 hie2 hhi' htmd

end Mathri.Exp2
