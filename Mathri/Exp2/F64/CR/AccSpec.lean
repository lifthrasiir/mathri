/-
**The accurate path of the correctly rounded binary64 `exp2` rounds right** (axiom
`Mathri.TMD.exp2_tmd`): on a finite `x` with `-1075 < x < 1024` and `|x| ≥ 2^-56`, `a64Acc D w` is
the word of `RN(2^x)`, given data `D` that passes `A64DataOK`.

With `Y = (x + 2048)·2^128` (`a64Red_spec`), `ie = ⌊x⌋` and `f = x - ie`, the kernel gives
`N = 2^128 + R` within 11 units below `2^128·2^f` (`a64Ker_spec`), so `z = N·2^(ie-128)` lies
within `2^-124·2^x` below `2^x`; the output rounds `z` half up on the binary64 grid
(`a64Out_spec`), which is `RN(2^x)` by the axiom (`rn_of_halfUp`). The word cannot overflow: below
`1024` a binary64 is at most `1024 - 2^-43`, and then `R ≤ 2^128 - 2^84`.
-/
import Mathri.Exp2.F64.CR.AccKernel
import Mathri.Exp2.F64.CR.AccRed
import Mathri.Exp2.F64.CR.AccOut

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `2^(-2^-43) ≤ 1 - 2^-45`. -/
theorem two_rpow_m43 : (2 : ℝ) ^ (-(1 / 2 ^ 43 : ℝ)) ≤ 1 - 1 / 2 ^ 45 := by
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := ln2_fixed.1
    push_cast at this
    linarith only [this]
  set a := 1 / 2 ^ 43 * Real.log 2 with ha
  have ha1 : 1 / 2 ^ 44 ≤ a := by rw [ha]; linarith only [hl]
  rw [Mathri.Real.two_rpow_eq, show -(1 / 2 ^ 43 : ℝ) * Real.log 2 = -a by rw [ha]; ring, Real.exp_neg,
    inv_le_comm₀ (Real.exp_pos a) (by norm_num)]
  have hE := Real.add_one_le_exp a
  have hc : ((1 : ℝ) - 1 / 2 ^ 45)⁻¹ ≤ 1 + 1 / 2 ^ 44 := by norm_num
  linarith only [hE, hc, ha1]

/-- A binary64 in `[512, 1024)` is at most `1024 - 2^-43`. -/
theorem le_1024 {x : Binary64} (hx : Fin64 x) (h1 : 512 ≤ val x) (h2 : val x < 1024) :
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

/-- **No overflow**: at `ie = 1023`, `2^128 + R ≤ 2^128·2^f` leaves `R + 2^75 < 2^128`. -/
theorem a64_no_overflow {x : Binary64} (hx : Fin64 x) (hhi : val x < 1024) {f : ℝ} {R : ℕ}
    (hxf : val x = 1023 + f) (hf0 : 0 ≤ f) (hK2 : 2 ^ 128 + (R : ℝ) ≤ 2 ^ 128 * 2 ^ f) :
    R + 2 ^ 75 < 2 ^ 128 := by
  have hx2 := le_1024 hx (by linarith only [hxf, hf0]) hhi
  have hfle : f ≤ 1 + -(1 / 2 ^ 43) := by linarith only [hx2, hxf]
  have hPle : (2 : ℝ) ^ f ≤ 2 * (1 - 1 / 2 ^ 45) := by
    calc (2 : ℝ) ^ f ≤ (2 : ℝ) ^ ((1 : ℝ) + -(1 / 2 ^ 43)) := Mathri.Real.two_rpow_le hfle
      _ = 2 * 2 ^ (-(1 / 2 ^ 43 : ℝ)) := by rw [Mathri.Real.two_rpow_add, Real.rpow_one]
      _ ≤ 2 * (1 - 1 / 2 ^ 45) := mul_le_mul_of_nonneg_left two_rpow_m43 (by norm_num)
  have h1 : (2 : ℝ) ^ 128 * 2 ^ f ≤ 2 ^ 128 * (2 * (1 - 1 / 2 ^ 45)) :=
    mul_le_mul_of_nonneg_left hPle (by positivity)
  have : (R : ℝ) + 2 ^ 75 < 2 ^ 128 := by norm_num at h1 ⊢; linarith only [h1, hK2]
  exact_mod_cast this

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
  obtain ⟨hK1, hK2⟩ := a64Ker_spec hD (ExecFloat.Binary.toNatBits x)
  have htmd := Mathri.TMD.exp2_tmd x hx hlo hhi htiny
  unfold Mathri.TMD.exp2B at htmd
  have hacc : a64Acc D (ExecFloat.Binary.toNatBits x) =
      a64Out (a64Ker D (ExecFloat.Binary.toNatBits x)).1 (a64Ker D (ExecFloat.Binary.toNatBits x)).2 := rfl
  have hie : (a64Ker D (ExecFloat.Binary.toNatBits x)).2 = a64Red (ExecFloat.Binary.toNatBits x) / 2 ^ 128 := rfl
  rw [hacc]
  set Y := a64Red (ExecFloat.Binary.toNatBits x)
  set R := (a64Ker D (ExecFloat.Binary.toNatBits x)).1
  set ie' := (a64Ker D (ExecFloat.Binary.toNatBits x)).2
  set f : ℝ := ((Y % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128 with hf
  -- `x = ie + f`, `0 ≤ f < 1`
  have hYd : (Y : ℝ) = (ie' : ℝ) * 2 ^ 128 + (Y % 2 ^ 128 : ℕ) := by
    rw [hie]; exact_mod_cast (Nat.div_add_mod' Y (2 ^ 128)).symm
  have hS : (0 : ℝ) < 2 ^ 128 := by positivity
  have hf0 : 0 ≤ f := by positivity
  have hf1 : f < 1 := by
    rw [hf, div_lt_one hS]
    exact_mod_cast Nat.mod_lt Y (by positivity)
  set ie : ℤ := (ie' : ℤ) - 2048 with hiedef
  have hxf : val x = (ie : ℝ) + f := by
    have : val x * 2 ^ 128 = ((ie' : ℝ) - 2048) * 2 ^ 128 + f * 2 ^ 128 := by
      rw [hf, div_mul_cancel₀ _ hS.ne']; linarith only [hY, hYd]
    have h2 := mul_right_cancel₀ hS.ne' (this.trans (add_mul _ _ _).symm)
    rw [h2, hiedef]; push_cast; ring
  set P := (2 : ℝ) ^ f with hP
  have hP1 : 1 ≤ P := by
    have := Mathri.Real.two_rpow_le hf0; rwa [Real.rpow_zero] at this
  have hP2 : P < 2 := by
    have := Mathri.Real.two_rpow_lt hf1; rwa [Real.rpow_one] at this
  set c : ℝ := (2 : ℝ) ^ (ie - 128) with hc
  have hc0 : 0 < c := by positivity
  have hie2c : (2 : ℝ) ^ ie = 2 ^ 128 * c := by
    rw [hc, show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hs : (2 : ℝ) ^ val x = 2 ^ 128 * c * P := by
    rw [hxf, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hie2c]
  set s := (2 : ℝ) ^ val x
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
    rw [hie1023] at hxf
    exact a64_no_overflow hx hhi hxf hf0 hK2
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
    calc (N : ℝ) * c ≤ (2 ^ 128 * P) * c := mul_le_mul_of_nonneg_right (by rw [hNr]; exact hK2) hc0.le
      _ = 2 ^ 128 * c * P := by ring
  have hz1 : s - s / 2 ^ 124 ≤ (N : ℝ) * c := by
    have h1 : (2 ^ 128 * P - 11) * c ≤ (N : ℝ) * c := mul_le_mul_of_nonneg_right (by rw [hNr]; linarith only [hK1]) hc0.le
    have h2 : s / 2 ^ 124 = 16 * c * P := by rw [hs]; ring
    have hcP : c ≤ c * P := le_mul_of_one_le_right hc0.le hP1
    have e1 : (2 ^ 128 * P - 11) * c = 2 ^ 128 * (c * P) - 11 * c := by ring
    have e2 : s = 2 ^ 128 * (c * P) := by rw [hs]; ring
    rw [h2]
    linarith only [h1, hcP, e1, e2, hc0]
  symm
  refine rn_of_halfUp (N := N) (k := k) (s := s) (by positivity) hk1 (by rwa [← hNc]) (by rwa [← hNc]) rfl
    hQ53 he ?_ ?_ htmd
  · rcases hcase with h | h
    · right
      rw [← hNc, h, show ie' - (2048 : ℤ) - 52 + 52 = ie by rw [hiedef]; ring, hie2c, hNr]
      have : (2 : ℝ) ^ 128 ≤ 2 ^ 128 + R := by linarith only [show (0 : ℝ) ≤ R by positivity]
      exact mul_le_mul_of_nonneg_right this hc0.le
    · exact Or.inl h.1
  · have hsl : s < 2 * 2 ^ ie := by
      rw [hs, hie2c]
      have := mul_lt_mul_of_pos_left hP2 (show (0 : ℝ) < 2 ^ 128 * c by positivity)
      linarith only [this]
    rcases hcase with h | h
    · rw [h, show ie' - (2048 : ℤ) - 52 + 53 = ie + 1 by rw [hiedef]; ring, zpow_add_one₀ (by norm_num)]
      linarith only [hsl]
    · rw [h.1]
      have : (2 : ℝ) * 2 ^ ie ≤ 2 ^ (-1074 + 53 : ℤ) := by
        rw [← zpow_one_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by rw [hiedef]; omega)
      linarith only [hsl, this]

end Mathri.Exp2
