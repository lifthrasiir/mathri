/-
The FMA-free programs of `Mathri.Pi.F64.AnyMode.NoFma.Fn` in every directed mode: the `…NfF` are
faithful, with the signed zeros and poles (`sinpiNfF_spec`, …), and the `…NfCR` are NaN or the value
rounded in the mode (`sinpiNfCR_spec`, …). Neither rests on a TMD axiom: below `2^-60` the rounded
`sinpi` and `tanpi` prove their test on the double-double `π·x·2^560`.
-/
module

public import Mathri.Pi.F64.AnyMode.NoFma.Fn
public import Mathri.Pi.F64.AnyMode.Prom
public import Mathri.Pi.F64.AnyMode.NoFma.Tiny
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.ModeZiv
import Mathri.F64.Sign
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The reduction of the huge arguments -/

private theorem pnf_mask (w : BitVec 64) (s : ℕ) (hs : s < 64) :
    (w &&& (0xffffffffffffffff#64 <<< s)).toNat = w.toNat / 2 ^ s * 2 ^ s := by
  have e : w &&& (0xffffffffffffffff#64 <<< s) = (w >>> s) <<< s := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    rw [show (0xffffffffffffffff#64) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]
    by_cases h : i < s
    · simp [h]
    · simp [h, hi, Nat.add_sub_cancel' (Nat.le_of_not_lt h), show i - s < 64 by omega]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  exact (Nat.div_mul_le_self _ _).trans_lt w.isLt

/-- What the programs need of `x` mod 2. -/
private theorem piArg_huge (m : Mode) {x : Binary64} (hx : Fin64 x) (h : ¬ alt64Cond wAnPiHi x) :
    Fin64 (piArg m x) ∧ (∃ j : ℤ, val x = val (piArg m x) + 2 * j) ∧ |val (piArg m x)| < 2 ∧
      (val (piArg m x) = 0 ∨ 1 / 2 ^ 60 ≤ |val (piArg m x)|) := by
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hw : w < 2 ^ 64 := toNatBits_lt64 x
  have hfw := (fin_iff_word64 x).1 hx
  rw [← hwd] at hfw
  have hax : (piAx x).toNat = w % 2 ^ 63 := word64_abs_toNat _
  have hlo : 1050 * 2 ^ 52 ≤ w % 2 ^ 63 := by
    unfold alt64Cond at h
    rw [word64_abs_toNat, show wAnPiHi.toNat = 1050 * 2 ^ 52 from rfl] at h
    omega
  set E := w / 2 ^ 52 % 2048 with hE
  set F := w % 2 ^ 52 with hF
  have hE1 : 1050 ≤ E := by omega
  have hE2 : E < 2047 := by omega
  have hFb : F < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  set s := if E < 1076 then 1076 - E else 0 with hsd
  have hs : s ≤ 26 := by rw [hsd]; split_ifs <;> omega
  have hsv : (piArgS (piAx x)).toNat % 64 = s := by
    unfold piArgS
    rw [hax, show wPiNfAll.toNat = 1076 * 2 ^ 52 from rfl, hsd]
    have hEa : w % 2 ^ 63 / 2 ^ 52 = E := by omega
    by_cases hc : w % 2 ^ 63 < 1076 * 2 ^ 52
    · have hc' : E < 1076 := by omega
      rw [ite_eq_left hc, ite_eq_left hc', BitVec.toNat_sub, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, hax, hEa, BitVec.toNat_ofNat]
      omega
    · have hc' : ¬ E < 1076 := by omega
      rw [ite_eq_right hc, ite_eq_right hc']
      rfl
  have hz : (piArgHi x).toNat = w / 2 ^ s * 2 ^ s := by
    unfold piArgHi
    rw [hsv, pnf_mask _ _ (by omega), BitVec.toNat_ofNat, ← hwd, Nat.mod_eq_of_lt hw]
  set sg := decide (w / 2 ^ 63 = 1) with hsg
  set G := F / 2 ^ s * 2 ^ s with hG
  have hGF : G ≤ F := Nat.div_mul_le_self _ _
  have hsplit : w = (if sg then 2 ^ 63 else 0) + E * 2 ^ 52 + F := by
    have : (if sg then 2 ^ 63 else 0) = w / 2 ^ 63 * 2 ^ 63 := by
      rw [hsg]
      rcases (show w / 2 ^ 63 = 0 ∨ w / 2 ^ 63 = 1 by omega) with h | h <;> rw [h] <;> rfl
    omega
  have hzw : w / 2 ^ s * 2 ^ s = (if sg then 2 ^ 63 else 0) + E * 2 ^ 52 + G := by
    obtain ⟨c, hc⟩ : 2 ^ s ∣ (if sg then 2 ^ 63 else 0) + E * 2 ^ 52 := by
      refine dvd_add ?_ (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _)
      split_ifs
      · exact pow_dvd_pow 2 (by omega)
      · exact dvd_zero _
    rw [hsplit, hc, Nat.mul_add_div (by positivity), add_mul, hG, mul_comm c]
  have vx : val x = (if sg then -1 else 1) * ((2 ^ 52 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    have := (val_ofNatBits_normal sg E F (by omega) hE2 hFb).2
    rwa [← hsplit, hwd, ExecFloat.Binary.ofNatBits_toNatBits] at this
  obtain ⟨fz, vz⟩ := val_ofNatBits_normal sg E G (by omega) hE2 (hGF.trans_lt hFb)
  rw [← hzw, ← hz] at fz vz
  set z : Binary64 := ExecFloat.Binary.ofNatBits (piArgHi x).toNat with hzd
  set σ : ℤ := if sg then -1 else 1 with hσ
  have hσr : (if sg then (-1 : ℝ) else 1) = (σ : ℝ) := by rw [hσ]; split_ifs <;> norm_num
  have hσa : |σ| = 1 := by rw [hσ]; split_ifs <;> rfl
  have eR : F = F % 2 ^ s + G := by rw [hG, mul_comm]; exact (Nat.mod_add_div F (2 ^ s)).symm
  have hr : F % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
  have hRF : F % 2 ^ s ≤ F := Nat.mod_le _ _
  have hs0 : ¬ E < 1076 → F % 2 ^ s = 0 := fun hc => by
    rw [hsd, ite_eq_right hc, pow_zero, Nat.mod_one]
  generalize F % 2 ^ s = R at eR hr hRF hs0
  have hD : val x - val z = ((σ * ((R : ℕ) : ℤ) : ℤ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    have er : (F : ℝ) = (R : ℝ) + (G : ℝ) := by exact_mod_cast eR
    rw [vx, vz, hσr]
    push_cast at er ⊢
    linear_combination ((σ : ℝ) * 2 ^ ((E : ℤ) - 1075)) * er
  have hr53 : R < 2 ^ 53 := hRF.trans_lt (hFb.trans (by norm_num))
  have gD : OnGrid (val x - val z) := by
    rw [hD]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_mul, hσa, one_mul, Nat.abs_cast]
    exact_mod_cast hr53
  have Da : |val x - val z| = ((R : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    rw [hD, abs_mul, abs_of_pos (two_zpow_pos ((E : ℤ) - 1075))]
    push_cast
    rw [abs_mul, show |(σ : ℝ)| = 1 by exact_mod_cast hσa, one_mul,
      abs_of_nonneg (by positivity)]
  have D2 : |val x - val z| < 2 := by
    rw [Da]
    by_cases hc : E < 1076
    · have hse : s = 1076 - E := by rw [hsd, ite_eq_left hc]
      have h1 : ((R : ℕ) : ℝ) < (2 : ℝ) ^ (s : ℤ) := by
        rw [zpow_natCast]; exact_mod_cast hr
      have := mul_lt_mul_of_pos_right h1 (two_zpow_pos ((E : ℤ) - 1075))
      rwa [← zpow_add₀ (by norm_num), show (s : ℤ) + ((E : ℤ) - 1075) = 1 by omega,
        zpow_one] at this
    · rw [hs0 hc]; simp
  have big : |val x - val z| ≤ 2 ^ (1023 : ℤ) :=
    D2.le.trans (by
      simpa using zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show (1 : ℤ) ≤ 1023 by norm_num))
  have ey : piArg m x = ExecFloat.Binary.sub x z m := by
    unfold piArg; rw [ite_eq_right h, ← hzd]
  have nz : Fin64 (-z) := neg_fin fz
  obtain ⟨fy, vy⟩ := subM_spec m hx fz big
  rw [roundAtM_of_onGrid m gD] at vy
  rw [ey]
  have even : ∃ j : ℤ, val z = 2 * j := by
    by_cases hc : E < 1076
    · have hse : s = 1076 - E := by rw [hsd, ite_eq_left hc]
      obtain ⟨c, hc2⟩ : 2 ^ s ∣ 2 ^ 52 + G := by
        refine dvd_add (pow_dvd_pow 2 (by omega)) ?_
        rw [hG]; exact dvd_mul_left _ _
      refine ⟨σ * c, ?_⟩
      have er : ((2 ^ 52 + G : ℕ) : ℝ) = (2 : ℝ) ^ (s : ℤ) * c := by
        rw [zpow_natCast]; exact_mod_cast hc2
      have p : (2 : ℝ) ^ (s : ℤ) * 2 ^ ((E : ℤ) - 1075) = 2 := by
        rw [← zpow_add₀ (by norm_num), show (s : ℤ) + ((E : ℤ) - 1075) = 1 by omega, zpow_one]
      rw [vz, hσr, er]
      push_cast
      linear_combination ((σ : ℝ) * c) * p
    · refine ⟨σ * (2 ^ 52 + G : ℕ) * 2 ^ (E - 1076), ?_⟩
      have p : (2 : ℝ) ^ ((E : ℤ) - 1075) = 2 * 2 ^ (E - 1076) := by
        rw [show (E : ℤ) - 1075 = ((E - 1076 : ℕ) : ℤ) + 1 by omega, zpow_add_one₀ (by norm_num),
          zpow_natCast, mul_comm]
      rw [vz, hσr, p]
      push_cast
      ring
  obtain ⟨j, hj⟩ := even
  refine ⟨fy, ⟨j, by rw [vy, ← hj]; ring⟩, by rw [vy]; exact D2, ?_⟩
  rw [vy, Da]
  rcases Nat.eq_zero_or_pos (R) with h0 | h0
  · left
    exact abs_eq_zero.1 (by rw [Da, h0, Nat.cast_zero, zero_mul])
  · right
    have h1 : (1 : ℝ) ≤ ((R : ℕ) : ℝ) := by exact_mod_cast h0
    have h2 : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact h2.trans (le_mul_of_one_le_left (two_zpow_pos _).le h1)

/-- **`x` mod 2** from `2^-60`: the value the reduction takes, with `x`'s values of `sin`, `cos`
and `tan`. -/
theorem piArg_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) :
    Fin64 (piArg m x) ∧ (∃ j : ℤ, val x = val (piArg m x) + 2 * j) ∧ |val (piArg m x)| < 2 ^ 27 ∧
      (val (piArg m x) = 0 ∨ 1 / 2 ^ 60 ≤ |val (piArg m x)|) := by
  by_cases h : alt64Cond wAnPiHi x
  · have e : piArg m x = x := by unfold piArg; exact ite_eq_left h
    rw [e]
    exact ⟨hx, ⟨0, by simp⟩, (piHi_cond h).2, .inr hlo⟩
  · obtain ⟨a, b, c, d⟩ := piArg_huge m hx h
    exact ⟨a, b, c.trans (by norm_num), d⟩

/-! ## The exact points -/

private theorem pnf_and31 {k : BitVec 32} {K : ℤ} (hK : (k.toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32) :
    k &&& 31#32 = 0#32 ↔ K % 32 = 0 := by
  have h : (k &&& 31#32).toNat = k.toNat % 32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  rw [← BitVec.toNat_inj, h, show (0#32).toNat = 0 from rfl]; omega

/-- The test of the multiples of `1/4`, and `k` there. -/
private theorem pnf_quarter (m : Mode) {y : Binary64} (hy : Fin64 y)
    (hlo : val y = 0 ∨ 1 / 2 ^ 60 ≤ |val y|) (hhi : |val y| < 2 ^ 27) :
    (piNfEx m 31#32 0#32 y ↔ ∃ j : ℤ, val y = j / 4) ∧
    (∀ j : ℤ, val y = j / 4 →
      ((piAnyRed m false y).1.toNat : ℤ) % 2 ^ 32 = 32 * j % 2 ^ 32) := by
  obtain ⟨K, r, rl, hK, ex, hr, f0, h0, -, -, -, -, -, -⟩ := pi_red m false hy hlo hhi
  have grid : ∀ j : ℤ, val y = j / 4 → r = 0 ∧ K = 32 * j := fun j hj =>
    pi_grid ex hr (j := 32 * j) (by rw [hj]; push_cast; ring)
  refine ⟨?_, fun j hj => by rw [hK, (grid j hj).2]⟩
  unfold piNfEx
  rw [pi_exW f0, h0, pnf_and31 hK]
  refine ⟨fun ⟨hr0, hm⟩ => ⟨K / 32, ?_⟩, fun ⟨j, hj⟩ => ?_⟩
  · have e : K = K / 32 * 32 := by omega
    rw [ex, hr0, add_zero]
    conv_lhs => rw [e]
    push_cast; ring
  · obtain ⟨h1, h2⟩ := grid j hj
    exact ⟨h1, by omega⟩

/-- The test of the multiples of `1/2`, `k` there, and the two rows elsewhere. -/
private theorem pnf_half (m : Mode) {y : Binary64}
    (hy : Fin64 y) (hlo : val y = 0 ∨ 1 / 2 ^ 60 ≤ |val y|) (hhi : |val y| < 2 ^ 27) :
    (piNfEx m 63#32 0#32 y ↔ ∃ j : ℤ, val y = j / 2) ∧
    (∀ j : ℤ, val y = j / 2 →
      ((piAnyRed m false y).1.toNat : ℤ) % 2 ^ 32 = 64 * j % 2 ^ 32) := by
  -- the test and `k` do not depend on the values: those of `tanpi_near`
  obtain ⟨K, r, rl, hK, ex, hr, f0, h0, -, -, -, -, -, -⟩ := pi_red m false hy hlo hhi
  have grid : ∀ j : ℤ, val y = j / 2 → r = 0 ∧ K = 64 * j := fun j hj =>
    pi_grid ex hr (j := 64 * j) (by rw [hj]; push_cast; ring)
  refine ⟨?_, fun j hj => by rw [hK, (grid j hj).2]⟩
  unfold piNfEx
  have h63 : (piAnyRed m false y).1 &&& 63#32 = 0#32 ↔ K % 64 = 0 := by
    have h : ((piAnyRed m false y).1 &&& 63#32).toNat = (piAnyRed m false y).1.toNat % 64 := by
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
    rw [← BitVec.toNat_inj, h, show (0#32).toNat = 0 from rfl]; omega
  rw [pi_exW f0, h0, h63]
  refine ⟨fun ⟨hr0, hm⟩ => ⟨K / 64, ?_⟩, fun ⟨j, hj⟩ => ?_⟩
  · have e : K = K / 64 * 64 := by omega
    rw [ex, hr0, add_zero]
    conv_lhs => rw [e]
    push_cast; ring
  · obtain ⟨h1, h2⟩ := grid j hj
    exact ⟨h1, by omega⟩

/-! ## The exact values -/

private theorem pnf_bit6 (k : BitVec 32) : k &&& 64#32 = 0#32 ↔ k.toNat / 64 % 2 = 0 := by
  have h64 : (k &&& 64#32).toNat = k.toNat / 64 % 2 * 64 := by
    rw [BitVec.toNat_and]
    change k.toNat &&& 2 ^ 6 = _
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rw [show k.toNat / 64 = k.toNat / 2 ^ 6 by norm_num]
    rcases Nat.mod_two_eq_zero_or_one (k.toNat / 2 ^ 6) with h | h <;> rw [h] <;> rfl
  rw [← BitVec.toNat_inj, h64, show (0#32).toNat = 0 from rfl]; omega

private theorem pnf_bit5 (k : BitVec 32) : k &&& 32#32 = 0#32 ↔ k.toNat / 32 % 2 = 0 := by
  have h32 : (k &&& 32#32).toNat = k.toNat / 32 % 2 * 32 := by
    rw [BitVec.toNat_and]
    change k.toNat &&& 2 ^ 5 = _
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rw [show k.toNat / 32 = k.toNat / 2 ^ 5 by norm_num]
    rcases Nat.mod_two_eq_zero_or_one (k.toNat / 2 ^ 5) with h | h <;> rw [h] <;> rfl
  rw [← BitVec.toNat_inj, h32, show (0#32).toNat = 0 from rfl]; omega

/-- `1` or `-1` by the parity of `b`. -/
private theorem pnf_one (k : BitVec 32) {n s : ℕ} (hs : n + s = 63)
    {b : ℤ} (hb : ((k.toNat / 2 ^ s % 2 : ℕ) : ℤ) = b % 2) :
    Fin64 (ExecFloat.Binary.ofNatBits (piNfOneW k n).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (piNfOneW k n).toNat : Binary64) = (-1) ^ b.natAbs := by
  have hkl := k.isLt
  have hsh : ((k.setWidth 64 <<< n) &&& 0x8000000000000000#64).toNat =
      k.toNat / 2 ^ s % 2 * 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show k.toNat < 2 ^ 64 by omega)]
    change _ &&& (2 ^ 63) = _
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    have e : k.toNat * 2 ^ n % 2 ^ 64 / 2 ^ 63 = k.toNat / 2 ^ s % 2 := by
      have h1 : (2 : ℕ) ^ 64 = 2 ^ (s + 1) * 2 ^ n := by rw [← pow_add]; congr 1; omega
      have h2 : (2 : ℕ) ^ 63 = 2 ^ s * 2 ^ n := by rw [← pow_add]; congr 1; omega
      rw [h1, Nat.mul_mod_mul_right, h2, Nat.mul_div_mul_right _ _ (by positivity),
        pow_succ, Nat.mod_mul_right_div_self]
    rcases Nat.mod_two_eq_zero_or_one (k.toNat / 2 ^ s) with h | h <;> rw [e, h] <;> rfl
  have hw : (piNfOneW k n).toNat = 0x3ff0000000000000 + k.toNat / 2 ^ s % 2 * 2 ^ 63 := by
    unfold piNfOneW
    rw [BitVec.toNat_or, hsh]
    rcases Nat.mod_two_eq_zero_or_one (k.toNat / 2 ^ s) with h | h <;> rw [h] <;> rfl
  have v1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have v2 := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  push_cast at v1 v2
  rw [hw]
  rcases Nat.mod_two_eq_zero_or_one (k.toNat / 2 ^ s) with h | h
  · have : Even b.natAbs := Int.natAbs_even.2 (Int.even_iff.2 (by omega))
    have key : 0x3ff0000000000000 + k.toNat / 2 ^ s % 2 * 2 ^ 63 = 0x3ff0000000000000 := by
      rw [h]; norm_num
    simp only [key, this.neg_one_pow]
    exact v1
  · have : Odd b.natAbs := Int.natAbs_odd.2 (Int.odd_iff.2 (by omega))
    have key : 0x3ff0000000000000 + k.toNat / 2 ^ s % 2 * 2 ^ 63 = 0xbff0000000000000 := by
      rw [h]; norm_num
    simp only [key, this.neg_one_pow]
    exact v2

private theorem pnf_sin_half (j : ℤ) :
    (∀ n : ℤ, j = 2 * n → Real.sin (Real.pi * (j / 2)) = 0) ∧
    (∀ n : ℤ, j = 2 * n + 1 → Real.sin (Real.pi * (j / 2)) = (-1) ^ n.natAbs) ∧
    (∀ n : ℤ, j = 2 * n → Real.cos (Real.pi * (j / 2)) = (-1) ^ n.natAbs) := by
  have np : ∀ n : ℤ, (-1 : ℝ) ^ n = (-1) ^ n.natAbs := fun n => by
    rcases Int.even_or_odd n with h | h
    · rw [h.neg_one_zpow, (Int.natAbs_even.2 h).neg_one_pow]
    · rw [h.neg_one_zpow, (Int.natAbs_odd.2 h).neg_one_pow]
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [show Real.pi * ((j : ℝ) / 2) = n * Real.pi by rw [hn]; push_cast; ring]
    exact Real.sin_int_mul_pi n
  · rw [show Real.pi * ((j : ℝ) / 2) = Real.pi / 2 + n * Real.pi by rw [hn]; push_cast; ring,
      Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, np]
  · rw [show Real.pi * ((j : ℝ) / 2) = n * Real.pi by rw [hn]; push_cast; ring,
      Real.cos_int_mul_pi, np]

private theorem pnf_tan_quarter (j : ℤ) (hj : j % 2 = 1) :
    Real.tan (Real.pi * (j / 4)) = (-1) ^ ((j - 1) / 2).natAbs := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, j = 4 * a + 1 ∨ j = 4 * a + 3 := ⟨j / 4, by omega⟩
  rcases ha with h | h
  · have : Even ((j - 1) / 2).natAbs := Int.natAbs_even.2 (Int.even_iff.2 (by omega))
    rw [this.neg_one_pow, show Real.pi * ((j : ℝ) / 4) = Real.pi / 4 + a * Real.pi by
      rw [h]; push_cast; ring, Real.tan_add_int_mul_pi, Real.tan_pi_div_four]
  · have : Odd ((j - 1) / 2).natAbs := Int.natAbs_odd.2 (Int.odd_iff.2 (by omega))
    rw [this.neg_one_pow, show Real.pi * ((j : ℝ) / 4) = -(Real.pi / 4) + (a + 1 : ℤ) * Real.pi by
      rw [h]; push_cast; ring, Real.tan_add_int_mul_pi, Real.tan_neg, Real.tan_pi_div_four]

/-! ## The faithful functions -/

private theorem pnf_not_tiny {x : Binary64} (hx : Fin64 x) (h : ¬ alt64Cond wAnPiTiny x) :
    1 / 2 ^ 60 ≤ |val x| := (piTiny_cond hx).2 h

private theorem pnf_exact {f : Binary64} {v : ℝ} (hf : Fin64 f) (hv : val f = v) :
    Fin64 f ∧ |val f - v| ≤ ulp v := by
  refine ⟨hf, ?_⟩
  rw [hv, sub_self, abs_zero]
  exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge v)

/-- The values at the exact points of `y = x - 2j`. -/
private theorem pnf_sinW {x : Binary64} {k : BitVec 32} {i : ℤ}
    (hk : (k.toNat : ℤ) % 2 ^ 32 = 64 * i % 2 ^ 32) :
    (∀ n : ℤ, i = 2 * n → piNfSinW x k =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64) ∧
    (∀ n : ℤ, i = 2 * n + 1 →
      Fin64 (ExecFloat.Binary.ofNatBits (piNfSinW x k).toNat : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits (piNfSinW x k).toNat : Binary64) = (-1) ^ n.natAbs) := by
  have hkl := k.isLt
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have e : k &&& 64#32 = 0#32 := (pnf_bit6 k).2 (by omega)
    unfold piNfSinW; exact ite_eq_left e
  · have e : k &&& 64#32 ≠ 0#32 := fun h => by
      have := (pnf_bit6 k).1 h; omega
    have e1 : piNfSinW x k = piNfOneW k 56 := by unfold piNfSinW; exact ite_eq_right e
    rw [e1]
    exact pnf_one k (n := 56) (s := 7) rfl (b := n) (by omega)

private theorem pnf_cosW {k : BitVec 32} {i : ℤ}
    (hk : (k.toNat : ℤ) % 2 ^ 32 = 64 * i % 2 ^ 32) :
    (∀ n : ℤ, i = 2 * n + 1 → piNfCosW k = 0#64) ∧
    (∀ n : ℤ, i = 2 * n →
      Fin64 (ExecFloat.Binary.ofNatBits (piNfCosW k).toNat : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits (piNfCosW k).toNat : Binary64) = (-1) ^ n.natAbs) := by
  have hkl := k.isLt
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have e : k &&& 64#32 ≠ 0#32 := fun h => by
      have := (pnf_bit6 k).1 h; omega
    unfold piNfCosW; exact ite_eq_right e
  · have e : k &&& 64#32 = 0#32 := (pnf_bit6 k).2 (by omega)
    have e1 : piNfCosW k = piNfOneW k 56 := by unfold piNfCosW; exact ite_eq_left e
    rw [e1]
    exact pnf_one k (n := 56) (s := 7) rfl (b := n) (by omega)

private theorem pnf_tanW {x : Binary64} {k : BitVec 32} {i : ℤ}
    (hk : (k.toNat : ℤ) % 2 ^ 32 = 32 * i % 2 ^ 32) :
    (∀ n : ℤ, i = 2 * n → piNfTanW x k = piTanW x k ∧
      (k.toNat : ℤ) % 2 ^ 32 = 64 * n % 2 ^ 32) ∧
    (i % 2 = 1 →
      Fin64 (ExecFloat.Binary.ofNatBits (piNfTanW x k).toNat : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits (piNfTanW x k).toNat : Binary64) =
          (-1) ^ ((i - 1) / 2).natAbs) := by
  have hkl := k.isLt
  refine ⟨fun n hn => ?_, fun hn => ?_⟩
  · have e : k &&& 32#32 = 0#32 := (pnf_bit5 k).2 (by omega)
    exact ⟨by unfold piNfTanW; exact ite_eq_left e, by omega⟩
  · have e : k &&& 32#32 ≠ 0#32 := fun h => by
      have := (pnf_bit5 k).1 h; omega
    have e1 : piNfTanW x k = piNfOneW k 57 := by unfold piNfTanW; exact ite_eq_right e
    rw [e1]
    exact pnf_one k (n := 57) (s := 6) rfl (b := (i - 1) / 2) (by omega)

private theorem pnf_zeroW (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat =
      zeroOf64 x :=
  (toNatBits_ofNatBits64 _ (BitVec.isLt _)).symm.trans (piZero_word x)

/-- Above the last odd integer the binary64 grid consists of even integers. -/
private theorem pnf_even {x : Binary64} (hx : Fin64 x) (h : ¬alt64Cond wPiNfAll x) :
    ∃ j : ℤ, val x = 2 * j := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wPiNfAll.toNat = 0x4340000000000000 from rfl] at h
  have c := word_cmp hx (c := 0x4340000000000000) (by norm_num)
  rw [show wordAbs 0x4340000000000000 = 2 ^ 53 by unfold wordAbs; norm_num] at c
  have hge : (2 : ℝ) ^ (53 : ℤ) ≤ |val x| := by
    rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num]
    rcases Nat.lt_or_ge 0x4340000000000000 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with e | e
    · exact (c.2.2 e).le
    · exact (c.2.1 (by omega)).ge
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) _ hge
  exact ⟨n, by rw [hn]; norm_num; ring⟩

private theorem pnf_not_half {x : Binary64} {j : ℤ} (hj : val x = 2 * j) (n : ℤ) :
    val x ≠ n + 1 / 2 := by
  intro hn
  have e : ((4 * j : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
    push_cast; linarith only [hn, hj]
  have : 4 * j = 2 * n + 1 := by exact_mod_cast e
  omega

/-- **`sinpi` in the directed modes without FMA**: faithful off the integers, the signed zero at
them. -/
theorem sinpiNfF_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    ((∀ n : ℤ, val x ≠ n) → Fin64 (sinpiNfF T.ws m x) ∧
      |val (sinpiNfF T.ws m x) - Real.sin (Real.pi * val x)| ≤
        ulp (Real.sin (Real.pi * val x))) ∧
    (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (sinpiNfF T.ws m x) = zeroOf64 x) := by
  unfold sinpiNfF
  by_cases huge : ¬alt64Cond wPiNfAll x
  · rw [ite_eq_left huge]
    obtain ⟨j, hj⟩ := pnf_even hx huge
    refine ⟨fun h => absurd (show val x = ((2 * j : ℤ) : ℝ) by push_cast; exact hj) (h _),
      fun _ _ => ?_⟩
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), pnf_zeroW]
  rw [ite_eq_right huge]
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_left h]
    have hs := (piTiny_cond hx).1 h
    refine ⟨fun hni => ?_, fun n hn => ?_⟩
    · exact piNfSmall_spec Real.sin_neg tiny_sin118 hm hx
        (fun h0 => hni 0 (by simp [h0])) hs
    · exact piNfSmall_zero hx (pi_int_zero hs hn).2 m
  rw [ite_eq_right h]
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx (pnf_not_tiny hx h)
  set y := piArg m x with hyd
  have es : Real.sin (Real.pi * val x) = Real.sin (Real.pi * val y) := by
    rw [hj, show Real.pi * (val y + 2 * j) = Real.pi * val y + j * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  obtain ⟨ex, hk⟩ := pnf_half m fy hylo hy27
  obtain ⟨-, val_⟩ := sinpi_near hok hcr m false fy hylo hy27
  by_cases hex : piNfEx m 63#32 0#32 y
  · rw [ite_eq_left hex]
    obtain ⟨i, hi⟩ := ex.1 hex
    obtain ⟨w0, w1⟩ := pnf_sinW (x := x) (hk i hi)
    have hxi : val x = (i + 4 * j : ℤ) / 2 := by rw [hj, hi]; push_cast; ring
    rcases Int.even_or_odd' i with ⟨n, hn | hn⟩
    · refine ⟨fun hni => absurd ?_ (hni (n + 2 * j)), fun N _ => ?_⟩
      · rw [hxi, hn]; push_cast; ring
      · rw [w0 n hn, toNatBits_ofNatBits64 _ (BitVec.isLt _), pnf_zeroW]
    · obtain ⟨a, b⟩ := w1 n hn
      refine ⟨fun _ => pnf_exact a ?_, fun N hN => ?_⟩
      · rw [b, es, hi, (pnf_sin_half i).2.1 n hn]
      · exfalso
        rw [hxi] at hN
        have : ((i + 4 * j : ℤ) : ℝ) = (2 * N : ℤ) := by push_cast at hN ⊢; linarith only [hN]
        have : i + 4 * j = 2 * N := by exact_mod_cast this
        omega
  · rw [ite_eq_right hex]
    have hni : ∀ n : ℤ, val y ≠ n := fun n hn =>
      hex (ex.2 ⟨2 * n, by rw [hn]; push_cast; ring⟩)
    refine ⟨fun _ => ?_, fun N hN => ?_⟩
    · obtain ⟨f1, f2, e1, e2, low⟩ := val_ hni
      rw [es]
      exact pi_fix hm f1 f2 (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
        e2 low ((Real.abs_sin_le_one _).trans (by norm_num))
    · exact absurd (show val y = (N - 2 * j : ℤ) by push_cast; linarith only [hj, hN]) (hni _)

/-- **`cospi` in the directed modes without FMA**: faithful off the half-integers, `+0` at them. -/
theorem cospiNfF_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    ((∀ n : ℤ, val x ≠ n + 1 / 2) → Fin64 (cospiNfF T.ws m x) ∧
      |val (cospiNfF T.ws m x) - Real.cos (Real.pi * val x)| ≤
        ulp (Real.cos (Real.pi * val x))) ∧
    (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (cospiNfF T.ws m x) = 0) := by
  unfold cospiNfF
  by_cases huge : ¬alt64Cond wPiNfAll x
  · rw [ite_eq_left huge]
    obtain ⟨j, hj⟩ := pnf_even hx huge
    refine ⟨fun _ => pnf_exact pi_one.1 ?_, fun n hn => absurd hn (pnf_not_half hj n)⟩
    rw [pi_one.2, hj, show Real.pi * (2 * (j : ℝ)) = 0 + j * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  rw [ite_eq_right huge]
  by_cases h : alt64Cond wAnCosTiny x
  · rw [ite_eq_left h]
    have hs := (piCos_cond hx).1 h
    refine ⟨fun _ => ⟨pi_one.1, ?_⟩, fun n hn => ?_⟩
    · obtain ⟨c1, c2, -⟩ := pi_cos_tiny hs
      rw [pi_one.2]
      have u := ulp_ge (Real.cos (Real.pi * val x))
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num,
        abs_of_nonneg (by linarith only [c1] : 0 ≤ Real.cos (Real.pi * val x))] at u
      rw [abs_of_nonneg (by linarith only [c2])]
      linarith only [u, c1]
    · exfalso
      have h1 : |((2 * n + 1 : ℤ) : ℝ)| < 1 := by
        have e : ((2 * n + 1 : ℤ) : ℝ) = 2 * val x := by rw [hn]; push_cast; ring
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hs]
      have : |2 * n + 1| < 1 := by exact_mod_cast h1
      have := Int.abs_lt_one_iff.1 this
      omega
  rw [ite_eq_right h]
  have hlo : 1 / 2 ^ 60 ≤ |val x| := le_trans (by norm_num) ((piCos_cond hx).2 h)
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx hlo
  set y := piArg m x with hyd
  have es : Real.cos (Real.pi * val x) = Real.cos (Real.pi * val y) := by
    rw [hj, show Real.pi * (val y + 2 * j) = Real.pi * val y + j * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  obtain ⟨ex, hk⟩ := pnf_half m fy hylo hy27
  obtain ⟨-, val_⟩ := cospi_near hok hcr m false fy hylo hy27
  by_cases hex : piNfEx m 63#32 0#32 y
  · rw [ite_eq_left hex]
    obtain ⟨i, hi⟩ := ex.1 hex
    obtain ⟨w0, w1⟩ := pnf_cosW (hk i hi)
    have hxi : val x = (i + 4 * j : ℤ) / 2 := by rw [hj, hi]; push_cast; ring
    rcases Int.even_or_odd' i with ⟨n, hn | hn⟩
    · obtain ⟨a, b⟩ := w1 n hn
      refine ⟨fun _ => pnf_exact a ?_, fun N hN => ?_⟩
      · rw [b, es, hi, (pnf_sin_half i).2.2 n hn]
      · exfalso
        rw [hxi] at hN
        have : ((i + 4 * j : ℤ) : ℝ) = (2 * N + 1 : ℤ) := by push_cast at hN ⊢; linarith only [hN]
        have : i + 4 * j = 2 * N + 1 := by exact_mod_cast this
        omega
    · refine ⟨fun hni => absurd ?_ (hni (n + 2 * j)), fun N _ => ?_⟩
      · rw [hxi, hn]; push_cast; ring
      · rw [w0 n hn]
        exact toNatBits_ofNatBits64 0 (by norm_num)
  · rw [ite_eq_right hex]
    have hni : ∀ n : ℤ, val y ≠ n + 1 / 2 := fun n hn =>
      hex (ex.2 ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩)
    refine ⟨fun _ => ?_, fun N hN => ?_⟩
    · obtain ⟨f1, f2, e1, e2, low⟩ := val_ hni
      rw [es]
      exact pi_fix hm f1 f2 (e1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
        e2 low ((Real.abs_cos_le_one _).trans (by norm_num))
    · exact absurd (show val y = (N - 2 * j : ℤ) + 1 / 2 by push_cast; linarith only [hj, hN])
        (hni _)

/-- **`tanpi` in the directed modes without FMA**: faithful off the multiples of `1/2`, the signed
zeros and poles at them. -/
theorem tanpiNfF_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    ((∀ n : ℤ, 2 * val x ≠ n) → Fin64 (tanpiNfF T.ws m x) ∧
      |val (tanpiNfF T.ws m x) - Real.tan (Real.pi * val x)| ≤
        ulp (Real.tan (Real.pi * val x))) ∧
    (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (tanpiNfF T.ws m x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
    (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (tanpiNfF T.ws m x) =
      0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) := by
  unfold tanpiNfF
  by_cases huge : ¬alt64Cond wPiNfAll x
  · rw [ite_eq_left huge]
    obtain ⟨j, hj⟩ := pnf_even hx huge
    refine ⟨fun h => absurd (show 2 * val x = ((4 * j : ℤ) : ℝ) by rw [hj]; push_cast; ring) (h _),
      fun n hn => ?_, fun n hn => absurd hn (pnf_not_half hj n)⟩
    have en : n = 2 * j := by
      have : (n : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast; exact hn.symm.trans hj
      exact_mod_cast this
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), pnf_zeroW, en, Int.natAbs_mul]
    unfold zeroOf64
    have := toNatBits_lt64 x
    rw [show Int.natAbs 2 = 2 from rfl]
    omega
  rw [ite_eq_right huge]
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_left h]
    have hs := (piTiny_cond hx).1 h
    refine ⟨fun hni => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · exact piNfSmall_spec Real.tan_neg tiny_tan118 hm hx
        (fun h0 => hni 0 (by simp [h0])) hs
    · obtain ⟨n0, x0⟩ := pi_int_zero hs hn
      rw [piNfSmall_zero hx x0 m, n0]
      unfold zeroOf64
      have := toNatBits_lt64 x
      rw [Int.natAbs_zero, add_zero, Nat.mod_eq_of_lt (show _ < 2 by omega)]
    · exfalso
      have h1 : |((2 * n + 1 : ℤ) : ℝ)| < 1 := by
        have e : ((2 * n + 1 : ℤ) : ℝ) = 2 * val x := by rw [hn]; push_cast; ring
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hs]
      have : |2 * n + 1| < 1 := by exact_mod_cast h1
      have := Int.abs_lt_one_iff.1 this
      omega
  rw [ite_eq_right h]
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx (pnf_not_tiny hx h)
  set y := piArg m x with hyd
  have es : Real.tan (Real.pi * val x) = Real.tan (Real.pi * val y) := by
    rw [hj, show Real.pi * (val y + 2 * j) = Real.pi * val y + (2 * j : ℤ) * Real.pi by
      push_cast; ring, Real.tan_add_int_mul_pi]
  obtain ⟨ex, hk⟩ := pnf_quarter m fy hylo hy27
  obtain ⟨-, -, val_⟩ := tanpi_near hok hcr m false fy hylo hy27
  by_cases hex : piNfEx m 31#32 0#32 y
  · rw [ite_eq_left hex]
    obtain ⟨i, hi⟩ := ex.1 hex
    obtain ⟨w0, w1⟩ := pnf_tanW (x := x) (hk i hi)
    have hxi : val x = (i + 8 * j : ℤ) / 4 := by rw [hj, hi]; push_cast; ring
    rcases Int.even_or_odd' i with ⟨n, hn | hn⟩
    · obtain ⟨e1, e3⟩ := w0 n hn
      rw [e1, toNatBits_ofNatBits64 _ (BitVec.isLt _)]
      have hxn : val x = ((n + 4 * j : ℤ) : ℝ) / 2 := by rw [hxi, hn]; push_cast; ring
      obtain ⟨t0, t1⟩ := pi_tanW (x := x) e3
      refine ⟨fun hni => absurd ?_ (hni (n + 4 * j)), fun N hN => ?_, fun N hN => ?_⟩
      · rw [hxn]; ring
      · have : ((n + 4 * j : ℤ) : ℝ) = (2 * N : ℤ) := by push_cast at hxn ⊢; linarith only [hxn, hN]
        have : n + 4 * j = 2 * N := by exact_mod_cast this
        rw [t0 (N - 2 * j) (by omega)]
        congr 1
        omega
      · have : ((n + 4 * j : ℤ) : ℝ) = (2 * N + 1 : ℤ) := by
          push_cast at hxn ⊢; linarith only [hxn, hN]
        have : n + 4 * j = 2 * N + 1 := by exact_mod_cast this
        rw [t1 (N - 2 * j) (by omega)]
        congr 2
        omega
    · obtain ⟨a, b⟩ := w1 (by omega)
      refine ⟨fun _ => pnf_exact a ?_, fun N hN => ?_, fun N hN => ?_⟩
      · rw [b, es, hi, pnf_tan_quarter i (by omega)]
      · exfalso
        have : ((i + 8 * j : ℤ) : ℝ) = (4 * N : ℤ) := by push_cast at hxi ⊢; linarith only [hxi, hN]
        have : i + 8 * j = 4 * N := by exact_mod_cast this
        omega
      · exfalso
        have : ((i + 8 * j : ℤ) : ℝ) = (4 * N + 2 : ℤ) := by
          push_cast at hxi ⊢; linarith only [hxi, hN]
        have : i + 8 * j = 4 * N + 2 := by exact_mod_cast this
        omega
  · rw [ite_eq_right hex]
    have hni : ∀ n : ℤ, 2 * val y ≠ n := fun n hn =>
      hex (ex.2 ⟨2 * n, by push_cast; linarith only [hn]⟩)
    have hxh : ∀ N : ℤ, 2 * val x = N → False := fun N hN =>
      hni (N - 4 * j) (by push_cast; linarith only [hj, hN])
    refine ⟨fun _ => ?_, fun N hN => (hxh (2 * N) (by rw [hN]; push_cast; ring)).elim,
      fun N hN => (hxh (2 * N + 1) (by rw [hN]; push_cast; ring)).elim⟩
    obtain ⟨f1, f2, e1, e2, low, up⟩ := val_ hni (piNfQT T.ws m y) rfl
    rw [es]
    exact pi_fix hm f1 f2 e1 (e2.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (abs_nonneg _))) low up

/-! ## The rounded versions -/

/-- The word of `2^-1022`. -/
def wPiNfLo : BitVec 64 := 0x0010000000000000#64

private theorem pnf_lo {x : Binary64} (hx : Fin64 x) (h : ¬ alt64Cond wPiNfLo x) :
    2 ^ (-1022 : ℤ) ≤ |val x| := by
  have hw := toNatBits_lt64 x
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wPiNfLo.toNat = 1 * 2 ^ 52 from rfl] at h
  have := (le_abs_of_word hx (T := 1) (by norm_num) (by omega)).1
  rwa [show ((1 : ℕ) : ℤ) - 1023 = -1022 by norm_num] at this

private theorem pnf_exactR {m : Mode} {y : Binary64} {v : ℝ} (hy : Fin64 y) (hv : val y = v)
    (g : OnGrid v) (hb : |v| ≤ 1) (hz : v = 0 → signBit y = false) : IsRound m v y := by
  unfold IsRound
  rw [roundAtM_of_onGrid m g, ite_eq_left (hb.trans pnf_one_le_maxR)]
  refine ⟨hy, hv, fun h => ?_⟩
  rw [hz h, h]
  simp

private theorem pnf_grid1 (n : ℕ) : OnGrid ((-1 : ℝ) ^ n) := by
  have := onGrid_of_int ((-1) ^ n) 0 (by rw [abs_pow]; norm_num) (by norm_num)
  simpa using this

/-- `±1` is rounded exactly. -/
private theorem pnf_oneR {m : Mode} {y : Binary64} {n : ℕ} (hy : Fin64 y) (hv : val y = (-1) ^ n) :
    IsRound m ((-1) ^ n) y :=
  pnf_exactR hy hv (pnf_grid1 n) (by rw [abs_pow]; norm_num) (fun h =>
    absurd h (pow_ne_zero _ (by norm_num)))

private theorem pnf_zeroR (m : Mode) : IsRound m 0 (ExecFloat.Binary.ofNatBits 0 : Binary64) := by
  have z := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at z
  refine pnf_exactR z.1 z.2 (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))
    (by norm_num) fun _ => by decide +kernel

/-- What `SinPiSpec64` states at the integers: the zero with the sign of `x`. -/
def sinpiSpecial (x : Binary64) : Option Binary64 :=
  match ExecFloat.Binary.toRat? x with
  | some q => if q.den = 1 then some (ExecFloat.Binary.ofNatBits (zeroOf64 x)) else none
  | none => none

/-- What `TanPiSpec64` states at the integers: a signed zero. -/
def tanpiSpecial (x : Binary64) : Option Binary64 :=
  match ExecFloat.Binary.toRat? x with
  | some q =>
    if q.den = 1 then
      some (ExecFloat.Binary.ofNatBits
        ((ExecFloat.Binary.toNatBits x / 2 ^ 63 + q.num.natAbs) % 2 * 2 ^ 63))
    else none
  | none => none

private theorem pnf_toRat {x : Binary64} (hx : Fin64 x) {q : ℚ} (h : val x = q) :
    ExecFloat.Binary.toRat? x = some q :=
  ExecFloat.Binary.toRat?_eq_some_of_toReal_eq hx h

theorem sinpiSpecial_int {x : Binary64} (hx : Fin64 x) {n : ℤ} (h : val x = n) :
    sinpiSpecial x = some (ExecFloat.Binary.ofNatBits (zeroOf64 x)) := by
  unfold sinpiSpecial
  rw [pnf_toRat hx (q := n) (by rw [h]; norm_cast)]
  exact ite_eq_left (Rat.den_intCast n)

theorem tanpiSpecial_int {x : Binary64} (hx : Fin64 x) {n : ℤ} (h : val x = n) :
    tanpiSpecial x = some (ExecFloat.Binary.ofNatBits
      ((ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63)) := by
  unfold tanpiSpecial
  rw [pnf_toRat hx (q := n) (by rw [h]; norm_cast)]
  simp only [Rat.den_intCast, Rat.num_intCast, ite_true]

/-- **`sinpi` without FMA**, rounded in the mode, the signed zero at the integers, or NaN, from
`2^-1022`. -/
theorem sinpiNfCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    {x : Binary64} (hx : Fin64 x) (hl : ¬ alt64Cond wPiNfLo x) :
    sinpiNfCR T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.sin (Real.pi * val x)) (sinpiNfCR T.ws m x) ∨
      sinpiSpecial x = some (sinpiNfCR T.ws m x) := by
  unfold sinpiNfCR
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_left h]
    have a := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
    push_cast at a
    refine Or.imp_right Or.inl ?_
    exact pnf_tinyR a.1 a.2 (by norm_num) (by norm_num) Real.sin_neg pnf_sin_near hx (pnf_lo hx hl)
      ((piTiny_cond hx).1 h)
  rw [ite_eq_right h]
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx (pnf_not_tiny hx h)
  set y := piArg m x with hyd
  have es : Real.sin (Real.pi * val x) = Real.sin (Real.pi * val y) := by
    rw [hj, show Real.pi * (val y + 2 * j) = Real.pi * val y + j * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  obtain ⟨ex, hk⟩ := pnf_half m fy hylo hy27
  obtain ⟨-, val_⟩ := sinpi_near hok hcr m false fy hylo hy27
  by_cases hex : piNfEx m 63#32 0#32 y
  · rw [ite_eq_left hex]
    obtain ⟨i, hi⟩ := ex.1 hex
    obtain ⟨w0, w1⟩ := pnf_sinW (x := x) (hk i hi)
    rcases Int.even_or_odd' i with ⟨n, hn | hn⟩
    · right; right
      have v : val x = ((n + 2 * j : ℤ) : ℝ) := by rw [hj, hi, hn]; push_cast; ring
      rw [w0 n hn, pnf_zeroW]
      exact sinpiSpecial_int hx v
    · obtain ⟨a, b⟩ := w1 n hn
      right; left
      rw [es, hi, (pnf_sin_half i).2.1 n hn]
      exact pnf_oneR a b
  · rw [ite_eq_right hex]
    have hni : ∀ n : ℤ, val y ≠ n := fun n hn =>
      hex (ex.2 ⟨2 * n, by rw [hn]; push_cast; ring⟩)
    obtain ⟨f1, f2, e1, e2, low⟩ := val_ hni
    have a := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
    push_cast at a
    rw [es]
    refine Or.imp_right Or.inl ?_
    refine zivDDN_spec m ⟨f1, f2, a.1, a.2, by norm_num, by norm_num, by norm_num, e1, e2,
      le_trans ?_ low, (Real.abs_sin_le_one _).trans (one_le_zpow₀ (by norm_num) (by norm_num))⟩
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **`tanpi` without FMA**, rounded in the mode, the signed zero at the integers, or NaN, from
`2^-1022`. -/
theorem tanpiNfCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (_hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hl : ¬ alt64Cond wPiNfLo x) :
    tanpiNfCR T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.tan (Real.pi * val x)) (tanpiNfCR T.ws m x) ∨
      tanpiSpecial x = some (tanpiNfCR T.ws m x) := by
  unfold tanpiNfCR
  by_cases h : alt64Cond wAnPiTiny x
  · rw [ite_eq_left h]
    have a := of_decodes (w := wTanE) (q := 768 / 2 ^ 69) (by decide +kernel)
    push_cast at a
    refine Or.imp_right Or.inl ?_
    exact pnf_tinyR a.1 a.2 (by norm_num) (by norm_num) Real.tan_neg pnf_tan_near hx (pnf_lo hx hl)
      ((piTiny_cond hx).1 h)
  rw [ite_eq_right h]
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx (pnf_not_tiny hx h)
  set y := piArg m x with hyd
  have es : Real.tan (Real.pi * val x) = Real.tan (Real.pi * val y) := by
    rw [hj, show Real.pi * (val y + 2 * j) = Real.pi * val y + (2 * j : ℤ) * Real.pi by
      push_cast; ring, Real.tan_add_int_mul_pi]
  obtain ⟨ex, hk⟩ := pnf_quarter m fy hylo hy27
  obtain ⟨-, -, val_⟩ := tanpi_near hok hcr m false fy hylo hy27
  by_cases hex : piNfEx m 31#32 0#32 y
  · rw [ite_eq_left hex]
    obtain ⟨i, hi⟩ := ex.1 hex
    obtain ⟨w0, w1⟩ := pnf_tanW (x := x) (hk i hi)
    rcases Int.even_or_odd' i with ⟨n, hn | hn⟩
    · obtain ⟨e1, e3⟩ := w0 n hn
      have e2 : piNfTanCW x (piAnyRed m false y).1 =
          if piTanW x (piAnyRed m false y).1 &&& 0x7fffffffffffffff#64 = 0#64
          then piTanW x (piAnyRed m false y).1 else wPiNfNaN := by
        unfold piNfTanCW
        exact ite_eq_left ((pnf_bit5 _).2 (by have := hk i hi; omega))
      rw [e2]
      split_ifs with h0
      swap
      · exact .inl rfl
      right; right
      have hxn : val y = (n : ℝ) / 2 := by rw [hi, hn]; push_cast; ring
      -- a zero word, so `n` is even: an integer
      rcases Int.even_or_odd' n with ⟨a, ha | ha⟩
      swap
      · exfalso
        have t := (pi_tanW (x := x) e3).2 a ha
        have z := congrArg BitVec.toNat h0
        rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, t] at z
        simp at z
      have vk : val x = ((a + 2 * j : ℤ) : ℝ) := by rw [hj, hxn, ha]; push_cast; ring
      -- The removed multiple of two leaves the sign of this zero unchanged.
      rw [tanpiSpecial_int hx vk, (pi_tanW (x := x) e3).1 a ha]
      have parity (w : ℕ) : (w + (a + 2 * j).natAbs) % 2 = (w + a.natAbs) % 2 := by omega
      rw [parity]
    · obtain ⟨a, b⟩ := w1 (by omega)
      have e : piNfTanCW x (piAnyRed m false y).1 = piNfTanW x (piAnyRed m false y).1 := by
        have h5 : (piAnyRed m false y).1 &&& 32#32 ≠ 0#32 := fun h0 => by
          have := (pnf_bit5 _).1 h0; have := hk i hi; omega
        unfold piNfTanCW piNfTanW
        rw [ite_eq_right h5, ite_eq_right h5]
      right; left
      rw [e]
      rw [es, hi, pnf_tan_quarter i (by omega)]
      exact pnf_oneR a b
  · rw [ite_eq_right hex]
    have hni : ∀ n : ℤ, 2 * val y ≠ n := fun n hn =>
      hex (ex.2 ⟨2 * n, by push_cast; linarith only [hn]⟩)
    obtain ⟨f1, f2, e1, e2, low, up⟩ := val_ hni (piNfQT T.ws m y) rfl
    have a := of_decodes (w := wTanE) (q := 768 / 2 ^ 69) (by decide +kernel)
    push_cast at a
    rw [es]
    refine Or.imp_right Or.inl ?_
    refine zivDDN_spec m ⟨f1, f2, a.1, a.2, by norm_num, by norm_num, by norm_num, e1,
      e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), le_trans ?_ low,
      up.trans ?_⟩
    · rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **`cospi` without FMA**, rounded in the mode or NaN. -/
theorem cospiNfCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    cospiNfCR T.ws m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.cos (Real.pi * val x)) (cospiNfCR T.ws m x) := by
  unfold cospiNfCR
  have one := pi_one
  by_cases h : alt64Cond wAnCosTiny x
  · rw [ite_eq_left h]
    have hw := toNatBits_lt64 x
    unfold piNfEps
    by_cases h0 : piAx x = 0#64
    · rw [ite_eq_left h0]
      right
      have x0 : val x = 0 := by
        have h1 := congrArg BitVec.toNat h0
        rw [show (piAx x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 from word64_abs_toNat _] at h1
        exact (val_word_sign x hx).2.2.2 (by
          rw [show (0#64).toNat = 0 from rfl] at h1
          exact h1)
      have z := of_decodes (w := 0) (q := 0) (by decide +kernel)
      push_cast at z
      have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
      have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      obtain ⟨f, v⟩ := subM_spec m one.1 z.1 (by rw [one.2, z.2]; simpa using big)
      rw [one.2, z.2, sub_zero, roundAtM_of_onGrid m g1] at v
      rw [x0, mul_zero, Real.cos_zero]
      exact pnf_exactR f v g1 (by norm_num) (fun h => absurd h one_ne_zero)
    · have hn : ¬ alt64Cond 1#64 x := by
        unfold alt64Cond
        intro hc
        apply h0
        apply BitVec.eq_of_toNat_eq
        change (piAx x).toNat < 1 at hc
        rw [show (0#64).toNat = 0 from rfl]; omega
      have h27 : alt64Cond wAnPiHi x := by
        unfold alt64Cond at h ⊢
        exact h.trans (by decide)
      have := cospiAnyCR_spec hok hcr hm hn h27
      rw [ite_eq_right h0]
      unfold cospiAnyCR at this
      rwa [ite_eq_left h] at this
  rw [ite_eq_right h]
  have hlo : 1 / 2 ^ 60 ≤ |val x| := le_trans (by norm_num) ((piCos_cond hx).2 h)
  obtain ⟨fy, ⟨j, hj⟩, hy27, hylo⟩ := piArg_spec m hx hlo
  set y := piArg m x with hyd
  have es : Real.cos (Real.pi * val x) = Real.cos (Real.pi * val y) := by
    rw [hj, show Real.pi * (val y + 2 * j) = Real.pi * val y + j * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  obtain ⟨ex, hk⟩ := pnf_half m fy hylo hy27
  obtain ⟨-, val_⟩ := cospi_near hok hcr m false fy hylo hy27
  by_cases hex : piNfEx m 63#32 0#32 y
  · rw [ite_eq_left hex]
    obtain ⟨i, hi⟩ := ex.1 hex
    obtain ⟨w0, w1⟩ := pnf_cosW (hk i hi)
    right
    rcases Int.even_or_odd' i with ⟨n, hn | hn⟩
    · obtain ⟨a, b⟩ := w1 n hn
      rw [es, hi, (pnf_sin_half i).2.2 n hn]
      exact pnf_oneR a b
    · have c0 : Real.cos (Real.pi * ((i : ℝ) / 2)) = 0 := by
        rw [show Real.pi * ((i : ℝ) / 2) = Real.pi / 2 + n * Real.pi by rw [hn]; push_cast; ring,
          Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
      rw [w0 n hn, es, hi, c0]
      exact pnf_zeroR m
  · rw [ite_eq_right hex]
    have hni : ∀ n : ℤ, val y ≠ n + 1 / 2 := fun n hn =>
      hex (ex.2 ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩)
    obtain ⟨f1, f2, e1, e2, low⟩ := val_ hni
    have a := of_decodes (w := wAnE) (q := 384 / 2 ^ 69) (by decide +kernel)
    push_cast at a
    rw [es]
    refine zivDDN_spec m ⟨f1, f2, a.1, a.2, by norm_num, by norm_num, by norm_num, e1, e2,
      le_trans ?_ low, (Real.abs_cos_le_one _).trans (one_le_zpow₀ (by norm_num) (by norm_num))⟩
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end Mathri.Pi
