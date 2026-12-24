/-
The cold path of `cbrtf_cr`: when the word of `y` is within 32 of a point `b` of the 25-bit grid,
`|T| = ∛|x|` is within `49 ulp` of `b` (`near_b`), so `|x| - b³` is `(X·2^s - B³)·W` with
`|X·2^s - B³| < 2^50` (`int_rel`): its sign, decided exactly in 64-bit integers, says on which side
of `b` the cube root lies, and `b` nudged by one word to that side rounds as `T` (`hard_round`).
-/
module

public import Mathri.Cbrt.F32.CR.Round
public import Mathri.Cbrt.F32.CR.HardWord
public import Mathri.Real.Cbrt

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **Near the grid point** `b` of the word `cb·2^28`, `cb` the nearest multiple of `2^28`. -/
theorem near_bE {y : Binary64} (fy : Fin64 y) {T δ : ℝ} {W : ℕ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 38)
    (hW2 : W ≤ 2 ^ 15) (hT1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |T|)
    (hT2 : |T| ≤ 2 ^ 100) (h : |val y - T| ≤ δ * |T|)
    (hL : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 < W ∨
      2 ^ 28 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 + W) :
    922 * 2 ^ 24 ≤ (ExecFloat.Binary.toNatBits y % 2 ^ 63 + 2 ^ 27) / 2 ^ 28 ∧
    (ExecFloat.Binary.toNatBits y % 2 ^ 63 + 2 ^ 27) / 2 ^ 28 < 2 ^ 35 ∧
    |(|T| - wordAbs ((ExecFloat.Binary.toNatBits y % 2 ^ 63 + 2 ^ 27) / 2 ^ 28 * 2 ^ 28))| ≤
      (W + δ * (2 ^ 53 + 2 ^ 40)) * ulpW ((ExecFloat.Binary.toNatBits y % 2 ^ 63 + 2 ^ 27) / 2 ^ 28 * 2 ^ 28) := by
  obtain ⟨h52, hE, hE', habs, -, -, -, -, hd⟩ := ywordE fy hδ hT1 hT2 h
  set a := ExecFloat.Binary.toNatBits y % 2 ^ 63
  set cb := (a + 2 ^ 27) / 2 ^ 28
  set c := a / 2 ^ 28
  set L := a % 2 ^ 28
  have ha : a = c * 2 ^ 28 + L := by omega
  obtain ⟨hadd, hUa⟩ := wordAbs_add (c * 2 ^ 28) L (by omega)
  rw [← ha] at hadd hUa
  have hlt := wordAbs_lt_ulp a
  -- `|wordAbs a - b| ≤ W·V` and `ulp a ≤ V`
  have key : |wordAbs a - wordAbs (cb * 2 ^ 28)| ≤ W * ulpW (cb * 2 ^ 28) ∧
      ulpW a ≤ ulpW (cb * 2 ^ 28) := by
    rcases hL with hl | hl
    · have hc : cb = c := by omega
      rw [hc]
      rw [hadd, hUa]
      have hl' : (L : ℝ) ≤ W := by exact_mod_cast hl.le
      have hl0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have hU0 := ulpW_pos (c * 2 ^ 28)
      refine ⟨?_, le_rfl⟩
      rw [show wordAbs (c * 2 ^ 28) + L * ulpW (c * 2 ^ 28) - wordAbs (c * 2 ^ 28) =
        L * ulpW (c * 2 ^ 28) by ring, abs_of_nonneg (by positivity)]
      nlinarith only [hl', hU0]
    · have hc : cb = c + 1 := by omega
      rw [hc]
      rw [hadd, hUa, wordAbs_next]
      have hl' : (2 : ℝ) ^ 28 - W ≤ L := by
        have : ((2 ^ 28 : ℕ) : ℝ) ≤ ((L + W : ℕ) : ℝ) := by exact_mod_cast hl
        push_cast at this; linarith only [this]
      have hl2 : (L : ℝ) ≤ 2 ^ 28 := by
        have : (L : ℝ) ≤ ((2 ^ 28 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 2 ^ 28)
        rw [show ((2 ^ 28 : ℕ) : ℝ) = 2 ^ 28 by norm_num] at this; exact this
      have hU0 := ulpW_pos (c * 2 ^ 28)
      have hmono : ulpW (c * 2 ^ 28) ≤ ulpW ((c + 1) * 2 ^ 28) := ulpW_mono (by omega)
      refine ⟨?_, hmono⟩
      rw [show wordAbs (c * 2 ^ 28) + L * ulpW (c * 2 ^ 28) -
        (wordAbs (c * 2 ^ 28) + 2 ^ 28 * ulpW (c * 2 ^ 28)) =
        -((2 ^ 28 - L) * ulpW (c * 2 ^ 28)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith only [hl2]) hU0.le)]
      have : (2 ^ 28 - L) * ulpW (c * 2 ^ 28) ≤ W * ulpW (c * 2 ^ 28) :=
        mul_le_mul_of_nonneg_right (by linarith only [hl']) hU0.le
      have h3 := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg W : (0 : ℝ) ≤ W)
      linarith only [this, h3]
  obtain ⟨hb, hU⟩ := key
  set V := ulpW (cb * 2 ^ 28)
  have hV0 : 0 < V := ulpW_pos _
  refine ⟨by omega, by omega, ?_⟩
  have hlt' : wordAbs a < 2 ^ 53 * V := by nlinarith only [hlt, hU]
  rw [habs] at hd
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hTU : δ * |T| ≤ δ * (2 ^ 53 + 2 ^ 40) * V := by
    have h1 : |T| * (1 - 1 / 2 ^ 38) ≤ wordAbs a := by
      have := mul_le_mul_of_nonneg_right hδ (abs_nonneg T)
      linarith only [d2, this]
    have h2 : |T| ≤ (2 ^ 53 + 2 ^ 40) * V := by nlinarith only [h1, hlt', hV0, abs_nonneg T]
    have h3 := mul_le_mul_of_nonneg_left h2 hδ0
    linarith only [h3]
  calc |(|T| - wordAbs (cb * 2 ^ 28))| ≤ |(|T| - wordAbs a)| + |wordAbs a - wordAbs (cb * 2 ^ 28)| :=
        abs_sub_le _ _ _
    _ ≤ (W + δ * (2 ^ 53 + 2 ^ 40)) * V := by
        have : |(|T| - wordAbs a)| ≤ δ * |T| := by
          rw [abs_le]; constructor <;> linarith only [d1, d2]
        linarith only [this, hb, hTU]

/-- The same within `2^-49·|T|` and 32 words. -/
theorem near_b {y : Binary64} (fy : Fin64 y) {T : ℝ} (hT1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |T|)
    (hT2 : |T| ≤ 2 ^ 100) (h : |val y - T| ≤ 1 / 2 ^ 49 * |T|)
    (hL : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 ≤ 31 ∨
      2 ^ 28 - 32 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28) :
    922 * 2 ^ 24 ≤ (ExecFloat.Binary.toNatBits y % 2 ^ 63 + 2 ^ 27) / 2 ^ 28 ∧
    (ExecFloat.Binary.toNatBits y % 2 ^ 63 + 2 ^ 27) / 2 ^ 28 < 2 ^ 35 ∧
    |(|T| - wordAbs ((ExecFloat.Binary.toNatBits y % 2 ^ 63 + 2 ^ 27) / 2 ^ 28 * 2 ^ 28))| ≤
      49 * ulpW ((ExecFloat.Binary.toNatBits y % 2 ^ 63 + 2 ^ 27) / 2 ^ 28 * 2 ^ 28) := by
  obtain ⟨h1, h2, h3⟩ := near_bE (W := 32) fy (by norm_num) (by norm_num) (by norm_num) hT1 hT2 h
    (hL.imp (by omega) (by omega))
  exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right (by norm_num) (ulpW_pos _).le)⟩

/-- `2^28·ulp(cb·2^28) = 2^(Eb - 1047)`. -/
private theorem v_eq (cb : ℕ) :
    (2 : ℝ) ^ 28 * ulpW (cb * 2 ^ 28) = 2 ^ (((cb / 2 ^ 24 : ℕ) : ℤ) - 1047) := by
  unfold ulpW
  rw [show cb * 2 ^ 28 / 2 ^ 52 = cb / 2 ^ 24 by omega, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 1; push_cast; ring

/-- **The integer relation** between `|x| = T³` and `b³`. -/
theorem int_rel {wdn cb : ℕ} {Tm K : ℝ} (hK : K ≤ 2 ^ 16) (h29 : wdn % 2 ^ 29 = 0)
    (hx : Tm ^ 3 = wordAbs (wdn % 2 ^ 63)) (hT0 : 0 ≤ Tm)
    (hn : |Tm - wordAbs (cb * 2 ^ 28)| ≤ K * ulpW (cb * 2 ^ 28)) :
    ∃ s : ℕ, wdn % 2 ^ 63 / 2 ^ 52 + 2095 = 3 * (cb / 2 ^ 24) + s ∧ s < 64 ∧
      (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * 2 ^ s <
        (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) + 2 ^ 62 ∧
      (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) <
        (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * 2 ^ s + 2 ^ 62 ∧
      ((2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * 2 ^ s =
        (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) ↔
          Tm = wordAbs (cb * 2 ^ 28)) ∧
      ((2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) <
        (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * 2 ^ s ↔ wordAbs (cb * 2 ^ 28) < Tm) := by
  set E := wdn % 2 ^ 63 / 2 ^ 52
  set X := (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29
  set B := 2 ^ 24 + cb % 2 ^ 24 with hBd
  set eb := cb / 2 ^ 24
  set V := ulpW (cb * 2 ^ 28)
  have hV0 : 0 < V := ulpW_pos _
  have hXe : X * 2 ^ 29 = 2 ^ 52 + wdn % 2 ^ 52 := by omega
  have hX1 : 2 ^ 23 ≤ X := by omega
  have hX2 : X < 2 ^ 24 := by omega
  have hB1 : 2 ^ 24 ≤ B := by omega
  have hB2 : B < 2 ^ 25 := by omega
  -- the values
  have hxv : wordAbs (wdn % 2 ^ 63) = X * (2 ^ 29 * 2 ^ ((E : ℤ) - 1075)) := by
    unfold wordAbs
    rw [show wdn % 2 ^ 63 % 2 ^ 52 = wdn % 2 ^ 52 by omega,
      show ((2 ^ 52 + wdn % 2 ^ 52 : ℕ) : ℝ) = (X : ℝ) * 2 ^ 29 by rw [← hXe]; push_cast; ring]
    ring
  have hbv : wordAbs (cb * 2 ^ 28) = B * (2 ^ 28 * V) := by
    unfold wordAbs V ulpW
    rw [show cb * 2 ^ 28 % 2 ^ 52 = cb % 2 ^ 24 * 2 ^ 28 by omega,
      show ((2 ^ 52 + cb % 2 ^ 24 * 2 ^ 28 : ℕ) : ℝ) = (B : ℝ) * 2 ^ 28 by rw [hBd]; push_cast; ring]
    ring
  set Z := (2 : ℝ) ^ 28 * V
  have hZ : Z = 2 ^ ((eb : ℤ) - 1047) := v_eq cb
  have hZ0 : 0 < Z := by positivity
  set sZ : ℤ := (E : ℤ) + 2095 - 3 * eb
  have hsc : (2 : ℝ) ^ 29 * 2 ^ ((E : ℤ) - 1075) = 2 ^ sZ * Z ^ 3 := by
    rw [hZ, ← zpow_natCast (2 ^ ((eb : ℤ) - 1047)), ← zpow_mul, ← zpow_add₀ (by norm_num),
      ← zpow_natCast (2 : ℝ) 29, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  have hx3 : Tm ^ 3 = X * 2 ^ sZ * Z ^ 3 := by rw [hx, hxv, hsc]; ring
  have hb3 : wordAbs (cb * 2 ^ 28) ^ 3 = (B : ℝ) * B * B * Z ^ 3 := by rw [hbv]; ring
  -- `|X·2^s - B³| < 2^50`
  set bb := wordAbs (cb * 2 ^ 28)
  have hbV : bb < 2 ^ 53 * V := wordAbs_lt_ulp _
  have hb0 : 0 < bb := wordAbs_pos _
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  have hKV : K * V ≤ 2 ^ 16 * V := mul_le_mul_of_nonneg_right hK hV0.le
  have hTm : Tm ≤ 2 ^ 54 * V := by linarith only [n2, hbV, hV0, hKV]
  have hK0 : (0 : ℝ) ≤ 2 ^ 54 * V := (mul_pos (by norm_num) hV0).le
  have hS0 : 0 ≤ Tm ^ 2 + Tm * bb + bb ^ 2 := by
    have := mul_nonneg hT0 hb0.le; nlinarith only [this, sq_nonneg Tm, sq_nonneg bb]
  have hS : Tm ^ 2 + Tm * bb + bb ^ 2 ≤ 3 * (2 ^ 54 * V) ^ 2 := by
    have h1 : bb ≤ 2 ^ 54 * V := by linarith only [hbV, hV0]
    have p1 := mul_le_mul hTm hTm hT0 hK0
    have p2 := mul_le_mul hTm h1 hb0.le hK0
    have p3 := mul_le_mul h1 h1 hb0.le hK0
    rw [sq, sq, sq]
    linarith only [p1, p2, p3]
  have hcube : |Tm ^ 3 - bb ^ 3| ≤ K * V * (3 * (2 ^ 54 * V) ^ 2) := by
    rw [show Tm ^ 3 - bb ^ 3 = (Tm - bb) * (Tm ^ 2 + Tm * bb + bb ^ 2) by ring, abs_mul,
      abs_of_nonneg hS0]
    exact mul_le_mul hn hS hS0 ((abs_nonneg _).trans hn)
  have e3 : Tm ^ 3 - bb ^ 3 = ((X : ℝ) * 2 ^ sZ - B * B * B) * Z ^ 3 := by rw [hx3, hb3]; ring
  rw [e3, abs_mul, abs_of_pos (pow_pos hZ0 3)] at hcube
  have hZ3 : Z ^ 3 = 2 ^ 84 * V ^ 3 := by rw [show Z = 2 ^ 28 * V from rfl]; ring
  rw [hZ3] at hcube
  have hd : |(X : ℝ) * 2 ^ sZ - B * B * B| < 2 ^ 50 := by
    have hV3 : 0 < 2 ^ 84 * V ^ 3 := by have := pow_pos hV0 3; positivity
    have : |(X : ℝ) * 2 ^ sZ - B * B * B| * (2 ^ 84 * V ^ 3) ≤ 3 * K * 2 ^ 24 * (2 ^ 84 * V ^ 3) := by
      refine hcube.trans (le_of_eq ?_); ring
    have := le_of_mul_le_mul_right this hV3
    linarith only [this, hK]
  obtain ⟨d1, d2⟩ := abs_lt.1 hd
  -- `48 ≤ s ≤ 52`
  have hX1' : (2 : ℝ) ^ 23 ≤ X := by exact_mod_cast hX1
  have hX2' : (X : ℝ) < 2 ^ 24 := by exact_mod_cast hX2
  have hB1' : (2 : ℝ) ^ 24 ≤ B := by exact_mod_cast hB1
  have hB2' : (B : ℝ) < 2 ^ 25 := by exact_mod_cast hB2
  have hBBB1 : (2 : ℝ) ^ 72 ≤ B * B * B := by
    have := mul_le_mul (mul_le_mul hB1' hB1' (by positivity) (by positivity)) hB1' (by positivity)
      (by positivity)
    linarith only [this]
  have hBBB2 : (B : ℝ) * B * B ≤ 2 ^ 75 := by
    have := mul_le_mul (mul_le_mul hB2'.le hB2'.le (by positivity) (by positivity)) hB2'.le
      (by positivity) (by positivity)
    linarith only [this]
  have hs1 : 48 ≤ sZ := by
    by_contra hc
    have : (2 : ℝ) ^ sZ ≤ 2 ^ (47 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (X : ℝ) * 2 ^ sZ ≤ 2 ^ 24 * 2 ^ (47 : ℤ) :=
      mul_le_mul hX2'.le this (by positivity) (by positivity)
    norm_num at this
    linarith only [this, d1, hBBB1]
  have hs2 : sZ ≤ 52 := by
    by_contra hc
    have : (2 : ℝ) ^ (53 : ℤ) ≤ 2 ^ sZ := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 23 * 2 ^ (53 : ℤ) ≤ X * 2 ^ sZ :=
      mul_le_mul hX1' this (by positivity) (by positivity)
    norm_num at this
    linarith only [this, d2, hBBB2]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, sZ = s := ⟨sZ.toNat, by omega⟩
  rw [hs, zpow_natCast] at d1 d2 hx3
  refine ⟨s, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have : ((X * 2 ^ s : ℕ) : ℝ) < ((B * B * B + 2 ^ 62 : ℕ) : ℝ) := by
      push_cast; linarith only [d2]
    exact_mod_cast this
  · have : ((B * B * B : ℕ) : ℝ) < ((X * 2 ^ s + 2 ^ 62 : ℕ) : ℝ) := by
      push_cast; linarith only [d1]
    exact_mod_cast this
  · have hc : Tm = bb ↔ Tm ^ 3 = bb ^ 3 := ⟨fun h => by rw [h], fun h => pow3_strictMono.injective h⟩
    rw [hc, hx3, hb3]
    have hZ3' : (0 : ℝ) < Z ^ 3 := by positivity
    constructor
    · intro h
      have := congrArg (fun k : ℕ => (k : ℝ)) h
      push_cast at this
      rw [this]
    · intro h
      have := mul_right_cancel₀ hZ3'.ne' h
      exact_mod_cast this
  · rw [← pow3_strictMono.lt_iff_lt]
    show _ ↔ bb ^ 3 < Tm ^ 3
    rw [hx3, hb3]
    have hZ3' : (0 : ℝ) < Z ^ 3 := by positivity
    rw [mul_lt_mul_iff_left₀ hZ3']
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h

/-- **The grid point `b` is a binary32 value** when its 25-bit significand `B` is even (`T = ±b`
then has 24 bits). -/
theorem onGrid_of_even {cb : ℕ} {T : ℝ} (hcb1 : 922 * 2 ^ 24 ≤ cb)
    (hev : 2 ∣ 2 ^ 24 + cb % 2 ^ 24) (hT : |T| = wordAbs (cb * 2 ^ 28)) :
    Mathri.F32.OnGrid T := by
  obtain ⟨k, hk⟩ := hev
  set V := ulpW (cb * 2 ^ 28)
  have hbv : wordAbs (cb * 2 ^ 28) = ((2 ^ 24 + cb % 2 ^ 24 : ℕ) : ℝ) * (2 ^ 28 * V) := by
    unfold wordAbs V ulpW
    rw [show cb * 2 ^ 28 % 2 ^ 52 = cb % 2 ^ 24 * 2 ^ 28 by omega,
      show ((2 ^ 52 + cb % 2 ^ 24 * 2 ^ 28 : ℕ) : ℝ) =
        ((2 ^ 24 + cb % 2 ^ 24 : ℕ) : ℝ) * 2 ^ 28 by push_cast; ring]
    ring
  have hZ : (2 : ℝ) ^ 28 * V = 2 ^ (((cb / 2 ^ 24 : ℕ) : ℤ) - 1047) := v_eq cb
  have hk2 : ((2 ^ 24 + cb % 2 ^ 24 : ℕ) : ℝ) = 2 * k := by rw [hk]; push_cast; ring
  have hk3 : |(k : ℤ)| < 2 ^ 24 := by
    rw [abs_of_nonneg (by positivity)]; have : k < 2 ^ 24 := by omega
    exact_mod_cast this
  have he : -149 ≤ ((cb / 2 ^ 24 : ℕ) : ℤ) - 1046 := by omega
  have hb : wordAbs (cb * 2 ^ 28) = ((k : ℤ) : ℝ) * 2 ^ (((cb / 2 ^ 24 : ℕ) : ℤ) - 1046) := by
    rw [hbv, hZ, hk2, show (((cb / 2 ^ 24 : ℕ) : ℤ) - 1046) = (((cb / 2 ^ 24 : ℕ) : ℤ) - 1047) + 1
      by ring, zpow_add_one₀ (by norm_num)]
    push_cast; ring
  rcases abs_cases T with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, hb] at hT
    rw [hT]; exact Mathri.F32.onGrid_of_int _ _ hk3 he
  · have : T = (((-(k : ℤ) : ℤ)) : ℝ) * 2 ^ (((cb / 2 ^ 24 : ℕ) : ℤ) - 1046) := by
      rw [h, hb] at hT; rw [Int.cast_neg, neg_mul]; linarith only [hT]
    rw [this]; exact Mathri.F32.onGrid_of_int _ _ (by rwa [abs_neg]) he

end Mathri.Cbrt.F32
