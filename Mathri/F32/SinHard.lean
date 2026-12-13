/-
The hard cases of the binary32 `sin` and `cos` TMD proofs: a lane computed alone (`laneAt`, at
the precision of its enclosures) lies within less than half an ulp of the value of the given word
(`hardSin`), so it rounds to that word (`hardSin_sound`).
-/
module

public import Mathri.F32.SinRegion
public import Mathri.F32.Bits
import Mathri.F32.ScaleReal

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-- The enclosure `[lo, hi]` of `2^P·|F|` rounds to `N·2^(E-150)`, `u = 2^(P+E-151)` half of its
ulp: strictly within `(N ∓ 1/2)·2u`, or, for `N = 2^23`, within `(2^24 - 1/4, 2^24 + 1/2)·u`
(below `2^23·2u` the ulp halves). -/
def hardIn (M : Nat) (u lo hi : Int) : Bool :=
  let N : Int := ((2 ^ 23 + M : Nat) : Int)
  if M = 0 then decide ((2 ^ 25 - 1) * u < 2 * lo) && decide (hi < (2 ^ 24 + 1) * u)
  else decide ((2 * N - 1) * u < lo) && decide (hi < (2 * N + 1) * u)

/-- Lane `J` rounds to the word `y = s·2^31 + E·2^23 + M` (`3 ≤ E < 255`): its enclosure of
`2^P·F` lies within half an ulp of `±(2^23 + M)·2^(E-150)` (`hardIn`). -/
def hardSin (C : SinCfg) (cs ds : List SQ) (x0 : SQ) (J y : Nat) : Bool :=
  let v := C.val (laneAt C.P cs ds x0 J)
  let E := y / 2 ^ 23 % 256
  let u : Int := ((pow2 (C.P + E - 151) : Nat) : Int)
  Nat.blt y (2 ^ 32) && Nat.ble 3 E && Nat.blt E 255 && Nat.ble 152 (C.P + E) &&
    if y / 2 ^ 31 = 0 then hardIn (y % 2 ^ 23) u v.1 v.2 else hardIn (y % 2 ^ 23) u (-v.2) (-v.1)

end Mathri.LaneGeo

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 10000 in
/-- A positive `F` with `2^P·F` strictly within `(N ∓ 1/2)·2^(E-150)·2^P` rounds to `N·2^(E-150)`,
`2^23 < N < 2^24`. -/
private theorem hard_mid {P E N : ℕ} (hE : 2 ≤ E) (hPE : 151 ≤ P + E) (hN1 : 2 ^ 23 < N) (hN2 : N < 2 ^ 24)
    {F : ℝ} {lo hi : ℤ} (hlo : (lo : ℝ) ≤ 2 ^ P * F) (hhi : 2 ^ P * F ≤ hi)
    (c1 : (2 * (N : ℤ) - 1) * ((2 ^ (P + E - 151) : ℕ) : ℤ) < lo)
    (c2 : hi < (2 * (N : ℤ) + 1) * ((2 ^ (P + E - 151) : ℕ) : ℤ)) :
    Model.roundAt fmt F = (N : ℝ) * 2 ^ ((E : ℤ) - 150) := by
  set g : ℤ := (E : ℤ) - 150 with hg
  have hP0 : (0 : ℝ) < 2 ^ P := by positivity
  have hu : (((2 ^ (P + E - 151) : ℕ) : ℤ) : ℝ) = 2 ^ P * (2 ^ g / 2) := by
    push_cast
    rw [← zpow_natCast, ← zpow_natCast (2 : ℝ) P, show g = ((P + E - 151 : ℕ) : ℤ) - P + 1 by omega,
      zpow_add_one₀ (by norm_num), zpow_sub₀ (by norm_num)]
    field_simp
  have r1 : ((2 * (N : ℤ) - 1 : ℤ) : ℝ) * (2 ^ P * (2 ^ g / 2)) < 2 ^ P * F := by
    rw [← hu]; exact lt_of_lt_of_le (by exact_mod_cast c1) hlo
  have r2 : 2 ^ P * F < ((2 * (N : ℤ) + 1 : ℤ) : ℝ) * (2 ^ P * (2 ^ g / 2)) := by
    rw [← hu]; exact lt_of_le_of_lt hhi (by exact_mod_cast c2)
  push_cast at r1 r2
  have s1 : ((2 * (N : ℝ) - 1) * (2 ^ g / 2)) < F := by
    have : 2 ^ P * ((2 * (N : ℝ) - 1) * (2 ^ g / 2)) < 2 ^ P * F := by linarith
    exact lt_of_mul_lt_mul_left this hP0.le
  have s2 : F < (2 * (N : ℝ) + 1) * (2 ^ g / 2) := by
    have : 2 ^ P * F < 2 ^ P * ((2 * (N : ℝ) + 1) * (2 ^ g / 2)) := by linarith
    exact lt_of_mul_lt_mul_left this hP0.le
  have hgp := two_zpow_pos' g
  have n1 : ((2 ^ 23 + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hN1
  have n2 : ((N + 1 : ℕ) : ℝ) ≤ ((2 ^ 24 : ℕ) : ℝ) := Nat.cast_le.2 hN2
  push_cast at n1 n2
  have ek : (2 : ℝ) ^ ((E : ℤ) - 127) = 2 ^ 23 * 2 ^ g := by
    rw [show (E : ℤ) - 127 = ((23 : ℕ) : ℤ) + g by push_cast; omega, zpow_add₀ two_ne_zero,
      zpow_natCast]
  have ek1 : (2 : ℝ) ^ ((E : ℤ) - 127 + 1) = 2 ^ 24 * 2 ^ g := by
    rw [show (E : ℤ) - 127 + 1 = ((24 : ℕ) : ℤ) + g by push_cast; omega, zpow_add₀ two_ne_zero,
      zpow_natCast]
  have m1 := mul_le_mul_of_nonneg_right n1 hgp.le
  have m2 := mul_le_mul_of_nonneg_right n2 hgp.le
  have h := round_near_eq (z := F) (k := (E : ℤ) - 127) (N := (N : ℤ)) (by omega)
    (by rw [ek]; linarith) (by rw [ek1]; linarith)
    (by
      rw [show (E : ℤ) - 127 - 23 = g by omega, abs_lt]; push_cast
      constructor <;> linarith)
  rw [h, show (E : ℤ) - 127 - 23 = g by omega]; push_cast; ring

/-- A passing `hardIn` rounds `F` to `(2^23 + M)·2^(E-150)`. -/
theorem hardIn_round {P E M : ℕ} (hE : 3 ≤ E) (hPE : 152 ≤ P + E) (hM : M < 2 ^ 23) {F : ℝ}
    {lo hi : ℤ} (hlo : (lo : ℝ) ≤ 2 ^ P * F) (hhi : 2 ^ P * F ≤ hi)
    (h : hardIn M ((2 ^ (P + E - 151) : ℕ) : ℤ) lo hi = true) :
    Model.roundAt fmt F = ((2 ^ 23 + M : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
  unfold hardIn at h
  dsimp only at h
  split at h
  · rename_i hM0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [hM0, Nat.add_zero]
    exact hard_pow hE hPE hlo hhi h.1 h.2
  · rename_i hM0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hard_mid (by omega) (by omega) (by omega) (by omega) hlo hhi h.1 h.2

/-- **A hard case**: a passing `hardSin` rounds lane `J` to the word `y`. -/
theorem hardSin_sound {C : SinCfg} {cs ds : List SQ} {x0 : SQ} {μ d : ℝ}
    (hcs : SEncList C.P cs d) (hds : SEncList C.P ds (2 ^ cs.length * d)) (hx0 : SEnc C.P x0 μ)
    {J y : ℕ} (hj : J / 2 ^ cs.length < 2 ^ ds.length) (h : hardSin C cs ds x0 J y = true) :
    Model.roundAt fmt (C.fn (μ + J * d)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  obtain ⟨v1, v2⟩ := C.val_enc (laneAt_enc hcs hds hx0 hj)
  unfold hardSin at h
  dsimp only at h
  generalize C.val (laneAt C.P cs ds x0 J) = v at h v1 v2
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hy, hE3⟩, hE⟩, hPE⟩, hs⟩ := h
  rw [pow2_eq] at hs
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits y : Binary32) = y :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) y hy
  have hfin : ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits y : Binary32) = true :=
    (fin_iff_word _).2 (by rw [hb]; omega)
  rw [val_of_word _ hfin (by rw [hb]; omega), hb]
  have hM := Nat.mod_lt y (by norm_num : 0 < 2 ^ 23)
  split at hs
  · rename_i hs0
    simp only [show ¬ y / 2 ^ 31 = 1 by omega, ↓reduceIte, one_mul]
    exact hardIn_round hE3 hPE hM v1 v2 hs
  · rename_i hs0
    have hs1 : y / 2 ^ 31 = 1 := by omega
    simp only [hs1, ↓reduceIte]
    have r := hardIn_round (F := -C.fn (μ + J * d)) hE3 hPE hM (lo := -v.2) (hi := -v.1)
      (by push_cast; linarith) (by push_cast; linarith) hs
    rw [show C.fn (μ + J * d) = -(-C.fn (μ + J * d)) by ring, Model.roundAt_neg_nearest, r]
    ring

end Mathri.F32
