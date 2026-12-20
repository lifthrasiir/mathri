/-
The output of `erf_cr`'s accurate path in any rounding mode: from the cell `n` of the 54-bit grid
(`Mathri.F64.g54`) that holds `|erf x|` and the sign word of `x`, the word of `erf x` rounded in the
caller's mode (`eaOut_round`), subnormal results included.

The mode is read from two probes, `±1 + ±2^-60` and `±1 - ±2^-60` rounded in it (the sign of `x`):
the first moves off `±1` when the magnitude rounds up, the second when it rounds down. The word is
then `⌊n/2⌋`, plus `1` when the magnitude rounds up, plus `n mod 2` when it rounds to nearest, with
the sign bit of `x`.
-/
module

public import Mathri.F64.CellRound
public import Mathri.IR.LinWord
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.IR.Lin

set_option exponentiation.threshold 2000

/-- The probes: how far `±1 + ±2^-60` and `±1 - ±2^-60`, rounded in `m`, move off `±1`, in words
(`sg` the sign word). -/
def eaProbe (m : Mode) (sg : BitVec 64) : BitVec 64 × BitVec 64 :=
  let y := (ExecFloat.Binary.ofNatBits (sg ||| 0x3ff0000000000000#64).toNat : Binary64)
  let t := (ExecFloat.Binary.ofNatBits (sg ||| 0x3c30000000000000#64).toNat : Binary64)
  (bits64 (add64M m y t) - bits64 y, bits64 y - bits64 (sub64M m y t))

/-- The output word from the cell `n` and the sign word `sg`. -/
def eaOutW (m : Mode) (sg n : BitVec 64) : BitVec 64 :=
  (n >>> 1) + ((eaProbe m sg).1 + ((1#64 - (eaProbe m sg).1 - (eaProbe m sg).2) &&& n)) + sg

/-- The mode in which the magnitude rounds. -/
def magMode (m : Mode) (b : Bool) : Mode := if b then m.negate else m

/-- What the probes give, by mode and sign. -/
def probeUp : Mode → ℕ
  | .up | .away => 1
  | _ => 0

def probeDn : Mode → ℕ
  | .down | .towardZero => 1
  | _ => 0

set_option maxRecDepth 8000 in
theorem eaProbe_eq (m : Mode) (b : Bool) :
    eaProbe m (sgw b) = (ow (probeUp (magMode m b)), ow (probeDn (magMode m b))) := by
  cases m <;> cases b <;> decide +kernel

/-- `⌊n/2⌋ + inc` is the half of `cellSel`. -/
private theorem out_half (mm : Mode) (n : ℕ) :
    n / 2 + (probeUp mm + (1 - probeUp mm - probeDn mm) * (n % 2)) = cellSel mm n / 2 := by
  cases mm <;> simp only [probeUp, probeDn, cellSel] <;> omega

theorem eaOutW_toNat (m : Mode) (b : Bool) {n : ℕ} (hn : n < 2 ^ 63) :
    (eaOutW m (sgw b) (ow n)).toNat = (if b then 2 ^ 63 else 0) + cellSel (magMode m b) n / 2 := by
  unfold eaOutW
  rw [eaProbe_eq]
  dsimp only
  set mm := magMode m b
  have hu : probeUp mm ≤ 1 := by cases mm <;> simp [probeUp]
  have hd : probeDn mm ≤ 1 := by cases mm <;> simp [probeDn]
  have hud : probeUp mm + probeDn mm ≤ 1 := by cases mm <;> simp [probeUp, probeDn]
  have h1 : 1#64 - ow (probeUp mm) - ow (probeDn mm) = ow (1 - probeUp mm - probeDn mm) := by
    rw [show (1#64) = ow 1 from rfl, ow_sub (by omega) (by norm_num), ow_sub (by omega) (by omega)]
  have h2 : ow (1 - probeUp mm - probeDn mm) &&& ow n = ow ((1 - probeUp mm - probeDn mm) * (n % 2)) := by
    apply BitVec.eq_of_toNat_eq
    rcases Nat.lt_or_ge (probeUp mm + probeDn mm) 1 with h | h
    · rw [show 1 - probeUp mm - probeDn mm = 1 by omega, Nat.one_mul, BitVec.toNat_and,
        ow_toNat (by norm_num), ow_toNat (by omega), ow_toNat (by omega), Nat.one_and_eq_mod_two]
    · rw [show 1 - probeUp mm - probeDn mm = 0 by omega, Nat.zero_mul]
      simp
  rw [h1, h2, ow_shr (by omega), pow_one, ow_add, ow_add, out_half]
  have hc : cellSel mm n ≤ n + 2 := by cases mm <;> simp only [cellSel] <;> omega
  unfold sgw
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [show (0#64) = ow 0 from rfl, ow_add, ow_toNat (by omega), Nat.add_zero]
  · simp only [↓reduceIte]
    rw [show (0x8000000000000000#64) = ow (2 ^ 63) from rfl, ow_add, ow_toNat (by omega), Nat.add_comm]

/-- The value of the word `k` with a sign: `±g54(2k)`. -/
theorem val_word_g54 (b : Bool) {k : ℕ} (hk : k < 0x7fd0000000000000) :
    Fin64 (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + k) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((if b then 2 ^ 63 else 0) + k) : Binary64) =
        (if b then -1 else 1) * g54 (2 * k) := by
  rcases Nat.lt_or_ge k (2 ^ 52) with h | h
  · obtain ⟨f, v⟩ := val_ofNatBits_grid b 0 k (by omega) (by norm_num) (Or.inl rfl)
    simp only [Nat.zero_mul, Nat.add_zero] at f v
    have hg : g54 (2 * k) = (k : ℝ) * 2 ^ (-1074 : ℤ) := by
      unfold g54
      rw [ite_eq_left (by omega)]
      push_cast
      rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ two_ne_zero]
      ring
    refine ⟨f, ?_⟩
    rw [v, hg, show ((0 : ℕ) : ℤ) - 1074 = -1074 by norm_num]
    ring
  · set E := k / 2 ^ 52
    set f := k % 2 ^ 52
    have hk' : k = (E - 1) * 2 ^ 52 + (2 ^ 52 + f) := by omega
    obtain ⟨fi, v⟩ := val_ofNatBits_grid b (E - 1) (2 ^ 52 + f) (by omega) (by omega)
      (Or.inr (by omega))
    have e : (if b then 2 ^ 63 else 0) + (E - 1) * 2 ^ 52 + (2 ^ 52 + f) =
        (if b then 2 ^ 63 else 0) + k := by rw [add_assoc, ← hk']
    simp only [e] at fi v
    have hE : 1 ≤ E := by omega
    have hg : g54 (2 * k) = ((2 ^ 52 + f : ℕ) : ℝ) * 2 ^ (((E - 1 : ℕ) : ℤ) - 1074) := by
      unfold g54
      rw [ite_eq_right (by omega), show 2 * k % 2 ^ 53 = 2 * f by omega,
        show 2 * k / 2 ^ 53 = E by omega, show ((E - 1 : ℕ) : ℤ) = (E : ℤ) - 1 by omega]
      push_cast
      rw [show ((E : ℤ) - 1076) = ((E : ℤ) - 1 - 1074) - 1 by ring, zpow_sub₀ (by norm_num)]
      ring
    refine ⟨fi, ?_⟩
    rw [v, hg]
    ring

/-- **The output is `v` rounded in the mode `m`**, for `v` (with the sign `b`) strictly inside
the cell `n ≥ 2`. -/
theorem eaOut_round (m : Mode) (b : Bool) {n : ℕ} (hn : 2 ≤ n) (hn2 : n < 2 ^ 63) {v : ℝ}
    (hv1 : g54 n < |v|) (hv2 : |v| < g54 (n + 1)) (hs : v < 0 ↔ b = true) :
    Fin64 (ExecFloat.Binary.ofNatBits (eaOutW m (sgw b) (ow n)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (eaOutW m (sgw b) (ow n)).toNat : Binary64) =
        Model.roundAt fmt v m := by
  rw [eaOutW_toNat m b hn2]
  have hc : cellSel (magMode m b) n ≤ n + 2 := by cases magMode m b <;> simp only [cellSel] <;> omega
  have hev : 2 * (cellSel (magMode m b) n / 2) = cellSel (magMode m b) n := by
    cases magMode m b <;> simp only [cellSel] <;> omega
  obtain ⟨f, hval⟩ := val_word_g54 b (k := cellSel (magMode m b) n / 2) (by omega)
  refine ⟨f, ?_⟩
  rw [hval, hev]
  cases b
  · have h0 : 0 ≤ v := not_lt.1 fun h => absurd (hs.1 h) Bool.false_ne_true
    rw [abs_of_nonneg h0] at hv1 hv2
    rw [roundAt_cell m n hv1 hv2]
    simp [magMode]
  · have h0 : v < 0 := hs.2 rfl
    rw [abs_of_neg h0] at hv1 hv2
    have e := Model.roundAt_neg fmt (-v) m
    rw [neg_neg] at e
    rw [e, roundAt_cell m.negate n hv1 hv2]
    simp [magMode]

end Mathri.Erf
