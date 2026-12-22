/-
The binary32 output of the accurate path of `compoundnf_cr` (`cmOut`), from the sum of the binary64
`pow`'s accurate exponential: with `N = 2^256 + R`, `2^256 ≤ N < 2^257`, and
`c = 2^(ie' - 2304)`, a real `v` with `|v - N·c| < 2^120·c` rounds to the word `cmOut R ie'`
when it is far from the rounding boundaries in the sense of `CmFar` (`cmOut_spec`).

The rounding position is bit `s = 232 + a` of `N` (`a = pfA ie'`, the subnormal shift of `powf`'s
output, capped at `26`), `H = 2^s` the half step and `J± = ⌊(N ± 2^120)/H⌋`. When `J+ = J-`, or
`J+` is even, `v` is within half a step of `Q·2H`, `Q = ⌊(J+ + 1)/2⌋` (`Mathri.Pow.paJ_near`).
Otherwise the midpoint `J+·H` lies within `2^120` of `N`, so within `2^121·c ≤ 2^-134·v` of `v`:
`CmFar` makes `v` that midpoint (`cm_mid`), which rounds to the even neighbour
(`Mathri.Pow.pf_tie`). The word adds `max(0, ie + 126)·2^23` and stops at `+∞`, as `powf`'s.
-/
module

public import Mathri.Compoundn.F32.CR.Far
public import Mathri.Pow.F32.CR.AccWord
import Mathri.Pow.F64.CR.AccOut
import Mathri.F32.RoundNear

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-! ## The model -/

/-- The half-width, in units of `c`, of the window around `N` tested for a midpoint. -/
def cmEU : ℕ := 2 ^ 120

/-- The significand: `N` rounded at bit `232 + a`, a midpoint within `2^120` taken as exact. -/
def cmQ (N a : ℕ) : ℕ :=
  if (N + cmEU) / 2 ^ (232 + a) ≠ (N - cmEU) / 2 ^ (232 + a) ∧
      (N + cmEU) / 2 ^ (232 + a) % 2 = 1 then
    ((N + cmEU) / 2 ^ (232 + a) + 1) / 2 - ((N + cmEU) / 2 ^ (232 + a) + 1) / 2 % 2
  else ((N + cmEU) / 2 ^ (232 + a) + 1) / 2

/-- **The output word.** -/
def cmOut (R ie' : ℕ) : ℕ := min (cmQ (2 ^ 256 + R) (pfA ie') + pfE ie' * 2 ^ 23) 0x7f800000

/-! ## The significand's range -/

private theorem cmQ_le_Jp (N a : ℕ) : cmQ N a ≤ ((N + cmEU) / 2 ^ (232 + a) + 1) / 2 := by
  unfold cmQ
  generalize (N + cmEU) / 2 ^ (232 + a) = A
  generalize (N - cmEU) / 2 ^ (232 + a) = B
  split_ifs <;> omega

private theorem cmQ_ge_Jp (N a : ℕ) : ((N + cmEU) / 2 ^ (232 + a) + 1) / 2 ≤ cmQ N a + 1 := by
  unfold cmQ
  generalize (N + cmEU) / 2 ^ (232 + a) = A
  generalize (N - cmEU) / 2 ^ (232 + a) = B
  split_ifs <;> omega

private theorem cmQ_bounds {N ie' : ℕ} (hN1 : 2 ^ 256 ≤ N) (hN2 : N < 2 ^ 257) :
    cmQ N (pfA ie') ≤ 2 ^ 24 ∧ (1922 ≤ ie' → 2 ^ 23 ≤ cmQ N (pfA ie')) ∧
      (ie' < 1922 → cmQ N (pfA ie') ≤ 2 ^ 23) ∧ (26 ≤ pfA ie' → cmQ N (pfA ie') = 0) := by
  have q1 := cmQ_le_Jp N (pfA ie')
  have q2 := cmQ_ge_Jp N (pfA ie')
  have hreg := pfA_cases ie'
  have hEU : cmEU = 2 ^ 120 := rfl
  have hJ : (N + cmEU) / 2 ^ (232 + pfA ie') ≤ 2 ^ 25 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have : 2 ^ 232 ≤ 2 ^ (232 + pfA ie') := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 25 * 2 ^ 232 ≤ 2 ^ 25 * 2 ^ (232 + pfA ie') := Nat.mul_le_mul_left _ this
    omega
  refine ⟨by omega, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have ha : pfA ie' = 0 := by rcases hreg with ⟨-, h0, -⟩ | ⟨h1, -⟩ <;> omega
    rw [ha] at q2 ⊢
    have : 2 ^ 24 ≤ (N + cmEU) / 2 ^ (232 + 0) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]; omega
    unfold cmQ; split_ifs <;> omega
  · have ha : 0 < pfA ie' := by rcases hreg with ⟨h1, -⟩ | ⟨-, h0, -⟩ <;> omega
    have : (N + cmEU) / 2 ^ (232 + pfA ie') ≤ 2 ^ 24 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
      have : 2 ^ 233 ≤ 2 ^ (232 + pfA ie') := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ 24 * 2 ^ 233 ≤ 2 ^ 24 * 2 ^ (232 + pfA ie') := Nat.mul_le_mul_left _ this
      omega
    omega
  · have : (N + cmEU) / 2 ^ (232 + pfA ie') = 0 := by
      apply Nat.div_eq_of_lt
      have : 2 ^ 258 ≤ 2 ^ (232 + pfA ie') := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    unfold cmQ; rw [this]; simp

/-! ## At a midpoint -/

/-- **`v` is the midpoint** `m` between `P₀·2^K` and `(P₀ + 1)·2^K`, when it is within `δ` of it
with `δ < v/2^130 < 2^K/2 - δ`, by `CmFar`. -/
theorem cm_mid {v m δ : ℝ} {P0 : ℕ} {K : ℤ} (hm : m = (2 * P0 + 1) * (2 ^ K / 2))
    (hvm : |v - m| < δ) (hb1 : δ < v / 2 ^ 130) (hb2 : v / 2 ^ 130 + δ < 2 ^ K / 2)
    (hfar : CmFar v)
    (hr0 : ∀ z, (P0 : ℝ) * 2 ^ K ≤ z → z < P0 * 2 ^ K + 2 ^ K / 2 →
      Model.roundAt fmt z = P0 * 2 ^ K)
    (hr1 : ∀ z, ((P0 : ℝ) + 1) * 2 ^ K - 2 ^ K / 2 < z → z ≤ ((P0 : ℝ) + 1) * 2 ^ K →
      Model.roundAt fmt z = ((P0 : ℝ) + 1) * 2 ^ K) :
    v = m := by
  have hv := abs_lt.1 hvm
  set b := v / 2 ^ 130 with hb
  have e0 : m = P0 * 2 ^ K + 2 ^ K / 2 := by rw [hm]; ring
  have e1 : m = ((P0 : ℝ) + 1) * 2 ^ K - 2 ^ K / 2 := by rw [hm]; ring
  have r0 := hr0 (v - b) (by linarith only [e0, hv.1, hb2]) (by linarith only [e0, hv.2, hb1])
  have r1 := hr1 (v + b) (by linarith only [e1, hv.1, hb1]) (by linarith only [e1, hv.2, hb2])
  have hK0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  rcases hfar with h | h
  · rw [r0, r1] at h; linarith only [h, hK0]
  · rw [r0, r1] at h; rw [hm]; linarith only [h]

/-! ## The rounding -/

set_option maxHeartbeats 800000 in
/-- **The significand rounds `v`**, for `v` within `2^120·c` of `N·c`, with `CmFar` from `2^-151`
up. -/
theorem cm_round {v : ℝ} {N ie' : ℕ} (hN1 : 2 ^ 256 ≤ N) (hN2 : N < 2 ^ 257)
    (hv : |v - N * (2 : ℝ) ^ ((ie' : ℤ) - 2304)| < 2 ^ 120 * (2 : ℝ) ^ ((ie' : ℤ) - 2304))
    (hfar : 1 / 2 ^ 151 ≤ v → CmFar v) :
    Model.roundAt fmt v = cmQ N (pfA ie') * (2 : ℝ) ^ ((ie' : ℤ) - 2071 + pfA ie') := by
  set a := pfA ie' with ha
  set c := (2 : ℝ) ^ ((ie' : ℤ) - 2304) with hcd
  set K := (ie' : ℤ) - 2071 + a with hKd
  set H := 2 ^ (232 + a) with hHd
  have hc : 0 < c := zpow_pos (by norm_num) _
  have hreg := pfA_cases ie'
  rw [← ha] at hreg
  have hEU : cmEU = 2 ^ 120 := rfl
  have hH1 : 2 ^ 232 ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hHr : (H : ℝ) = 2 ^ (232 + a) := by rw [hHd]; push_cast; ring
  have hK : (2 : ℝ) ^ K = 2 * H * c := by
    have e : (2 : ℝ) * H = 2 ^ ((233 + a : ℕ) : ℤ) := by
      rw [hHr, zpow_natCast, show 233 + a = (232 + a) + 1 by ring, pow_succ]; ring
    rw [e, hcd, hKd, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  have hK0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hzp : ∀ j : ℤ, (2 : ℝ) ^ (K + j) = 2 ^ K * 2 ^ j := fun j => zpow_add₀ (by norm_num) K j
  have hv' := abs_lt.1 hv
  have hNr1 : (2 : ℝ) ^ 256 ≤ N := by exact_mod_cast hN1
  have hNr2 : (N : ℝ) < 2 ^ 257 := by exact_mod_cast hN2
  have hNc1 : 2 ^ 256 * c ≤ N * c := mul_le_mul_of_nonneg_right hNr1 hc.le
  have hNc2 : N * c ≤ 2 ^ 257 * c := mul_le_mul_of_nonneg_right hNr2.le hc.le
  have hHc : (2 : ℝ) ^ 232 * c ≤ H * c := by
    have : (2 : ℝ) ^ 232 ≤ H := by exact_mod_cast hH1
    exact mul_le_mul_of_nonneg_right this hc.le
  -- at `a = 0`, `2^K = 2^233·c`
  have hK0a : a = 0 → (2 : ℝ) ^ K = 2 ^ 233 * c := fun h => by
    rw [hK, hHr, h]; norm_num
  set Jp := (N + cmEU) / H with hJp
  set Jm := (N - cmEU) / H with hJm
  have hQd : cmQ N a = if Jp ≠ Jm ∧ Jp % 2 = 1 then (Jp + 1) / 2 - (Jp + 1) / 2 % 2
      else (Jp + 1) / 2 := rfl
  have hJ25 : Jp ≤ 2 ^ 25 := by
    rw [hJp, Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have : 2 ^ 25 * 2 ^ 232 ≤ 2 ^ 25 * H := Nat.mul_le_mul_left _ hH1
    omega
  have hJ24 : a = 0 → 2 ^ 24 ≤ Jp := fun h => by
    rw [hJp, Nat.le_div_iff_mul_le (by positivity), hHd, h]; omega
  have hJ24' : 0 < a → Jp ≤ 2 ^ 24 := fun h => by
    rw [hJp, Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have : 2 ^ 233 ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 24 * 2 ^ 233 ≤ 2 ^ 24 * H := Nat.mul_le_mul_left _ this
    omega
  have hJ0 : 26 ≤ a → Jp = 0 := fun h => by
    apply Nat.div_eq_of_lt
    have : 2 ^ 258 ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- the multiples of `2^K`
  have hmul : ∀ z : ℝ, (K ≤ -149 ∨ ((2 : ℝ) ^ (K + 23) ≤ z ∧ z < 2 ^ (K + 25))) →
      ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
    intro z hz
    rcases hz with hz | ⟨hz1, hz2⟩
    · exact roundAt_mul_of_le z hz
    · rcases le_or_gt K (-149) with hK1 | hK1
      · exact roundAt_mul_of_le z hK1
      · exact roundAt_mul_of_binade (by omega) hz1 hz2
  -- the regimes: `a = 0` and `-149 ≤ K`, or `K ≤ -149` with `K = -149` for `a ≤ 25`
  have hKreg : (a = 0 ∧ -149 ≤ K) ∨ (0 < a ∧ K ≤ -149 ∧ (a ≤ 25 → K = -149)) := by
    rcases hreg with ⟨hie, ha0, -⟩ | ⟨-, ha0, -, -, hK1, hK2⟩
    · left; omega
    · right; exact ⟨ha0, by omega, fun h => by have := hK2 h; omega⟩
  by_cases hw : Jp ≠ Jm ∧ Jp % 2 = 1
  · -- **a midpoint within the window**
    rw [hQd, ite_eq_left hw]
    obtain ⟨hne, hodd⟩ := hw
    have hm1 : Jm * H ≤ N - cmEU := Nat.div_mul_le_self _ _
    have hm2 : N - cmEU < (Jm + 1) * H := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
    have hp1 : Jp * H ≤ N + cmEU := Nat.div_mul_le_self _ _
    have hle : Jm ≤ Jp := Nat.div_le_div_right (by omega)
    have hJ : Jp = Jm + 1 := by
      have : Jp * H < (Jm + 2) * H := by
        have e : (Jm + 2) * H = (Jm + 1) * H + H := by ring
        omega
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    have ha26 : a < 26 := by
      by_contra h; rw [hJ0 (by omega)] at hodd; simp at hodd
    set P0 := Jp / 2 with hP0d
    have hJP : Jp = 2 * P0 + 1 := by omega
    have hP0lt : P0 < 2 ^ 24 := by omega
    have hK1 : -149 ≤ K := by
      rcases hKreg with ⟨-, h⟩ | ⟨-, -, h⟩
      · exact h
      · rw [h (by omega)]
    have hn : 2 ^ 23 ≤ P0 ∨ K = -149 := by
      rcases hKreg with ⟨h0, -⟩ | ⟨-, -, h⟩
      · left; have := hJ24 h0; omega
      · right; exact h (by omega)
    -- the multiples of `2^K` around the two neighbours
    have hP0r : (P0 : ℝ) < 2 ^ 24 := by exact_mod_cast hP0lt
    have hmz : ∀ z : ℝ, (P0 : ℝ) * 2 ^ K ≤ z → z ≤ ((P0 : ℝ) + 1) * 2 ^ K →
        ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
      intro z h1 h2
      rcases le_or_gt K (-149) with h | h
      · exact hmul z (Or.inl h)
      · have hP23 : (2 : ℝ) ^ 23 ≤ P0 := by
          rcases hn with hn | hn
          · exact_mod_cast hn
          · omega
        refine hmul z (Or.inr ⟨?_, ?_⟩)
        · rw [hzp]; norm_num; nlinarith only [h1, hP23, hK0]
        · rw [hzp]; norm_num; nlinarith only [h2, hP0r, hK0]
    have hP0g : OnGrid ((P0 : ℤ) * (2 : ℝ) ^ K) := pf_onGrid (by omega) (Or.inl hK1)
    have hP1g : OnGrid (((P0 + 1 : ℕ) : ℤ) * (2 : ℝ) ^ K) := pf_onGrid (by omega) (Or.inl hK1)
    have hr0 : ∀ z, (P0 : ℝ) * 2 ^ K ≤ z → z < P0 * 2 ^ K + 2 ^ K / 2 →
        Model.roundAt fmt z = P0 * 2 ^ K := by
      intro z h1 h2
      have e := roundAt_eq_of_near (hmz z h1 (by linarith only [h2, hK0])) hP0g (by
        push_cast; rw [abs_lt]; constructor <;> linarith only [h1, h2, hK0])
      push_cast at e; exact e
    have hr1 : ∀ z, ((P0 : ℝ) + 1) * 2 ^ K - 2 ^ K / 2 < z → z ≤ ((P0 : ℝ) + 1) * 2 ^ K →
        Model.roundAt fmt z = ((P0 : ℝ) + 1) * 2 ^ K := by
      intro z h1 h2
      have e := roundAt_eq_of_near (hmz z (by linarith only [h1, hK0]) h2) hP1g (by
        push_cast; rw [abs_lt]; constructor <;> linarith only [h1, h2, hK0])
      push_cast at e; exact e
    -- the midpoint `Jp·H·c` is within `2^121·c` of `v`
    set M := (2 * (P0 : ℝ) + 1) * (2 ^ K / 2) with hMd
    have hM : M = Jp * H * c := by
      rw [hMd, hK, hJP]; push_cast; ring
    have hJr1 : (Jp : ℝ) * H ≤ N + 2 ^ 120 := by
      have : ((Jp * H : ℕ) : ℝ) ≤ ((N + cmEU : ℕ) : ℝ) := by exact_mod_cast hp1
      rw [hEU] at this; push_cast at this
      linarith only [this, show (2 : ℝ) ^ 120 = 1329227995784915872903807060280344576 by norm_num]
    have hJr2 : (N : ℝ) - 2 ^ 120 < Jp * H := by
      have : ((N - cmEU : ℕ) : ℝ) < (((Jm + 1) * H : ℕ) : ℝ) := by exact_mod_cast hm2
      rw [Nat.cast_sub (by rw [hEU]; omega), hEU, ← hJ] at this
      push_cast at this
      linarith only [this, show (2 : ℝ) ^ 120 = 1329227995784915872903807060280344576 by norm_num]
    have hJc1 := mul_le_mul_of_nonneg_right hJr1 hc.le
    have hJc2 := mul_lt_mul_of_pos_right hJr2 hc
    have hvm : |v - M| < 2 ^ 121 * c := by
      rw [hM, abs_lt]; constructor <;> nlinarith only [hv'.1, hv'.2, hJc1, hJc2]
    have hv1 : (2 ^ 256 - 2 ^ 120) * c < v := by linarith only [hv'.1, hNc1]
    have hv2 : v < (2 ^ 257 + 2 ^ 120) * c := by linarith only [hv'.2, hNc2]
    have hHc' : 2 ^ K / 2 = H * c := by rw [hK]; ring
    have hb1 : 2 ^ 121 * c < v / 2 ^ 130 := by
      rw [lt_div_iff₀ (by norm_num)]; nlinarith only [hv1, hc]
    have hb2 : v / 2 ^ 130 + 2 ^ 121 * c < 2 ^ K / 2 := by
      rw [hHc']
      have : v / 2 ^ 130 < 2 ^ 128 * c := by
        rw [div_lt_iff₀ (by norm_num)]; nlinarith only [hv2, hc]
      nlinarith only [this, hHc, hc]
    have hv151 : 1 / 2 ^ 151 ≤ v := by
      have hJ1 : (1 : ℝ) ≤ Jp := by exact_mod_cast (show 1 ≤ Jp by omega)
      have hMH : H * c ≤ M := by
        rw [hM]; nlinarith only [hJ1, hHc, hc, show (0 : ℝ) ≤ H * c by positivity]
      have hK149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) hK1
      have : (1 : ℝ) / 2 ^ 151 = 2 ^ (-149 : ℤ) / 4 := by norm_num
      have hvm' := abs_lt.1 hvm
      have hsm : 2 ^ 121 * c ≤ H * c / 2 := by linarith only [hHc, hc]
      rw [this]
      have h1 : H * c / 2 ≤ v := by linarith only [hvm'.1, hMH, hsm]
      have h2 : (2 : ℝ) ^ (-149 : ℤ) / 4 ≤ 2 ^ K / 4 :=
        div_le_div_of_nonneg_right hK149 (by norm_num)
      linarith only [h1, h2, hHc']
    have hvM := cm_mid hMd hvm hb1 hb2 (hfar hv151) hr0 hr1
    rw [hvM, hMd, pf_tie hP0lt hK1 hn]
    congr 2
    rw [hJP]; split_ifs <;> omega
  · -- **away from every midpoint**
    rw [hQd, ite_eq_right hw]
    have hu : |v / c - N| < cmEU := by
      rw [hEU, Nat.cast_pow, Nat.cast_ofNat]
      rw [show v / c - N = (v - N * c) / c by field_simp, abs_div, abs_of_pos hc,
        div_lt_iff₀ hc]
      exact hv
    have hn := paJ_near (by rw [hEU]; omega) (by rw [hEU]; omega) hw hu
    rw [← hJp] at hn
    set Q := (Jp + 1) / 2 with hQ
    have hn' : |v - Q * 2 ^ K| < 2 ^ K / 2 := by
      have e : v - Q * 2 ^ K = (v / c - Q * (2 * H)) * c := by
        rw [hK]; field_simp
      rw [e, abs_mul, abs_of_pos hc, show (2 : ℝ) ^ K / 2 = H * c by rw [hK]; ring]
      exact mul_lt_mul_of_pos_right hn hc
    have hQ24 : Q ≤ 2 ^ 24 := by omega
    have hg : OnGrid ((Q : ℤ) * (2 : ℝ) ^ K) := by
      refine pf_onGrid hQ24 ?_
      rcases hKreg with ⟨-, h⟩ | ⟨-, -, h⟩
      · exact Or.inl h
      · rcases Nat.lt_or_ge a 26 with h' | h'
        · exact Or.inl (by rw [h (by omega)])
        · right; rw [hQ, hJ0 h']
    by_cases hlow : -148 ≤ K ∧ v < 2 ^ (K + 23)
    · -- just below `2^(K+23)`: `Q = 2^23`, and `v` rounds to `2^(K+23)`
      obtain ⟨hK1, hv1⟩ := hlow
      have ha0 : a = 0 := by rcases hKreg with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
      have hK' := hK0a ha0
      have e23 : (2 : ℝ) ^ (K + 23) = 2 ^ 256 * c := by rw [hzp, hK']; ring
      rw [e23] at hv1
      have hNlt : (N : ℝ) < 2 ^ 256 + 2 ^ 120 := by
        have : (N : ℝ) * c < (2 ^ 256 + 2 ^ 120) * c := by linarith only [hv'.1, hv1]
        exact lt_of_mul_lt_mul_right this hc.le
      have hNlt' : N < 2 ^ 256 + 2 ^ 120 := by exact_mod_cast hNlt
      have hQ23 : Q = 2 ^ 23 := by
        have : Jp = 2 ^ 24 := by
          rw [hJp, hHd, ha0, hEU]
          apply Nat.div_eq_of_lt_le <;> norm_num <;> omega
        rw [hQ, this]; norm_num
      rw [hQ23]
      have eT : ((2 ^ 23 : ℕ) : ℝ) * 2 ^ K = 2 ^ (K + 23) := by rw [hzp]; push_cast; ring
      rw [eT]
      have hm' : ∃ m : ℤ, Model.roundAt fmt v = m * 2 ^ (K - 1) := by
        rcases le_or_gt (K - 1) (-149) with h | h
        · exact roundAt_mul_of_le v h
        · refine roundAt_mul_of_binade (by omega) ?_ ?_
          · rw [show K - 1 + 23 = K + 22 by ring, hzp, hK']
            have : (2 : ℝ) ^ (22 : ℤ) = 2 ^ 22 := by norm_num
            rw [this]; nlinarith only [hv'.1, hNc1, hc]
          · rw [show K - 1 + 25 = K + 24 by ring, hzp, hK']
            have : (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 := by norm_num
            rw [this]; nlinarith only [hv1, hc]
      refine roundAt_eq_pow (by omega) (by omega) hm' ?_
      rw [e23, abs_lt]
      have : (2 : ℝ) ^ (K - 1) / 2 = 2 ^ 231 * c := by
        rw [zpow_sub₀ (by norm_num), hK']; norm_num; ring
      rw [this]
      constructor <;> nlinarith only [hv'.1, hv1, hNc1, hc]
    · have hm := hmul v (by
        by_cases hK1 : K ≤ -149
        · exact Or.inl hK1
        · right
          have ha0 : a = 0 := by rcases hKreg with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
          have hK' := hK0a ha0
          refine ⟨by by_contra h; exact hlow ⟨by omega, lt_of_not_ge h⟩, ?_⟩
          rw [hzp, hK']
          have : (2 : ℝ) ^ (25 : ℤ) = 2 ^ 25 := by norm_num
          rw [this]; nlinarith only [hv'.2, hNc2, hc])
      have e := roundAt_eq_of_near hm hg (by push_cast; exact hn')
      push_cast at e; exact e

/-- At the top binade, from `2^257 - 2^232 - 2^120` up, the significand is `2^24`. -/
private theorem cmQ_top {N : ℕ} (hN1 : 2 ^ 257 - 2 ^ 232 - 2 ^ 120 < N) (hN2 : N < 2 ^ 257) :
    cmQ N 0 = 2 ^ 24 := by
  have hEU : cmEU = 2 ^ 120 := rfl
  have h1 : (N + cmEU) / 2 ^ (232 + 0) ≤ 2 ^ 25 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]; omega
  have h2 : 2 ^ 25 - 1 ≤ (N + cmEU) / 2 ^ (232 + 0) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]; omega
  have h3 : 2 ^ 25 - 2 ≤ (N - cmEU) / 2 ^ (232 + 0) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]; omega
  have h4 : (N - cmEU) / 2 ^ (232 + 0) ≤ (N + cmEU) / 2 ^ (232 + 0) :=
    Nat.div_le_div_right (by omega)
  unfold cmQ
  generalize (N + cmEU) / 2 ^ (232 + 0) = A at h1 h2 h4 ⊢
  generalize (N - cmEU) / 2 ^ (232 + 0) = B at h3 h4 ⊢
  split_ifs <;> omega

set_option maxHeartbeats 400000 in
/-- **The output word is `RN(v)`**, for `v > 0` within `2^120·c` of `N·c`, `N = 2^256 + R`,
`c = 2^(ie' - 2304)`, `ie' ≤ 2176`, with `CmFar` on `[2^-151, 2^128]`. -/
theorem cmOut_spec {v : ℝ} {R ie' : ℕ} (hR : R < 2 ^ 256) (hie : ie' ≤ 2176)
    (hv : |v - (2 ^ 256 + R : ℕ) * (2 : ℝ) ^ ((ie' : ℤ) - 2304)| <
      2 ^ 120 * (2 : ℝ) ^ ((ie' : ℤ) - 2304))
    (hv0 : 0 < v) (hfar : 1 / 2 ^ 151 ≤ v → v ≤ 2 ^ 128 → CmFar v) :
    cmOut R ie' < 2 ^ 31 ∧ RN32 (ExecFloat.Binary.ofNatBits (cmOut R ie')) v := by
  refine ⟨by unfold cmOut; omega, ?_⟩
  set N := 2 ^ 256 + R with hNd
  have hN1 : 2 ^ 256 ≤ N := by omega
  have hN2 : N < 2 ^ 257 := by omega
  have hinf : infOf32 v = ExecFloat.Binary.ofNatBits 0x7f800000 := by
    unfold infOf32; rw [ite_eq_right (not_lt.2 hv0.le)]
  obtain ⟨pb1, pb2, pb3, pb4⟩ := cmQ_bounds (ie' := ie') hN1 hN2
  have hreg := pfA_cases ie'
  set P := cmQ N (pfA ie') with hPd
  unfold RN32
  rw [abs_of_pos hv0]
  have hv' := abs_lt.1 hv
  set u := (2 : ℝ) ^ ((ie' : ℤ) - 2304) with hud
  have hu : 0 < u := zpow_pos (by norm_num) _
  have hNr2 : (N : ℝ) < 2 ^ 257 := by exact_mod_cast hN2
  have hNu2 : N * u ≤ 2 ^ 257 * u := mul_le_mul_of_nonneg_right hNr2.le hu.le
  constructor
  · intro hov
    have hov128 : ovf32 ≤ 2 ^ 128 := by rw [ovf32_def]; norm_num
    have hr := cm_round hN1 hN2 hv (fun h => hfar h (by linarith only [hov, hov128]))
    have hmx := roundAt_le_max32 hov
    rw [hr] at hmx
    rw [← hPd] at hr hmx
    rcases hreg with ⟨hie1, ha0, hE⟩ | ⟨hie1, ha0, ha26, hE, hK1, hK2⟩
    · -- normal
      rw [ha0] at hr hmx
      have hP1 := pb2 hie1
      have hPr : (2 : ℝ) ^ 23 ≤ P := by exact_mod_cast hP1
      have hlt : P + pfE ie' * 2 ^ 23 < 0x7f800000 := by
        rw [hE]
        by_contra hc
        have hK : (128 : ℤ) ≤ (ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ) + 23 ∨
            ((ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ) = 104 ∧ P = 2 ^ 24) := by omega
        have hmx' : (P : ℝ) * 2 ^ ((ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ)) < 2 ^ 128 := by
          rw [max32_def] at hmx; linarith only [hmx]
        rcases hK with hK | ⟨hK, hP⟩
        · have : (2 : ℝ) ^ (128 : ℤ) ≤
              2 ^ (23 : ℤ) * 2 ^ ((ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2 := mul_le_mul_of_nonneg_right hPr
            (zpow_pos (by norm_num : (0 : ℝ) < 2) ((ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ))).le
          norm_num at this h2 hmx'
          linarith only [this, h2, hmx']
        · rw [hK, hP] at hmx'; norm_num at hmx'
      have hw : cmOut R ie' = P + pfE ie' * 2 ^ 23 := by
        unfold cmOut; rw [← hNd, ← hPd]; omega
      obtain ⟨hf, hval⟩ := pf_word_normal hP1 pb1 hlt
      rw [hw, hr]
      refine ⟨hf, ?_⟩
      rw [hval, hE, show ((ie' - 1922 : ℕ) : ℤ) - 149 = (ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ) by
        push_cast [show 1922 ≤ ie' from hie1]; ring]
    · -- subnormal
      have hP23 := pb3 hie1
      have hw : cmOut R ie' = P := by unfold cmOut; rw [← hNd, ← hPd, hE]; omega
      obtain ⟨hf, hval⟩ := pf_word_sub hP23
      rw [hw, hr]
      refine ⟨hf, ?_⟩
      rw [hval]
      rcases Nat.lt_or_ge (pfA ie') 26 with h | h
      · rw [hK2 (by omega)]
      · rw [pb4 h]; simp
  · intro hov
    rw [hinf]
    refine congrArg _ ?_
    -- `ie ≥ 127`
    have hie2 : 2175 ≤ ie' := by
      by_contra hc
      have hu4 : u ≤ 2 ^ (-130 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h1 : v ≤ (2 ^ 257 + 2 ^ 120) * u := by linarith only [hv'.2, hNu2]
      have h2 := mul_le_mul_of_nonneg_left hu4 (by norm_num : (0 : ℝ) ≤ 2 ^ 257 + 2 ^ 120)
      rw [ovf32_def] at hov
      norm_num at h2 hov
      linarith only [h1, h2, hov]
    have hE : pfE ie' = ie' - 1922 := by unfold pfE; rw [ite_eq_left (by omega)]
    have hie1 : 1922 ≤ ie' := by omega
    have hP1 := pb2 hie1
    unfold cmOut; rw [← hNd, ← hPd, hE]
    rcases (show ie' = 2175 ∨ ie' = 2176 by omega) with h | h
    · have hu2 : u = 1 / 2 ^ 129 := by rw [hud, h]; norm_num
      have hNlo : (2 : ℝ) ^ 257 - 2 ^ 232 - 2 ^ 120 < N := by
        have a := hv'.2
        rw [hu2] at a
        rw [ovf32_def] at hov
        have : ((2 : ℝ) ^ 128 - 2 ^ 103) * 2 ^ 129 ≤ v * 2 ^ 129 := by nlinarith only [hov]
        have e : v - N * (1 / 2 ^ 129) < 2 ^ 120 * (1 / 2 ^ 129) := a
        have e2 : v * 2 ^ 129 - N < 2 ^ 120 := by
          have h1 := mul_lt_mul_of_pos_right e (by norm_num : (0 : ℝ) < 2 ^ 129)
          have h2 : (v - N * (1 / 2 ^ 129)) * 2 ^ 129 = v * 2 ^ 129 - N := by field_simp
          have h3 : (2 : ℝ) ^ 120 * (1 / 2 ^ 129) * 2 ^ 129 = 2 ^ 120 := by norm_num
          linarith only [h1, h2, h3]
        have h3 : ((2 : ℝ) ^ 128 - 2 ^ 103) * 2 ^ 129 = 2 ^ 257 - 2 ^ 232 := by norm_num
        linarith only [this, e2, h3]
      have hNlo' : 2 ^ 257 - 2 ^ 232 - 2 ^ 120 < N := by
        have : ((2 ^ 257 - 2 ^ 232 - 2 ^ 120 : ℕ) : ℝ) < N := by
          norm_num at hNlo ⊢; linarith only [hNlo]
        exact_mod_cast this
      have ha : pfA ie' = 0 := by unfold pfA; rw [ite_eq_left (by omega)]
      rw [hPd, ha, cmQ_top hNlo' hN2, h]; norm_num
    · rw [h]; omega

end Mathri.Compoundn
