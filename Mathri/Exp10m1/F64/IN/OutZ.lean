/-
The truncating output of the series of the binary64 `exp10m1_in` (`|x| < 1/32`): `exp2_in`'s
output word `Mathri.Exp2.a64OutIn R ie'` without its top bit holds `c = Q·2^e`, the value
`z = (2^128 + R)·2^(ie' - 2176)` rounded down on the binary64 grid (`outZ_val`, after `exp2_in`'s
private `a64OutIn_spec`). When `z` lies within `2^-124·s` below `s` and no binary64 lies within
`2^-118·s` of `s`, no binary64 lies in `[z, s]`, so `c` truncates `s` strictly (`outZ_trunc`).
-/
module

public import Mathri.Exp2.F64.IN.Acc
public import Mathri.F64.EndsZ
import Mathri.Exp2.F64.CR.AccOut
import Mathri.F64.Abs
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `⌊⌊J/2^a⌋/2⌋ = ⌊N/2^(76+a)⌋`. -/
private theorem qin_eq (R a : ℕ) : (2 ^ 53 + R / 2 ^ 75) / 2 ^ a / 2 = (2 ^ 128 + R) / 2 ^ (76 + a) := by
  have e1 : 2 ^ 53 + R / 2 ^ 75 = (2 ^ 128 + R) / 2 ^ 75 := by
    rw [show 2 ^ 128 + R = R + 2 ^ 53 * 2 ^ 75 by ring, Nat.add_mul_div_right _ _ (by positivity)]
    ring
  rw [e1, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  congr 1
  rw [pow_add]; ring

/-- **The low 63 bits of the output word**: with `k = 76` (`ie' ≥ 1026`) or `k = 1102 - ie'`, the
finite binary64 `Q·2^(k + ie' - 2176)`, `Q = ⌊(2^128 + R)/2^k⌋`. -/
theorem outZ_val {R ie' : ℕ} (hR : R < 2 ^ 128) (h1 : 973 ≤ ie') (h2 : ie' ≤ 3071) :
    let k : ℕ := if 1026 ≤ ie' then 76 else 1102 - ie'
    let Q : ℕ := (2 ^ 128 + R) / 2 ^ k
    Fin64 (d64 (a64OutIn R ie' % 2 ^ 63)) ∧
      val (d64 (a64OutIn R ie' % 2 ^ 63)) = (Q : ℝ) * 2 ^ ((k : ℤ) + ((ie' : ℤ) - 2048) - 128) ∧
      1 ≤ k ∧ Q < 2 ^ 53 ∧ -1074 ≤ (k : ℤ) + ((ie' : ℤ) - 2048) - 128 ∧
      (((k : ℤ) + ((ie' : ℤ) - 2048) - 128 = ((ie' : ℤ) - 2048) - 52 ∧ 2 ^ 52 ≤ Q) ∨
        ((k : ℤ) + ((ie' : ℤ) - 2048) - 128 = -1074 ∧ (ie' : ℤ) - 2048 ≤ -1023)) := by
  intro k Q
  have hQd : Q = (2 ^ 128 + R) / 2 ^ k := rfl
  set L := (2 ^ 53 + R / 2 ^ 75) / 2 ^ (if 1026 ≤ ie' then 0 else 1026 - ie') / 2 +
    (if 1026 ≤ ie' then ie' - 1026 else 0) * 2 ^ 52 with hL
  have hLQ : (2 ^ 53 + R / 2 ^ 75) / 2 ^ (if 1026 ≤ ie' then 0 else 1026 - ie') / 2 = Q := by
    rw [qin_eq, hQd]
    congr 2
    by_cases hn : 1026 ≤ ie'
    · rw [show k = 76 from ite_eq_left hn, ite_eq_left hn]
    · rw [show k = 1102 - ie' from ite_eq_right hn, ite_eq_right hn]; omega
  have hQ53 : Q < 2 ^ 53 := by
    rw [hQd, Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ 76 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by
      by_cases hn : 1026 ≤ ie'
      · rw [show k = 76 from ite_eq_left hn]
      · rw [show k = 1102 - ie' from ite_eq_right hn]; omega)
    calc 2 ^ 128 + R < 2 ^ 53 * 2 ^ 76 := by omega
      _ ≤ 2 ^ 53 * 2 ^ k := Nat.mul_le_mul_left _ this
  have hLlt : L < 2 ^ 63 := by
    rw [hL, hLQ]; split_ifs <;> omega
  have hlow : a64OutIn R ie' % 2 ^ 63 = L := by
    have hw : a64OutIn R ie' = L + (if R = 0 then 0 else 2 ^ 63) := rfl
    rw [hw]; split_ifs
    · rw [Nat.add_zero, Nat.mod_eq_of_lt hLlt]
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hLlt]
  rw [hlow]
  by_cases hn : 1026 ≤ ie'
  · have hk : k = 76 := ite_eq_left hn
    have hQ1 : 2 ^ 52 ≤ Q := by
      rw [hQd, hk, Nat.le_div_iff_mul_le (by positivity)]; norm_num
    have hLv : L = 0 + (ie' - 1026 + 1) * 2 ^ 52 + (Q - 2 ^ 52) := by
      rw [hL, hLQ, ite_eq_left hn]; omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal false (ie' - 1026 + 1) (Q - 2 ^ 52) (by omega) (by omega)
      (by omega)
    simp only [Bool.false_eq_true, ite_false] at hf hv
    rw [hLv]
    refine ⟨hf, ?_, by rw [hk]; norm_num, hQ53, by rw [hk]; omega, Or.inl ⟨by rw [hk]; ring, hQ1⟩⟩
    rw [hv, show 2 ^ 52 + (Q - 2 ^ 52) = Q by omega, hk]
    simp only [one_mul]
    congr 1
    push_cast [show 1026 ≤ ie' from hn]
    ring_nf
  · have hk : k = 1102 - ie' := ite_eq_right hn
    have hQ52 : Q ≤ 2 ^ 52 := by
      rw [hQd, Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul (by positivity)]
      have : 2 ^ 77 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by rw [hk]; omega)
      calc 2 ^ 128 + R < (2 ^ 52 + 1) * 2 ^ 77 := by omega
        _ ≤ (2 ^ 52 + 1) * 2 ^ k := Nat.mul_le_mul_left _ this
    have hLv : L = 0 + 0 * 2 ^ 52 + Q := by rw [hL, hLQ, ite_eq_right hn]; omega
    obtain ⟨hf, hv⟩ := Mathri.F64.val_ofNatBits_grid false 0 Q (by omega) (by norm_num) (Or.inl rfl)
    simp only [Bool.false_eq_true, ite_false] at hf hv
    rw [hLv]
    have he : (k : ℤ) + ((ie' : ℤ) - 2048) - 128 = -1074 := by
      rw [hk]; push_cast [show ie' ≤ 1102 by omega]; ring
    refine ⟨hf, ?_, by rw [hk]; omega, hQ53, by omega, Or.inr ⟨he, by omega⟩⟩
    rw [hv, he]
    simp

set_option maxHeartbeats 1000000 in
/-- **The output truncates strictly**: for `z = (2^128 + R)·2^(ie' - 2176)` within `2^-124·s`
below `s ≥ 2^-1074` and no binary64 within `2^-118·s` of `s`. -/
theorem outZ_trunc {R ie' : ℕ} (hR : R < 2 ^ 128) (h1 : 973 ≤ ie') (h2 : ie' ≤ 3071) {s : ℝ}
    (hmin : (2 : ℝ) ^ (-1074 : ℤ) ≤ s)
    (hz1 : s - s / 2 ^ 124 ≤ ((2 ^ 128 + R : ℕ) : ℝ) * 2 ^ ((ie' : ℤ) - 2176))
    (hz2 : ((2 ^ 128 + R : ℕ) : ℝ) * 2 ^ ((ie' : ℤ) - 2176) ≤ s)
    (hfar : ∀ g : Binary64, Fin64 g → s / 2 ^ 118 < |val g - s|) :
    TruncOK (d64 (a64OutIn R ie' % 2 ^ 63)) s := by
  obtain ⟨hfin, hval, hk1, hQ53, he, hcase⟩ := outZ_val hR h1 h2
  set k : ℕ := if 1026 ≤ ie' then 76 else 1102 - ie'
  set Q : ℕ := (2 ^ 128 + R) / 2 ^ k with hQd
  set e : ℤ := (k : ℤ) + ((ie' : ℤ) - 2048) - 128 with hed
  set c := d64 (a64OutIn R ie' % 2 ^ 63) with hcd
  set N := 2 ^ 128 + R with hN
  set z : ℝ := (N : ℝ) * 2 ^ ((ie' : ℤ) - 2176) with hzd
  have hs0 : 0 < s := lt_of_lt_of_le (two_zpow_pos _) hmin
  have hB : s / 2 ^ 124 < s / 2 ^ 118 := div_lt_div_of_pos_left hs0 (by positivity) (by norm_num)
  -- `c ≤ z < c + 2^e`
  have hek : e - k = (ie' : ℤ) - 2176 := by rw [hed]; ring
  have hg : (2 : ℝ) ^ (e - k) * 2 ^ k = 2 ^ e := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), sub_add_cancel]
  have hzc : z = (N : ℝ) * 2 ^ (e - k) := by rw [hzd, hek]
  have hq1 : Q * 2 ^ k ≤ N := by rw [hQd]; exact Nat.div_mul_le_self _ _
  have hq2 : N < (Q + 1) * 2 ^ k := by
    rw [hQd, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hgk : (0 : ℝ) < 2 ^ (e - k) := by positivity
  have hcz : val c ≤ z := by
    rw [hval, hzc, ← hg]
    have : ((Q * 2 ^ k : ℕ) : ℝ) ≤ N := by exact_mod_cast hq1
    push_cast at this
    nlinarith only [this, hgk]
  have hzc2 : z < val c + 2 ^ e := by
    rw [hval, hzc, ← hg]
    have : (N : ℝ) < ((Q + 1) * 2 ^ k : ℕ) := by exact_mod_cast hq2
    push_cast at this
    nlinarith only [this, hgk]
  -- no binary64 in `[z, s]`
  have near : ∀ g : Binary64, Fin64 g → z ≤ val g → val g ≤ s → False := by
    intro g fg g1 g2
    have := hfar g fg
    rw [abs_of_nonpos (by linarith only [g2])] at this
    linarith only [this, g1, hz1, hB]
  have hcs : val c < s := lt_of_le_of_ne (hcz.trans hz2) fun h => near c hfin (h ▸ hz2) h.le
  have hc0 : 0 < val c := by
    rcases hcase with ⟨-, hQ1⟩ | ⟨he', -⟩
    · rw [hval]
      have : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
      positivity
    · by_contra hneg
      rw [not_lt] at hneg
      obtain ⟨f1, v1⟩ := d64_one_spec
      have h2e : (2 : ℝ) ^ e = 2 ^ (-1074 : ℤ) := by rw [he']
      exact near _ f1 (by rw [v1]; linarith only [hzc2, hneg, h2e]) (by rw [v1]; exact hmin)
  refine ⟨hfin, mul_pos hc0 hs0, by rw [abs_of_pos hc0, abs_of_pos hs0]; exact hcs, ?_, ?_⟩
  · intro w fw hcw
    rw [abs_of_pos hc0] at hcw
    rw [abs_of_pos hs0]
    have fa := abs_fin fw
    have va := val_abs fw
    set g := ExecFloat.Binary.abs w
    rw [← va] at hcw ⊢
    refine lt_of_not_ge fun hgs => ?_
    -- `g` above `c` is a multiple of `2^e` above `z`
    obtain ⟨n, hn⟩ := roundAt_mul_of_step (y := val g) (e := e) he (by
      rcases hcase with ⟨he', hQ1⟩ | ⟨he', -⟩
      · right
        have : (2 : ℝ) ^ (e + 52) = 2 ^ 52 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
        rw [this]
        have hQr : (2 : ℝ) ^ 52 ≤ Q := by exact_mod_cast hQ1
        rw [hval] at hcw
        nlinarith only [hcw, hQr, two_zpow_pos e]
      · exact Or.inl he')
    rw [roundAt_of_onGrid (onGrid_val fa)] at hn
    rw [hval, hn] at hcw
    have h2e := two_zpow_pos e
    have hnQ : (Q : ℝ) < n := lt_of_mul_lt_mul_right hcw h2e.le
    have hnQ' : (Q : ℤ) + 1 ≤ n := by
      have : (Q : ℤ) < n := by exact_mod_cast hnQ
      omega
    have hnQ'' : ((Q : ℝ) + 1) ≤ n := by exact_mod_cast hnQ'
    have hgz : z < val g := by
      rw [hn]
      rw [hval] at hzc2
      nlinarith only [hzc2, hnQ'', h2e]
    exact near g fa hgz.le hgs
  · intro w fw hw
    have := hfar w fw
    rw [hw, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by positivity))

end Mathri.Exp10m1
