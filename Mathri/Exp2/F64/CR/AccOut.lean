/-
The output of the accurate path of the correctly rounded binary64 `exp2`: the word `a64Out R ie'`
holds `Q·2^e`, where `Q = ⌊(N + 2^(k-1))/2^k⌋` is `N = 2^128 + R` rounded half up at the bit `2^k`
and `e = k + ie - 128` (`ie = ie' - 2048`): `k = 76` for normal results (`e = ie - 52`), and
`k = 1102 - ie'` below `2^-1022` (`e = -1074`, the subnormal grid). Then `rn_of_halfUp`: an
approximation `z` within `2^-124` below `s`, rounded half up on a grid of spacing `2^e` around it,
gives `RN(s)` when `s` is not within `2^-118·s` of a breakpoint (the TMD axiom).
-/
import Mathri.Exp2.F64.CR.Acc
import Mathri.Sin.F64.CR.AccOut
import Mathri.F64.EFT

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The word -/

/-- The rounding of `a64Out`: `⌊(⌊⌊N/2^75⌋/2^a⌋ + 1)/2⌋ = ⌊(N + 2^(75+a))/2^(76+a)⌋`. -/
theorem a64Q_eq (R a : ℕ) :
    ((2 ^ 53 + R / 2 ^ 75) / 2 ^ a + 1) / 2 = (2 ^ 128 + R + 2 ^ (75 + a)) / 2 ^ (76 + a) := by
  have e1 : 2 ^ 53 + R / 2 ^ 75 = (2 ^ 128 + R) / 2 ^ 75 := by
    rw [show 2 ^ 128 + R = R + 2 ^ 53 * 2 ^ 75 by ring, Nat.add_mul_div_right _ _ (by positivity)]
    ring
  rw [e1, Nat.div_div_eq_div_mul, ← pow_add, ← Nat.add_div_right _ (by positivity), Nat.div_div_eq_div_mul,
    ← pow_succ]
  congr 2
  omega

/-- **The output word**: with `k = 76` (`ie' ≥ 1026`) or `k = 1102 - ie'` and `ie = ie' - 2048`,
`a64Out R ie'` is the finite binary64 `Q·2^(k + ie - 128)`, `Q = ⌊(2^128 + R + 2^(k-1))/2^k⌋`. -/
theorem a64Out_spec {R ie' : ℕ} (hR : R < 2 ^ 128) (h1 : 973 ≤ ie') (h2 : ie' ≤ 3071)
    (h3 : ie' = 3071 → R + 2 ^ 75 < 2 ^ 128) :
    let k : ℕ := if 1026 ≤ ie' then 76 else 1102 - ie'
    let Q : ℕ := (2 ^ 128 + R + 2 ^ (k - 1)) / 2 ^ k
    a64Out R ie' < 2 ^ 64 ∧ Fin64 (ExecFloat.Binary.ofNatBits (a64Out R ie') : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (a64Out R ie') : Binary64) = (Q : ℝ) * 2 ^ ((k : ℤ) + ((ie' : ℤ) - 2048) - 128) ∧
      1 ≤ k ∧ Q ≤ 2 ^ 53 ∧ -1074 ≤ (k : ℤ) + ((ie' : ℤ) - 2048) - 128 ∧
      ((k : ℤ) + ((ie' : ℤ) - 2048) - 128 = ((ie' : ℤ) - 2048) - 52 ∨
        ((k : ℤ) + ((ie' : ℤ) - 2048) - 128 = -1074 ∧ (ie' : ℤ) - 2048 ≤ -1023)) := by
  intro k Q
  unfold a64Out
  simp only
  by_cases hn : 1026 ≤ ie'
  · have hk : k = 76 := ite_eq_left hn
    simp only [hn, ite_true, pow_zero, Nat.div_one]
    have hQ : ((2 ^ 53 + R / 2 ^ 75) + 1) / 2 = (Q : ℕ) := by
      have := a64Q_eq R 0
      rw [pow_zero, Nat.div_one] at this
      rw [this, show Q = (2 ^ 128 + R + 2 ^ (k - 1)) / 2 ^ k from rfl, hk]
    rw [hQ]
    have hQ1 : 2 ^ 52 ≤ Q := by
      rw [show Q = (2 ^ 128 + R + 2 ^ (k - 1)) / 2 ^ k from rfl, hk, Nat.le_div_iff_mul_le (by positivity)]
      norm_num; omega
    have hQ2 : Q ≤ 2 ^ 53 := by
      rw [show Q = (2 ^ 128 + R + 2 ^ (k - 1)) / 2 ^ k from rfl, hk, Nat.le_iff_lt_add_one,
        Nat.div_lt_iff_lt_mul (by positivity)]
      norm_num; omega
    have he : (k : ℤ) + ((ie' : ℤ) - 2048) - 128 = ((ie' - 1026 + 1 : ℕ) : ℤ) - 1075 := by
      rw [hk]; push_cast [show 1026 ≤ ie' from hn]; ring
    rcases Nat.lt_or_ge Q (2 ^ 53) with hlt | hge
    · obtain ⟨hf, hv⟩ := val_ofNatBits_normal false (ie' - 1026 + 1) (Q - 2 ^ 52) (by omega) (by omega) (by omega)
      rw [show (if false = true then 2 ^ 63 else 0) + (ie' - 1026 + 1) * 2 ^ 52 + (Q - 2 ^ 52) =
        Q + (ie' - 1026) * 2 ^ 52 by simp only [Bool.false_eq_true, ite_false]; omega] at hf hv
      refine ⟨by omega, hf, ?_, by omega, hQ2, by rw [hk]; omega, Or.inl (by rw [hk]; ring)⟩
      rw [hv, he, show 2 ^ 52 + (Q - 2 ^ 52) = Q by omega]
      simp
    · have hQe : Q = 2 ^ 53 := le_antisymm hQ2 hge
      have h3' : ie' ≠ 3071 := by
        intro h
        have := h3 h
        have : Q < 2 ^ 53 := by
          rw [show Q = (2 ^ 128 + R + 2 ^ (k - 1)) / 2 ^ k from rfl, hk, Nat.div_lt_iff_lt_mul (by positivity)]
          norm_num; omega
        omega
      obtain ⟨hf, hv⟩ := val_ofNatBits_normal false (ie' - 1026 + 2) 0 (by omega) (by omega) (by norm_num)
      rw [show (if false = true then 2 ^ 63 else 0) + (ie' - 1026 + 2) * 2 ^ 52 + 0 =
        Q + (ie' - 1026) * 2 ^ 52 by simp only [Bool.false_eq_true, ite_false]; omega] at hf hv
      refine ⟨by omega, hf, ?_, by omega, hQ2, by rw [hk]; omega, Or.inl (by rw [hk]; ring)⟩
      rw [hv, he, hQe]
      have e2 : ((ie' - 1026 + 2 : ℕ) : ℤ) - 1075 = (((ie' - 1026 + 1 : ℕ) : ℤ) - 1075) + 1 := by
        push_cast [show 1026 ≤ ie' from hn]; ring
      rw [e2, zpow_add₀ (by norm_num)]
      push_cast
      ring
  · have hk : k = 1102 - ie' := ite_eq_right hn
    simp only [hn, ite_false, Nat.zero_mul, Nat.add_zero]
    have hQ : ((2 ^ 53 + R / 2 ^ 75) / 2 ^ (1026 - ie') + 1) / 2 = (Q : ℕ) := by
      rw [a64Q_eq, show Q = (2 ^ 128 + R + 2 ^ (k - 1)) / 2 ^ k from rfl, hk]
      congr 3 <;> omega
    rw [hQ]
    have hQ2 : Q ≤ 2 ^ 52 := by
      rw [show Q = (2 ^ 128 + R + 2 ^ (k - 1)) / 2 ^ k from rfl, hk, Nat.le_iff_lt_add_one,
        Nat.div_lt_iff_lt_mul (by positivity)]
      obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (1102 - ie' - 1) := ⟨_, rfl⟩
      have hX2 : 2 ^ (1102 - ie') = 2 * X := by
        rw [hX, ← pow_succ']; congr 1; omega
      have hX1 : 2 ^ 76 ≤ X := by rw [hX]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hX2, ← hX]
      omega
    obtain ⟨hf, hv⟩ := Mathri.F64.val_ofNatBits_grid false 0 Q (by omega) (by norm_num) (Or.inl rfl)
    rw [show (if false = true then 2 ^ 63 else 0) + 0 * 2 ^ 52 + Q = Q by
      simp only [Bool.false_eq_true, ite_false]; omega] at hf hv
    have he : (k : ℤ) + ((ie' : ℤ) - 2048) - 128 = -1074 := by
      rw [hk]; push_cast [show ie' ≤ 1102 by omega]; ring
    refine ⟨by omega, hf, ?_, by omega, by omega, by omega, Or.inr ⟨he, by omega⟩⟩
    rw [hv, he]
    simp

/-! ## Rounding half up on the grid -/

/-- If `a ± B` round the same way in binary64, so does everything within `B` of `a`. -/
theorem round_eq_of_tmd {a B v : ℝ} (hB : 0 ≤ B)
    (h : Model.roundAt fmt (a - B) = Model.roundAt fmt (a + B)) (hv : |v - a| ≤ B) :
    Model.roundAt fmt v = Model.roundAt fmt a := by
  have h1 := Model.roundAt_mono fmt (show a - B ≤ v by linarith only [(abs_le.1 hv).1])
  have h2 := Model.roundAt_mono fmt (show v ≤ a + B by linarith only [(abs_le.1 hv).2])
  have h3 := Model.roundAt_mono fmt (show a - B ≤ a by linarith only [hB])
  have h4 := Model.roundAt_mono fmt (show a ≤ a + B by linarith only [hB])
  rw [h] at h1 h3
  linarith only [h1, h2, h3, h4]

/-- Near a real `y` that is subnormal (`e = -1074`) or at least `2^(e+52)`, `RN(y)` is a multiple
of `2^e`. -/
theorem roundAt_mul_of_step {y : ℝ} {e : ℤ} (he : -1074 ≤ e) (h : e = -1074 ∨ (2 : ℝ) ^ (e + 52) ≤ y) :
    ∃ n : ℤ, Model.roundAt fmt y = n * 2 ^ e := by
  rcases h with h | h
  · obtain ⟨m, e', hme, -, he'⟩ := onGrid_roundAt y
    refine ⟨m * 2 ^ (e' - e).toNat, ?_⟩
    rw [hme]
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 2
    omega
  · have hg : OnGrid ((2 : ℝ) ^ (e + 52)) := ⟨1, e + 52, by simp, by norm_num, by omega⟩
    have hm := Model.roundAt_mono fmt h
    rw [roundAt_of_onGrid hg] at hm
    have hp : (0 : ℝ) < 2 ^ (e + 52) := by positivity
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_roundAt y) (e + 52) (by rw [abs_of_pos (hp.trans_le hm)]; exact hm)
    exact ⟨n, by rw [hn]; congr 2; ring⟩

/-- **Rounding half up gives `RN`**: let `z = N·2^(e-k)` lie within `2^-124·s` below `s`, and
`Q = ⌊(N + 2^(k-1))/2^k⌋`, so that `Q·2^e` is `z` rounded half up at `2^e`. If the binary64 grid
has spacing `2^e` from `z` up (`e = -1074`, or `z ≥ 2^(e+52)`), `s < 2^(e+54)`, and `s ± 2^-118·s`
round the same way, then `RN(s) = Q·2^e`. (`s` may pass `2^(e+53)` when `z` is just below it.) -/
theorem rn_of_halfUp {s : ℝ} {N k Q : ℕ} {e : ℤ} (hs0 : 0 < s) (hk : 1 ≤ k)
    (hz1 : s - s / 2 ^ 124 ≤ (N : ℝ) * 2 ^ (e - k)) (hz2 : (N : ℝ) * 2 ^ (e - k) ≤ s)
    (hQ : Q = (N + 2 ^ (k - 1)) / 2 ^ k) (hQ53 : Q ≤ 2 ^ 53) (he : -1074 ≤ e)
    (hstep : e = -1074 ∨ (2 : ℝ) ^ (e + 52) ≤ (N : ℝ) * 2 ^ (e - k)) (hsg : s < 2 ^ (e + 54))
    (htmd : Model.roundAt fmt (s - s / 2 ^ 118) = Model.roundAt fmt (s + s / 2 ^ 118)) :
    Model.roundAt fmt s = (Q : ℝ) * 2 ^ e := by
  set z := (N : ℝ) * 2 ^ (e - k) with hz
  set g : ℝ := 2 ^ e with hg
  have hg0 : 0 < g := by positivity
  -- `Q·g - g/2 ≤ z < Q·g + g/2`
  have hq1 : Q * 2 ^ k ≤ N + 2 ^ (k - 1) := by rw [hQ]; exact Nat.div_mul_le_self _ _
  have hq2 : N + 2 ^ (k - 1) < (Q + 1) * 2 ^ k := by
    rw [hQ, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hkk : (2 : ℝ) ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ]; congr 1; omega
  have hc : (2 : ℝ) ^ (e - k) * 2 ^ k = g := by
    rw [hg, ← zpow_natCast, ← zpow_add₀ (by norm_num), sub_add_cancel]
  have hc0 : (0 : ℝ) < 2 ^ (e - k) := by positivity
  have hq1' : (Q : ℝ) * 2 ^ k ≤ N + 2 ^ (k - 1) := by exact_mod_cast hq1
  have hq2' : (N : ℝ) + 2 ^ (k - 1) < (Q + 1) * 2 ^ k := by exact_mod_cast hq2
  have hd1 : (Q : ℝ) * g - g / 2 ≤ z := by
    have := mul_le_mul_of_nonneg_left hq1' hc0.le
    have e1 : (2 : ℝ) ^ (e - k) * ((Q : ℝ) * 2 ^ k) = Q * g := by rw [← hc]; ring
    have e2 : (2 : ℝ) ^ (e - k) * ((N : ℝ) + 2 ^ (k - 1)) = z + g / 2 := by rw [← hc, ← hkk, hz]; ring
    linarith only [this, e1, e2]
  have hd2 : z < (Q : ℝ) * g + g / 2 := by
    have := mul_lt_mul_of_pos_left hq2' hc0
    have e1 : (2 : ℝ) ^ (e - k) * (((Q : ℝ) + 1) * 2 ^ k) = Q * g + g := by rw [← hc]; ring
    have e2 : (2 : ℝ) ^ (e - k) * ((N : ℝ) + 2 ^ (k - 1)) = z + g / 2 := by rw [← hc, ← hkk, hz]; ring
    linarith only [this, e1, e2]
  -- the shift of a tie
  have hsg' : s / 2 ^ 120 < g := by
    have : (2 : ℝ) ^ (e + 54) = g * 2 ^ 54 := by rw [hg, zpow_add₀ (by norm_num)]; norm_num
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hsg, this, hg0]
  have hb0 : 0 < s / 2 ^ 120 := by positivity
  obtain ⟨y, hy1, hy2, hyz⟩ : ∃ y : ℝ, |y - Q * g| < g / 2 ∧ |y - s| ≤ s / 2 ^ 118 ∧ z ≤ y := by
    have hB1 : s / 2 ^ 124 ≤ s / 2 ^ 118 := div_le_div_of_nonneg_left hs0.le (by positivity) (by norm_num)
    have hB2 : s / 2 ^ 120 ≤ s / 2 ^ 118 := div_le_div_of_nonneg_left hs0.le (by positivity) (by norm_num)
    by_cases ht : z = Q * g - g / 2
    · refine ⟨z + s / 2 ^ 120, ?_, ?_, by linarith only [hb0]⟩
      · rw [abs_lt]; constructor <;> linarith only [ht, hb0, hsg']
      · rw [abs_le]; constructor <;> linarith only [hz1, hz2, hB1, hB2, hb0]
    · refine ⟨z, ?_, ?_, le_refl z⟩
      · rw [abs_lt]; constructor
        · exact lt_of_le_of_ne (by linarith only [hd1]) (fun h => ht (by linarith only [h]))
        · linarith only [hd2]
      · rw [abs_le]; constructor <;> linarith only [hz1, hz2, hB1]
  have hrs := round_eq_of_tmd (by positivity) htmd hy2
  rw [← hrs]
  obtain ⟨n, hn⟩ := roundAt_mul_of_step he (by
    rcases hstep with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans hyz))
  have hgrid : OnGrid ((Q : ℝ) * g) := by
    have := onGrid_of_int_le (Q : ℤ) e (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hQ53) he
    simpa using this
  have hnear := round_nearest hgrid y
  rw [← hg] at hn
  rw [hn] at hnear ⊢
  -- `|n - Q|·g < g`
  have hlt : |((n - Q : ℤ) : ℝ)| * g < 1 * g := by
    rw [← abs_of_pos hg0, ← abs_mul, abs_of_pos hg0]
    have e3 : ((n - Q : ℤ) : ℝ) * g = n * g - Q * g := by push_cast; ring
    rw [e3]
    have h4 := abs_sub_le ((n : ℝ) * g) y (Q * g)
    have h5 : |(Q : ℝ) * g - y| = |y - Q * g| := abs_sub_comm _ _
    linarith only [hnear, h4, hy1, h5]
  have h1 : |((n - Q : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt hg0.le
  rw [← Int.cast_abs] at h1
  have h2 : |n - (Q : ℤ)| < 1 := by exact_mod_cast h1
  have h3 : n = Q := by rw [abs_lt] at h2; omega
  rw [h3]
  push_cast
  ring

end Mathri.Exp2
