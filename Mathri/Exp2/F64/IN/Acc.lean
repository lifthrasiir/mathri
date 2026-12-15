/-
The accurate path of the binary64 `exp2_in` (and `exp_in`), as a model on natural numbers: the
kernel of `mathri_exp2_cr`'s accurate path (`Mathri.Exp2.a64KerY`), and an output that truncates
`N = 2^128 + R` where `cr`'s rounds it half up (`a64OutIn`):

    J = 2^53 + ⌊R/2^75⌋,  a = max(0, 1026 - ie'),  Q = ⌊⌊J/2^a⌋/2⌋ = ⌊N/2^k⌋
    word = Q + max(0, ie' - 1026)·2^52 + (R ≠ 0)·2^63

The low 63 bits hold `c = Q·2^e`, `z = N·2^(e-k)` rounded down on the binary64 grid; the top bit
is the sign word of `2^X - c` (`accSplit`). `a64AccInY_spec`: `z` lies within `2^-124·2^X` below
`2^X`, so under the strict axiom (no binary64 within `2^-118·2^X` of `2^X`) no binary64 lies in
`(z, 2^X]`: `c` is `RD(2^X)`, below it, and the ends are `[c, c⁺]`, strict since `2^X` is no
binary64. Where `Y` is exact and a multiple of `2^128` (`X` an integer), `R = 0`, `c = z = 2^X` and
the ends are `[c, c]`.
-/
module

public import Mathri.Exp2.F64.CR.AccSpec
public import Mathri.Exp2.F64.IN.Fn
import Mathri.Exp2.F64.Spec
public import Mathri.Exp2.F64.CR.AccOut
public import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.F64.Ends
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The output word of `_in` from `R` and `ie' = ie + 2048`. -/
def a64OutIn (R ie' : ℕ) : ℕ :=
  let J := 2 ^ 53 + R / 2 ^ 75
  let a := if 1026 ≤ ie' then 0 else 1026 - ie'
  let E := if 1026 ≤ ie' then ie' - 1026 else 0
  J / 2 ^ a / 2 + E * 2 ^ 52 + (if R = 0 then 0 else 2 ^ 63)

/-- The accurate path of `_in` on any `Y ≈ (X + 2048)·2^128`. -/
def a64AccInY (D : A64Data) (Y : ℕ) : ℕ := a64OutIn (a64KerY D Y).1 (Y / 2 ^ 128)

/-- **The accurate path of `exp2_in`** on the word `w` of `x`. -/
def a64AccIn (D : A64Data) (w : ℕ) : ℕ := a64AccInY D (a64Red w)

/-! ## The word -/

/-- The truncation of `a64OutIn`: `⌊⌊J/2^a⌋/2⌋ = ⌊N/2^(76+a)⌋`. -/
private theorem a64Qin_eq (R a : ℕ) : (2 ^ 53 + R / 2 ^ 75) / 2 ^ a / 2 = (2 ^ 128 + R) / 2 ^ (76 + a) := by
  have e1 : 2 ^ 53 + R / 2 ^ 75 = (2 ^ 128 + R) / 2 ^ 75 := by
    rw [show 2 ^ 128 + R = R + 2 ^ 53 * 2 ^ 75 by ring, Nat.add_mul_div_right _ _ (by positivity)]
    ring
  rw [e1, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  congr 1
  rw [pow_add]; ring

/-- The split of a word below `2^64`: its low 63 bits and its top bit. -/
private theorem accSplit_word {w : ℕ} (hw : w < 2 ^ 64) :
    (accSplit (d64 w)).1 = d64 (w % 2 ^ 63) ∧ (accSplit (d64 w)).2 = BitVec.ofNat 64 (w / 2 ^ 63) := by
  have hb : ExecFloat.Binary.toNatBits (d64 w) = w := bits_lt64 w hw
  refine ⟨?_, ?_⟩
  · unfold accSplit absF
    rw [hb, and_mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  · unfold accSplit
    rw [hb]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

/-- **The output word of `_in`**: with `k = 76` (`ie' ≥ 1026`) or `k = 1102 - ie'` and
`ie = ie' - 2048`, the low 63 bits of `a64OutIn R ie'` hold the finite binary64 `Q·2^(k + ie - 128)`,
`Q = ⌊(2^128 + R)/2^k⌋`, and the top bit is `R ≠ 0`. -/
private theorem a64OutIn_spec {R ie' : ℕ} (hR : R < 2 ^ 128) (h1 : 973 ≤ ie') (h2 : ie' ≤ 3071) :
    let k : ℕ := if 1026 ≤ ie' then 76 else 1102 - ie'
    let Q : ℕ := (2 ^ 128 + R) / 2 ^ k
    a64OutIn R ie' < 2 ^ 64 ∧
      (accSplit (d64 (a64OutIn R ie'))).2 = (if R = 0 then 0 else 1) ∧
      Fin64 (accSplit (d64 (a64OutIn R ie'))).1 ∧
      val (accSplit (d64 (a64OutIn R ie'))).1 = (Q : ℝ) * 2 ^ ((k : ℤ) + ((ie' : ℤ) - 2048) - 128) ∧
      1 ≤ k ∧ Q < 2 ^ 53 ∧ -1074 ≤ (k : ℤ) + ((ie' : ℤ) - 2048) - 128 ∧
      (((k : ℤ) + ((ie' : ℤ) - 2048) - 128 = ((ie' : ℤ) - 2048) - 52 ∧ 2 ^ 52 ≤ Q) ∨
        ((k : ℤ) + ((ie' : ℤ) - 2048) - 128 = -1074 ∧ (ie' : ℤ) - 2048 ≤ -1023)) := by
  intro k Q
  have hQd : Q = (2 ^ 128 + R) / 2 ^ k := rfl
  -- the low part
  set L := (2 ^ 53 + R / 2 ^ 75) / 2 ^ (if 1026 ≤ ie' then 0 else 1026 - ie') / 2 +
    (if 1026 ≤ ie' then ie' - 1026 else 0) * 2 ^ 52 with hL
  have hLQ : (2 ^ 53 + R / 2 ^ 75) / 2 ^ (if 1026 ≤ ie' then 0 else 1026 - ie') / 2 = Q := by
    rw [a64Qin_eq, hQd]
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
  have hw : a64OutIn R ie' = L + (if R = 0 then 0 else 2 ^ 63) := rfl
  have hw64 : a64OutIn R ie' < 2 ^ 64 := by rw [hw]; split_ifs <;> omega
  obtain ⟨s1, s2⟩ := accSplit_word hw64
  have hlow : a64OutIn R ie' % 2 ^ 63 = L := by
    rw [hw]; split_ifs
    · rw [Nat.add_zero, Nat.mod_eq_of_lt hLlt]
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hLlt]
  have htop : a64OutIn R ie' / 2 ^ 63 = if R = 0 then 0 else 1 := by
    rw [hw]; split_ifs
    · rw [Nat.add_zero, Nat.div_eq_of_lt hLlt]
    · rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hLlt]
  rw [s1, s2, hlow, htop]
  refine ⟨hw64, by split_ifs <;> rfl, ?_⟩
  by_cases hn : 1026 ≤ ie'
  · have hk : k = 76 := ite_eq_left hn
    have hQ1 : 2 ^ 52 ≤ Q := by
      rw [hQd, hk, Nat.le_div_iff_mul_le (by positivity)]; norm_num
    have hLv : L = 0 + (ie' - 1026 + 1) * 2 ^ 52 + (Q - 2 ^ 52) := by
      rw [hL, hLQ, ite_eq_left hn]; omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal false (ie' - 1026 + 1) (Q - 2 ^ 52) (by omega) (by omega) (by omega)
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

/-! ## The enclosure -/

/-- `2^-1074`, the smallest positive binary64. -/
theorem d64_one_spec : Fin64 (d64 1) ∧ val (d64 1) = 2 ^ (-1074 : ℤ) := by
  obtain ⟨hf, hv⟩ := Mathri.F64.val_ofNatBits_grid false 0 1 (by norm_num) (by norm_num) (Or.inl rfl)
  simp only [Bool.false_eq_true, ite_false] at hf hv
  rw [show (0 + 0 * 2 ^ 52 + 1 : ℕ) = 1 by norm_num] at hf hv
  exact ⟨hf, by rw [hv]; norm_num⟩

/-- `2^(128-k)·2^(k + ie - 128) = 2^ie`. -/
private theorem pow_mul_zpow_k {k : ℕ} (hk : k ≤ 128) (ie : ℤ) :
    ((2 ^ (128 - k) : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℤ) + ie - 128) = 2 ^ ie := by
  push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 1
  push_cast [hk]
  ring

/-- The kernel's `R` is below `2^128`. -/
theorem a64KerY_lt {D : A64Data} (hD : A64DataOK D = true) (Y : ℕ) : (a64KerY D Y).1 < 2 ^ 128 := by
  obtain ⟨-, hK2⟩ := a64KerY_spec hD Y
  have hf1 : ((Y % 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.mod_lt Y (by positivity)
  have hP2 := Mathri.Real.two_rpow_lt hf1
  rw [Real.rpow_one] at hP2
  have : ((a64KerY D Y).1 : ℝ) < 2 ^ 128 := by
    have := mul_lt_mul_of_pos_left hP2 (show (0 : ℝ) < 2 ^ 128 by positivity)
    linarith only [this, hK2]
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- **The accurate path of `_in` encloses `2^X` strictly**, for any `Y` at most `2` below
`(X + 2048)·2^128`, with `ie' = ⌊Y/2^128⌋` in `[973, 3071]`, `-1074 ≤ X ≤ 1024 - 2^-45`, and either
no binary64 within `2^-118·2^X` of `2^X`, or `Y` exactly `(X + 2048)·2^128` and a multiple of
`2^128`. -/
theorem a64AccInY_spec {D : A64Data} (hD : A64DataOK D = true) {Y : ℕ} {X : ℝ}
    (hY1 : (Y : ℝ) ≤ (X + 2048) * 2 ^ 128) (hY2 : (X + 2048) * 2 ^ 128 ≤ (Y : ℝ) + 2)
    (hie1 : 973 ≤ Y / 2 ^ 128) (hie2 : Y / 2 ^ 128 ≤ 3071) (hlo : -1074 ≤ X)
    (hax : (∀ f : Binary64, Fin64 f → (2 : ℝ) ^ X / 2 ^ 118 < |val f - (2 : ℝ) ^ X|) ∨
      ((Y : ℝ) = (X + 2048) * 2 ^ 128 ∧ Y % 2 ^ 128 = 0)) :
    a64AccInY D Y < 2 ^ 64 ∧
      EnclX (endsF (accSplit (d64 (a64AccInY D Y))).1 (accSplit (d64 (a64AccInY D Y))).2).1
        (endsF (accSplit (d64 (a64AccInY D Y))).1 (accSplit (d64 (a64AccInY D Y))).2).2
        ((2 : ℝ) ^ X) := by
  obtain ⟨hK1, hK2⟩ := a64KerY_spec hD Y
  unfold a64AccInY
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
  set cc : ℝ := (2 : ℝ) ^ (ie - 128) with hc
  have hc0 : 0 < cc := by positivity
  have hie2c : (2 : ℝ) ^ ie = 2 ^ 128 * cc := by
    rw [hc, show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hs : (2 : ℝ) ^ X = 2 ^ 128 * cc * P * Qe := by
    rw [hxf, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hie2c]
  set s := (2 : ℝ) ^ X
  have hs0 : 0 < s := Mathri.Real.two_rpow_pos X
  have hcP : 0 < cc * P := by positivity
  have hR : R < 2 ^ 128 := a64KerY_lt hD Y
  obtain ⟨hw64, hsgn, hfin, hval, hk1, hQ53, he, hcase⟩ := a64OutIn_spec hR hie1 hie2
  refine ⟨hw64, ?_⟩
  set k : ℕ := if 1026 ≤ ie' then 76 else 1102 - ie'
  set Q : ℕ := (2 ^ 128 + R) / 2 ^ k with hQd
  set e : ℤ := (k : ℤ) + ((ie' : ℤ) - 2048) - 128 with hed
  set c := (accSplit (d64 (a64OutIn R ie'))).1 with hcd
  set N := 2 ^ 128 + R with hN
  have hNr : (N : ℝ) = 2 ^ 128 + R := by rw [hN]; push_cast; ring
  have hek : e - k = ie - 128 := by rw [hed, hiedef]; ring
  set z : ℝ := (N : ℝ) * cc with hzd
  have hz2 : z ≤ s := by
    rw [hs, hzd]
    have h1 : (N : ℝ) * cc ≤ (2 ^ 128 * P) * cc := mul_le_mul_of_nonneg_right (by rw [hNr]; exact hK2) hc0.le
    have h2 : 2 ^ 128 * cc * P ≤ 2 ^ 128 * cc * P * Qe :=
      le_mul_of_one_le_right (by positivity) hQ1
    linarith only [h1, h2]
  have hz1 : s - s / 2 ^ 124 ≤ z := by
    have h1 : (2 ^ 128 * P - 11) * cc ≤ (N : ℝ) * cc :=
      mul_le_mul_of_nonneg_right (by rw [hNr]; linarith only [hK1]) hc0.le
    have h2 : s ≤ 2 ^ 128 * (cc * P) + 4 * (cc * P) := by
      rw [hs]
      have := mul_le_mul_of_nonneg_left hQ2 (show (0 : ℝ) ≤ 2 ^ 128 * cc * P by positivity)
      linarith only [this]
    have h3 : 16 * (cc * P) ≤ s / 2 ^ 124 := by
      rw [hs, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hQ1 (show (0 : ℝ) ≤ 2 ^ 128 * cc * P by positivity)
      linarith only [this]
    have hcP1 : cc ≤ cc * P := le_mul_of_one_le_right hc0.le hP1
    have e1 : (2 ^ 128 * P - 11) * cc = 2 ^ 128 * (cc * P) - 11 * cc := by ring
    rw [hzd]
    linarith only [h1, h2, h3, hcP1, e1, hc0]
  -- `c ≤ z < c + 2^e`
  have hg : (2 : ℝ) ^ (e - k) * 2 ^ k = 2 ^ e := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), sub_add_cancel]
  have hzc : z = (N : ℝ) * 2 ^ (e - k) := by rw [hzd, hc, hek]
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
  have hB : s / 2 ^ 124 < s / 2 ^ 118 := div_lt_div_of_pos_left hs0 (by positivity) (by norm_num)
  have hsv : (2 : ℝ) ^ (-1074 : ℤ) ≤ |s| := by
    rw [abs_of_pos hs0]; exact zpow_two_rpow (by push_cast; exact hlo)
  rcases hax with hax | ⟨hYe, hY0⟩
  · -- the axiom: no binary64 within `2^-118·s` of `s`
    have near : ∀ g : Binary64, Fin64 g → z ≤ val g → val g ≤ s → False := by
      intro g fg h1 h2
      have := hax g fg
      rw [abs_of_nonpos (by linarith only [h2])] at this
      linarith only [this, h1, hz1, hB]
    have hcs : val c < s := lt_of_le_of_ne (hcz.trans hz2) fun h => near c hfin (h ▸ hz2) h.le
    have hc0' : 0 < val c := by
      rcases hcase with ⟨-, hQ1⟩ | ⟨he', -⟩
      · rw [hval]
        have : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
        positivity
      · by_contra hneg
        rw [not_lt] at hneg
        obtain ⟨f1, v1⟩ := d64_one_spec
        have h2e : (2 : ℝ) ^ e = 2 ^ (-1074 : ℤ) := by rw [he']
        refine near _ f1 (by rw [v1]; linarith only [hzc2, hneg, h2e]) ?_
        rw [v1]
        exact zpow_two_rpow (by push_cast; exact hlo)
    have hne : ∀ g : Binary64, Fin64 g → val g ≠ s := fun g fg e => by
      have := hax g fg
      rw [e, sub_self, abs_zero] at this
      exact absurd this (not_lt.2 (by positivity))
    refine enclX_gap hfin hc0' ?_ ?_ hsv fun _ => hne
    · rw [hsgn]
      split_ifs with hR0
      · -- `R = 0`: `z = 2^ie` is `c` itself, too near to `s`
        exfalso
        have hz2ie : z = 2 ^ ie := by
          rw [hzd, hNr, hR0, Nat.cast_zero, add_zero, ← hie2c]
        have hk128 : k ≤ 128 := by
          by_contra hk
          have hie : ie < -1074 := by
            rw [hiedef]
            by_cases hn : 1026 ≤ ie'
            · exact absurd (show k = 76 from ite_eq_left hn) (by omega)
            · have : k = 1102 - ie' := ite_eq_right hn
              omega
          have hzlt : z ≤ 2 ^ (-1075 : ℤ) := by
            rw [hz2ie]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ s := zpow_two_rpow (by push_cast; exact hlo)
          have h75 : (2 : ℝ) ^ (-1075 : ℤ) * 2 = 2 ^ (-1074 : ℤ) := by
            rw [← zpow_add_one₀ (by norm_num)]; norm_num
          have h1074 := two_zpow_pos (-1075)
          have h2 : s / 2 ^ 124 ≤ s / 4 := div_le_div_of_nonneg_left hs0.le (by norm_num) (by norm_num)
          linarith only [hzlt, hz1, h1, h2, h75, h1074]
        have hQe : Q = 2 ^ (128 - k) := by
          rw [hQd, hN, hR0, Nat.add_zero, Nat.pow_div hk128 (by norm_num)]
        have hcz' : val c = z := by
          rw [hval, hQe, hz2ie, hiedef]
          exact pow_mul_zpow_k hk128 _
        exact near c hfin (le_of_eq hcz'.symm) (hcs.le)
      · exact signW_of_int (D := 1) (by norm_num) (by norm_num) (fun _ => by linarith only [hcs])
          (by norm_num)
    · intro g fg
      refine ⟨fun hcg => le_of_not_gt fun hgs => ?_, fun hgc => by linarith only [hgc, hcz, hz2]⟩
      -- `g` above `c` is a multiple of `2^e` above `z`
      obtain ⟨n, hn⟩ := roundAt_mul_of_step (y := val g) (e := e) he (by
        rcases hcase with ⟨he', hQ1⟩ | ⟨he', -⟩
        · right
          have : (2 : ℝ) ^ (e + 52) = 2 ^ 52 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
          rw [this]
          have hQr : (2 : ℝ) ^ 52 ≤ Q := by exact_mod_cast hQ1
          rw [hval] at hcg
          nlinarith only [hcg, hQr, two_zpow_pos e]
        · exact Or.inl he')
      rw [roundAt_of_onGrid (onGrid_val fg)] at hn
      rw [hval, hn] at hcg
      have h2e := two_zpow_pos e
      have hnQ : (Q : ℝ) < n := lt_of_mul_lt_mul_right hcg h2e.le
      have hnQ' : (Q : ℤ) + 1 ≤ n := by
        have : (Q : ℤ) < n := by exact_mod_cast hnQ
        omega
      have hnQ'' : ((Q : ℝ) + 1) ≤ n := by exact_mod_cast hnQ'
      have hgz : z < val g := by
        rw [hn]
        rw [hval] at hzc2
        nlinarith only [hzc2, hnQ'', h2e]
      exact near g fg hgz.le hgs.le
  · -- `Y` exact, a multiple of `2^128`: `X = ie`, `R = 0`, `c = 2^X`
    have hf0' : f = 0 := by rw [hf, hY0]; simp
    have hR0 : R = 0 := by
      have hP1' : P = 1 := by rw [hP, hf0', Real.rpow_zero]
      have : (R : ℝ) ≤ 0 := by
        rw [hP1'] at hK2; linarith only [hK2]
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le R)
    have hε0' : ε = 0 := by
      have : ε * 2 ^ 128 = 0 := by rw [hε, hYe]; ring
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    have hXie : X = ie := by rw [hxf, hf0', hε0']; ring
    have hk128 : k ≤ 128 := by
      have : -1074 ≤ ie := by have := hlo; rw [hXie] at this; exact_mod_cast this
      by_cases hn : 1026 ≤ ie'
      · rw [show k = 76 from ite_eq_left hn]; norm_num
      · rw [show k = 1102 - ie' from ite_eq_right hn]; rw [hiedef] at this; omega
    have hcs : val c = s := by
      have hQe : Q = 2 ^ (128 - k) := by rw [hQd, hN, hR0, Nat.add_zero, Nat.pow_div hk128 (by norm_num)]
      rw [hval, hQe, show s = (2 : ℝ) ^ X from rfl, hXie, Mathri.Real.two_rpow_int, hiedef]
      exact pow_mul_zpow_k hk128 _
    have hc0' : 0 < val c := by rw [hcs]; exact hs0
    refine enclX_gap hfin hc0' ?_ (fun g _ => ⟨fun h => by rw [← hcs]; exact h.le,
      fun h => by rw [← hcs]; exact h.le⟩) hsv fun hne => absurd hcs.symm hne
    rw [hsgn, ite_eq_left hR0, hcs, sub_self]
    exact ⟨fun _ => rfl, fun a => absurd rfl a, fun a => absurd rfl a⟩

end Mathri.Exp2
