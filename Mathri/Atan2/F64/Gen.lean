/-
The general case of the binary64 `atan2` (`Mathri.Atan2.a2Gen`) on finite `x ≠ 0`, `y ≠ 0`
(`a2Gen_cases`): the magnitude `F` of `atan2(y, x)` (`a2F`) is `a2G xpos inv (arctan Q)` for
`Q = a/b ≤ 1`, the quotient of the smaller of `|x|`, `|y|` by the larger, and the result is

* the tiny branch `tn a b` for `x > 0`, `|y| ≤ |x|` and `Q ≤ 2^-55`;
* `RN(π/2)` or `RN(π)` where `F` is `π/2 ± t` or `π - t` with `0 ≤ t ≤ 2^-55` (the clamp);
* otherwise the tail on `A`, `B`: `B ∈ [1/2, 1)`, `A ≤ B`, `A/B = Q ≥ 2^-55`.
-/
module

public import Mathri.Atan2.F64.Word
import Mathri.Real.Atan2
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (wPI2h wPIh)

set_option exponentiation.threshold 2000

/-- The magnitude of `atan2(y, x)` for `y ≠ 0`: `atan2R y x = ±a2F y x` by the sign of `y`. -/
noncomputable def a2F (vy vx : ℝ) : ℝ :=
  if 0 < vx then Real.arctan (|vy| / |vx|) else Real.pi - Real.arctan (|vy| / |vx|)

/-- The magnitude from `t = arctan Q`, `Q` the smaller of `|x|`, `|y|` over the larger: `t`,
`π/2 - t` (`inv`), `π - t` (`x < 0`) or `π/2 + t` (both). -/
noncomputable def a2G (xpos inv : Bool) (t : ℝ) : ℝ :=
  if xpos then (if inv then Real.pi / 2 - t else t)
  else (if inv then Real.pi / 2 + t else Real.pi - t)

theorem a2F_nonneg (vy vx : ℝ) : 0 ≤ a2F vy vx := by
  have h0 : 0 ≤ Real.arctan (|vy| / |vx|) := Real.arctan_nonneg.2 (by positivity)
  have h1 := Real.arctan_lt_pi_div_two (|vy| / |vx|)
  have hp := Real.pi_gt_three
  unfold a2F
  split_ifs <;> linarith only [h0, h1, hp]

/-- `a2F` as `a2G` of the smaller over the larger. -/
private theorem a2F_eq {vy vx : ℝ} (hy : vy ≠ 0) (hx : vx ≠ 0) (inv : Bool)
    (hinv : inv = true ↔ |vx| < |vy|) :
    a2F vy vx = a2G (decide (0 < vx)) inv
      (Real.arctan ((if inv then |vx| else |vy|) / (if inv then |vy| else |vx|))) := by
  have hX := abs_pos.2 hx
  have hY := abs_pos.2 hy
  unfold a2F a2G
  cases inv
  · by_cases h : 0 < vx <;> simp [h]
  · have e : Real.arctan (|vy| / |vx|) = Real.pi / 2 - Real.arctan (|vx| / |vy|) := by
      rw [Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos hY hX), one_div_div]
    by_cases h : 0 < vx
    · simp only [h, decide_true, ite_true, e]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, ite_true, e]; ring

/-! ## Words and values -/

/-- Taking `k·2^52` off a normal word divides its value by `2^k`, while it stays normal. -/
private theorem wordAbs_sub (w k : ℕ) (h : (k + 1) * 2 ^ 52 ≤ w) :
    wordAbs (w - k * 2 ^ 52) = wordAbs w * 2 ^ (-(k : ℤ)) := by
  unfold wordAbs
  have e1 : (w - k * 2 ^ 52) % 2 ^ 52 = w % 2 ^ 52 := by omega
  have e2 : (((w - k * 2 ^ 52) / 2 ^ 52 : ℕ) : ℤ) = ((w / 2 ^ 52 : ℕ) : ℤ) - k := by omega
  rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

private theorem wa_ScT : wordAbs wScT = 2 ^ (-967 : ℤ) := by unfold wordAbs wScT; norm_num

private theorem sc_val : Fin64 (d64 wSc) ∧ val (d64 wSc) = 2 ^ (968 : ℤ) := by
  have := of_decodes (w := wSc) (q := 2 ^ 968) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; norm_num⟩

/-- **The prescaling** by `2^968`, exact on `|v| ≤ 1`. -/
private theorem sc_mul {v : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 1) :
    Fin64 (v * d64 wSc) ∧ val (v * d64 wSc) = val v * 2 ^ (968 : ℤ) := by
  obtain ⟨fs, vs⟩ := sc_val
  have hb : |val v * val (d64 wSc)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vs, abs_mul, abs_of_pos (two_zpow_pos _)]
    calc |val v| * 2 ^ (968 : ℤ) ≤ 1 * 2 ^ (968 : ℤ) :=
          mul_le_mul_of_nonneg_right hv (two_zpow_pos _).le
      _ ≤ 2 ^ (1023 : ℤ) := by rw [one_mul]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have f := mul_fin fv fs hb
  refine ⟨f, ?_⟩
  rw [mul_exact f, vs]
  obtain ⟨m, e, hm, hm1, he⟩ := onGrid_val fv
  rw [vs, hm, mul_assoc, ← zpow_add₀ (by norm_num)]
  exact onGrid_of_int m (e + 968) hm1 (by omega)

/-! ## The core of the general case, on `a ≤ b` -/

variable {α : Type}

/-- The branches after the prescaling, on positive finite `a ≤ b` with `b ≥ 2^-967`. -/
def a2Br (k : Binary64 → α) (tn : Binary64 → Binary64 → α) (tF : Binary64 → Binary64 → Bool → Bool → α)
    (a b : Binary64) (xpos inv : Bool) : α :=
  if decide ((bits64 b - bits64 a).toNat < (BitVec.ofNat 64 wTiny).toNat) then
    tF (a2Norm (bits64 a) (bits64 b)) (a2Norm (bits64 b) (bits64 b)) xpos inv
  else if xpos then (if inv then k (d64 wPI2h) else tn a b)
  else (if inv then k (d64 wPI2h) else k (d64 wPIh))

/-- The three outcomes of the general case on `Q`, the target `G = a2G xpos inv (arctan Q)`. -/
def A2Out (k : Binary64 → α) (tn : Binary64 → Binary64 → α)
    (tF : Binary64 → Binary64 → Bool → Bool → α) (r : α) (xpos inv : Bool) (a b : Binary64) : Prop :=
  -- the tiny branch
  (xpos = true ∧ inv = false ∧ val a / val b ≤ 1 / 2 ^ 55 ∧ 2 ^ (-967 : ℤ) ≤ val b ∧ r = tn a b) ∨
  -- the clamp
  ((xpos = true → inv = true) ∧ val a / val b ≤ 1 / 2 ^ 55 ∧
    r = k (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh)) ∨
  -- the tail
  (∃ A B : Binary64, Fin64 A ∧ Fin64 B ∧ 1 / 2 ≤ val B ∧ val B < 1 ∧ val A ≤ val B ∧
    1 / 2 ^ 55 < val A / val B ∧ val A / val B = val a / val b ∧ r = tF A B xpos inv)

set_option maxRecDepth 8000 in
private theorem a2Br_out (k : Binary64 → α) (tn : Binary64 → Binary64 → α)
    (tF : Binary64 → Binary64 → Bool → Bool → α) {a b : Binary64}
    (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a) (hab : val a ≤ val b)
    (hb : 2 ^ (-967 : ℤ) ≤ val b) (xpos inv : Bool) :
    A2Out k tn tF (a2Br k tn tF a b xpos inv) xpos inv a b := by
  have hbp : 0 < val b := lt_of_lt_of_le ha hab
  have aw := w64_pos_word fa ha
  have bw := w64_pos_word fb hbp
  have hle := w64_le_of_val fa ha hab
  set wa := ExecFloat.Binary.toNatBits a with hwa
  set wb := ExecFloat.Binary.toNatBits b with hwb
  have da : d64 wa = a := ExecFloat.Binary.ofNatBits_toNatBits a
  have db : d64 wb = b := ExecFloat.Binary.ofNatBits_toNatBits b
  -- `b` is normal, its word at least `56·2^52`
  have hbw : wScT ≤ wb := by
    by_contra h
    push Not at h
    have := w64_lt h (by unfold wScT; norm_num)
    rw [db, w64_val_normal (by unfold wScT; norm_num) (by unfold wScT; norm_num), wa_ScT] at this
    linarith
  unfold wScT at hbw
  have vb : val b = wordAbs wb := by rw [← db]; exact w64_val_normal (by omega) bw
  -- the word `c` of `b·2^-55`
  have vc : val (d64 (wb - 55 * 2 ^ 52)) = val b * 2 ^ (-55 : ℤ) := by
    rw [w64_val_normal (by omega) (by omega), wordAbs_sub _ _ (by omega), vb]; norm_num
  have hsub : (bits64 b - bits64 a).toNat = wb - wa := by
    rw [BitVec.toNat_sub, sp64_bits, sp64_bits]; omega
  have p55 : (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 := by norm_num
  unfold a2Br
  rw [hsub]
  simp only [BitVec.toNat_ofNat, wTiny]
  by_cases ht : wb - wa < 0x0370000000000000
  · -- the tail
    rw [ite_eq_left (decide_eq_true (by omega))]
    right; right
    have hlt : wb - 55 * 2 ^ 52 < wa := by omega
    have hca := w64_lt hlt aw
    rw [da, vc] at hca
    have hQ : 1 / 2 ^ 55 < val a / val b := by
      rw [lt_div_iff₀ hbp, ← p55]; linarith only [hca]
    -- exponents
    obtain ⟨E, hE⟩ : ∃ E : ℕ, wb / 2 ^ 52 = E := ⟨_, rfl⟩
    obtain ⟨b1, b2⟩ := wordAbs_bounds wb
    rw [hE, ← vb] at b1 b2
    have hk : (2 : ℝ) ^ (1022 - (E : ℤ)) * 2 ^ ((E : ℤ) - 1023) = 1 / 2 := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have hk' : (2 : ℝ) ^ (1022 - (E : ℤ)) * 2 ^ ((E : ℤ) - 1022) = 1 := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have hkp := two_zpow_pos (1022 - (E : ℤ))
    have B1 : 1 / 2 ≤ val b * 2 ^ (1022 - (E : ℤ)) := by
      rw [← hk, mul_comm (val b)]; exact mul_le_mul_of_nonneg_left b1 hkp.le
    have B2 : val b * 2 ^ (1022 - (E : ℤ)) < 1 := by
      rw [← hk', mul_comm (val b)]; exact mul_lt_mul_of_pos_left b2 hkp
    have hQab : val a * 2 ^ (1022 - (E : ℤ)) = val a / val b * (val b * 2 ^ (1022 - (E : ℤ))) := by
      field_simp
    have A1 : 1 / 2 ^ 56 ≤ val a * 2 ^ (1022 - (E : ℤ)) := by
      rw [hQab]
      calc (1 : ℝ) / 2 ^ 56 = 1 / 2 ^ 55 * (1 / 2) := by norm_num
        _ ≤ _ := mul_le_mul hQ.le B1 (by norm_num) (div_nonneg ha.le hbp.le)
    have A2 : val a * 2 ^ (1022 - (E : ℤ)) ≤ val b * 2 ^ (1022 - (E : ℤ)) :=
      mul_le_mul_of_nonneg_right hab hkp.le
    have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 56 := by
      rw [show (1 : ℝ) / 2 ^ 56 = 2 ^ (-56 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have n2 : (1 : ℝ) < 2 ^ (1024 : ℤ) := one_lt_zpow₀ (by norm_num) (by norm_num)
    -- `a` is normal
    have ha1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a := by
      have := (wordAbs_bounds wa).1
      rw [← da, w64_val_normal (by omega) aw]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans this
    have hb1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b := by
      rw [vb]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (wordAbs_bounds wb).1
    have hwb63 : wb < 2 ^ 63 := by omega
    obtain ⟨fA, vA⟩ := w64_norm fa wb hwb63 ha1 (by rw [hE]; exact n1.trans A1)
      (by rw [hE]; linarith only [A2, B2, n2])
    obtain ⟨fB, vB⟩ := w64_norm fb wb hwb63 hb1 (by rw [hE]; exact n1.trans (by linarith only [A1, A2]))
      (by rw [hE]; linarith only [B2, n2])
    rw [hE] at vA vB
    have hq : val (a2Norm (bits64 a) (BitVec.ofNat 64 wb)) / val (a2Norm (bits64 b) (BitVec.ofNat 64 wb)) =
        val a / val b := by
      rw [vA, vB, mul_div_mul_right _ _ hkp.ne']
    refine ⟨_, _, fA, fB, by rw [vB]; exact B1, by rw [vB]; exact B2, by rw [vA, vB]; exact A2,
      by rw [hq]; linarith only [hQ], hq, rfl⟩
  · -- the tiny branch and the clamp
    rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
    have hle' : wa ≤ wb - 55 * 2 ^ 52 := by omega
    have hca : val a ≤ val b * 2 ^ (-55 : ℤ) := by
      rcases Nat.lt_or_eq_of_le hle' with h | h
      · have := w64_lt h (by omega); rw [da, vc] at this; exact this.le
      · rw [← vc, ← h, da]
    have hQ : val a / val b ≤ 1 / 2 ^ 55 := by
      rw [div_le_iff₀ hbp, ← p55]; linarith only [hca]
    cases xpos <;> cases inv
    · right; left; exact ⟨by simp, hQ, by simp⟩
    · right; left; exact ⟨by simp, hQ, by simp⟩
    · left; exact ⟨rfl, rfl, hQ, hb, by simp⟩
    · right; left; exact ⟨fun _ => rfl, hQ, by simp⟩

/-! ## The general case -/

private theorem a2Gen_br (k : Binary64 → α) (tn : Binary64 → Binary64 → α)
    (tF : Binary64 → Binary64 → Bool → Bool → α) (ux ax ay : BitVec 64) :
    a2GenK k tn tF ux ax ay =
      let inv := decide (ax.toNat < ay.toNat)
      let mn := if inv then ax else ay
      let mx := if inv then ay else ax
      let sc := decide (mx.toNat < (BitVec.ofNat 64 wScT).toNat)
      a2Br k tn tF (if sc then d64 mn.toNat * d64 wSc else d64 mn.toNat)
        (if sc then d64 mx.toNat * d64 wSc else d64 mx.toNat)
        (decide (ux.toNat < (0x8000000000000000#64).toNat)) inv := by
  unfold a2GenK a2Br; rfl

set_option maxRecDepth 8000 in
/-- **The general case**: on finite `x ≠ 0`, `y ≠ 0`, one of the three outcomes on the quotient
`Q = a/b` of the smaller of `|x|`, `|y|` by the larger, with `a2F y x = a2G xpos inv (arctan Q)`. -/
theorem a2Gen_cases (k : Binary64 → α) (tn : Binary64 → Binary64 → α)
    (tF : Binary64 → Binary64 → Bool → Bool → α) {y x : Binary64}
    (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    ∃ (a b : Binary64) (xpos inv : Bool), Fin64 a ∧ Fin64 b ∧ 0 < val a ∧ val a ≤ val b ∧
      (xpos = true ↔ 0 < val x) ∧
      val a / val b = min |val y| |val x| / max |val y| |val x| ∧
      a2F (val y) (val x) = a2G xpos inv (Real.arctan (val a / val b)) ∧
      A2Out k tn tF (a2GenK k tn tF (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64)) xpos inv a b := by
  rw [a2Gen_br]
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    sp64_absW x
  have hay : (bits64 y &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits y % 2 ^ 63 :=
    sp64_absW y
  obtain ⟨fX, -, vX⟩ := w64_abs hx
  obtain ⟨fY, -, vY⟩ := w64_abs hy
  have hX := abs_pos.2 hx0
  have hY := abs_pos.2 hy0
  have wX := w64_fin hx
  have wY := w64_fin hy
  set wx := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hwx
  set wy := ExecFloat.Binary.toNatBits y % 2 ^ 63 with hwy
  have hxpos : decide ((bits64 x).toNat < (0x8000000000000000#64).toNat) = true ↔ 0 < val x := by
    rw [decide_eq_true_iff, sp64_bits]
    obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
    constructor
    · intro h; exact lt_of_le_of_ne (s0 h) (Ne.symm hx0)
    · intro h; by_contra hc; push Not at hc
      exact absurd (s1 hc) (not_le.2 h)
  -- the value order from the word order
  have hord : wx < wy ↔ |val x| < |val y| := by
    constructor
    · intro h; have := w64_lt h wY; rwa [vX, vY] at this
    · intro h; by_contra hc; push Not at hc
      rcases Nat.lt_or_eq_of_le hc with hc | hc
      · have := w64_lt hc wX; rw [vX, vY] at this; linarith
      · have : val (d64 wy) = val (d64 wx) := by rw [hc]
        rw [vX, vY] at this; linarith
  simp only [hax, hay]
  set inv := decide (wx < wy) with hinv
  have hinv' : inv = true ↔ |val x| < |val y| := by rw [hinv, decide_eq_true_iff]; exact hord
  -- the smaller and the larger
  have hmn : (if inv then bits64 x &&& 0x7fffffffffffffff#64 else bits64 y &&& 0x7fffffffffffffff#64).toNat =
      if inv then wx else wy := by split_ifs <;> assumption
  have hmx : (if inv then bits64 y &&& 0x7fffffffffffffff#64 else bits64 x &&& 0x7fffffffffffffff#64).toNat =
      if inv then wy else wx := by split_ifs <;> assumption
  rw [hmn, hmx]
  set mn := if inv then wx else wy with hmnd
  set mx := if inv then wy else wx with hmxd
  have fmn : Fin64 (d64 mn) := by rw [hmnd]; split_ifs <;> assumption
  have fmx : Fin64 (d64 mx) := by rw [hmxd]; split_ifs <;> assumption
  have vmn : val (d64 mn) = if inv then |val x| else |val y| := by rw [hmnd]; split_ifs <;> assumption
  have vmx : val (d64 mx) = if inv then |val y| else |val x| := by rw [hmxd]; split_ifs <;> assumption
  have pmn : 0 < val (d64 mn) := by rw [vmn]; split_ifs <;> assumption
  have lmn : val (d64 mn) ≤ val (d64 mx) := by
    rw [vmn, vmx]
    split_ifs with h
    · exact (hinv'.1 h).le
    · exact not_lt.1 (fun h' => h (hinv'.2 h'))
  have wmx : mx < 0x7ff0000000000000 := by rw [hmxd]; split_ifs <;> assumption
  have hF := a2F_eq hy0 hx0 inv hinv'
  have hmm : val (d64 mn) / val (d64 mx) = min |val y| |val x| / max |val y| |val x| := by
    rw [vmn, vmx]
    split_ifs with h
    · have := (hinv'.1 h).le
      rw [min_eq_right this, max_eq_left this]
    · have : |val y| ≤ |val x| := not_lt.1 (fun h' => h (hinv'.2 h'))
      rw [min_eq_left this, max_eq_right this]
  have hxe : decide (0 < val x) = decide ((bits64 x).toNat < (0x8000000000000000#64).toNat) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hxpos.symm
  rw [← vmn, ← vmx, hxe] at hF
  -- the prescaling
  set sc := decide (mx < (BitVec.ofNat 64 wScT).toNat) with hscd
  by_cases hsc : sc = true
  · have hs : mx < wScT := by
      rw [hscd, decide_eq_true_iff] at hsc; simpa [wScT] using hsc
    have hm1 : val (d64 mx) < 2 ^ (-967 : ℤ) := by
      have := w64_lt hs (by unfold wScT; norm_num)
      rwa [w64_val_normal (w := wScT) (by unfold wScT; norm_num) (by unfold wScT; norm_num),
        wa_ScT] at this
    have hle1 : (2 : ℝ) ^ (-967 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨fa, va⟩ := sc_mul fmn (by rw [abs_of_pos pmn]; linarith only [lmn, hm1, hle1])
    obtain ⟨fb, vb⟩ := sc_mul fmx (by rw [abs_of_pos (pmn.trans_le lmn)]; linarith only [hm1, hle1])
    have hsp := two_zpow_pos (968 : ℤ)
    have hq : val (d64 mn * d64 wSc) / val (d64 mx * d64 wSc) = val (d64 mn) / val (d64 mx) := by
      rw [va, vb, mul_div_mul_right _ _ hsp.ne']
    rw [ite_eq_left hsc, ite_eq_left hsc]
    have pa : 0 < val (d64 mn * d64 wSc) := by rw [va]; positivity
    have lab : val (d64 mn * d64 wSc) ≤ val (d64 mx * d64 wSc) := by
      rw [va, vb]; exact mul_le_mul_of_nonneg_right lmn hsp.le
    have hF' : a2F (val y) (val x) = a2G (decide ((bits64 x).toNat < (0x8000000000000000#64).toNat))
        inv (Real.arctan (val (d64 mn * d64 wSc) / val (d64 mx * d64 wSc))) := by rw [hq]; exact hF
    refine ⟨_, _, _, inv, fa, fb, pa, lab, hxpos, by rw [hq, hmm], hF', ?_⟩
    apply a2Br_out k tn tF fa fb pa lab
    -- `b ≥ 2^-1074·2^968`
    rw [vb]
    have h1074 : (2 : ℝ) ^ (-1074 : ℤ) ≤ val (d64 mx) := by
      rcases (show mx < 2 ^ 52 ∨ 2 ^ 52 ≤ mx by omega) with h | h
      · rw [(val_sub_word h).2]
        have : (1 : ℝ) ≤ mx := by
          have : 0 < mx := by
            by_contra h0
            have hm0 : mx = 0 := by omega
            have := pmn.trans_le lmn
            rw [hm0, (val_sub_word (n := 0) (by norm_num)).2] at this
            simp at this
          exact_mod_cast this
        calc (2 : ℝ) ^ (-1074 : ℤ) = 1 * 2 ^ (-1074 : ℤ) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right this (two_zpow_pos _).le
      · rw [w64_val_normal h wmx]
        exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (wordAbs_bounds mx).1
    calc (2 : ℝ) ^ (-967 : ℤ) = 2 ^ (-1074 : ℤ) * 2 ^ (107 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ 2 ^ (-1074 : ℤ) * 2 ^ (968 : ℤ) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
            (two_zpow_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right h1074 hsp.le
  · have hs : ¬ mx < wScT := by
      intro h; apply hsc; rw [hscd, decide_eq_true_iff]; simpa [wScT] using h
    rw [ite_eq_right hsc, ite_eq_right hsc]
    refine ⟨_, _, _, inv, fmn, fmx, pmn, lmn, hxpos, hmm, hF, ?_⟩
    apply a2Br_out k tn tF fmn fmx pmn lmn
    push Not at hs
    rcases Nat.lt_or_eq_of_le hs with h | h
    · have := w64_lt h wmx
      rw [w64_val_normal (w := wScT) (by unfold wScT; norm_num) (by unfold wScT; norm_num),
        wa_ScT] at this
      exact this.le
    · rw [← h, w64_val_normal (w := wScT) (by unfold wScT; norm_num) (by unfold wScT; norm_num),
        wa_ScT]

end Mathri.Atan2
