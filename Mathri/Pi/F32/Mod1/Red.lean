/-
The reduction of the binary32 `sinpi`, `cospi` and `tanpi` of `Mathri.Pi.F32.Mod1.Fn`, on
`0 ≤ a < 2^24`, all in binary32 and exact except one rounding of `cospi`:

    a1 = a - ((a + 2^25) - 2^25)     -- a - 4M, |a1| ≤ 2; a itself below 2
    w  = a1 (sinpi, tanpi), 1/2 - a1 (cospi)
    t  = w + 1.5·2^23               -- 1.5·2^23 + n, n = round(w)
    r  = w - (t - 1.5·2^23)         -- w - n, |r| ≤ 1/2

`1/2 - a1` is exact unless `0 ≤ a1 < 1/4`; then it is within `2^-26` of `1/2 - a1` and in
`[1/4, 1/2]`. The parity of `n` is the low bit of `t`'s word.
-/
module

public import Mathri.Pi.F32.PolyRed

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.F32 Mathri.Pi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `1/2`. -/
def chalf : Binary32 := ExecFloat.Binary.ofNatBits 0x3f000000

/-- `a1 = a - ((a + 2^25) - 2^25)`. -/
def mA (a : Binary32) : Binary32 := a - ((a + c25) - c25)
/-- `w`: `a1`, or `1/2 - a1` for `cospi`. -/
def mW : PiFn → Binary32 → Binary32
  | .cos, a1 => chalf - a1
  | _, a1 => a1
/-- `t = w + 1.5·2^23`. -/
def mT (w : Binary32) : Binary32 := w + c15
/-- `r = w - (t - 1.5·2^23)`. -/
def mR (w : Binary32) : Binary32 := w - (mT w - c15)

theorem chalf_dec : Fin32 chalf ∧ val chalf = ((1 / 2 : ℚ) : ℝ) := F32.of_decodes (by decide +kernel)
theorem c25_dec' : Fin32 c25 ∧ val c25 = ((2 ^ 25 : ℚ) : ℝ) := F32.of_decodes (by decide +kernel)

/-- A multiple `k·2^e` of at most `2^(e+24)` in magnitude is a grid point. -/
theorem onGrid_mul_le (k e : ℤ) (he : -149 ≤ e) (h : |(k : ℝ) * 2 ^ e| ≤ 2 ^ (e + 24)) :
    OnGrid ((k : ℝ) * 2 ^ e) := by
  refine onGrid_of_int_le k e ?_ he
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  rw [abs_mul, abs_of_pos hp, zpow_add₀ (by norm_num), mul_comm] at h
  have h' : |(k : ℝ)| ≤ 2 ^ (24 : ℤ) := le_of_mul_le_mul_left h hp
  have : |(k : ℝ)| ≤ ((2 ^ 24 : ℤ) : ℝ) := h'.trans (by norm_num)
  exact_mod_cast this

/-- A binary32 value of magnitude at least `2^E` is a multiple of `2^(E-23)`. -/
theorem mult_of_ge {x : Binary32} (hx : Fin32 x) (E : ℤ) (h : (2 : ℝ) ^ E ≤ |val x|) :
    ∃ k : ℤ, val x = k * 2 ^ (E - 23) :=
  exists_int_of_le (onGrid_val hx) E h

/-! ## `a1` -/

/-- **`a1 = a - 4M`**, exact, `|a1| ≤ 2`; `a1 = a` below `2`, a multiple of `2^-22` from `2` on. -/
theorem mA_spec {a : Binary32} (ha : Fin32 a) (h0 : 0 ≤ val a) (h24 : val a < 2 ^ 24) :
    Fin32 (mA a) ∧ ∃ M : ℤ, val (mA a) = val a - 4 * M ∧ |val (mA a)| ≤ 2 ∧
      (val a < 2 → M = 0) ∧ (2 ≤ val a → ∃ k : ℤ, val (mA a) = k * 2 ^ (-22 : ℤ)) := by
  obtain ⟨c25f, c25v⟩ := c25_dec'
  push_cast at c25v
  unfold mA
  have hsf : Fin32 (a + c25) := add_fin ha c25f (by
    rw [c25v, abs_le]; constructor <;> norm_num <;> linarith only [h0, h24])
  obtain ⟨n, hn, hd, hlo, hhi⟩ := round_int (y := val a / 4 + 2 ^ 23) 2 (by norm_num)
    (by linarith only [h0]) (by linarith only [h24])
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num,
    show (val a / 4 + 2 ^ 23) * 4 = val a + 2 ^ 25 by ring] at hn
  have hsv : val (a + c25) = n * 4 := by rw [add_val hsf, c25v, hn]
  have hnlo : (2 ^ 23 : ℝ) ≤ n := by exact_mod_cast hlo
  have hnhi : (n : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hhi
  have hdf : Fin32 (a + c25 - c25) := sub_fin hsf c25f (by
    rw [hsv, c25v, abs_le]; constructor <;> linarith only [hnlo, hnhi])
  have hdv : val (a + c25 - c25) = 4 * ((n - 2 ^ 23 : ℤ) : ℝ) := by
    have hg := onGrid_of_int_le (n - 2 ^ 23) 2 (by rw [abs_le]; constructor <;> omega) (by norm_num)
    rw [sub_exact hdf (by rw [hsv, c25v]; convert hg using 1; push_cast; norm_num; ring), hsv, c25v]
    push_cast; ring
  have hd' := abs_le.mp hd
  have hb : |val a - 4 * ((n - 2 ^ 23 : ℤ) : ℝ)| ≤ 2 := by
    push_cast; rw [abs_le]; constructor <;> linarith only [hd']
  have hf : Fin32 (a - (a + c25 - c25)) :=
    sub_fin ha hdf (by rw [hdv]; exact hb.trans (by norm_num))
  have hsmall : val a < 2 → n - 2 ^ 23 = 0 := by
    intro h2
    have h1' : (n : ℝ) < 2 ^ 23 + 1 := by linarith only [hd', h2]
    have : n < 2 ^ 23 + 1 := by exact_mod_cast h1'
    omega
  have hgA : OnGrid (val a - val (a + c25 - c25)) := by
    rw [hdv]
    by_cases h2 : val a < 2
    · rw [hsmall h2]; simpa using onGrid_val ha
    · obtain ⟨m, hm⟩ := mult_of_ge ha 1 (by rw [abs_of_nonneg h0]; norm_num; linarith only [h2])
      have e : val a - 4 * ((n - 2 ^ 23 : ℤ) : ℝ) =
          ((m - (n - 2 ^ 23) * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-22 : ℤ) := by
        rw [hm]; push_cast; norm_num; ring
      rw [e]
      refine onGrid_mul_le _ _ (by norm_num) ?_
      rw [← e]; exact hb.trans (by norm_num)
  have hv : val (a - (a + c25 - c25)) = val a - 4 * ((n - 2 ^ 23 : ℤ) : ℝ) := by
    rw [sub_exact hf hgA, hdv]
  refine ⟨hf, n - 2 ^ 23, hv, by rw [hv]; exact hb, hsmall, fun h2 => ?_⟩
  obtain ⟨m, hm⟩ := mult_of_ge ha 1 (by rw [abs_of_nonneg h0]; norm_num; linarith only [h2])
  exact ⟨m - (n - 2 ^ 23) * 2 ^ 24, by rw [hv, hm]; push_cast; norm_num; ring⟩

/-- The facts about `a1 = a - 4M` the rest uses. -/
structure A1 (a a1 : Binary32) (M : ℤ) : Prop where
  fin : Fin32 a1
  val_eq : val a1 = val a - 4 * M
  le2 : |val a1| ≤ 2
  small : val a < 2 → M = 0
  grid : 2 ≤ val a → ∃ k : ℤ, val a1 = k * 2 ^ (-22 : ℤ)

theorem mA_A1 {a : Binary32} (ha : Fin32 a) (h0 : 0 ≤ val a) (h24 : val a < 2 ^ 24) :
    ∃ M, A1 a (mA a) M := by
  obtain ⟨f, M, h1, h2, h3, h4⟩ := mA_spec ha h0 h24
  exact ⟨M, f, h1, h2, h3, h4⟩

/-- `a1` is a multiple of `2^-25` from `a ≥ 1/4` on. -/
theorem A1.grid25 {a a1 : Binary32} {M : ℤ} (ha : Fin32 a) (h : A1 a a1 M) (h4 : 1 / 4 ≤ val a) :
    ∃ k : ℤ, val a1 = k * 2 ^ (-25 : ℤ) := by
  by_cases h2 : 2 ≤ val a
  · obtain ⟨k, hk⟩ := h.grid h2
    exact ⟨k * 8, by rw [hk]; push_cast; norm_num; ring⟩
  · have hM := h.small (lt_of_not_ge h2)
    obtain ⟨m, hm⟩ := mult_of_ge ha (-2) (by rw [abs_of_nonneg (by linarith only [h4])]; norm_num; linarith only [h4])
    exact ⟨m, by rw [h.val_eq, hM, hm]; norm_num⟩

/-! ## `w` of `cospi` -/

/-- **`1/2 - b`** for `0 ≤ b ≤ 1/4`: in `[1/4, 1/2]`, within `2^-26` of the exact value. -/
theorem half_sub {b : Binary32} (hb : Fin32 b) (h0 : 0 ≤ val b) (h4 : val b ≤ 1 / 4) :
    Fin32 (chalf - b) ∧ 1 / 4 ≤ val (chalf - b) ∧ val (chalf - b) ≤ 1 / 2 ∧
      |val (chalf - b) - (1 / 2 - val b)| ≤ 2 ^ (-26 : ℤ) := by
  obtain ⟨hf, hv⟩ := chalf_dec
  push_cast at hv
  have hwf : Fin32 (chalf - b) := sub_fin hf hb (by
    rw [hv, abs_le]; constructor <;> norm_num <;> linarith only [h0, h4])
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / 2 - val b := ⟨_, rfl⟩
  have hwv : val (chalf - b) = Model.roundAt fmt x := by rw [sub_val hwf, hv, hx]
  have hq : ∀ q : ℚ, OnGrid (q : ℝ) → Model.roundAt fmt (q : ℝ) = q := fun q hq =>
    roundAt_of_onGrid hq
  have g4 : OnGrid ((1 / 4 : ℚ) : ℝ) := by
    have := onGrid_of_int_le 1 (-2) (by norm_num) (by norm_num); push_cast at this ⊢
    norm_num at this ⊢; exact this
  have g2 : OnGrid ((1 / 2 : ℚ) : ℝ) := by
    have := onGrid_of_int_le 1 (-1) (by norm_num) (by norm_num); push_cast at this ⊢
    norm_num at this ⊢; exact this
  have hlo : 1 / 4 ≤ val (chalf - b) := by
    have := Model.roundAt_mono fmt (show ((1 / 4 : ℚ) : ℝ) ≤ x by push_cast; linarith only [h4, hx])
    rw [hq _ g4] at this; push_cast at this; rw [hwv]; exact this
  have hhi : val (chalf - b) ≤ 1 / 2 := by
    have := Model.roundAt_mono fmt (show x ≤ ((1 / 2 : ℚ) : ℝ) by push_cast; linarith only [h0, hx])
    rw [hq _ g2] at this; push_cast at this; rw [hwv]; exact this
  refine ⟨hwf, hlo, hhi, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊x * 2 ^ 25 + 1 / 2⌋ := ⟨_, rfl⟩
  have hk1 := Int.floor_le (x * 2 ^ 25 + 1 / 2)
  have hk2 := Int.lt_floor_add_one (x * 2 ^ 25 + 1 / 2)
  rw [← hk] at hk1 hk2
  have hk0 : (0 : ℝ) ≤ k := by
    have : (0 : ℤ) ≤ k := by rw [hk]; exact Int.floor_nonneg.2 (by linarith only [h4, hx])
    exact_mod_cast this
  have hk24 : (k : ℝ) ≤ 2 ^ 24 := by
    have h1 : (k : ℝ) < 2 ^ 24 + 1 := by linarith only [hk1, h0, hx]
    have h2 : k < 2 ^ 24 + 1 := by exact_mod_cast h1
    have h3 : k ≤ 2 ^ 24 := by omega
    exact_mod_cast h3
  have hg : OnGrid ((k : ℝ) * 2 ^ (-25 : ℤ)) := by
    refine onGrid_of_int_le k _ ?_ (by norm_num)
    have : |(k : ℝ)| ≤ ((2 ^ 24 : ℤ) : ℝ) := by
      rw [abs_of_nonneg hk0]; push_cast; linarith only [hk24]
    exact_mod_cast this
  rw [hwv, ← hx]
  refine (round_nearest hg x).trans ?_
  have e : (k : ℝ) * 2 ^ (-25 : ℤ) - x = ((k : ℝ) - x * 2 ^ 25) / 2 ^ 25 := by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]; field_simp
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 25),
    show (2 : ℝ) ^ (-26 : ℤ) = (1 / 2) / 2 ^ 25 by norm_num]
  gcongr
  rw [abs_le]; constructor <;> linarith only [hk1, hk2]

/-- `1/2 - a1` by cases: exact with a multiple of `2^-25` unless `a < 1/4`, where `a1 = a`. -/
theorem mWcos_spec {a a1 : Binary32} {M : ℤ} (ha : Fin32 a) (h0 : 0 ≤ val a) (h : A1 a a1 M) :
    Fin32 (chalf - a1) ∧ |val (chalf - a1)| ≤ 5 / 2 ∧
      (∃ k : ℤ, val (chalf - a1) = k * 2 ^ (-25 : ℤ)) ∧
      (val (chalf - a1) = 1 / 2 - val a1 ∨
        (val a < 1 / 4 ∧ val a1 = val a ∧ 1 / 4 ≤ val (chalf - a1) ∧ val (chalf - a1) ≤ 1 / 2 ∧
          |val (chalf - a1) - (1 / 2 - val a1)| ≤ 2 ^ (-26 : ℤ))) := by
  obtain ⟨hf, hv⟩ := chalf_dec
  push_cast at hv
  have hb : |val chalf - val a1| ≤ 5 / 2 := by
    rw [hv]; have := abs_le.mp h.le2; rw [abs_le]; constructor <;> linarith only [this]
  have hwf : Fin32 (chalf - a1) := sub_fin hf h.fin (hb.trans (by norm_num))
  -- the exact cases
  have exact_case : ∀ E : ℤ, -2 ≤ E → E ≤ 22 → (∃ k : ℤ, val a1 = k * 2 ^ (E - 23)) →
      |1 / 2 - val a1| ≤ 2 ^ (E + 1) →
      val (chalf - a1) = 1 / 2 - val a1 ∧ ∃ k : ℤ, val (chalf - a1) = k * 2 ^ (-25 : ℤ) := by
    intro E hE hE' ⟨k, hk⟩ hle
    have e : val chalf - val a1 = ((2 ^ (22 - E).toNat - k : ℤ) : ℝ) * 2 ^ (E - 23) := by
      rw [hv, hk]; push_cast
      rw [sub_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]
      norm_num
    have hg : OnGrid (val chalf - val a1) := by
      rw [e]; refine onGrid_mul_le _ _ (by omega) ?_
      rw [← e, hv, show E - 23 + 24 = E + 1 by ring]; exact hle
    have hval : val (chalf - a1) = 1 / 2 - val a1 := by rw [sub_exact hwf hg, hv]
    refine ⟨hval, (2 ^ (22 - E).toNat - k) * 2 ^ (E + 2).toNat, ?_⟩
    have hp : (2 : ℝ) ^ (E - 23) = ((2 ^ (E + 2).toNat : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
      congr 1; ring
    rw [hval, ← hv, e, hp]; push_cast; ring
  have hle1 : ∀ E : ℤ, -2 ≤ E → E ≤ 22 → (∃ k : ℤ, val a1 = k * 2 ^ (E - 23)) →
      |1 / 2 - val a1| ≤ 2 ^ (E + 1) →
      Fin32 (chalf - a1) ∧ |val (chalf - a1)| ≤ 5 / 2 ∧
      (∃ k : ℤ, val (chalf - a1) = k * 2 ^ (-25 : ℤ)) ∧
      (val (chalf - a1) = 1 / 2 - val a1 ∨
        (val a < 1 / 4 ∧ val a1 = val a ∧ 1 / 4 ≤ val (chalf - a1) ∧ val (chalf - a1) ≤ 1 / 2 ∧
          |val (chalf - a1) - (1 / 2 - val a1)| ≤ 2 ^ (-26 : ℤ))) := by
    intro E hE hE' hk hle
    obtain ⟨hval, hg⟩ := exact_case E hE hE' hk hle
    exact ⟨hwf, by rw [hval, ← hv]; exact hb, hg, .inl hval⟩
  have hl2 := abs_le.mp h.le2
  by_cases hA : val a < 1 / 4
  · -- `a1 = a`, `1/2 - a ∈ (1/4, 1/2]` rounds within `2^-26`
    have ha1 : val a1 = val a := by rw [h.val_eq, h.small (by linarith only [hA])]; ring
    obtain ⟨-, hlo, hhi, hnear⟩ := half_sub h.fin (by rw [ha1]; exact h0)
      (by rw [ha1]; exact hA.le)
    obtain ⟨k, hk⟩ := mult_of_ge hwf (-2) (by
      rw [abs_of_pos (by linarith only [hlo])]; norm_num; linarith only [hlo])
    refine ⟨hwf, by rw [abs_le]; constructor <;> linarith only [hlo, hhi], ⟨k, by rw [hk]; norm_num⟩,
      .inr ⟨hA, ha1, hlo, hhi, hnear⟩⟩
  · push Not at hA
    by_cases h2 : val a < 2
    · have ha1 : val a1 = val a := by rw [h.val_eq, h.small h2]; ring
      by_cases hB : val a < 1 / 2
      · refine hle1 (-2) (by norm_num) (by norm_num) ?_ ?_
        · obtain ⟨k, hk⟩ := mult_of_ge ha (-2) (by rw [abs_of_nonneg h0]; norm_num; linarith only [hA])
          exact ⟨k, by rw [ha1, hk]⟩
        · rw [ha1, abs_le]; norm_num; constructor <;> linarith only [hA, hB]
      by_cases hC : val a < 1
      · refine hle1 (-1) (by norm_num) (by norm_num) ?_ ?_
        · obtain ⟨k, hk⟩ := mult_of_ge ha (-1) (by rw [abs_of_nonneg h0]; norm_num; linarith only [hB])
          exact ⟨k, by rw [ha1, hk]⟩
        · rw [ha1, abs_le]; norm_num; constructor <;> linarith only [hC, hB]
      · refine hle1 0 (by norm_num) (by norm_num) ?_ ?_
        · obtain ⟨k, hk⟩ := mult_of_ge ha 0 (by rw [abs_of_nonneg h0]; norm_num; linarith only [hC])
          exact ⟨k, by rw [ha1, hk]⟩
        · rw [ha1, abs_le]; norm_num; constructor <;> linarith only [hC, h2]
    · push Not at h2
      obtain ⟨k, hk⟩ := h.grid h2
      refine hle1 1 (by norm_num) (by norm_num) ⟨k, by rw [hk]; norm_num⟩ ?_
      rw [abs_le]; norm_num; constructor <;> linarith only [hl2.1, hl2.2]

/-! ## `t` and `r` -/

/-- **`r = w - n`**, exact, `|r| ≤ 1/2`, with `n = round(w)` and its parity in the low bit of `t`.
Below `1/2`, `n = 0`. -/
theorem mR_spec {w : Binary32} (hw : Fin32 w) (h5 : |val w| ≤ 5 / 2) :
    Fin32 (mR w) ∧ Fin32 (mT w) ∧ |val (mR w)| ≤ 1 / 2 ∧ ∃ n : ℤ, val w = n + val (mR w) ∧
      ((ExecFloat.Binary.toNatBits (mT w) : ℤ) % 2 = n % 2) ∧ (|val w| < 1 / 2 → n = 0) ∧
      |n| ≤ 3 := by
  obtain ⟨c15f, c15v⟩ := c15_dec
  push_cast at c15v
  have h5' := abs_le.mp h5
  obtain ⟨n, hn, hd, hlo, hhi⟩ := round_int (y := val w + 12582912) 0 le_rfl
    (by linarith only [h5'.1]) (by linarith only [h5'.2])
  rw [zpow_zero, mul_one, mul_one] at hn
  have htf : Fin32 (mT w) := add_fin hw c15f (by
    rw [c15v, abs_le]; constructor <;> linarith only [h5'.1, h5'.2])
  have htv : val (mT w) = n := by rw [mT, add_val htf, c15v, hn]
  have hd' := abs_le.mp hd
  have hn1 : (n : ℝ) < 12582912 + 4 := by linarith only [hd', h5'.2]
  have hn2 : (12582912 - 4 : ℝ) < n := by linarith only [hd', h5'.1]
  have hn1' : n < 12582912 + 4 := by exact_mod_cast hn1
  have hn2' : 12582912 - 4 < n := by exact_mod_cast hn2
  have hkf : Fin32 (mT w - c15) := sub_fin htf c15f (by
    rw [htv, c15v, abs_le]; constructor <;> linarith only [hn1, hn2])
  have hkv : val (mT w - c15) = ((n - 12582912 : ℤ) : ℝ) := by
    have hg := onGrid_of_int_le (n - 12582912) 0 (by rw [abs_le]; constructor <;> omega)
      (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [sub_exact hkf (by rw [htv, c15v]; push_cast at hg ⊢; exact hg), htv, c15v]; push_cast; ring
  have hr2 : |val w - ((n - 12582912 : ℤ) : ℝ)| ≤ 1 / 2 := by
    push_cast; rw [abs_le]; constructor <;> linarith only [hd']
  have hrf : Fin32 (mR w) := sub_fin hw hkf (by rw [hkv]; exact hr2.trans (by norm_num))
  have hsmall : |val w| < 1 / 2 → n - 12582912 = 0 := by
    intro h
    have h' := abs_lt.mp h
    have h1 : (n : ℝ) < 12582912 + 1 := by linarith only [hd', h'.2]
    have h2 : (12582912 - 1 : ℝ) < n := by linarith only [hd', h'.1]
    have h1' : n < 12582912 + 1 := by exact_mod_cast h1
    have h2' : 12582912 - 1 < n := by exact_mod_cast h2
    omega
  have hgrid : OnGrid (val w - val (mT w - c15)) := by
    rw [hkv]
    by_cases hs : |val w| < 1 / 2
    · rw [hsmall hs]; simpa using onGrid_val hw
    · push Not at hs
      obtain ⟨m, hm⟩ := mult_of_ge hw (-1) (by norm_num; linarith only [hs])
      have e : val w - ((n - 12582912 : ℤ) : ℝ) =
          ((m - (n - 12582912) * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
        rw [hm]; push_cast; norm_num; ring
      rw [e]
      refine onGrid_mul_le _ _ (by norm_num) ?_
      rw [← e]; exact hr2.trans (by norm_num)
  have hrv : val (mR w) = val w - ((n - 12582912 : ℤ) : ℝ) := by
    rw [mR, sub_exact hrf hgrid, hkv]
  refine ⟨hrf, htf, by rw [hrv]; exact hr2, n - 12582912, by rw [hrv]; ring, ?_, hsmall,
    by rw [abs_le]; constructor <;> omega⟩
  have := toNatBits_mod_two (mT w) htf n htv (by omega) (by omega)
  omega

end Mathri.Pi.Mod1
