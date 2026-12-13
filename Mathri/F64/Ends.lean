/-
The ends of a binary64 interval version from a value `c` and a sign word, without `c = RN(h)`
(`Mathri.F64.ends_encl` asks for it): what the binary64 `_in` programs of `exp2` and `exp` need.

- `Gap c h`: no finite binary64 lies strictly between `c` and `h`.
- `ends_encl_gap`: from a positive finite `c` with `Gap c h` and the sign word `e` of `h - c`,
  `endsF c e` encloses `h`.
- `gap_of_near`, `signW_near`: when `c` is a nearest binary64 to some `v` (any tie) and `h` is
  nearer to `v` than `c` is, `Gap c h` holds and the sign of `v - c` is that of `h - c`. A kernel
  value `v` of known error and a test on `|v - c|` give both, with no table-maker's dilemma.
-/
module

public import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- No finite binary64 lies strictly between `val c` and `h`. -/
def Gap (c : Binary64) (h : ℝ) : Prop :=
  ∀ z : Binary64, Fin64 z → (val c < val z → h ≤ val z) ∧ (val z < val c → val z ≤ h)

set_option maxRecDepth 8000 in
/-- **The ends enclose `h`**: from a positive finite `c` with no binary64 strictly between it and
`h`, and the sign word of `h - c`. -/
theorem ends_encl_gap {c : Binary64} {e : BitVec 64} {h : ℝ} (fc : Fin64 c) (c0 : 0 < val c)
    (se : SignW e (h - val c)) (gap : Gap c h) :
    Encl (endsF c e).1 (endsF c e).2 h := by
  obtain ⟨w0, w1⟩ := word_pos fc c0
  have hwc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat =
      ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; omega
  unfold endsF
  rw [ite_eq_left (by rw [hwc]; exact w1)]
  obtain ⟨s0, sp, sn⟩ := steps e _ (and_mask e)
  have hcb : ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c) = c :=
    ExecFloat.Binary.ofNatBits_toNatBits c
  by_cases ha : e &&& 0x7fffffffffffffff#64 = 0
  · obtain ⟨d0, d1⟩ := s0 ha
    have hz := se.1 ha
    rw [d1, d0, sub_zero, add_zero, hwc, hcb]
    have : h = val c := by linarith only [hz]
    rw [this]; exact encl_self fc
  by_cases hp : e < 0x8000000000000000#64
  · obtain ⟨d0, d1⟩ := sp ha hp
    have hpos := se.2.1 ha hp
    rw [d1, d0, sub_zero, hwc, hcb, word_add_one (by omega)]
    obtain ⟨nx, nz⟩ := next_spec fc c0
    refine ⟨.inr ⟨fc, by linarith only [hpos]⟩, ?_, fun z hz h1 h2 => ?_⟩
    · rcases nx with nx | ⟨fn, cn⟩
      · exact .inl nx
      exact .inr ⟨fn, (gap _ fn).1 cn⟩
    · rcases h1 with h1 | ⟨-, h1⟩
      · exact absurd (h1 ▸ fc) ninf_not_fin
      obtain ⟨fn, nle⟩ := nz z hz h1
      rcases h2 with h2 | ⟨-, h2⟩
      · exact absurd (h2 ▸ fn) pinf_not_fin
      exact absurd nle (not_le.2 h2)
  · obtain ⟨d0, d1⟩ := sn ha hp
    have hneg := se.2.2 ha hp
    rw [d1, d0, add_zero, hwc, hcb, word_sub_one w0 (by omega)]
    obtain ⟨fp, -, plt, pall⟩ := prev_spec (.inl ⟨fc, c0⟩)
    refine ⟨.inr ⟨fp, (gap _ fp).2 (plt fc)⟩, .inr ⟨fc, by linarith only [hneg]⟩,
      fun z hz h1 h2 => ?_⟩
    · rcases h1 with h1 | ⟨-, h1⟩
      · exact absurd (h1 ▸ fp) ninf_not_fin
      rcases h2 with h2 | ⟨-, h2⟩
      · exact absurd (h2 ▸ fc) pinf_not_fin
      exact absurd (pall z hz (.inr h2)) (not_le.2 h1)

/-- The word of a finite `δ`, zero or not, carries the sign of `r` when `δ` does. -/
theorem signW_bits {δ : Binary64} {r : ℝ} (fδ : Fin64 δ) (h0 : val δ = 0 → r = 0)
    (hp : 0 < val δ → 0 < r) (hn : val δ < 0 → r < 0) :
    SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ)) r := by
  by_cases hz : val δ = 0
  · have hs := val_word_sign δ fδ
    have hw := toNatBits_lt64 δ
    have hm := and_mask (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))
    have ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ)).toNat =
        ExecFloat.Binary.toNatBits δ := by
      rw [BitVec.toNat_ofNat]; omega
    rw [ht] at hm
    have h63 : ExecFloat.Binary.toNatBits δ % 2 ^ 63 = 0 := by
      by_contra h; exact hs.2.2.1 h hz
    have hm0 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ) &&& 0x7fffffffffffffff#64 = 0 :=
      BitVec.eq_of_toNat_eq (by rw [hm, h63]; rfl)
    exact ⟨fun _ => h0 hz, fun a => absurd hm0 a, fun a => absurd hm0 a⟩
  · exact signW_of_val fδ hz hp hn

/-- `c` is a nearest finite binary64 to `v`, whatever the tie. -/
def Nearest (c : Binary64) (v : ℝ) : Prop := ∀ z : Binary64, Fin64 z → |v - val c| ≤ |v - val z|

/-- `RN(v)` is a nearest binary64 to `v`. -/
theorem nearest_of_rn {c : Binary64} {v : ℝ} (hc : val c = Model.roundAt fmt v) : Nearest c v :=
  fun z hz => by
    have := round_nearest (onGrid_val hz) v
    rw [← hc, abs_sub_comm (val c), abs_sub_comm (val z)] at this
    exact this

/-- **No binary64 between `c` and `h`** when `c` is a nearest binary64 to `v` and `h` is nearer to
`v` than `c` is. -/
theorem gap_of_near {c : Binary64} {v h : ℝ} (hn : Nearest c v) (hv : |h - v| < |v - val c|) :
    Gap c h := by
  intro z hz
  have hz' := hn z hz
  have hab := abs_le.1 (le_refl |h - v|)
  refine ⟨fun hcz => le_of_not_gt fun hzh => ?_, fun hzc => le_of_not_gt fun hhz => ?_⟩
  · -- `c < z < h`: `v` is above `c`, and `z` would be nearer to it
    have hvc : val c < v := by
      by_contra hc
      rw [not_lt] at hc
      rw [abs_of_nonpos (show v - val c ≤ 0 by linarith only [hc])] at hv
      linarith only [hv, hab.2, hcz, hzh]
    rw [abs_of_pos (show 0 < v - val c by linarith only [hvc])] at hv hz'
    rcases le_or_gt (val z) v with hzv | hzv
    · rw [abs_of_nonneg (show 0 ≤ v - val z by linarith only [hzv])] at hz'
      linarith only [hz', hcz]
    · rw [abs_of_neg (show v - val z < 0 by linarith only [hzv])] at hz'
      linarith only [hz', hv, hab.2, hzh]
  · -- `h < z < c`: symmetric
    have hvc : v < val c := by
      by_contra hc
      rw [not_lt] at hc
      rw [abs_of_nonneg (show 0 ≤ v - val c by linarith only [hc])] at hv
      linarith only [hv, hab.1, hzc, hhz]
    rw [abs_of_neg (show v - val c < 0 by linarith only [hvc])] at hv hz'
    rcases le_or_gt v (val z) with hzv | hzv
    · rw [abs_of_nonpos (show v - val z ≤ 0 by linarith only [hzv])] at hz'
      linarith only [hz', hzc]
    · rw [abs_of_pos (show 0 < v - val z by linarith only [hzv])] at hz'
      linarith only [hz', hv, hab.1, hhz]

/-- The sign of `v - c` is that of `h - c` when `h` is nearer to `v` than `c` is. -/
private theorem signW_near {e : BitVec 64} {c v h : ℝ} (se : SignW e (v - c)) (hv : |h - v| < |v - c|) :
    SignW e (h - c) := by
  have hab := abs_le.1 (le_refl |h - v|)
  refine ⟨fun a => ?_, fun a b => ?_, fun a b => ?_⟩
  · have := se.1 a
    rw [this, abs_zero] at hv
    exact absurd hv (not_lt.2 (abs_nonneg _))
  · have := se.2.1 a b
    rw [abs_of_pos (show 0 < v - c from this)] at hv
    linarith only [hv, hab.1, this]
  · have := se.2.2 a b
    rw [abs_of_neg (show v - c < 0 from this)] at hv
    linarith only [hv, hab.2, this]

/-- **The ends enclose `h`**, from a nearest binary64 `c` to a value `v` nearer to `h` than to `c`,
and the sign word of `v - c`. -/
theorem ends_encl_near {c : Binary64} {e : BitVec 64} {v h : ℝ} (fc : Fin64 c) (c0 : 0 < val c)
    (hn : Nearest c v) (hv : |h - v| < |v - val c|) (se : SignW e (v - val c)) :
    Encl (endsF c e).1 (endsF c e).2 h :=
  ends_encl_gap fc c0 (signW_near se hv) (gap_of_near hn hv)

end Mathri.F64
