/-
The binary64 `exp2_in` of `Mathri.Exp2.F64.IN.Fn` against its promise (`Exp2Spec64In`), from the
promises of its kernel (`E64KerGood`) and of its accurate path (`E64InAccSpec`).

The shell returns `[MAX, +∞]` from `1024` up, `[+0, 2^-1074]` below `-1074`, `endsF(1, x)` for
`|x| < 2^-56` (`1 = RN(2^x)` there, and `2^x - 1` has the sign of `x`), and the main path's ends
between. From `-1021` up the fast path's ends enclose when its test passes (`e64InFast_encl`); the
accurate path's otherwise (`a64AccInY_spec`, under `Mathri.TMD.exp2_in_tmd` off the integers).

Every enclosure is strict (`Mathri.F64.EnclX`): `2^x` is a binary64 only at the integers from
`-1074` to `1023`, where the accurate path gives `[2^x, 2^x]`, and at `x = ±0`, where the shell
gives `[1, 1]`; below `-1074` the lower end is `+0` (`enclX_min`).
-/
module

import Mathri.Exp2.F64.IN.Fast
public import Mathri.Exp2.F64.IN.LinAcc
public import Mathri.Exp2.F64.IN.TMD
public import Mathri.Exp2.F64.CR.Spec
public import Mathri.Exp2.F64.CR.AccRed
import Mathri.F64.Bits
import Mathri.F64.Ends
public import Mathri.F64.EndsX
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

/-- What the accurate path of `_in` promises: on the word of `x`, its `c` and its sign word give
ends that enclose `2^x` strictly. -/
def E64InAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1074 ≤ val x → val x < 1024 → 1 / 2 ^ 56 ≤ |val x| →
    EnclX (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).1
      (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).2
      ((2 : ℝ) ^ val x)

/-! ## The accurate path of `exp2_in` -/

/-- **The accurate path of `exp2_in` encloses `2^x` strictly**, under the strict axiom. -/
theorem a64AccIn_spec {D : A64Data} (hD : A64DataOK D = true) (htmd : Mathri.TMD.Exp2InTMD)
    {x : Binary64} (hx : Fin64 x) (hlo : -1074 ≤ val x) (hhi : val x < 1024)
    (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    a64AccIn D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      EnclX (endsF (accSplit (d64 (a64AccIn D (ExecFloat.Binary.toNatBits x)))).1
          (accSplit (d64 (a64AccIn D (ExecFloat.Binary.toNatBits x)))).2).1
        (endsF (accSplit (d64 (a64AccIn D (ExecFloat.Binary.toNatBits x)))).1
          (accSplit (d64 (a64AccIn D (ExecFloat.Binary.toNatBits x)))).2).2
        ((2 : ℝ) ^ val x) := by
  have hlo' : -1075 < val x := by linarith only [hlo]
  obtain ⟨-, -, hY⟩ := a64Red_spec hx hlo' hhi htiny
  obtain ⟨-, -, hie1, hie2⟩ := a64_domain (D := D) hx hlo' hhi htiny
  refine a64AccInY_spec hD (le_of_eq hY) (by rw [hY]; linarith only) hie1 hie2 hlo ?_
  by_cases hint : ∃ n : ℤ, val x = n
  · obtain ⟨n, hn⟩ := hint
    refine .inr ⟨hY, ?_⟩
    have hz : ((a64Red (ExecFloat.Binary.toNatBits x) : ℤ) : ℝ) = (((n + 2048) * 2 ^ 128 : ℤ) : ℝ) := by
      push_cast; rw [hY, hn]; norm_num
    have hz' : (a64Red (ExecFloat.Binary.toNatBits x) : ℤ) = (n + 2048) * 2 ^ 128 := by exact_mod_cast hz
    omega
  · simp only [not_exists] at hint
    refine .inl fun f hf => ?_
    have := htmd x hx hlo' hhi htiny hint f hf
    unfold Mathri.TMD.exp2B at this
    exact this

/-! ## The shell -/

private theorem c_loIn : wLoIn.toNat = 2 ^ 63 + 0x4090c80000000000 + 1 := rfl
private theorem c_subIn : wSubIn.toNat = 2 ^ 63 + 0x408fe80000000000 + 1 := rfl
theorem wordAbs_loIn : wordAbs 0x4090c80000000000 = 1074 := by unfold wordAbs; norm_num
theorem wordAbs_subIn : wordAbs 0x408fe80000000000 = 1021 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs.** -/
private theorem e64InShell_fin (main : Binary64 → Binary64 × BitVec 64) {x : Binary64} (hx : Fin64 x) :
    (1024 ≤ val x ∧ e64InShellG wHi64 wLoIn main x =
        (ExecFloat.Binary.ofNatBits wMax64.toNat, ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)) ∨
      (val x < -1074 ∧ e64InShellG wHi64 wLoIn main x = (d64 0, d64 1)) ∨
      (|val x| < 1 / 2 ^ 56 ∧
        e64InShellG wHi64 wLoIn main x = endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∨
      (-1074 ≤ val x ∧ val x < 1024 ∧ 1 / 2 ^ 56 ≤ |val x| ∧
        e64InShellG wHi64 wLoIn main x = endsF (main x).1 (main x).2) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  unfold e64InShellG
  simp only [word64_toNat, word64_abs_toNat, c_inf, c_sign, c_tiny, c_hi, c_loIn, hf, ite_true]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1033 * 2 ^ 52
  · simp only [h1, ite_true]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 967 * 2 ^ 52
    · have hlt := (word_cmp hx (c := 967 * 2 ^ 52) (by norm_num)).1 ht
      rw [wordAbs_tiny] at hlt
      right; right; left
      exact ⟨hlt, by simp only [ht, ite_true]⟩
    · have hge := word_ge hx (c := 967 * 2 ^ 52) (by norm_num) ht
      rw [wordAbs_tiny] at hge
      have hlt := (word_cmp hx (c := 1033 * 2 ^ 52) (by norm_num)).1 h1
      rw [wordAbs_hi] at hlt
      have := abs_lt.1 hlt
      right; right; right
      exact ⟨by linarith only [this.1], this.2, hge, by simp only [ht, ite_false]⟩
  · simp only [h1, ite_false]
    have hge := word_ge hx (c := 1033 * 2 ^ 52) (by norm_num) h1
    rw [wordAbs_hi] at hge
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    by_cases h2 : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · left
      have := (sign_word hx h0).1 h2
      rw [abs_of_pos this] at hge
      exact ⟨hge, by simp only [h2, ite_true]⟩
    · have hn := (sign_word hx h0).2 (by omega)
      rw [abs_of_neg hn] at hge
      by_cases h3 : ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x4090c80000000000 + 1
      · right; right; right
        have hle : |val x| ≤ 1074 := by
          have hc := word_cmp hx (c := 0x4090c80000000000) (by norm_num)
          rw [wordAbs_loIn] at hc
          rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x4090c80000000000 by omega)
            with h | h
          · exact (hc.1 h).le
          · exact (hc.2.1 h).le
        rw [abs_of_neg hn] at hle
        have ht : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 967 * 2 ^ 52 := by omega
        refine ⟨by linarith only [hle], by linarith only [hn], ?_, by simp only [h2, h3, ht, ite_true, ite_false]⟩
        rw [abs_of_neg hn]; linarith only [hge]
      · right; left
        have hc := (word_cmp hx (c := 0x4090c80000000000) (by norm_num)).2.2 (by omega)
        rw [wordAbs_loIn, abs_of_neg hn] at hc
        exact ⟨by linarith only [hc], by simp only [h2, h3, ite_false]⟩

set_option maxRecDepth 100000 in
/-- **The shell on the non-finite inputs.** -/
private theorem e64InShell_special (main : Binary64 → Binary64 × BitVec 64) :
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e64InShellG wHi64 wLoIn main x).1 = true ∧
        ExecFloat.Binary.isNaN (e64InShellG wHi64 wLoIn main x).2 = true) ∧
    e64InShellG wHi64 wLoIn main inf64 = (inf64, inf64) ∧
    e64InShellG wHi64 wLoIn main ninf64 = (zero64, zero64) := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := toNatBits_lt64 x
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      intro h
      exact hnf ((fin_iff_word64 x).2 (by omega))
    have hne : ∀ c : BitVec 64, (ExecFloat.Binary.ofNatBits c.toNat : Binary64).isNaN = false →
        ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e64InShellG
    simp only [word64_abs_toNat, c_inf, hlt, hne 0x7ff0000000000000#64 (by decide),
      hne 0xfff0000000000000#64 (by decide), ite_false]
    decide
  · unfold e64InShellG inf64; simp +decide only [ite_true, ite_false]
  · unfold e64InShellG ninf64 zero64; simp +decide only [ite_true, ite_false]

/-! ## The ends of the shell -/

set_option maxRecDepth 8000 in
/-- `[MAX, +∞]` encloses `2^x` from `1024` up. -/
theorem encl_max64 {X : ℝ} (h : 1024 ≤ X) :
    Encl (ExecFloat.Binary.ofNatBits wMax64.toNat) (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)
      ((2 : ℝ) ^ X) := by
  have hm : (Model.posMaxFinite fmt).toReal ≤ (2 : ℝ) ^ X := by
    rw [posMax_eq]
    have h1 : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ X := zpow_two_rpow (by push_cast; exact h)
    have e : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 53 * 2 ^ (971 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have h971 := two_zpow_pos 971
    rw [e] at h1
    generalize (2 : ℝ) ^ (971 : ℤ) = c at h1 h971 ⊢
    nlinarith only [h1, h971]
  have := ends_encl (c := pinf) (e := 0) (h := (2 : ℝ) ^ X) (.inr ⟨rfl, hm⟩)
  have e : endsF pinf 0 = (ExecFloat.Binary.ofNatBits wMax64.toNat,
      ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat) := by
    unfold endsF pinf; decide
  rwa [e] at this

/-- `[MAX, +∞]` encloses `2^x` strictly from `1024` up. -/
theorem enclX_max64 {X : ℝ} (h : 1024 ≤ X) :
    EnclX (ExecFloat.Binary.ofNatBits wMax64.toNat) (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)
      ((2 : ℝ) ^ X) := by
  have h1 : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ X := zpow_two_rpow (by push_cast; exact h)
  have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) X
  have hb : (Model.posMaxFinite fmt).toReal < |(2 : ℝ) ^ X| := by
    rw [abs_of_pos hp]
    exact max_lt_two_1024.trans_le (by rw [show (2 : ℝ) ^ 1024 = 2 ^ (1024 : ℤ) by norm_num]; exact h1)
  refine enclX_of_ne (encl_max64 h) (ne_of_big hb) ?_
  rw [abs_of_pos hp]
  exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (1024 : ℤ)).trans h1

/-- `[+0, 2^-1074]` encloses `2^x` below `-1074`. -/
theorem encl_min {X : ℝ} (h : X < -1074) : Encl (d64 0) (d64 1) ((2 : ℝ) ^ X) := by
  obtain ⟨f0, v0⟩ := zero64_spec
  obtain ⟨f1, v1⟩ := d64_one_spec
  have hpos := Mathri.Real.two_rpow_pos X
  have hle : (2 : ℝ) ^ X ≤ 2 ^ (-1074 : ℤ) := two_rpow_zpow (by push_cast; exact h.le)
  refine ⟨.inr ⟨f0, by rw [show d64 0 = zero64 from rfl, v0]; exact hpos.le⟩, .inr ⟨f1, by rw [v1]; exact hle⟩,
    fun z hz h1 h2 => ?_⟩
  rcases h1 with h1 | ⟨-, h1⟩
  · exact absurd (h1 ▸ f0) ninf_not_fin
  rcases h2 with h2 | ⟨-, h2⟩
  · exact absurd (h2 ▸ f1) pinf_not_fin
  rw [show d64 0 = zero64 from rfl, v0] at h1
  rw [v1] at h2
  obtain ⟨n, hn⟩ := roundAt_mul_of_step (y := val z) (e := -1074) le_rfl (.inl rfl)
  rw [roundAt_of_onGrid (onGrid_val hz)] at hn
  rw [hn] at h1 h2
  have h2e := two_zpow_pos (-1074)
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left h1 h2e.le
  have hn1 : (n : ℝ) < 1 := by nlinarith only [h2, h2e]
  have a : (0 : ℤ) < n := by exact_mod_cast hn0
  have b : n < (1 : ℤ) := by exact_mod_cast hn1
  omega

/-- `[+0, 2^-1074]` encloses `2^x` strictly below `-1074`. -/
theorem enclX_min {X : ℝ} (h : X < -1074) : EnclX (d64 0) (d64 1) ((2 : ℝ) ^ X) := by
  have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) X
  have hlt : (2 : ℝ) ^ X < 2 ^ (-1074 : ℤ) := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h
    rwa [show ((-1074 : ℝ)) = ((-1074 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] at this
  refine enclX_tiny (encl_min h) hp hlt ?_
  unfold signBit
  rw [bits_lt64 0 (by norm_num)]
  decide

/-- `endsF(1, x)` encloses `2^x` strictly for `|x| < 2^-56`: `[1, 1]` at `x = ±0`. -/
private theorem encl_tiny {x : Binary64} (hx : Fin64 x) (ht : |val x| < 1 / 2 ^ 56) :
    EnclX (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1
      (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2 ((2 : ℝ) ^ val x) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hv : (2 : ℝ) ^ (-1074 : ℤ) ≤ |(2 : ℝ) ^ val x| := by
    rw [abs_of_pos (Mathri.Real.two_rpow_pos _)]
    exact zpow_two_rpow (by push_cast; linarith only [(abs_lt.1 ht).1])
  refine enclX_rn f1 (by rw [v1]; norm_num) (by rw [v1, roundAt_two_rpow_tiny64 ht]) ?_ hv
  rw [v1]
  refine signW_bits hx (fun h0 => by rw [h0, Real.rpow_zero, sub_self]) (fun hp => ?_) (fun hn => ?_)
  · have := Mathri.Real.two_rpow_lt hp; rw [Real.rpow_zero] at this; linarith only [this]
  · have := Mathri.Real.two_rpow_lt hn; rw [Real.rpow_zero] at this; linarith only [this]

/-! ## The main path -/

set_option maxRecDepth 100000 in
/-- The test `ux < wSubIn` is `x ≥ -1021`. -/
private theorem word_subIn_iff {x : Binary64} (hx : Fin64 x) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x408fe80000000000 + 1 ↔ -1021 ≤ val x := by
  have h0 := word_normal htiny
  have hw := toNatBits_lt64 x
  have hc := word_cmp hx (c := 0x408fe80000000000) (by norm_num)
  rw [wordAbs_subIn] at hc
  constructor
  · intro hs
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := (sign_word hx h0).1 hp; linarith only [this]
    · have hn := (sign_word hx h0).2 (by omega)
      have : |val x| ≤ 1021 := by
        rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408fe80000000000 by omega)
          with h | h
        · exact (hc.1 h).le
        · exact (hc.2.1 h).le
      rw [abs_of_neg hn] at this; linarith only [this]
  · intro hl
    by_contra hs
    have hc' := hc.2.2 (by omega)
    have hn := (sign_word hx h0).2 (by omega)
    rw [abs_of_neg hn] at hc'; linarith only [hc', hl]

/-- **The main path's ends enclose `2^X`**, for a kernel that keeps `E64KerOK`, a word `sub` that
tests `X ≥ -1021` and an accurate path whose ends enclose `2^X`. -/
theorem e64InMainG_spec {sub : BitVec 64} {ker : Ker64} {acc : BitVec 64 → Binary64} {x : Binary64}
    {X : ℝ} (hK : E64KerOK X (ker x)) (hhi : X ≤ 1024 - 1 / 2 ^ 45)
    (hsub : ExecFloat.Binary.toNatBits x < sub.toNat ↔ -1021 ≤ X)
    (hA : Encl (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).1
      (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).2 ((2 : ℝ) ^ X)) :
    Encl (endsF (e64InMainG sub ker acc x).1 (e64InMainG sub ker acc x).2).1
      (endsF (e64InMainG sub ker acc x).1 (e64InMainG sub ker acc x).2).2 ((2 : ℝ) ^ X) := by
  unfold e64InMainG
  simp only [word64_toNat]
  split_ifs with h1 h2
  · exact (e64InFast_encl hK (hsub.1 h1) hhi h2).1
  · exact hA
  · exact hA

/-- **The main path's ends enclose `2^X` strictly**, as `e64InMainG_spec`, for an accurate path
whose ends enclose `2^X` strictly. -/
theorem e64InMainG_specX {sub : BitVec 64} {ker : Ker64} {acc : BitVec 64 → Binary64} {x : Binary64}
    {X : ℝ} (hK : E64KerOK X (ker x)) (hhi : X ≤ 1024 - 1 / 2 ^ 45)
    (hsub : ExecFloat.Binary.toNatBits x < sub.toNat ↔ -1021 ≤ X)
    (hA : EnclX (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).1
      (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).2 ((2 : ℝ) ^ X)) :
    EnclX (endsF (e64InMainG sub ker acc x).1 (e64InMainG sub ker acc x).2).1
      (endsF (e64InMainG sub ker acc x).1 (e64InMainG sub ker acc x).2).2 ((2 : ℝ) ^ X) := by
  unfold e64InMainG
  simp only [word64_toNat]
  split_ifs with h1 h2
  · exact e64InFast_encl hK (hsub.1 h1) hhi h2
  · exact hA
  · exact hA

/-- **`exp2_in` encloses**, around any kernel that meets `E64KerOK` and an accurate path that
meets `E64InAccSpec`. -/
private theorem e64InFG_spec {ker : Ker64} {acc : BitVec 64 → Binary64} (hK : E64KerGood ker)
    (hA : E64InAccSpec acc) : Exp2Spec64In (e64InF ker acc) := by
  obtain ⟨hn, hi, hni⟩ := e64InShell_special (e64InMainG wSubIn ker acc)
  refine ⟨fun x hx => ?_, hn, hi, hni⟩
  unfold e64InF
  rcases e64InShell_fin (e64InMainG wSubIn ker acc) hx with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨hl, hh, ht, he⟩
  · rw [he]; exact enclX_max64 h
  · rw [he]; exact enclX_min h
  · rw [he]; exact encl_tiny hx h
  · rw [he]
    exact e64InMainG_specX (hK x hx (by linarith only [hl]) hh ht) (f64_lt_1024 hx hh)
      (by rw [c_subIn]; exact word_subIn_iff hx ht) (hA x hx hl hh ht)

/-- **`exp2_in` as a program encloses**, for an accurate path program that computes `accF`. -/
theorem e64InFn_spec {ker : Ker64} {kerIR : Ker64IR}
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hK : E64KerGood ker) (hk : kerIR.Eval ker) (hacc : AccIR acc accF) (hA : E64InAccSpec accF)
    (name : String) : Exp2Spec64In (e64InFn kerIR acc name).run := by
  rw [show (e64InFn kerIR acc name).run = e64InF ker accF from funext fun x => e64InFn_run hk hacc name x]
  exact e64InFG_spec hK hA

end Mathri.Exp2
