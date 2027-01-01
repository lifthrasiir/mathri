/-
For agreement in a directed mode the rounded point is strictly to one side of
the cube root. Probing g with a tiny positive increment identifies that side:
g and the root have the same sign. The word difference is 0 for a lower
rounding, or the signed step to the next value for an upper rounding.
-/
module

public import Mathri.Cbrt.F64.CR.Directed
public import Mathri.Cbrt.F64.IN.Quick
public import Mathri.Cbrt.F64.IN.QuickNoFma
import Mathri.F64.EndsZ
import Mathri.F64.TinyStep
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cbrt.F64.InDir

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Cbrt
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

def dirMode (m : Mode) (g : Binary64) : Mode :=
  if m = .away then (if signBit g then .down else .up) else m

def upper (m : Mode) (g : Binary64) : Bool :=
  let m := dirMode m g
  decide (m = .up) || (decide (m = .towardZero) && signBit g)

def step (g : Binary64) : BitVec 64 :=
  (0#64 - (bits64 g >>> 63)) ||| 1#64

def probe (m : Mode) (g : Binary64) : Binary64 :=
  ExecFloat.Binary.add g (d64 0x0010000000000000) m

def pair (m : Mode) (g r : Binary64) : Binary64 × Binary64 :=
  let w := bits64 r - (bits64 (probe m g) - bits64 g)
  (d64 w.toNat, d64 (w + step g).toNat)

private theorem scaled (m : Mode) {g : Binary64} (fg : Fin64 g)
    (g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val g|) (g2 : |val g| ≤ 2 ^ (400 : ℤ))
    {z : ℝ} (hz : |z - val g| ≤ |val g| / 2) :
    |Model.roundAt fmt z m| ≤ maxR ∧
    ((signBit g = false ∧ 0 < z ∧ 0 < Model.roundAt fmt z m) ∨
      (signBit g = true ∧ z < 0 ∧ Model.roundAt fmt z m < 0)) := by
  have lo : OnGrid ((2 : ℝ) ^ (-901 : ℤ)) := by
    simpa using onGrid_of_int 1 (-901) (by norm_num) (by norm_num)
  have hi : OnGrid ((2 : ℝ) ^ (401 : ℤ)) := by
    simpa using onGrid_of_int 1 401 (by norm_num) (by norm_num)
  have big : (2 : ℝ) ^ (401 : ℤ) ≤ maxR := by
    rw [maxR, posMax_eq]
    calc (2 : ℝ) ^ (401 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (two_zpow_pos _).le (by norm_num)
  have a : (2 : ℝ) ^ (-900 : ℤ) = 2 * 2 ^ (-901 : ℤ) := by
    rw [show (-900 : ℤ) = -901 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have b : (2 : ℝ) ^ (401 : ℤ) = 2 * 2 ^ (400 : ℤ) := by
    rw [show (401 : ℤ) = 400 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have hp := two_zpow_pos (-901)
  have hs := val_word_sign g fg
  by_cases s : ExecFloat.Binary.toNatBits g < 2 ^ 63
  · rw [abs_of_nonneg (hs.1 s)] at g1 g2 hz
    obtain ⟨l, u⟩ := abs_le.mp hz
    have lz : (2 : ℝ) ^ (-901 : ℤ) ≤ z := by linarith only [l, a, g1]
    obtain ⟨lr, ur⟩ := roundAtM_between m lo hi lz (by linarith only [u, b, g2, l, lz, hp])
    refine ⟨?_, .inl ⟨decide_eq_false_iff_not.mpr (not_le.mpr s), hp.trans_le lz, hp.trans_le lr⟩⟩
    rw [abs_of_pos (hp.trans_le lr)]
    exact ur.trans big
  · rw [abs_of_nonpos (hs.2.1 (not_lt.mp s))] at g1 g2 hz
    obtain ⟨l, u⟩ := abs_le.mp hz
    have uz : z ≤ -(2 : ℝ) ^ (-901 : ℤ) := by linarith only [u, a, g1]
    obtain ⟨lr, ur⟩ := roundAtM_between m (onGrid_neg hi) (onGrid_neg lo)
      (by linarith only [l, b, g2, u, uz, hp]) uz
    refine ⟨?_, .inr ⟨decide_eq_true (not_lt.mp s), by linarith only [uz, hp], by linarith only [ur, hp]⟩⟩
    exact abs_le.mpr ⟨by linarith only [lr, big], by linarith only [ur, hp, lr, big]⟩

private theorem signs {g : Binary64} (fg : Fin64 g) (h0 : val g ≠ 0) :
    signBit g = true ↔ val g < 0 := by
  simp only [signBit, decide_eq_true_eq]
  exact ⟨fun h => lt_of_le_of_ne ((val_word_sign g fg).2.1 h) h0,
    fun h => not_lt.mp (fun hx => (not_lt.mpr ((val_word_sign g fg).1 hx)) h)⟩

private theorem eq_val {a b : Binary64} (h : val a = val b) (h0 : val a ≠ 0) : a = b := by
  have e := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel a)
    (y := ExecFloat.Binary.toModel b) h h0
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b]
  change ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel a).bits.toNat = _
  rw [e]; rfl

private theorem low_eq (g : Binary64) : (endsSF g 1#64).1 = g := by
  change d64 ((bits64 g) - _).toNat = g
  simp only [show (((1#64 &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63 +
    (1#64 >>> 63)) >>> 1 = 0#64 by decide, BitVec.zero_xor, BitVec.sub_self, BitVec.sub_zero]
  rw [sp64_bits]
  exact ExecFloat.Binary.ofNatBits_toNatBits g

private theorem high_bits (g : Binary64) : bits64 (endsSF g 1#64).2 = bits64 g + step g := by
  apply BitVec.eq_of_toNat_eq
  rw [sp64_bits]
  unfold endsSF
  dsimp only
  rw [bits_lt64 _ (BitVec.isLt _)]
  unfold step bits64
  congr 1
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits g) = w
  have h : w >>> 63 = 0#64 ∨ w >>> 63 = 1#64 := by bv_omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem probe_delta (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero ∨ m = .away)
    {g : Binary64} (fg : Fin64 g) (g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val g|)
    (g2 : |val g| ≤ 2 ^ (400 : ℤ)) :
    bits64 (probe m g) - bits64 g = if upper m g then step g else 0 := by
  have g0 := abs_pos.mp ((two_zpow_pos _).trans_le g1)
  let t := d64 0x0010000000000000
  obtain ⟨ft, vt⟩ := of_decodes (w := 0x0010000000000000) (q := 1 / 2 ^ 1022) (by decide +kernel)
  have et : val t = 2 ^ (-1022 : ℤ) := by
    refine vt.trans ?_
    push_cast; rw [zpow_neg, one_div]; rfl
  have pt := et.symm ▸ two_zpow_pos (-1022)
  have st : val t ≤ |val g| / 2 ^ 54 := by
    rw [et, le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 54)]
    refine le_trans ?_ g1
    rw [show (2 : ℝ) ^ 54 = 2 ^ (54 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have near : |val g + val t - val g| ≤ |val g| / 2 := by
    rw [add_sub_cancel_left, abs_of_pos pt]
    linarith only [pt, st]
  have above (z : Binary64) (fz : Fin64 z) (hz : val g < val z) : val g + val t < val z := by
    have h := grid_dist (onGrid_val fg) (onGrid_val fz) g0 hz.ne'
    rw [abs_of_pos (sub_pos.mpr hz)] at h
    linarith only [h, st, pt]
  have ok : EndsOK g 1#64 (val g + val t) := by
    refine ⟨fg, g0, fun z fz => ⟨fun hz => (above z fz hz).le,
      fun hz => by linarith only [hz, pt]⟩, ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact ⟨fun h => absurd h (by decide), fun _ _ => pt, fun _ h => absurd h (by decide)⟩
    · intro z fz eq
      exact (above z fz (by linarith only [eq, pt])).ne eq.symm
  obtain ⟨small, side⟩ := scaled m fg g1 g2 near
  have h0 : val g + val t ≠ 0 := side.elim (fun h => h.2.1.ne') (fun h => h.2.1.ne)
  have h1 : Model.roundAt fmt (val g + val t) m ≠ 0 :=
    side.elim (fun h => h.2.2.ne') (fun h => h.2.2.ne)
  have dm : dirMode m g = .down ∨ dirMode m g = .up ∨ dirMode m g = .towardZero := by
    rcases hm with rfl | rfl | rfl | rfl <;> cases s : signBit g <;> simp [dirMode, s]
  have same : Model.roundAt fmt (val g + val t) (dirMode m g) =
      Model.roundAt fmt (val g + val t) m := by
    unfold dirMode
    split
    · subst m
      rcases side with ⟨s, hz, _⟩ | ⟨s, hz, _⟩
      · rw [s, ite_eq_right (by decide : ¬ false = true), Model.roundAt_away,
          round_congr (rnd' := ceilRound) (awayRound_eq_ceil (scaledMantissa_nonneg hz.le))]
        rfl
      · rw [s, ite_eq_left (rfl : true = true), Model.roundAt_away]
        have h1 := (round_away_point (β := binaryRadix) (fexp := Model.fexpOf fmt)
          (val g + val t)).2 hz.le
        have h2 := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) (val g + val t)
        exact le_antisymm (h1.2.2 _ h2.1 h2.2.1) (h2.2.2 _ h1.1 h1.2.1)
    · rfl
  have selg := sel_spec dm (enclX_ends ok) h0
  rw [IsRound, same, ite_eq_left small, low_eq] at selg
  have big : |val g + val t| ≤ 2 ^ (1023 : ℤ) := by
    have b : (2 : ℝ) ^ (401 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine (le_trans (abs_add_le _ _) (le_trans ?_ b))
    rw [abs_of_pos pt, show (401 : ℤ) = 400 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    linarith only [st, g2, pt]
  have vp : val (probe m g) = Model.roundAt fmt (val g + val t) m := (addM_spec m fg ft big).2
  have eq := eq_val (vp.trans selg.2.1.symm) (vp.symm ▸ h1)
  rw [eq]
  unfold upper
  generalize dirMode m g = u at dm ⊢
  rcases dm with rfl | rfl | rfl
  · simp [sel]
  · simp [sel, high_bits]
  · cases s : signBit g <;> simp [s, sel, high_bits]

/-- Directed agreement brackets the root strictly, so a representable root has to miss. -/
private theorem strict (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero ∨ m = .away)
    {g r : Binary64} {v a b : ℝ} (ha : a < v) (hb : v < b)
    (va : val r = Model.roundAt fmt a m) (vb : val r = Model.roundAt fmt b m)
    (side : (signBit g = false ∧ 0 < v ∧ 0 < val r) ∨ (signBit g = true ∧ v < 0 ∧ val r < 0)) :
    if upper m g then v < val r else val r < v := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact lt_of_le_of_lt (va.le.trans (round_floor_point (β := binaryRadix)
      (fexp := Model.fexpOf fmt) a).2.1) ha
  · exact lt_of_lt_of_le hb ((round_ceil_point (β := binaryRadix)
      (fexp := Model.fexpOf fmt) b).2.1.trans vb.ge)
  · rcases side with ⟨sg, _, hr⟩ | ⟨sg, _, hr⟩
    · simp [upper, dirMode, sg]
      have pa : 0 ≤ a := by
        by_contra! hn
        have h := Model.roundAt_mono fmt hn.le .towardZero
        rw [Model.roundAt_zero fmt .towardZero, ← va] at h
        exact hr.not_ge h
      exact lt_of_le_of_lt (va.le.trans
        ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) a).1 pa).2.1) ha
    · simp [upper, dirMode, sg]
      have nb : b ≤ 0 := by
        by_contra! hn
        have h := Model.roundAt_mono fmt hn.le .towardZero
        rw [Model.roundAt_zero fmt .towardZero, ← vb] at h
        exact hr.not_ge h
      exact lt_of_lt_of_le hb
        (((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) b).2 nb).2.1.trans vb.ge)

  · rcases side with ⟨sg, pv, _⟩ | ⟨sg, nv, _⟩
    · simp [upper, dirMode, sg]
      exact lt_of_lt_of_le hb
        (((round_away_point (β := binaryRadix) (fexp := Model.fexpOf fmt) b).1 (pv.trans hb).le).2.1.trans vb.ge)
    · simp [upper, dirMode, sg]
      exact lt_of_le_of_lt (va.le.trans
        ((round_away_point (β := binaryRadix) (fexp := Model.fexpOf fmt) a).2 (ha.trans nv).le).2.1) ha

private theorem step_eq {g r : Binary64} (hs : signBit g = signBit r) : step g = step r := by
  have same : (2 ^ 63 ≤ (bits64 g).toNat) ↔ (2 ^ 63 ≤ (bits64 r).toNat) := by
    rw [sp64_bits, sp64_bits]
    simp only [signBit, decide_eq_decide] at hs
    exact hs
  have s : bits64 g >>> 63 = bits64 r >>> 63 := by bv_omega
  rw [step, step, s]

private theorem pair_eq (m : Mode) {g r : Binary64}
    (hp : bits64 (probe m g) - bits64 g = if upper m g then step g else 0)
    (hs : signBit g = signBit r) :
    pair m g r = endsSF r (if upper m g then 0x8000000000000001#64 else 1#64) := by
  unfold pair
  rw [hp, step_eq hs]
  unfold endsSF
  dsimp only
  unfold step bits64
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) = w
  have h : w >>> 63 = 0#64 ∨ w >>> 63 = 1#64 := by bv_omega
  split
  · rw [BitVec.sub_add_cancel]
    rcases h with h | h <;> rw [h] <;>
      exact Prod.ext rfl (congrArg (fun b : BitVec 64 => d64 b.toNat) (BitVec.add_zero w).symm)
  · rw [show (0 : BitVec 64) = 0#64 by rfl, BitVec.sub_zero]
    rcases h with h | h <;> rw [h] <;>
      exact Prod.ext (congrArg (fun b : BitVec 64 => d64 b.toNat) (BitVec.sub_zero w).symm) rfl

private theorem pair_spec (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero ∨ m = .away)
    {g r : Binary64} (fg : Fin64 g) (g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val g|)
    (g2 : |val g| ≤ 2 ^ (400 : ℤ)) (fr : Fin64 r) {v : ℝ}
    (hz : |v - val g| ≤ |val g| / 2)
    {a b : ℝ} (ha : a < v) (hb : v < b)
    (va : val r = Model.roundAt fmt a m) (vb : val r = Model.roundAt fmt b m) :
    EnclX (pair m g r).1 (pair m g r).2 v := by
  have vr : val r = Model.roundAt fmt v m :=
    le_antisymm (va.le.trans (Model.roundAt_mono fmt ha.le m)) ((Model.roundAt_mono fmt hb.le m).trans vb.ge)
  have hs := (scaled m fg g1 g2 hz).2
  rw [← vr] at hs
  have r0 : val r ≠ 0 := hs.elim (fun h => h.2.2.ne') (fun h => h.2.2.ne)
  have sg : signBit g = signBit r := by
    rcases hs with ⟨s, _, p⟩ | ⟨s, _, n⟩
    · rw [s, eq_comm, Bool.eq_false_iff]
      exact fun hh => p.le.not_gt ((signs fr r0).mp hh)
    · exact s.trans ((signs fr r0).2 n).symm
  have h := strict m hm ha hb va vb hs
  rw [pair_eq m (probe_delta m hm fg g1 g2) sg]
  apply enclX_ends
  refine ⟨fr, r0, ?_, ?_, ?_⟩
  · intro z fz
    have hgrid := roundAtM_of_onGrid m (onGrid_val fz)
    constructor
    · intro hlt
      by_contra! hg
      exact hlt.not_ge (hgrid.symm.le.trans ((Model.roundAt_mono fmt hg.le m).trans vr.ge))
    · intro hlt
      by_contra! hg
      exact hlt.not_ge (vr.le.trans ((Model.roundAt_mono fmt hg.le m).trans hgrid.le))
  · split at h
    · next hu =>
        rw [ite_eq_left hu]
        exact ⟨fun he => absurd he (by decide), fun _ he => absurd he (by decide),
          fun _ _ => sub_neg.mpr h⟩
    · next hu =>
        rw [ite_eq_right hu]
        exact ⟨fun he => absurd he (by decide), fun _ _ => sub_pos.mpr h,
          fun _ he => absurd he (by decide)⟩
  · intro z fz eq
    rw [← eq, roundAtM_of_onGrid m (onGrid_val fz), eq] at vr
    split at h <;> exact (by linarith only [h, vr])

theorem directed_encl (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero ∨ m = .away) (fma : Bool)
    {x : Binary64} (h : dNormal (bits64 x))
    (he : bits64 (Directed.lo m fma (bits64 x)) = bits64 (Directed.hi m fma (bits64 x))) :
    let p := pair m (dG (bits64 x)) (Directed.lo m fma (bits64 x))
    EnclX p.1 p.2 (cbrt (val x)) := by
  obtain ⟨-, -, W, _, R⟩ := w_red h
  obtain ⟨fr, _, _, ha, hb, va, vb⟩ := Directed.agree_bounds m fma h he
  refine pair_spec m hm R.fg R.g1 R.g2 fr ?_ ha hb va vb
  rw [R.v, mul_add, mul_one, add_sub_cancel_left, abs_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (R.w.trans (by norm_num)) (abs_nonneg _)

def reverseProbe (m : Mode) (g : Binary64) : Binary64 :=
  ExecFloat.Binary.sub g (d64 0x0010000000000000) m

/-- MathriIR has a second nearest mode. Both probes there return g, so the
directed test sends the lane to the integer path. -/
theorem near_eq {g : Binary64} (fg : Fin64 g) (g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val g|)
    (g2 : |val g| ≤ 2 ^ (400 : ℤ)) : probe .nearestAway g = reverseProbe .nearestAway g := by
  have g0 := abs_pos.mp ((two_zpow_pos _).trans_le g1)
  let t := d64 0x0010000000000000
  obtain ⟨ft, vt⟩ := of_decodes (w := 0x0010000000000000) (q := 1 / 2 ^ 1022) (by decide +kernel)
  have et : val t = 2 ^ (-1022 : ℤ) := by
    refine vt.trans ?_
    push_cast; rw [zpow_neg, one_div]; rfl
  have pt := et.symm ▸ two_zpow_pos (-1022)
  have st : 2 * val t ≤ |val g| / 2 ^ 54 := by
    rw [et, le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 54)]
    refine le_trans ?_ g1
    rw [mul_comm (2 : ℝ) _, ← zpow_add_one₀ (by norm_num),
      show (2 : ℝ) ^ 54 = 2 ^ (54 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h : ∀ z : ℝ, |val g - z| = val t → Model.roundAt fmt z .nearestAway = val g := by
    intro z hz
    have hpt : RoundNearestPoint (GenericRepresentable binaryRadix (Model.fexpOf fmt)) z
        (Model.roundAt fmt z .nearestAway) := by
      rw [Model.roundAt_nearestAway]
      exact round_toNearest_point _ z
    by_contra hne
    have k := grid_dist (onGrid_val fg) ((onGrid_iff _).mp hpt.1) g0 hne
    have e := hpt.2 _ ((onGrid_iff _).mpr (onGrid_val fg))
    have tr := abs_sub_le (Model.roundAt fmt z .nearestAway) z (val g)
    rw [abs_sub_comm z (val g)] at tr
    linarith only [tr, e, k, hz, st, pt]
  have b : |val g| + |val t| ≤ 2 ^ (1023 : ℤ) := by
    have b1 : (2 : ℝ) ^ (401 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (401 : ℤ) = 400 + 1 by norm_num, zpow_add_one₀ (by norm_num)] at b1
    rw [abs_of_pos pt]
    linarith only [st, g2, b1, pt]
  have vp := (addM_spec .nearestAway fg ft ((abs_add_le _ _).trans b)).2
  have vn := (subM_spec .nearestAway fg ft ((abs_sub _ _).trans b)).2
  have l : val (probe .nearestAway g) = val g := vp.trans (h _ (by
    change |val g - (val g + val t)| = _
    rw [show val g - (val g + val t) = -val t by ring, abs_neg, abs_of_pos pt]))
  have r : val (reverseProbe .nearestAway g) = val g := vn.trans (h _ (by
    change |val g - (val g - val t)| = _
    rw [sub_sub_cancel, abs_of_pos pt]))
  exact (eq_val l (l.symm ▸ g0)).trans (eq_val r (r.symm ▸ g0)).symm

end Mathri.Cbrt.F64.InDir
