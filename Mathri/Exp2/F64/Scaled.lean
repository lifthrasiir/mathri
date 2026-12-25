/-
The scaling of `t` to `[1, 2)` (`Mathri/Exp2/F64/ScaledFn.lean`), and the neighbour test on it: the ends enclose
strictly (`sclIn_spec`).
-/
module

public import Mathri.Exp2.F64.ScaledFn
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickTest
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.EndsX
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The scaling -/

/-- `t = h·2^k`. -/
theorem sclT_spec {t : Binary64} (ft : Fin64 t) (h1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ val t)
    (h2 : val t ≤ 2 ^ (1021 : ℤ)) :
    ∃ k : ℤ, -1021 ≤ k ∧ k ≤ 1021 ∧ sclE t = BitVec.ofInt 64 (k * 2 ^ 52) ∧ Fin64 (sclT t) ∧
      (∃ m < 2 ^ 52, ExecFloat.Binary.toNatBits (sclT t) = 1023 * 2 ^ 52 + m ∧
        val (sclT t) = 1 + (m : ℝ) / 2 ^ 52) ∧ val t = val (sclT t) * 2 ^ k := by
  have h0 : 0 < val t := (two_zpow_pos _).trans_le h1
  obtain ⟨-, w1⟩ := word_pos ft h0
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t := by
    by_contra hc
    have h3 := abs_val_lt_of_word (x := t) (by omega)
    rw [abs_of_pos h0] at h3
    have h4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h3, h4]
  have vt := val_word ft (by omega)
  rw [ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at vt
  unfold sclE
  have hb : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0xfffffffffffff#64) +
      0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 + ExecFloat.Binary.toNatBits t % 2 ^ 52 := by
    rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits t) (by norm_num : 0 < 2 ^ 52)
    rw [Nat.mod_eq_of_lt (a := ExecFloat.Binary.toNatBits t) (by omega)]
    rw [Nat.add_comm]
    exact Nat.mod_eq_of_lt (by omega)
  have hs : sclT t = ExecFloat.Binary.ofNatBits (1023 * 2 ^ 52 + ExecFloat.Binary.toNatBits t % 2 ^ 52) := by
    unfold sclT; rw [hb]
  set n := ExecFloat.Binary.toNatBits t
  have bh : ExecFloat.Binary.toNatBits (sclT t) = 1023 * 2 ^ 52 + n % 2 ^ 52 := by
    rw [hs]; exact toNatBits_ofNatBits_lt _ (by omega)
  have fh : Fin64 (sclT t) := (fin_iff_word64 _).2 (by rw [bh]; omega)
  have vh := val_word fh (by rw [bh]; omega)
  rw [bh, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at vh
  unfold wordAbs at vh vt
  rw [show (1023 * 2 ^ 52 + n % 2 ^ 52) / 2 ^ 52 = 1023 by omega,
    show (1023 * 2 ^ 52 + n % 2 ^ 52) % 2 ^ 52 = n % 2 ^ 52 by omega] at vh
  have vh' : val (sclT t) = 1 + ((n % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 52 := by
    rw [vh, Nat.cast_add]; norm_num; ring
  obtain ⟨m1, m2⟩ : (0 : ℝ) ≤ ((n % 2 ^ 52 : ℕ) : ℝ) ∧ ((n % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 :=
    ⟨Nat.cast_nonneg _, by
      have := (Nat.cast_lt (α := ℝ)).2 (Nat.mod_lt n (Nat.two_pow_pos 52))
      rwa [Nat.cast_pow, Nat.cast_ofNat] at this⟩
  have e : val t = val (sclT t) * 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) := by
    rw [vt, vh, mul_assoc, ← zpow_add₀ (by norm_num), show ((1023 : ℕ) : ℤ) - 1075 +
      (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) = ((n / 2 ^ 52 : ℕ) : ℤ) - 1075 by omega]
  have hk := two_zpow_pos (((n / 2 ^ 52 : ℕ) : ℤ) - 1023)
  refine ⟨((n / 2 ^ 52 : ℕ) : ℤ) - 1023, ?_, ?_, ?_, fh, ⟨n % 2 ^ 52, Nat.mod_lt _ (by norm_num), bh, vh'⟩, e⟩
  · by_contra hc
    have h4 : (2 : ℝ) ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023 + 1) ≤ 2 ^ (-1021 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num), zpow_one] at h4
    have h5 : val t < 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) * 2 := by
      rw [e, mul_comm]
      refine mul_lt_mul_of_pos_left ?_ hk
      rw [vh']
      have := (div_lt_one (by norm_num : (0 : ℝ) < 2 ^ 52)).2 m2
      linarith only [this]
    exact lt_irrefl _ (h1.trans_lt (h5.trans_le h4))
  · by_contra hc
    have h4 : (2 : ℝ) ^ (1021 : ℤ) < 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have h5 : (2 : ℝ) ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ val t := by
      rw [e]; refine le_mul_of_one_le_left hk.le ?_
      rw [vh']; linarith only [div_nonneg m1 (by norm_num : (0 : ℝ) ≤ 2 ^ 52)]
    exact lt_irrefl _ (h2.trans_lt (h4.trans_le h5))
  · rw [bh]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    push_cast; omega

/-- `y·2^k` is a binary64 number. -/
theorem sclA_spec {y : Binary64} (fy : Fin64 y) {k : ℤ} (hk1 : -1021 ≤ k) (hk2 : k ≤ 1021)
    (h1 : 1 / 2 ≤ val y) (h2 : val y < 4) :
    Fin64 (sclA y (BitVec.ofInt 64 (k * 2 ^ 52))) ∧
      val (sclA y (BitVec.ofInt 64 (k * 2 ^ 52))) = val y * 2 ^ k := by
  have hk := two_zpow_pos k
  refine scale_word fy k ?_ ?_ ?_
  · refine le_trans ?_ h1
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (k - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 * 2 ^ k := by rw [zpow_sub₀ (by norm_num)]; ring
      _ ≤ val y * 2 ^ k := mul_le_mul_of_nonneg_right h1 hk.le
  · calc val y * 2 ^ k < 4 * 2 ^ k := mul_lt_mul_of_pos_right h2 hk
      _ = 2 ^ (k + 2) := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
      _ ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The value over `2^k`. -/
theorem scl_err {T Q Y H ε : ℝ} {k : ℤ} (hT : T = H * 2 ^ k)
    (hV : |T * Q + T - Y| ≤ ε * T) : |H * Q + H - Y * 2 ^ (-k)| ≤ ε * H := by
  have hk := two_zpow_pos k
  have e : T * Q + T - Y = (H * Q + H - Y * 2 ^ (-k)) * 2 ^ k := by
    rw [sub_mul, mul_assoc Y, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, hT]; ring
  rw [e, hT, abs_mul, abs_of_pos hk, ← mul_assoc] at hV
  exact le_of_mul_le_mul_right hV hk

/-! ## The neighbour test -/

/-- Two positive neighbours enclose strictly what is between them. -/
theorem enclX_next {lo hi : Binary64} {Y : ℝ} (fl : Fin64 lo) (fh : Fin64 hi)
    (hb : ExecFloat.Binary.toNatBits hi = ExecFloat.Binary.toNatBits lo + 1) (h0 : 0 < val lo)
    (h1 : val lo < Y) (h2 : Y < val hi) : EnclX lo hi Y := by
  have hgap : ∀ z : Binary64, Fin64 z → val lo < val z → val hi ≤ val z := by
    intro z fz hz
    obtain ⟨-, h3⟩ := (next_spec fl h0).2 z fz hz
    rwa [← hb, ExecFloat.Binary.ofNatBits_toNatBits] at h3
  refine enclX_of ⟨.inr ⟨fl, h1.le⟩, .inr ⟨fh, h2.le⟩, fun z fz k1 k2 => ?_⟩ (fun z fz h => ?_)
    (fun _ _ h => absurd h h0.ne') (fun h => absurd h (by linarith only [h0, h1]))
  · rcases k1 with k1 | ⟨-, k1⟩
    · exact absurd (k1 ▸ fl) ninf_not_fin
    rcases k2 with k2 | ⟨-, k2⟩
    · exact absurd (k2 ▸ fh) pinf_not_fin
    exact absurd (hgap z fz k1) (not_le.2 k2)
  · have := hgap z fz (by rw [h]; exact h1)
    rw [h] at this
    exact absurd this (not_le.2 h2)

/-- The rounding of a small value, against `2^-63`. -/
theorem rnd_small {z : ℝ} (H : ℝ) (hH : 1 ≤ H)
    (hz' : |z| ≤ 1002 / 1000000 * H) : |Model.roundAt fmt z - z| ≤ 103 / 100 / 2 ^ 63 * H := by
  have e := roundAt_err z
  rw [u_val] at e
  have hη : η ≤ 1 / 2 ^ 100 := η_le.trans (by norm_num)
  have h1 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 100 * H := le_mul_of_one_le_right (by norm_num) hH
  refine e.trans ?_
  linarith only [hz', hη, h1]

/-- `h·q ∓ w`, by an FMA or two roundings. -/
private theorem sclB_spec (f : Bool) {h q w : Binary64} (fh : Fin64 h) (fq : Fin64 q) (fw : Fin64 w)
    (h1 : 1 ≤ val h) (h2 : val h < 2) (hq : |val q| ≤ 1001 / 1000000) (hw : |val w| ≤ 1 / 2 ^ 52) :
    (Fin64 (sclLo f h q w) ∧ |val (sclLo f h q w) - (val h * val q - val w)| ≤
        (if f then 103 / 100 else 206 / 100) / 2 ^ 63 * val h) ∧
      (Fin64 (sclHi f h q w) ∧ |val (sclHi f h q w) - (val h * val q + val w)| ≤
        (if f then 103 / 100 else 206 / 100) / 2 ^ 63 * val h) := by
  have ha : |val h| = val h := abs_of_nonneg (by linarith only [h1])
  have hm : |val h * val q| ≤ 1001 / 1000000 * val h := by
    rw [abs_mul, ha, mul_comm]; exact mul_le_mul_of_nonneg_right hq (by linarith only [h1])
  have h52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 10 ^ 12 * val h :=
    le_trans (by norm_num) (le_mul_of_one_le_right (by norm_num) h1)
  have big : ∀ z : ℝ, |z| ≤ 1 → |z| ≤ 2 ^ (1023 : ℤ) := fun z hz =>
    hz.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  have key : ∀ (p : ℝ) (c : Binary64), |p| ≤ 10011 / 10000000 * val h → |val c| ≤ 1 / 2 ^ 52 →
      |p + val c| ≤ 1002 / 1000000 * val h := fun p c hp hc =>
    (abs_add_le _ _).trans (by linarith only [hp, hc, h52, h1])
  have small : ∀ z : ℝ, |z| ≤ 1002 / 1000000 * val h → |z| ≤ 1 ∧ |z| ≤ 1002 / 1000000 * 2 := fun z hz =>
    ⟨by linarith only [hz, h2], by linarith only [hz, h2]⟩
  cases f
  · have m1 := small _ (hm.trans (by linarith only [h1]))
    have fp : Fin64 (h * q) := mul_fin fh fq (big _ m1.1)
    have ep := rnd_small _ h1 (hm.trans (by linarith only [h1]))
    rw [← mul_val fp] at ep
    have hp : |val (h * q)| ≤ 10011 / 10000000 * val h := by
      have := abs_le_of_sub ep; linarith only [this, hm, h1]
    have k1 := key _ (-w) hp (by rw [val_neg fw, abs_neg]; exact hw)
    rw [val_neg fw, ← sub_eq_add_neg] at k1
    have k2 := key _ w hp hw
    have f1 : Fin64 (h * q - w) := sub_fin fp fw (big _ (small _ k1).1)
    have f2 : Fin64 (h * q + w) := add_fin fp fw (big _ (small _ k2).1)
    have e1 := rnd_small _ h1 k1
    have e2 := rnd_small _ h1 k2
    rw [← sub_val f1] at e1
    rw [← add_val f2] at e2
    simp only [sclLo, sclHi, Bool.false_eq_true, ite_false]
    refine ⟨⟨f1, ?_⟩, f2, ?_⟩
    · have := abs_add_le (val (h * q - w) - (val (h * q) - val w)) (val (h * q) - val h * val q)
      rw [show val (h * q - w) - (val (h * q) - val w) + (val (h * q) - val h * val q) =
        val (h * q - w) - (val h * val q - val w) by ring] at this
      linarith only [this, e1, ep]
    · have := abs_add_le (val (h * q + w) - (val (h * q) + val w)) (val (h * q) - val h * val q)
      rw [show val (h * q + w) - (val (h * q) + val w) + (val (h * q) - val h * val q) =
        val (h * q + w) - (val h * val q + val w) by ring] at this
      linarith only [this, e2, ep]
  · have hm' : |val h * val q| ≤ 10011 / 10000000 * val h := hm.trans (by linarith only [h1])
    have k1 := key _ (-w) hm' (by rw [val_neg fw, abs_neg]; exact hw)
    have k2 := key _ w hm' hw
    have f1 : Fin64 (ExecFloat.Binary.fma h q (-w)) := fma_fin fh fq (neg_fin fw) (big _ (small _ k1).1)
    have f2 : Fin64 (ExecFloat.Binary.fma h q w) := fma_fin fh fq fw (big _ (small _ k2).1)
    have e1 := rnd_small _ h1 k1
    have e2 := rnd_small _ h1 k2
    rw [← fma_val f1, val_neg fw, ← sub_eq_add_neg] at e1
    rw [← fma_val f2] at e2
    simp only [sclLo, sclHi, ite_true]
    exact ⟨⟨f1, e1⟩, f2, e2⟩

/-- **The ends enclose strictly**, if those of the slow path `z` do, for `t + t·q` within `ε·t` of `Y`. -/
theorem sclIn_spec (f : Bool) {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {t q : Binary64} (r : Binary64) {z : Binary64 × Binary64} {Y ε : ℝ} (ft : Fin64 t)
    (fq : Fin64 q) (ht1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1021 : ℤ))
    (hq : |val q| ≤ 1001 / 1000000) (hV : |val t * val q + val t - Y| ≤ ε * val t)
    (hε : ε + (if f then 103 / 100 else 206 / 100) / 2 ^ 63 < (D : ℝ) / 2 ^ 107)
    (hz : EnclX z.1 z.2 Y) : EnclX (sclIn f K t r q z).1 (sclIn f K t r q z).2 Y := by
  obtain ⟨k, hk1, hk2, he, fh, ⟨m, hm, bh, vh⟩, vt⟩ := sclT_spec ft ht1 ht2
  rw [sclIn_eq, he]
  set h := sclT t
  have hm1 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ 52 := by positivity
  have hm2 : (m : ℝ) / 2 ^ 52 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hm
  have h1 : 1 ≤ val h := by linarith only [vh, hm1]
  have h2 : val h < 2 := by linarith only [vh, hm2]
  obtain ⟨fw, i, vw, i1, i2⟩ := nbrHalfR_spec hK hD0 hD r fh (le_trans (by
    rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1)
  replace i1 : 2 ^ i ≤ (1 : ℝ) / 2 ^ 52 := by linarith only [i1, h2]
  set w := nbrHalfR K h r
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDr' : (D : ℝ) ≤ 2 ^ 51 := by exact_mod_cast hD
  have hi := two_zpow_pos i
  have hwa : |val w| ≤ 1 / 2 ^ 52 := by
    have h3 : 0 ≤ 1 - (D : ℝ) / 2 ^ 53 := by linarith only [hDr']
    rw [vw, abs_of_nonneg (mul_nonneg hi.le h3)]
    have := mul_le_mul_of_nonneg_left (by linarith only [hDr] : 1 - (D : ℝ) / 2 ^ 53 ≤ 1) hi.le
    linarith only [this, i1]
  obtain ⟨⟨f1, e1⟩, f2, e2⟩ := sclB_spec f fh fq fw h1 h2 hq hwa
  set a := sclLo f h q w
  set b := sclHi f h q w
  set c := (if f then (103 : ℝ) / 100 else 206 / 100) / 2 ^ 63
  have hc : c ≤ 1 / 2 ^ 60 := by simp only [c]; split_ifs <;> norm_num
  have hch : c * val h ≤ 1 / 2 ^ 59 := by
    have := mul_le_mul hc h2.le (by linarith only [h1]) (by norm_num); linarith only [this]
  split_ifs with ho
  swap
  · exact hz
  have hhq : |val h * val q| ≤ 2 * (1001 / 1000000) :=
    pm (by rw [abs_of_nonneg (by linarith only [h1])]; exact h2.le) hq
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_le_of_sub e1)
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_le_of_sub e2)
  have n1 := abs_sub (val h * val q) (val w)
  have n2 := abs_add_le (val h * val q) (val w)
  have big : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fl : Fin64 (h + a) := add_fin fh f1 (by
    refine le_trans ?_ big
    rw [abs_le]; constructor <;> linarith only [a1, a2, n1, hhq, hwa, hch, h1, h2])
  have fg : Fin64 (h + b) := add_fin fh f2 (by
    refine le_trans ?_ big
    rw [abs_le]; constructor <;> linarith only [b1, b2, n2, hhq, hwa, hch, h1, h2])
  have vl := add_val fl
  have vg := add_val fg
  have near : ∀ v : ℝ, |v| ≤ 1 / 100 →
      9 / 10 ≤ Model.roundAt fmt (val h + v) ∧ Model.roundAt fmt (val h + v) < 3 := fun v hv => by
    have e := roundAt_err (val h + v)
    rw [u_val] at e
    have hη : η ≤ 1 / 2 ^ 100 := η_le.trans (by norm_num)
    have h3 : |val h + v| ≤ 3 := (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (by linarith only [h1])]; linarith only [hv, h2])
    obtain ⟨g1, g2⟩ := abs_le.1 e
    obtain ⟨g3, g4⟩ := abs_le.1 hv
    constructor <;> linarith only [g1, g2, g3, g4, h3, hη, h1, h2]
  obtain ⟨l1, l2⟩ := near (val a) (by rw [abs_le]; constructor <;> linarith only [a1, a2, n1, hhq, hwa, hch])
  obtain ⟨g1, g2⟩ := near (val b) (by rw [abs_le]; constructor <;> linarith only [b1, b2, n2, hhq, hwa, hch])
  rw [← vl] at l1 l2
  rw [← vg] at g1 g2
  have hl0 : 0 < val (h + a) := by linarith only [l1]
  obtain ⟨-, w1⟩ := word_pos fl hl0
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (h + a) := by
    by_contra hc
    have h3 := abs_val_lt_of_word (x := h + a) (by omega)
    rw [abs_of_pos hl0] at h3
    have h4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at h3 h4
    linarith only [h3, h4, l1]
  obtain ⟨-, y1, y2⟩ := nbr_core (δ := (D : ℝ) / 2 ^ 53) (V := val h * val q + val h) (w := val w)
    (e := ε * val h) (ε := c * val h) (Y := Y * 2 ^ (-k)) fl fg hn (by omega) ho vl vg
    (by rw [show val h + val a - (val h * val q + val h - val w) = val a - (val h * val q - val w) by ring]
        exact e1)
    (by rw [show val h + val b - (val h * val q + val h + val w) = val b - (val h * val q + val w) by ring]
        exact e2)
    vw (by linarith only [hDr']) (scl_err vt hV) (by
      have h3 := mul_lt_mul_of_pos_right hε (by linarith only [h1] : 0 < val h)
      have h4 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ (D : ℝ) / 2 ^ 107)
      linarith only [h3, h4])
  obtain ⟨fl', vl'⟩ := sclA_spec fl hk1 hk2 (by linarith only [l1]) (by linarith only [l2])
  obtain ⟨fg', vg'⟩ := sclA_spec fg hk1 hk2 (by linarith only [g1]) (by linarith only [g2])
  have hk := two_zpow_pos k
  have eY : Y * 2 ^ (-k) * 2 ^ k = Y := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have hl0' : 0 < val (sclA (h + a) (BitVec.ofInt 64 (k * 2 ^ 52))) := by rw [vl']; exact mul_pos hl0 hk
  refine enclX_next fl' fg' ?_ hl0' ?_ ?_
  · obtain ⟨hb, -⟩ := nbrOK_words ho (by omega)
    obtain ⟨-, w2⟩ := word_pos fl' hl0'
    unfold sclA at w2 ⊢
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _)] at w2 ⊢
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _), hb]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at w2 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [vl', ← eY]; exact mul_lt_mul_of_pos_right y1 hk
  · rw [vg', ← eY]; exact mul_lt_mul_of_pos_right y2 hk

/-! ## The rounding test, without FMA -/

end Mathri.Exp2
