/-
The fast path of the FMA-free binary64 `log2_p3` and `log_p3` (`Mathri.Log2.F64.P3.NoFma.Fn`):
within `2^p` ulp on every positive normal `x` (`lr3nFast_spec`), for an instance of the FMA program
(`Mathri.Log2.LR64Inst`) in which `P.addA` marks base `e`, `|C0| ≥ 1/2`, and the polynomial error `φ`
also meets `7.1u + 1.51·φ·L ≤ 2^p·u`.

The binary steps; the bound on real numbers is `Mathri.Log2.lr3n_bound`
(`Mathri.Log2.F64.P3.NoFma.Bound`).
-/
module

public import Mathri.Log2.F64.P3.NoFma.Fn
public import Mathri.Log2.F64.NoFma.PnInst
import Mathri.Log2.F64.P3.NoFma.Bound
import Mathri.Log2.F64.P3.NoFma.Tail
import Mathri.Log2.F64.P1.NoFma.Red
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The fast path, through the tail. -/
private theorem lr3nFast_eq (P : LR64Words) (Q : LRQ) (x : Binary64) :
    lr3nFast P Q x =
      let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let kk := (ix + wAdd) >>> 52
      let iw := (ix + wAdd) >>> 45
      let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat :
        Binary64)
      let r := l64Tab P.R iw
      let w := (hi z 27 * hi r 26 - d64 wOne64) + (hi z 27 * (r - hi r 26) + (z - hi z 27) * r)
      lr3nTail P w (cvt64F kk - d64 w1024) (l64Tab P.T iw) (w * w * Q.qf w (w * w)) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The fast path**: within `2^p` ulp of `log_b x` on every positive normal `x`. -/
theorem lr3nFast_spec {b2 : Bool} {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst b2 P Q c c0 φ p) (hAB : P.addA = !b2) (hc0l : 1 / 2 ≤ |c0|)
    (hacc : 71 / 10 / 2 ^ 53 + 151 / 100 * φ * baseLUp b2 ≤ 2 ^ p / 2 ^ 53) {x : Binary64}
    (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (lr3nFast P Q x) ∧
      |val (lr3nFast P Q x) - Real.log (val x) / baseL b2| ≤
        2 ^ (p : ℤ) * ulp (Real.log (val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fC, vC⟩ := F64.of_decodes hdec.1
  obtain ⟨fC0, vC0⟩ := F64.of_decodes hdec.2
  obtain ⟨hCb, -, hC0, hC1, -, hc0b⟩ := lrBase_spec hI.base
  have hc0l' : 1 / 2 ≤ |(c0 : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).2 hc0l; push_cast at this; exact this
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  set L := baseL b2 with hLd
  have hL0 : 0 < L := by linarith only [hL1']
  obtain ⟨hφ0', hφ1'⟩ := hI.φb
  have hφ0 : (0 : ℝ) ≤ φ := by exact_mod_cast hφ0'
  have hφ1 : (φ : ℝ) ≤ 1 / 2 ^ 20 := by have := (Rat.cast_le (K := ℝ)).2 hφ1'; push_cast at this; exact this
  -- the reduction and the entry
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red hx hn
  obtain ⟨hRl, hTl, hT⟩ := lrTab_spec hI.tab
  obtain ⟨r, t, fR, vR, fT, vT, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr32, htb, hlam, hone, hother⟩ := lrEntry_spec hE
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  rw [lr3nFast_eq]
  simp only []
  rw [hTab _ hRl, hTab _ hTl, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz141 : z ≤ 141 / 100 := hzhi.trans zh141
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  -- `k`
  have hkn : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52).toNat < 2 ^ 53 := by
    omega
  obtain ⟨fkd, vkd⟩ := cvt_small hkn
  rw [hkk] at vkd
  obtain ⟨fa, va⟩ := F64.of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at va
  set k : ℤ := (q : ℤ) - 1024 with hkd
  have hkbZ : |k| ≤ 1024 := by rw [abs_le]; constructor <;> omega
  have hkb : |(k : ℝ)| ≤ 1024 := by rw [← Int.cast_abs]; exact_mod_cast hkbZ
  have hkf : Fin64 (cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) -
      d64 w1024) :=
    sub_fin fkd fa (by
      rw [vkd, va, show ((q : ℝ) - 1024) = (k : ℝ) by rw [hkd]; push_cast; ring]
      exact hkb.trans (by norm_num))
  have hkv : val (cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) -
      d64 w1024) = k := by
    rw [sub_exact hkf ?_, vkd, va]
    · rw [hkd]; push_cast; ring
    rw [vkd, va, show ((q : ℝ) - 1024) = (k : ℝ) by rw [hkd]; push_cast; ring]
    exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega)
  set kf := cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) - d64 w1024
  -- `w`, split
  set ws := z * r - 1 with hwsd
  have hr0' : (0 : ℝ) < r := hr0
  have hwsb : |ws| ≤ 1 / 256 := by
    by_cases hr1 : r = 1
    · have := (hone hr1).2 z hzlo hzhi
      rw [hwsd, show (r : ℝ) = 1 by rw [hr1]; norm_num, mul_one]
      exact this.trans (by norm_num)
    · exact (hother hr1 z hzlo hzhi).1
  have hr6 : (6 : ℝ) / 10 ≤ r := by
    have h1 := (abs_le.1 hwsb).1
    have h2 := mul_nonneg (sub_nonneg.2 hz141) hr0'.le
    nlinarith only [h1, h2, hwsd]
  obtain ⟨fw, ew, hw0, hone'⟩ := lq64n_w fZ fR (by rw [vZ]; exact hz7)
    (by rw [vZ]; linarith only [hz141]) (by rw [vR]; exact hr6) (by rw [vR]; exact hr32)
    (by rw [vZ, vR]; linarith only [hwsb, hwsd])
  rw [vZ, vR] at ew hone'
  set w := (hi (ExecFloat.Binary.ofNatBits zw : Binary64) 27 *
      hi (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64) 26 - d64 wOne64) +
    (hi (ExecFloat.Binary.ofNatBits zw : Binary64) 27 *
        ((ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64) -
          hi (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64) 26) +
      ((ExecFloat.Binary.ofNatBits zw : Binary64) - hi (ExecFloat.Binary.ofNatBits zw : Binary64) 27) *
        (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64)) with hwd
  rw [← hwsd] at ew
  have hwb : |val w| ≤ 1 / 255 := by
    have := abs_sub_abs_le_abs_sub (val w) ws
    have h1 := mul_le_mul_of_nonneg_left hwsb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, ew, hwsb, h1]
  -- `w2`, `q`, `m`
  obtain ⟨fw2, ew2, -⟩ := mul_step fw fw (B := 1) (by
    rw [abs_mul]; have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this])
    (by norm_num)
  obtain ⟨fq, eq, hQ⟩ := Q.spec w (w * w) fw fw2 hwb ew2
  have hqb : |val (Q.qf w (w * w))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (Q.qf w (w * w)))
      (hornR (Q.Qc.map (fun q : ℚ => (q : ℝ))) (val w))
    linarith only [this, eq, hQ]
  have hw2b : |val (w * w)| ≤ 1 / 60000 := by
    have := abs_sub_abs_le_abs_sub (val (w * w)) (val w * val w)
    have h1 : |val w * val w| ≤ 1 / 255 ^ 2 := by
      rw [abs_mul]; have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, ew2, h1, h2]
  have hw2q : |val (w * w) * val (Q.qf w (w * w))| ≤ 1 / 30000 := by
    rw [abs_mul]; have := mul_le_mul hw2b hqb (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fm, em, -⟩ := mul_step fw2 fq hw2q (by norm_num)
  have hmb : |val (w * w * Q.qf w (w * w))| ≤ 1 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val (w * w * Q.qf w (w * w)))
      (val (w * w) * val (Q.qf w (w * w)))
    have h2 := mul_le_mul_of_nonneg_left hw2q (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, em, hw2q, h2]
  set m := w * w * Q.qf w (w * w) with hmd
  -- the tail
  obtain ⟨fy, ⟨a, Es, ey, hEs0, hEs, ha⟩, hy0⟩ := lr3nTail_spec hAB fC vC fC0 vC0 hI.base hc0l' fw
    hkf fT fm hkv hkbZ hwb hw0 (by rw [vT]; exact htb) hmb
  rw [vT] at hEs ha hy0
  refine ⟨fy, ?_⟩
  set y := lr3nTail P w kf (ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat) m
  -- `log_b x`
  have hP := hI.poly (val w) hwb
  rw [← hLd] at hP
  simp only [List.map_cons, hornR] at hP
  have hacc' : 71 / 10 / 2 ^ 53 + 151 / 100 * (φ : ℝ) * baseLUp b2 ≤ 2 ^ p / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 hacc; push_cast at this; exact this
  have hm0 : val w = 0 → val m = 0 := by
    intro hvw
    have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
    have vw2 : val (w * w) = 0 := by rw [mul_val fw2, hvw, mul_zero, r0]
    rw [mul_val fm, vw2, zero_mul, r0]
  have hq1 : (r : ℝ) = 1 → r = 1 := fun h => by exact_mod_cast h
  exact lr3n_bound hL1' hL2' (baseL_le_up b2) hzx hz7 hz141 (by rw [← vZ]; exact onGrid_val fZ) hr0'
    hwsd hwsb
    (fun h => ⟨by rw [(hone (hq1 h)).1]; norm_num, (hone (hq1 h)).2 z hzlo hzhi⟩)
    (fun h => hother (fun hr => h (by rw [hr]; norm_num)) z hzlo hzhi)
    htb hlam hCb hc0b ew hwb hone' ew2 eq hQ em hm0 ey hEs0 hEs ha hy0 hφ0 hφ1 hP hacc'

end Mathri.Log2
