/-
The polynomial path of the binary64 `tanh` without FMA, on `2^-27 ≤ a < 1/8`: `p0`'s Horner scheme
(`Mathri.Sinh.thPolyF`) with each `fma(z, h, c)` as `RN(RN(z·h) + c)`,

    z = a·a;  h = (… ((z·C15 + C13)·z + C11) …)·z + C3      (each product and sum rounded)
    p0:  y = a + a·(z·h)                                     (`nfThPolyF`)
    cr:  the pair (a, a·(z·h)), then Ziv's test              (`nfThPolyCRF`, as `thPolyCRF`)

The product's rounding adds at most `2^-59` to each step (`|z·h| ≤ 1/63`), so each step stays within
`2^-51` of `P(s)`'s (`nf_th_step`, as `th_step`), and the last within `0.46·2^-53` of `C₃ + s·H₅`
(`nf_th_d3`), the bound `Mathri.Sinh.thCR_polyR3` takes. In `p0`, `a + RN(a·w)` replaces
`fma(a, w, a)`: the product's rounding adds under `a·2^-60`, and `a + a·w` stays within
`a·2^-56 + a·2^-60` of `a·(1 + s·P(s))` (`nfThPoly_spec`).
-/
module

import Mathri.Sinh.F64.TanhSpec
public import Mathri.Sinh.F64.CR.TanhSpec
public import Mathri.Exp2.F64.CR.Fast
import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Horner's scheme without FMA up to `h₅`, on `z = a²`. -/
def nfThH5 (z : Binary64) : Binary64 :=
  let h13 := z * d64 wTC15 + d64 wTC13
  let h11 := z * h13 + d64 wTC11
  let h9 := z * h11 + d64 wTC9
  let h7 := z * h9 + d64 wTC7
  z * h7 + d64 wTC5

/-- The polynomial path without FMA, on `a`. -/
def nfThPolyF (a : Binary64) : Binary64 :=
  let z := a * a
  let h3 := z * nfThH5 z + d64 wTC3
  a + a * (z * h3)

/-- The polynomial fast path without FMA, on `a`, with the accurate path `acc` on the word of `a`. -/
def nfThPolyCRF (acc : BitVec 64 → Binary64) (a : Binary64) : Binary64 :=
  let z := a * a
  let h3 := z * nfThH5 z + d64 wTC3
  chZivF id acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) a (a * (z * h3))

/-- One step `h' = RN(RN(z·h) + c)` against `c + s·H`. -/
private theorem nf_th_step {z s h H c m h' : ℝ} (hz : |z - s| ≤ s / 2 ^ 52) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 64) (hh : |h - H| ≤ 1 / 2 ^ 51) (hH : |H| ≤ 1 / 2) (hc : |c| ≤ 34 / 100)
    (em : |m - z * h| ≤ 1 / 9007199254740992 * |z * h| + 1 / 2 ^ 200)
    (e : |h' - (m + c)| ≤ 1 / 9007199254740992 * |m + c| + 1 / 2 ^ 200) :
    |h' - (c + s * H)| ≤ 1 / 2 ^ 51 ∧ |c + s * H| ≤ 1 / 2 ∧ |h'| ≤ 1 := by
  have hb : |h| ≤ 1 := by have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh, hH]
  have k1 : |(z - s) * h| ≤ s / 2 ^ 52 * 1 := pm hz hb
  have k2 : |s * (h - H)| ≤ s * (1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hh hs0
  have k3 : |s * H| ≤ s * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hH hs0
  have d : z * h + c - (c + s * H) = (z - s) * h + s * (h - H) := by ring
  have k1' := abs_le.1 k1
  have k2' := abs_le.1 k2
  have k3' := abs_le.1 k3
  have hc' := abs_le.1 hc
  have b1 : |z * h + c - (c + s * H)| ≤ 1 / 2 ^ 56 := by
    rw [d, abs_le]; constructor <;> linarith only [k1'.1, k1'.2, k2'.1, k2'.2, hs, hs0]
  have b2 : |c + s * H| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, k3'.1, k3'.2, hs, hs0]
  have b1' := abs_le.1 b1
  have b2' := abs_le.1 b2
  -- the product
  have bzh : |z * h| ≤ 1 / 32 := by
    have := abs_le.1 hz
    have az : |z| ≤ 1 / 32 := by rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs, hs0]
    have := pm az hb; linarith only [this]
  have em' := abs_le.1 em
  have bm : |m + c - (c + s * H)| ≤ 1 / 2 ^ 56 + 1 / 2 ^ 57 := by
    rw [abs_le]; constructor <;> linarith only [em'.1, em'.2, bzh, b1'.1, b1'.2]
  have bm' := abs_le.1 bm
  have b3 : |m + c| ≤ 1 / 2 + 1 / 2 ^ 55 := by
    rw [abs_le]; constructor <;> linarith only [bm'.1, bm'.2, b2'.1, b2'.2]
  have e' := abs_le.1 e
  have ha := abs_nonneg (m + c)
  refine ⟨?_, b2, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, bm'.1, bm'.2, b3, ha]
  · rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, bm'.1, bm'.2, b2'.1, b2'.2, b3, ha]

/-- The last step `h₃ = RN(RN(z·h₅) + C₃)` against `C₃ + s·H₅`, to `0.46·2^-53`. -/
private theorem nf_th_d3 {z s h5 H5 m h3 : ℝ} (hz : |z - s| ≤ 1 / 9007199254740992 * |s| + 1 / 2 ^ 200)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 64) (hh5 : |h5 - H5| ≤ 1 / 2 ^ 51) (hH5 : |H5| ≤ 1 / 2)
    (em : |m - z * h5| ≤ 1 / 9007199254740992 * |z * h5| + 1 / 2 ^ 200)
    (e3 : |h3 - (m + -6004799503160661 / 2 ^ 54)| ≤
      1 / 9007199254740992 * |m + -6004799503160661 / 2 ^ 54| + 1 / 2 ^ 200) :
    |h3 - (-6004799503160661 / 2 ^ 54 + s * H5)| ≤ 46 / 100 / 2 ^ 53 + 1 / 2 ^ 199 := by
  rw [abs_of_nonneg hs0] at hz
  obtain ⟨c3, hc3⟩ : ∃ c : ℝ, c = -6004799503160661 / 2 ^ 54 := ⟨_, rfl⟩
  rw [← hc3] at e3 ⊢
  have hc3' : |c3| ≤ 33334 / 100000 := by rw [hc3, abs_le]; constructor <;> norm_num
  have b5 : |h5| ≤ 1 := by have := abs_le_of_sub hh5; linarith only [this, hH5]
  have k1 : |(z - s) * h5| ≤ (s / 2 ^ 53 + 1 / 2 ^ 200) * 1 := pm (by linarith only [hz]) b5
  have k2 : |s * (h5 - H5)| ≤ s * (1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hh5 hs0
  have k3 : |s * H5| ≤ s * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left hH5 hs0
  have d1 : z * h5 - s * H5 = (z - s) * h5 + s * (h5 - H5) := by ring
  have bz5 : |z * h5 - s * H5| ≤ s / 2 ^ 53 + s / 2 ^ 51 + 1 / 2 ^ 200 := by
    rw [d1]; have := abs_add_le ((z - s) * h5) (s * (h5 - H5)); linarith only [this, k1, k2]
  have bzh : |z * h5| ≤ s + s / 2 ^ 53 + s / 2 ^ 51 + 1 / 2 ^ 200 := by
    have := abs_le_of_sub bz5; linarith only [this, k3, hs0]
  have em' := abs_le.1 em
  have bm : |m + c3 - (c3 + s * H5)| ≤
      s / 2 ^ 53 + s / 2 ^ 51 + 1 / 2 ^ 200 + (1 / 9007199254740992 * (s + s / 2 ^ 53 +
        s / 2 ^ 51 + 1 / 2 ^ 200) + 1 / 2 ^ 200) := by
    have := abs_le.1 bz5
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, em'.1, em'.2, bzh]
  have bH3 : |c3 + s * H5| ≤ 33334 / 100000 + s / 2 := by
    have := abs_add_le c3 (s * H5); linarith only [this, hc3', k3]
  have bmc : |m + c3| ≤ 342 / 1000 := by
    have := abs_le_of_sub bm; linarith only [this, bH3, hs1, hs0]
  have := abs_sub_le h3 (m + c3) (c3 + s * H5)
  have := abs_nonneg (m + c3)
  linarith only [‹|h3 - (c3 + s * H5)| ≤ _›, e3, bm, bmc, hs1, hs0, this]

set_option maxHeartbeats 400000 in
/-- Horner's scheme up to `h₅` against the exact `H₅`. -/
private theorem nf_th_h5 {z : Binary64} {s : ℝ} (fz : Fin64 z) (hz : |val z - s| ≤ s / 2 ^ 52)
    (az : |val z| ≤ 1) (hsp : 0 ≤ s) (hs1 : s ≤ 1 / 64) :
    Fin64 (nfThH5 z) ∧
      |val (nfThH5 z) - (val (d64 wTC5) + s * (val (d64 wTC7) + s * (val (d64 wTC9) +
        s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15))))))| ≤ 1 / 2 ^ 51 ∧
      |val (d64 wTC5) + s * (val (d64 wTC7) + s * (val (d64 wTC9) +
        s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))| ≤ 1 / 2 ∧
      |val (nfThH5 z)| ≤ 1 := by
  obtain ⟨f5, v5⟩ := tc5
  obtain ⟨f7, v7⟩ := tc7
  obtain ⟨f9, v9⟩ := tc9
  obtain ⟨f11, v11⟩ := tc11
  obtain ⟨f13, v13⟩ := tc13
  obtain ⟨f15, v15⟩ := tc15
  have c5 : |val (d64 wTC5)| ≤ 34 / 100 := by rw [v5, abs_le]; constructor <;> norm_num
  have c7 : |val (d64 wTC7)| ≤ 34 / 100 := by rw [v7, abs_le]; constructor <;> norm_num
  have c9 : |val (d64 wTC9)| ≤ 34 / 100 := by rw [v9, abs_le]; constructor <;> norm_num
  have c11 : |val (d64 wTC11)| ≤ 34 / 100 := by rw [v11, abs_le]; constructor <;> norm_num
  have c13 : |val (d64 wTC13)| ≤ 34 / 100 := by rw [v13, abs_le]; constructor <;> norm_num
  have c15 : |val (d64 wTC15)| ≤ 34 / 100 := by rw [v15, abs_le]; constructor <;> norm_num
  have a1 : ∀ c : ℝ, |c| ≤ 34 / 100 → |c| ≤ 1 := fun c h => h.trans (by norm_num)
  have a15 : |val (d64 wTC15) - val (d64 wTC15)| ≤ 1 / 2 ^ 51 := by simp
  simp only [nfThH5]
  obtain ⟨m13, e13, am13⟩ := rn_mul fz f15 az (a1 _ c15) (by norm_num)
  obtain ⟨g13, e13', -⟩ := rn_add m13 f13 am13 (a1 _ c13) (by norm_num)
  obtain ⟨d13, b13, a13⟩ := nf_th_step hz hsp hs1 a15 (c15.trans (by norm_num)) c13
    (weaken_η e13) (weaken_η e13')
  obtain ⟨m11, e11, am11⟩ := rn_mul fz g13 az a13 (by norm_num)
  obtain ⟨g11, e11', -⟩ := rn_add m11 f11 am11 (a1 _ c11) (by norm_num)
  obtain ⟨d11, b11, a11⟩ := nf_th_step hz hsp hs1 d13 b13 c11 (weaken_η e11) (weaken_η e11')
  obtain ⟨m9, e9, am9⟩ := rn_mul fz g11 az a11 (by norm_num)
  obtain ⟨g9, e9', -⟩ := rn_add m9 f9 am9 (a1 _ c9) (by norm_num)
  obtain ⟨d9, b9, a9⟩ := nf_th_step hz hsp hs1 d11 b11 c9 (weaken_η e9) (weaken_η e9')
  obtain ⟨m7, e7, am7⟩ := rn_mul fz g9 az a9 (by norm_num)
  obtain ⟨g7, e7', -⟩ := rn_add m7 f7 am7 (a1 _ c7) (by norm_num)
  obtain ⟨d7, b7, a7⟩ := nf_th_step hz hsp hs1 d9 b9 c7 (weaken_η e7) (weaken_η e7')
  obtain ⟨m5, e5, am5⟩ := rn_mul fz g7 az a7 (by norm_num)
  obtain ⟨g5, e5', -⟩ := rn_add m5 f5 am5 (a1 _ c5) (by norm_num)
  obtain ⟨d5, b5, a5⟩ := nf_th_step hz hsp hs1 d7 b7 c5 (weaken_η e5) (weaken_η e5')
  exact ⟨g5, d5, b5, a5⟩

/-- `a`, `s = a²` and `z = RN(a·a)` on `2^-27 ≤ a < 1/8`. -/
private theorem nf_th_z {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8) :
    0 < val a ∧ |val a| ≤ 1 / 8 ∧ 1 / 2 ^ 54 ≤ val a ^ 2 ∧ val a ^ 2 ≤ 1 / 64 ∧ Fin64 (a * a) ∧
      |val (a * a) - val a ^ 2| ≤ 1 / 9007199254740992 * |val a ^ 2| + 1 / 2 ^ 200 ∧
      |val (a * a) - val a ^ 2| ≤ val a ^ 2 / 2 ^ 52 ∧ |val (a * a)| ≤ 1 := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have aa : |val a| ≤ 1 / 8 := by rw [abs_of_pos ha0]; exact h1.le
  have hs0 : 1 / 2 ^ 54 ≤ val a ^ 2 := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ val a ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
    norm_num at this ⊢; linarith only [this]
  have hs1 : val a ^ 2 ≤ 1 / 64 := by nlinarith only [ha0, h1]
  have hsp : 0 ≤ val a ^ 2 := sq_nonneg _
  obtain ⟨fz, ez, -⟩ := rn_mul fa fa aa aa (by norm_num)
  have ez' := weaken_η ez
  rw [← sq] at ez'
  have hz : |val (a * a) - val a ^ 2| ≤ val a ^ 2 / 2 ^ 52 := by
    rw [abs_of_nonneg hsp] at ez'
    have := abs_le.1 ez'
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs0]
  have az : |val (a * a)| ≤ 1 := by
    have := abs_le.1 hz; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs1, hsp]
  exact ⟨ha0, aa, hs0, hs1, fz, ez', hz, az⟩

set_option maxHeartbeats 400000 in
/-- **The polynomial path without FMA is faithful** on `2^-27 ≤ a < 1/8`. -/
theorem nfThPoly_spec : ThPolyGood nfThPolyF := by
  intro a fa h0 h1
  obtain ⟨ha0, aa, hs0, hs1, fz, -, hz, az⟩ := nf_th_z fa h0 h1
  set s := val a ^ 2 with hsd
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  obtain ⟨f3, v3⟩ := tc3
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by rw [v3, abs_le]; constructor <;> norm_num
  obtain ⟨g5, d5, b5, a5⟩ := nf_th_h5 fz hz az hsp hs1
  simp only [nfThPolyF]
  obtain ⟨m3, e3, am3⟩ := rn_mul fz g5 az a5 (by norm_num)
  obtain ⟨g3, e3', -⟩ := rn_add m3 f3 am3 (c3.trans (by norm_num : (34 : ℝ) / 100 ≤ 1)) (by norm_num)
  obtain ⟨d3, b3, a3⟩ := nf_th_step hz hsp hs1 d5 b5 c3 (weaken_η e3) (weaken_η e3')
  obtain ⟨gw, ew, aw⟩ := rn_mul fz g3 az a3 (by norm_num)
  have dw := th_last hz hs0 d3 b3 (weaken_η ew)
  have hP : val (d64 wTC3) + s * (val (d64 wTC5) + s * (val (d64 wTC7) + s * (val (d64 wTC9) +
      s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))) = thP s := by
    obtain ⟨-, v5⟩ := tc5
    obtain ⟨-, v7⟩ := tc7
    obtain ⟨-, v9⟩ := tc9
    obtain ⟨-, v11⟩ := tc11
    obtain ⟨-, v13⟩ := tc13
    obtain ⟨-, v15⟩ := tc15
    rw [v3, v5, v7, v9, v11, v13, v15, thP]
  rw [hP] at dw
  generalize a * a * (a * a * nfThH5 (a * a) + d64 wTC3) = w at gw aw dw
  -- `l = RN(a·w)`, `y = a + l`
  have bw : |val w| ≤ s := by
    have := abs_le_of_sub dw
    have := thP_small hsp hs1
    have : |s * thP s| ≤ s * (1 / 2) := this
    linarith only [‹|val w| ≤ _›, this, hs1, hsp]
  obtain ⟨gl, el, al⟩ := rn_mul fa gw aa (B := 1) (by linarith only [bw, hs1]) (by norm_num)
  obtain ⟨fy, -, -⟩ := rn_add fa gl aa al (by norm_num)
  refine ⟨fy, ?_⟩
  rw [add_val fy]
  apply faithful
  have tp := tanh_poly ha0.le h1.le
  rw [← hsd] at tp
  have kaw : |val a * val w| ≤ val a * s := by
    rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left bw ha0.le
  have el' : |val (a * w) - val a * val w| ≤ val a / 2 ^ 59 + 1 / 2 ^ 200 := by
    have := weaken_η el
    have h2 : val a * s ≤ val a * (1 / 64) := mul_le_mul_of_nonneg_left hs1 ha0.le
    linarith only [this, kaw, h2]
  have k : |val a * val w - val a * (s * thP s)| ≤ val a * (s / 2 ^ 50) := by
    rw [← mul_sub, abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left dw ha0.le
  have ks : val a * (s / 2 ^ 50) ≤ val a / 2 ^ 56 := by
    rw [show val a / 2 ^ 56 = val a * (1 / 64 / 2 ^ 50) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs1]) ha0.le
  have m : |val a * (s * thP s)| ≤ val a * (s * (1 / 2)) := by
    rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left (thP_small hsp hs1) ha0.le
  have m2 : val a * (s * (1 / 2)) ≤ val a * (1 / 128) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs1]) ha0.le
  have m' := abs_le.1 m
  have k' := abs_le.1 k
  have el'' := abs_le.1 el'
  rw [show val a * (1 + s * thP s) = val a + val a * (s * thP s) by ring] at tp
  have tp' := abs_le.1 tp
  have hu := ulp_ge (Real.tanh (val a))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hT := le_abs_self (Real.tanh (val a))
  rw [abs_le]; constructor <;>
    linarith only [m'.1, m'.2, m2, k'.1, k'.2, ks, tp'.1, tp'.2, hu, hT, ha0, el''.1, el''.2, h0]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 10000 in
/-- **The polynomial fast path without FMA** on `2^-27 ≤ a < 1/8`: the accurate path, or
`RN(tanh a)`. -/
theorem nfThPolyCR_spec : ThPolyCRGood nfThPolyCRF := by
  intro acc a fa h0 h1
  obtain ⟨ha0, aa, hs0, hs1, fz, ez', hz, az⟩ := nf_th_z fa h0 h1
  set s := val a ^ 2 with hsd
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  obtain ⟨f3, v3⟩ := tc3
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by rw [v3, abs_le]; constructor <;> norm_num
  obtain ⟨g5, d5, b5, a5⟩ := nf_th_h5 fz hz az hsp hs1
  simp only [nfThPolyCRF]
  obtain ⟨m3, e3, am3⟩ := rn_mul fz g5 az a5 (by norm_num)
  obtain ⟨g3, e3', -⟩ := rn_add m3 f3 am3 (c3.trans (by norm_num : (34 : ℝ) / 100 ≤ 1)) (by norm_num)
  obtain ⟨-, -, a3⟩ := nf_th_step hz hsp hs1 d5 b5 c3 (weaken_η e3) (weaken_η e3')
  obtain ⟨gw, ew, aw⟩ := rn_mul fz g3 az a3 (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_mul fa gw aa (B := 3) (by linarith only [aw]) (by norm_num)
  have e3'' := weaken_η e3'
  rw [v3] at e3''
  have d3 := nf_th_d3 ez' hsp hs1 d5 b5 (weaken_η e3) e3''
  -- `tanh a` against the exact polynomial
  have hp : |val a * (1 + val a ^ 2 * thP (val a ^ 2))| ≤ 1 := by
    have hP := abs_le.1 (thP_small (sq_nonneg (val a)) (by rw [← hsd]; exact hs1))
    rw [abs_mul, abs_of_pos ha0]
    have : |1 + val a ^ 2 * thP (val a ^ 2)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hP.1, hP.2, hs1, hsp, hsd]
    nlinarith only [this, ha0, h1, abs_nonneg (1 + val a ^ 2 * thP (val a ^ 2))]
  have g := tanh_poly_hb thR ha0.le h1.le hp (by
      rw [show val a * expSd (val a ^ 2) - val a * (1 + val a ^ 2 * thP (val a ^ 2)) *
        expCs (val a ^ 2) = val a * (expSd (val a ^ 2) - (1 + val a ^ 2 * thP (val a ^ 2)) *
        expCs (val a ^ 2)) by ring, thR_eq]
      ring) thR_abs
  rw [← hsd] at g
  have hP : -6004799503160661 / 2 ^ 54 + s * (val (d64 wTC5) + s * (val (d64 wTC7) +
      s * (val (d64 wTC9) + s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))) =
      thP s := by
    obtain ⟨-, v5⟩ := tc5
    obtain ⟨-, v7⟩ := tc7
    obtain ⟨-, v9⟩ := tc9
    obtain ⟨-, v11⟩ := tc11
    obtain ⟨-, v13⟩ := tc13
    obtain ⟨-, v15⟩ := tc15
    rw [v5, v7, v9, v11, v13, v15, thP]
  rw [← hP] at g
  push_cast at g
  have key := thCR_polyR3 h0 h1 hsd ez' b5 d3 (weaken_η ew) (weaken_η el) g
  unfold chZivF
  simp only
  split_ifs with hb
  · exact Or.inl rfl
  right
  obtain ⟨fE, vE⟩ := wE56_spec
  exact thCR_ziv fa gl fE vE key.1 le_rfl key.2.1 key.2.2.1 key.2.2.2 (by rw [eq_of_xor hb])

end Mathri.Sinh
