/-
The body of the FMA-free binary64 `log2_p0` kernel (`Mathri.Log2.l64KerB`), the FMA body
`l64pBody` (`Mathri.Log2.F64.P0.Kernel`) with each FMA replaced:

    (wh, zl) = l64nRed z R                          wh + ζ = z·R - 1 exactly, zl = RN(ζ)
    th = hi(wh, 27)·c1,  t1 = (wh - hi(wh, 27))·c1     th + t1 = wh·c1, exactly
    w2 = wh·wh
    q  = w2·(w2·(wh·C7 + C6) + (wh·C5 + C4)) + (wh·C3 + C2)
    lo = (wh·cl + zl·C1h) + (wh·(wh + (zl + zl)))·q
    h  = s0 + th,  e = (s0 - h) + th                  h + e = s0 + th, exactly
    l  = ((e + t1) + lo) + Ll

with `c1 = hi(C1h, 30)` (23 bits, `wC1a`) and `cl = RN((C1h - c1) + C1l)` (`wC1b`), two words
computed from `C1h` and `C1l`. `l64nBody_ok`: `h + l` is within `2^-55·|w| + …` of
`s0 + Ll + log2(z·R)` (`Mathri.Log2.l64n_err`), as for the FMA body.
-/
module

public import Mathri.Log2.F64.P0.Kernel
public import Mathri.Log2.F64.P0.NoFma.Red
import Mathri.Log2.F64.P0.NoFma.Err
import Mathri.Log2.F64.P1.Kernel
public import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The body -/

/-- `c1 = hi(C1h, 30)`. -/
def wC1a (W : L64Words) : Nat := hiWord (d64 W.wC1h) 30

/-- `cl = RN((C1h - c1) + C1l)`. -/
def wC1b (W : L64Words) : Nat :=
  ExecFloat.Binary.toNatBits ((d64 W.wC1h - d64 (wC1a W)) + d64 W.wC1l)

/-- The body: `(h, l)`. -/
def l64nBody (W : L64Words) (z r s0 ll : Binary64) : Binary64 × Binary64 :=
  let wh := (l64nRed z r).1
  let zl := (l64nRed z r).2
  let w1 := hi wh 27
  let th := w1 * d64 (wC1a W)
  let t1 := (wh - w1) * d64 (wC1a W)
  let w2 := wh * wh
  let q := w2 * (w2 * (wh * d64 W.wC7 + d64 W.wC6) + (wh * d64 W.wC5 + d64 W.wC4)) +
    (wh * d64 W.wC3 + d64 W.wC2h)
  let lo := (wh * d64 (wC1b W) + zl * d64 W.wC1h) + (wh * (wh + (zl + zl))) * q
  let h := s0 + th
  let e := (s0 - h) + th
  (h, ((e + t1) + lo) + ll)

/-! ## `th + t1 = wh·c1` -/

set_option maxRecDepth 8000 in
/-- **The split product by `c1`**: `c1` of 23 bits in `[1/2, 1.443]`, `wh` zero or at least `2^-81`:
`th = hi(wh, 27)·c1` and `t1 = (wh - hi(wh, 27))·c1` are exact. -/
theorem l64n_th {wh c : Binary64} (fwh : Fin64 wh) (fc : Fin64 c)
    (hwh0 : val wh = 0 ∨ 1 / 2 ^ 81 ≤ |val wh|) (hwh1 : |val wh| ≤ 2048)
    {M e : ℤ} (hcM : val c = M * 2 ^ e) (hM : |M| < 2 ^ 23) (hc1 : 1 / 2 ≤ val c)
    (hc2 : val c ≤ 1443 / 1000) :
    Fin64 (hi wh 27 * c) ∧ Fin64 ((wh - hi wh 27) * c) ∧
      val (hi wh 27 * c) + val ((wh - hi wh 27) * c) = val wh * val c ∧
      |val (hi wh 27 * c)| ≤ 1443 / 1000 * |val wh| ∧
      |val ((wh - hi wh 27) * c)| ≤ 1 / 2 ^ 24 * |val wh| ∧
      (val (hi wh 27 * c) = 0 ∨ 1 / 2 ^ 84 ≤ |val (hi wh 27 * c)|) := by
  have nrm : val wh = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val wh| :=
    hwh0.imp_right (fun h => le_trans (by norm_num) h)
  obtain ⟨fw1, ⟨M1, e1, hM1e, hM1, -⟩, gw, hwl, hw1⟩ := hi_spec fwh nrm 27 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hwl
  set w1 := hi wh 27
  have hca : |val c| = val c := abs_of_pos (by linarith only [hc1])
  have fd : Fin64 (wh - w1) := sub_fin fwh fw1 (big4096 (by linarith only [hwl, hwh1]))
  have vd : val (wh - w1) = val wh - val w1 := sub_exact fd gw
  have f1 : Fin64 (w1 * c) := mul_fin fw1 fc (big4096 (by
    rw [abs_mul, hca]
    have := mul_le_mul hw1 hc2 (by linarith only [hc1]) (abs_nonneg _)
    linarith only [this, hwh1]))
  have f2 : Fin64 ((wh - w1) * c) := mul_fin fd fc (big4096 (by
    rw [abs_mul, hca, vd]
    have := mul_le_mul hwl hc2 (by linarith only [hc1]) (by positivity)
    linarith only [this, hwh1]))
  have b1 : |val w1 * val c| ≤ 1443 / 1000 * |val wh| := by
    rw [abs_mul, hca]
    have := mul_le_mul hw1 hc2 (by linarith only [hc1]) (abs_nonneg _)
    linarith only [this]
  have b2 : |(val wh - val w1) * val c| ≤ 1 / 2 ^ 24 * |val wh| := by
    rw [abs_mul, hca]
    have := mul_le_mul hwl hc2 (by linarith only [hc1]) (by positivity)
    linarith only [this, abs_nonneg (val wh)]
  rcases hwh0 with h0 | h0
  · -- `wh = 0`
    have v1 : val w1 = 0 := abs_nonpos_iff.1 (by rw [h0, abs_zero] at hw1; exact hw1)
    have e1 : val (w1 * c) = 0 := by
      rw [mul_exact f1 (by rw [v1, zero_mul]; exact onGrid_zero), v1, zero_mul]
    have e2 : val ((wh - w1) * c) = 0 := by
      rw [mul_exact f2 (by rw [vd, h0, v1, sub_zero, zero_mul]; exact onGrid_zero), vd, h0, v1,
        sub_zero, zero_mul]
    refine ⟨f1, f2, by rw [e1, e2, h0]; ring, by rw [e1, abs_zero]; positivity,
      by rw [e2, abs_zero]; positivity, Or.inl e1⟩
  -- the binade of `wh`
  have hne : val wh ≠ 0 := by
    intro h; rw [h, abs_zero] at h0; norm_num at h0
  obtain ⟨E, hE1, hE2⟩ := exists_binade hne
  have hEl : -82 ≤ E := by
    have : (2 : ℝ) ^ (-81 : ℤ) < 2 ^ (E + 1) :=
      (le_trans (by norm_num) h0).trans_lt hE2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this; omega
  obtain ⟨nw, hnw⟩ := exists_int_of_le (onGrid_val fwh) E hE1
  have mwh : IsMul (E - 52) (val wh) := ⟨nw, hnw⟩
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) E
  have hE2' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hw1l : (2 : ℝ) ^ (E - 1) ≤ |val w1| := by
    have h1 := abs_sub_abs_le_abs_sub (val wh) (val w1)
    have : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
    rw [this]
    have h2 : 1 / 2 ^ 25 * |val wh| ≤ 1 / 2 * |val wh| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h1, hwl, h2, hE1]
  have mw1 : IsMul (E - 26) (val w1) :=
    isMul_split hM1e (n := 26) (by simpa using hM1) hw1l (by push_cast; omega)
  have mc : IsMul (-23) (val c) :=
    isMul_split hcM (n := 23) (by simpa using hM) (E := -1)
      (by rw [hca, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; exact hc1) (by norm_num)
  -- `th`, exact
  have bw1c : |val w1 * val c| ≤ 2 ^ (E + 2) := by
    have : (2 : ℝ) ^ (E + 2) = 4 * 2 ^ E := by
      rw [zpow_add₀ (by norm_num)]; norm_num; ring
    rw [this]; linarith only [b1, hE2, hE2', hp]
  have v1 : val (w1 * c) = val w1 * val c :=
    mul_exact f1 (onGrid_isMul (K := E - 49) (by omega) ((mw1.mul mc).mono (by omega)) bw1c
      (zpow_lt_zpow_right₀ (by norm_num) (by omega)))
  -- `t1`, exact
  have md : IsMul (E - 52) (val wh - val w1) := mwh.sub (mw1.mono (by omega))
  have bdc : |(val wh - val w1) * val c| ≤ 2 ^ (E - 23) := by
    have : (2 : ℝ) ^ (E - 23) = 2 ^ E / 2 ^ 23 := by
      rw [zpow_sub₀ (by norm_num)]; norm_num
    rw [this]; linarith only [b2, hE2, hE2', hp]
  have v2 : val ((wh - w1) * c) = (val wh - val w1) * val c := by
    rw [mul_exact f2 (by
      rw [vd]
      exact onGrid_isMul (K := E - 75) (by omega) ((md.mul mc).mono (by omega)) bdc
        (zpow_lt_zpow_right₀ (by norm_num) (by omega))), vd]
  refine ⟨f1, f2, by rw [v1, v2]; ring, by rw [v1]; exact b1, by rw [v2]; exact b2, Or.inr ?_⟩
  rw [v1, abs_mul, hca]
  have h3 : (1 : ℝ) / 2 ^ 84 ≤ 2 ^ (E - 1) * (1 / 2) := by
    rw [show (1 : ℝ) / 2 ^ 84 = 2 ^ (-83 : ℤ) * (1 / 2) by norm_num]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
  have := mul_le_mul hw1l hc1 (by norm_num) (abs_nonneg _)
  linarith only [this, h3]

/-! ## The body -/

set_option maxRecDepth 8000 in
/-- **The split of `C1h`**: `c1 = hi(C1h, 30)` has 23 bits, `cl = RN((C1h - c1) + C1l)`. -/
theorem l64n_c1 {W : L64Words} (f1h : Fin64 (d64 W.wC1h)) (f1l : Fin64 (d64 W.wC1l))
    (r1h0 : 1 ≤ val (d64 W.wC1h)) (r1h : val (d64 W.wC1h) ≤ 1443 / 1000)
    (b1l : |val (d64 W.wC1l)| ≤ 1 / 2 ^ 54) :
    Fin64 (d64 (wC1a W)) ∧ (∃ M e : ℤ, val (d64 (wC1a W)) = M * 2 ^ e ∧ |M| < 2 ^ 23) ∧
      1 / 2 ≤ val (d64 (wC1a W)) ∧ val (d64 (wC1a W)) ≤ 1443 / 1000 ∧ Fin64 (d64 (wC1b W)) ∧
      RE (val (d64 (wC1b W))) (val (d64 W.wC1h) - val (d64 (wC1a W)) + val (d64 W.wC1l)) ∧
      |val (d64 (wC1b W))| ≤ 1 / 2 ^ 20 ∧
      |val (d64 W.wC1h) - val (d64 (wC1a W)) + val (d64 W.wC1l)| ≤ 1 / 2 ^ 21 := by
  have hpos : |val (d64 W.wC1h)| = val (d64 W.wC1h) := abs_of_pos (by linarith only [r1h0])
  have b1h : |val (d64 W.wC1h)| ≤ 1443 / 1000 := by rw [hpos]; exact r1h
  obtain ⟨fc1, ⟨Mc, ec, hMce, hMc, -⟩, gc, hcl, hcb⟩ := hi_spec f1h (Or.inr (by
      rw [hpos]; exact le_trans (by norm_num) r1h0)) 30 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((30 : ℕ) : ℤ) - 52) = 1 / 2 ^ 22 by norm_num] at hcl
  have ec1 : d64 (wC1a W) = hi (d64 W.wC1h) 30 := rfl
  rw [← ec1] at fc1 hMce gc hcl hcb
  set c1 := d64 (wC1a W) with hc1d
  have hc1lo : 1 / 2 ≤ val c1 := by
    have := (abs_le.1 hcl).2; rw [hpos] at this; linarith only [this, r1h0, r1h]
  have hc1hi : val c1 ≤ 1443 / 1000 := by
    have := le_abs_self (val c1); linarith only [this, hcb, b1h]
  have fc2 : Fin64 (d64 W.wC1h - c1) := sub_fin f1h fc1 (big4096 (by linarith only [hcl, b1h]))
  have vc2 : val (d64 W.wC1h - c1) = val (d64 W.wC1h) - val c1 := sub_exact fc2 gc
  have bc2 : |val (d64 W.wC1h) - val c1| ≤ 1443 / 1000 / 2 ^ 22 := by linarith only [hcl, b1h]
  have hK : |val (d64 W.wC1h) - val c1 + val (d64 W.wC1l)| ≤ 1 / 2 ^ 21 :=
    (fk_abs_add bc2 b1l).trans (by norm_num)
  have fcl : Fin64 ((d64 W.wC1h - c1) + d64 W.wC1l) := add_fin fc2 f1l (big4096 (by
    rw [vc2]; linarith only [hK]))
  have ecl : d64 (wC1b W) = (d64 W.wC1h - c1) + d64 W.wC1l := ExecFloat.Binary.ofNatBits_toNatBits _
  have fcl' : Fin64 (d64 (wC1b W)) := by rw [ecl]; exact fcl
  have rcl : RE (val (d64 (wC1b W))) (val (d64 W.wC1h) - val c1 + val (d64 W.wC1l)) := by
    rw [ecl]; exact re_of (by rw [add_val fcl, vc2])
  have bcl : |val (d64 (wC1b W))| ≤ 1 / 2 ^ 20 := by
    obtain ⟨-, b⟩ := fk_err rcl hK; linarith only [b]
  exact ⟨fc1, ⟨Mc, ec, hMce, hMc⟩, hc1lo, hc1hi, fcl', rcl, bcl, hK⟩

set_option maxRecDepth 8000 in
/-- **Estrin's scheme without FMA**: `q` within `2^-52` of `P(wh)`, the polynomial after `C1`. -/
private theorem l64n_estrin {wh C2 C3 C4 C5 C6 C7 w2 m3 a1 m5 a2 m7 a3 n1 bq n2 q : Binary64}
    (fwh : Fin64 wh) (f2h : Fin64 C2) (f3 : Fin64 C3) (f4 : Fin64 C4) (f5 : Fin64 C5)
    (f6 : Fin64 C6) (f7 : Fin64 C7) (hwhb : |val wh| ≤ 1 / 255)
    (b2h : |val C2| ≤ 3 / 4) (b3 : |val C3| ≤ 1 / 2) (b4 : |val C4| ≤ 1 / 2)
    (b5 : |val C5| ≤ 1 / 2) (b6 : |val C6| ≤ 1 / 2) (b7 : |val C7| ≤ 1 / 2)
    (dw2 : wh * wh = w2) (dm3 : wh * C3 = m3) (da1 : m3 + C2 = a1)
    (dm5 : wh * C5 = m5) (da2 : m5 + C4 = a2)
    (dm7 : wh * C7 = m7) (da3 : m7 + C6 = a3)
    (dn1 : w2 * a3 = n1) (dbq : n1 + a2 = bq) (dn2 : w2 * bq = n2) (dq : n2 + a1 = q) :
    Fin64 q ∧ |val q - (val C2 + val wh * (val C3 + val wh * (val C4 + val wh * (val C5 +
      val wh * (val C6 + val wh * val C7)))))| ≤ 1 / 2 ^ 52 ∧ |val q| ≤ 76 / 100 := by
  have hwp1 : |val wh| ≤ 1 := hwhb.trans (by norm_num)
  obtain ⟨fw2, ew2, -⟩ := rn_mul fwh fwh hwp1 hwp1 (by norm_num)
  rw [dw2] at fw2 ew2
  obtain ⟨-, bw2⟩ := fk_err (weaken_η ew2) (pm hwhb hwhb)
  obtain ⟨fm3, em3, am3⟩ := rn_mul fwh f3 hwp1 b3 (by norm_num)
  rw [dm3] at fm3 em3 am3
  obtain ⟨fa1, ea1, -⟩ := rn_add fm3 f2h am3 b2h (by norm_num)
  rw [da1] at fa1 ea1
  obtain ⟨fm5, em5, am5⟩ := rn_mul fwh f5 hwp1 b5 (by norm_num)
  rw [dm5] at fm5 em5 am5
  obtain ⟨fa2, ea2, -⟩ := rn_add fm5 f4 am5 b4 (by norm_num)
  rw [da2] at fa2 ea2
  obtain ⟨fm7, em7, am7⟩ := rn_mul fwh f7 hwp1 b7 (by norm_num)
  rw [dm7] at fm7 em7 am7
  obtain ⟨fa3, ea3, -⟩ := rn_add fm7 f6 am7 b6 (by norm_num)
  rw [da3] at fa3 ea3
  have ra1 := rf_two (weaken_η em3) (weaken_η ea1) ((pm hwhb b3).trans (by norm_num))
  have ra2 := rf_two (weaken_η em5) (weaken_η ea2) ((pm hwhb b5).trans (by norm_num))
  have ra3 := rf_two (weaken_η em7) (weaken_η ea3) ((pm hwhb b7).trans (by norm_num))
  obtain ⟨-, ba1⟩ := rf_err ra1 (fk_abs_add (pm hwhb b3) b2h)
  obtain ⟨-, ba2⟩ := rf_err ra2 (fk_abs_add (pm hwhb b5) b4)
  obtain ⟨-, ba3⟩ := rf_err ra3 (fk_abs_add (pm hwhb b7) b6)
  have hw2 : |val w2| ≤ 1 := by linarith only [bw2]
  have ha1 : |val a1| ≤ 1 := by linarith only [ba1]
  have ha2 : |val a2| ≤ 1 := by linarith only [ba2]
  have ha3 : |val a3| ≤ 1 := by linarith only [ba3]
  obtain ⟨fn1, en1, -⟩ := rn_mul fw2 fa3 hw2 ha3 (by norm_num)
  rw [dn1] at fn1 en1
  obtain ⟨fbq, ebq, -⟩ := rn_add fn1 fa2 (by
    obtain ⟨-, b⟩ := fk_err (weaken_η en1) (pm bw2 ba3); exact b.trans (by norm_num)) ha2
    (by norm_num : (2 : ℝ) + 1 ≤ 2 ^ 64)
  rw [dbq] at fbq ebq
  have rbq := rf_two (weaken_η en1) (weaken_η ebq) ((pm bw2 ba3).trans (by norm_num))
  obtain ⟨-, bbq⟩ := rf_err rbq (fk_abs_add (pm bw2 ba3) ba2)
  have hbq : |val bq| ≤ 1 := by linarith only [bbq]
  obtain ⟨fn2, en2, -⟩ := rn_mul fw2 fbq hw2 hbq (by norm_num)
  rw [dn2] at fn2 en2
  obtain ⟨fq, eq, -⟩ := rn_add fn2 fa1 (by
    obtain ⟨-, b⟩ := fk_err (weaken_η en2) (pm bw2 bbq); exact b.trans (by norm_num)) ha1
    (by norm_num : (2 : ℝ) + 1 ≤ 2 ^ 64)
  rw [dq] at fq eq
  have rq := rf_two (weaken_η en2) (weaken_η eq) ((pm bw2 bbq).trans (by norm_num))
  obtain ⟨hqe, hqb⟩ := l64n_q hwhb b2h b3 b4 b5 b6 b7 ra1 ra2 ra3 (weaken_η ew2) rbq rq
  exact ⟨fq, hqe, hqb⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- The body on named steps, after the reduction. -/
private theorem l64nCore {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    {z r s0 ll wh zl wd th t1 w2 m3 a1 m5 a2 m7 a3 n1 bq n2 q m0 m f g g2 m1 b lo h e f1 f2 l :
      Binary64} {ζ : ℝ}
    (fs0 : Fin64 s0) (fll : Fin64 ll)
    (hwb : |val z * val r - 1| ≤ 1 / 256)
    (hsg : ∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ)) (hsb : |val s0| ≤ 1100)
    (hll : |val ll| ≤ 1 / 2 ^ 43)
    (fwh : Fin64 wh) (fzl : Fin64 zl) (hw : val wh + ζ = val z * val r - 1) (hζ : |ζ| ≤ 1 / 2 ^ 59)
    (ezl : RE (val zl) ζ) (hwh0 : val wh = 0 ∨ 1 / 2 ^ 81 ≤ |val wh|)
    (dth : hi wh 27 * d64 (wC1a W) = th) (dwd : wh - hi wh 27 = wd)
    (dt1 : wd * d64 (wC1a W) = t1)
    (dw2 : wh * wh = w2) (dm3 : wh * d64 W.wC3 = m3) (da1 : m3 + d64 W.wC2h = a1)
    (dm5 : wh * d64 W.wC5 = m5) (da2 : m5 + d64 W.wC4 = a2)
    (dm7 : wh * d64 W.wC7 = m7) (da3 : m7 + d64 W.wC6 = a3)
    (dn1 : w2 * a3 = n1) (dbq : n1 + a2 = bq) (dn2 : w2 * bq = n2) (dq : n2 + a1 = q)
    (dm0 : wh * d64 (wC1b W) = m0) (dm : zl * d64 W.wC1h = m) (df : m0 + m = f)
    (dg : zl + zl = g) (dg2 : wh + g = g2) (dm1 : wh * g2 = m1) (db : m1 * q = b)
    (dlo : f + b = lo) (dh : s0 + th = h) (de : (s0 - h) + th = e) (df1 : e + t1 = f1)
    (df2 : f1 + lo = f2) (dl : f2 + ll = l) :
    Fin64 h ∧ Fin64 l ∧
      |val th| ≤ 29 / 20 * (|val z * val r - 1| + |ζ|) + 1 / 2 ^ 200 ∧
      |val h + val l - (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
        1 / 2 ^ 55 * |val z * val r - 1| + |ζ| / 2 ^ 48 + |val s0 + val th| / 2 ^ 104 +
          |val ll| / 2 ^ 52 + 1 / 2 ^ 188 ∧
      |val l| ≤ |val s0 + val th| / 2 ^ 52 + 1 / 256 * |val z * val r - 1| +
        7 * |ζ| + 2 * |val ll| + 1 / 2 ^ 180 ∧
      (val wh = 0 → val zl = 0 → val h = val s0 ∧ val l = val ll) := by
  obtain ⟨hc1h0, hc1h, hc1l, -, hc2h, -, hc3, hc4, hc5, hc6, hc7, -, -⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1h, d1l⟩, d2h⟩, -⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, -⟩, -⟩ := hdec
  obtain ⟨f1h, v1h⟩ := F64.of_decodes d1h
  obtain ⟨f1l, v1l⟩ := F64.of_decodes d1l
  obtain ⟨f2h, v2h⟩ := F64.of_decodes d2h
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  obtain ⟨f4, v4⟩ := F64.of_decodes d4
  obtain ⟨f5, v5⟩ := F64.of_decodes d5
  obtain ⟨f6, v6⟩ := F64.of_decodes d6
  obtain ⟨f7, v7⟩ := F64.of_decodes d7
  have r1h0 : (1 : ℝ) ≤ c1h := by exact_mod_cast hc1h0
  have r1h : (c1h : ℝ) ≤ 1443 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1h; push_cast at this; exact this
  have r1l := cast_abs_le' hc1l
  have r2h := cast_abs_le' hc2h
  have r3 := cast_abs_le' hc3
  have r4 := cast_abs_le' hc4
  have r5 := cast_abs_le' hc5
  have r6 := cast_abs_le' hc6
  have r7 := cast_abs_le' hc7
  push_cast at r1l r2h r3 r4 r5 r6 r7
  have b1h : |val (d64 W.wC1h)| ≤ 1443 / 1000 := by
    rw [v1h, abs_of_pos (by linarith)]; exact r1h
  have b1l : |val (d64 W.wC1l)| ≤ 1 / 2 ^ 54 := by rw [v1l]; exact r1l
  have b2h : |val (d64 W.wC2h)| ≤ 3 / 4 := by rw [v2h]; exact r2h
  have b3 : |val (d64 W.wC3)| ≤ 1 / 2 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 2 := by rw [v4]; exact r4
  have b5 : |val (d64 W.wC5)| ≤ 1 / 2 := by rw [v5]; exact r5
  have b6 : |val (d64 W.wC6)| ≤ 1 / 2 := by rw [v6]; exact r6
  have b7 : |val (d64 W.wC7)| ≤ 1 / 2 := by rw [v7]; exact r7
  -- `c1 = hi(C1h, 30)`, `cl = RN((C1h - c1) + C1l)`
  obtain ⟨fc1, ⟨Mc, ec, hMce, hMc⟩, hc1lo, hc1hi', fcl', rcl, bcl, hK⟩ :=
    l64n_c1 (W := W) f1h f1l (by rw [v1h]; exact r1h0) (by rw [v1h]; exact r1h) b1l
  set c1 := d64 (wC1a W) with hc1d
  -- `wh`, `zl`
  have hwhb : |val wh| ≤ 1 / 255 := by
    have e : val wh = (val z * val r - 1) - ζ := by linarith only [hw]
    rw [e]; have := abs_sub (val z * val r - 1) ζ; linarith only [this, hwb, hζ]
  have hwp1 : |val wh| ≤ 1 := hwhb.trans (by norm_num)
  obtain ⟨-, bzl⟩ := fk_err ezl (le_refl |ζ|)
  have hzl1 : |val zl| ≤ 1 := by linarith only [bzl, hζ]
  -- `th + t1 = wh·c1`
  obtain ⟨fth, ft1, vtt, bth, bt1, hth0⟩ :=
    l64n_th fwh fc1 hwh0 (hwp1.trans (by norm_num)) hMce hMc hc1lo hc1hi'
  rw [dth] at fth vtt bth hth0
  rw [dwd, dt1] at ft1 vtt bt1
  have hthb : |val th| ≤ 1 := by linarith only [bth, hwhb]
  have ht1b : |val t1| ≤ 1 := by linarith only [bt1, hwhb]
  -- Estrin's scheme
  obtain ⟨fq, hqe, hqb⟩ := l64n_estrin fwh f2h f3 f4 f5 f6 f7 hwhb b2h b3 b4 b5 b6 b7 dw2 dm3 da1
    dm5 da2 dm7 da3 dn1 dbq dn2 dq
  -- `lo`
  obtain ⟨fm0, em0, am0⟩ :=
    rn_mul fwh fcl' hwp1 (bcl.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1)) (by norm_num)
  have vm0' := mul_val fm0
  rw [dm0] at fm0 em0 am0 vm0'
  obtain ⟨fm, em, am⟩ := rn_mul fzl f1h hzl1 b1h (by norm_num)
  have vm' := mul_val fm
  rw [dm] at fm em am vm'
  obtain ⟨ff, ef, af⟩ := rn_add fm0 fm am0 am (by norm_num)
  have vf' := add_val ff
  rw [df] at ff ef af vf'
  have fg : Fin64 (zl + zl) := add_fin fzl fzl
    ((abs_add_le _ _).trans (by linarith [show (1 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]))
  have vg : val (zl + zl) = val zl + val zl := by
    refine add_exact fg ?_
    obtain ⟨m, e, hm, hm1, he⟩ := onGrid_val fzl
    refine ⟨m, e + 1, ?_, hm1, by omega⟩
    rw [hm, zpow_add₀ (by norm_num)]; ring
  rw [dg] at fg vg
  have hgb : |val g| ≤ 2 := by
    rw [vg]; have := abs_add_le (val zl) (val zl); linarith only [this, hzl1]
  obtain ⟨fg2, eg2, ag2⟩ := rn_add fwh fg hwp1 hgb (by norm_num)
  have vg2' := add_val fg2
  rw [dg2, vg] at eg2
  rw [dg2] at fg2 ag2 vg2'
  obtain ⟨fm1, em1, am1⟩ := rn_mul fwh fg2 hwp1 ag2 (by norm_num)
  have vm1' := mul_val fm1
  rw [dm1] at fm1 em1 am1 vm1'
  obtain ⟨fb, eb, ab⟩ := rn_mul fm1 fq am1 hqb (by norm_num)
  have vb' := mul_val fb
  rw [db] at fb eb ab vb'
  obtain ⟨flo, elo, alo⟩ := rn_add ff fb af ab (by norm_num)
  have vlo' := add_val flo
  rw [dlo] at flo elo alo vlo'
  obtain ⟨hloe, hlob⟩ := l64n_lo hwhb hqb b1h hK ezl rcl (weaken_η em0) (weaken_η em) (weaken_η ef)
    (weaken_η eg2) (weaken_η em1) (weaken_η eb) (weaken_η elo)
  -- `h + e = s0 + th`
  obtain ⟨fh, fe, vhe⟩ := l64_f2s fs0 fth hsg hsb hthb (hth0.imp_right (le_trans (by norm_num)))
  have vh := add_val fh
  rw [dh] at fh fe vhe vh
  rw [de] at fe vhe
  have eh := re_of vh
  have heb : |val e| ≤ 1 := by
    obtain ⟨e', -⟩ := fk_err eh ((abs_add_le _ _).trans (add_le_add hsb hthb))
    rw [show val e = -(val h - (val s0 + val th)) by linarith only [vhe], abs_neg]
    linarith only [e']
  -- `l`
  obtain ⟨ff1, ef1, af1⟩ := rn_add fe ft1 heb ht1b (by norm_num)
  have vf1 := add_val ff1
  rw [df1] at ff1 ef1 af1 vf1
  obtain ⟨ff2, ef2, af2⟩ := rn_add ff1 flo af1 alo (by norm_num)
  have vf2 := add_val ff2
  rw [df2] at ff2 ef2 af2 vf2
  obtain ⟨fl, el, -⟩ := rn_add ff2 fll af2 (hll.trans (by norm_num : (1 : ℝ) / 2 ^ 43 ≤ 1))
    (by norm_num)
  have vl := add_val fl
  rw [dl] at fl el vl
  -- the polynomial against `log2`
  have hwr : |val wh + ζ| ≤ 1 / 256 := by rw [hw]; exact hwb
  have hA := l64Approx7 (cs := [c1h + c1l, c2h, c3, c4, c5, c6, c7]) rfl hP hwr
  simp only [List.map_cons, List.map_nil, hornR, Rat.cast_add, mul_zero, add_zero] at hA
  rw [← v1h, ← v1l, ← v2h, ← v3, ← v4, ← v5, ← v6, ← v7] at hA
  have hC : ∀ c ∈ [val (d64 W.wC3), val (d64 W.wC4), val (d64 W.wC5), val (d64 W.wC6),
      val (d64 W.wC7)], |c| ≤ 1 / 2 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;> rw [h]
    exacts [b3, b4, b5, b6, b7]
  have hR2 := hornR_le (hwr.trans (by norm_num)) _ hC
  have hRR := hornR_lip (hwhb.trans (by norm_num)) (hwr.trans (by norm_num)) _ hC
  simp only [hornR, mul_zero, add_zero] at hR2 hRR
  rw [show val wh - (val wh + ζ) = -ζ by ring, abs_neg] at hRR
  obtain ⟨E1, E2, E3⟩ := l64n_err (c1 := val c1) (c2 := val (d64 W.wC1h) - val c1) hwhb
    (hζ.trans (by norm_num)) hwr b1l b2h (by ring) hR2 hRR hqe hloe hlob vtt bth bt1 vhe eh
    (weaken_η ef1) (weaken_η ef2) (weaken_η el) hA le_rfl
  rw [hw, show 1 + (val z * val r - 1) = val z * val r by ring] at E1
  rw [hw] at E2 E3
  refine ⟨fh, fl, E3, E1, E2, ?_⟩
  -- `wh = zl = 0`: every rounding is exact
  intro hwh00 hzl00
  have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  have vth0 : val th = 0 := by
    have := bth; rw [hwh00, abs_zero, mul_zero] at this; exact abs_nonpos_iff.1 this
  have vt10 : val t1 = 0 := by
    have := bt1; rw [hwh00, abs_zero, mul_zero] at this; exact abs_nonpos_iff.1 this
  have vh0 : val h = val s0 := by rw [vh, vth0, add_zero, roundAt_of_onGrid (onGrid_val fs0)]
  have ve0 : val e = 0 := by linarith only [vhe, vh0, vth0]
  have vm00 : val m0 = 0 := by rw [vm0', hwh00, zero_mul, g0]
  have vm0 : val m = 0 := by rw [vm', hzl00, zero_mul, g0]
  have vf0 : val f = 0 := by rw [vf', vm00, vm0, add_zero, g0]
  have vg20 : val g2 = 0 := by rw [vg2', hwh00, vg, hzl00, add_zero, add_zero, g0]
  have vm10 : val m1 = 0 := by rw [vm1', hwh00, zero_mul, g0]
  have vb0 : val b = 0 := by rw [vb', vm10, zero_mul, g0]
  have vlo0 : val lo = 0 := by rw [vlo', vf0, vb0, add_zero, g0]
  have vf10 : val f1 = 0 := by rw [vf1, ve0, vt10, add_zero, g0]
  have vf20 : val f2 = 0 := by rw [vf2, vf10, vlo0, add_zero, g0]
  exact ⟨vh0, by rw [vl, vf20, zero_add, roundAt_of_onGrid (onGrid_val fll)]⟩

/-- **The body** meets the kernel's obligation, with `c = 2^-55` and `L = 1/256`. -/
theorem l64nBody_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    L64BodyOK (l64nBody W) (1 / 2 ^ 55) (1 / 256) := by
  intro z r s0 ll fz fr fs0 fll hz7 hz15 hr0 hnr hwb hsg hsb hll
  obtain ⟨fwh, fzl, ζ, hw, hζ, ezl, hζ1, hwh0, h11⟩ := l64n_red fz fr hz7 hz15 hr0 hnr hwb
  obtain ⟨fh, fl, E3, E1, E2, Ez⟩ := l64nCore hI hP fs0 fll hwb hsg hsb hll fwh fzl hw hζ ezl hwh0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl
  exact ⟨fh, fl, ζ, _, hζ.trans (by norm_num), hζ1, E3, E1, E2,
    fun hz hr => Ez (h11 hz hr).1 (h11 hz hr).2⟩

end Mathri.Log2
