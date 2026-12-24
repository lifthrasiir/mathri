/-
**The kernel of `mathri_cbrtf_cr` with FMA in any rounding mode**: on a normal `x`, `y` is finite and
within `3·2^-40·|∛x|` of `∛x` (`d3_err`). Nearly all of it is the error of the cubic
(`D3Data.poly_cube`); the roundings of the cubic are below `2^-50` (`d3Poly_err`).
-/
module

public import Mathri.Cbrt.F32.CR.D3Word
public import Mathri.Real.Cbrt
import Mathri.Cbrt.F32.Ker
import Mathri.Cbrt.Err
import Mathri.F64.Err
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

section
variable (m : Mode) {a b c : Binary64} {A B C ea eb ec MA MB MC : ℝ}

/-- One FMA: error and magnitude bounds in, an error bound out. -/
private theorem fmaE (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) (ha : |val a - A| ≤ ea)
    (hb : |val b - B| ≤ eb) (hc : |val c - C| ≤ ec) (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hC : |C| ≤ MC)
    (hs : (MA + ea) * (MB + eb) + (MC + ec) ≤ 2 ^ 64) :
    Fin64 (fma64M m a b c) ∧ |val (fma64M m a b c) - (A * B + C)| ≤
      MA * eb + MB * ea + ea * eb + ec + 1 / 2 ^ 52 * ((MA + ea) * (MB + eb) + (MC + ec)) +
        1 / 2 ^ 1000 := by
  have ea0 : 0 ≤ ea := (abs_nonneg _).trans ha
  have eb0 : 0 ≤ eb := (abs_nonneg _).trans hb
  have hMA : 0 ≤ MA := (abs_nonneg _).trans hA
  have hMB : 0 ≤ MB := (abs_nonneg _).trans hB
  have ha' : |val a| ≤ MA + ea := (abs_le_of_sub ha).trans (by linarith only [hA])
  have hb' : |val b| ≤ MB + eb := (abs_le_of_sub hb).trans (by linarith only [hB])
  have hc' : |val c| ≤ MC + ec := (abs_le_of_sub hc).trans (by linarith only [hC])
  obtain ⟨f, e, -⟩ := rm_fma m fa fb fc ha' hb' hc' hs
  refine ⟨f, ?_⟩
  have hp : |val a * val b + val c| ≤ (MA + ea) * (MB + eb) + (MC + ec) :=
    (abs_add_le _ _).trans (add_le_add (pm ha' hb') hc')
  have hd : |val a * val b + val c - (A * B + C)| ≤ MA * eb + MB * ea + ea * eb + ec := by
    rw [show val a * val b + val c - (A * B + C) = A * (val b - B) + B * (val a - A) +
      (val a - A) * (val b - B) + (val c - C) by ring]
    refine (abs_add4 _ _ _ _).trans ?_
    exact add_le_add (add_le_add (add_le_add (pm hA hb) (pm hB ha)) (pm ha hb)) hc
  have u0 : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have h0 : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  rw [u0] at e
  have h2 := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have := abs_sub_le (val (fma64M m a b c)) (val a * val b + val c) (A * B + C)
  linarith only [this, e, hd, h2, h0]

end

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) :
    Fin64 (f64w w) ∧ |val (f64w w) - (q : ℝ)| ≤ 0 := by
  obtain ⟨f, v⟩ := cbQ_spec h
  exact ⟨f, by rw [v, sub_self, abs_zero]⟩

private theorem abs_q (q : ℚ) (B : ℚ) (h : |q| ≤ B) : |(q : ℝ)| ≤ (B : ℝ) := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

/-- **The cubic in any mode.** -/
theorem d3Poly_err (m : Mode) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 200) :
    Fin64 (d3Poly m t) ∧ |val (d3Poly m t) - D3Data.poly (val t)| ≤ 1 / 2 ^ 50 := by
  obtain ⟨f0, e0⟩ := coef D3Data.d0_q
  obtain ⟨f1, e1⟩ := coef D3Data.d1_q
  obtain ⟨f2, e2⟩ := coef D3Data.d2_q
  obtain ⟨f3, e3⟩ := coef D3Data.d3_q
  have b0 := abs_q D3Data.qD0 (1 / 1000) (by unfold D3Data.qD0; norm_num [abs_le])
  have b1 := abs_q D3Data.qD1 (1 / 2) (by unfold D3Data.qD1; norm_num [abs_le])
  have b2 := abs_q D3Data.qD2 (1 / 8) (by unfold D3Data.qD2; norm_num [abs_le])
  have b3 := abs_q D3Data.qD3 (1 / 16) (by unfold D3Data.qD3; norm_num [abs_le])
  push_cast at b0 b1 b2 b3
  have et : |val t - val t| ≤ 0 := by rw [sub_self, abs_zero]
  set T := val t
  obtain ⟨g2, h2⟩ := mulE m ft ft et et ht ht (by norm_num)
  replace h2 : |val (mul64M m t t) - T * T| ≤ 1 / 2 ^ 60 := h2.trans (by norm_num [u, η])
  have k2 : |T * T| ≤ 1 / 200 * (1 / 200) := pm ht ht
  obtain ⟨g3, h3⟩ := fmaE m f3 ft f2 e3 et e2 b3 ht b2 (by norm_num)
  replace h3 : |val (fma64M m (f64w D3Data.wD3) t (f64w D3Data.wD2)) - (D3Data.qD3 * T + D3Data.qD2)| ≤
    1 / 2 ^ 52 := h3.trans (by norm_num)
  have k3 : |(D3Data.qD3 : ℝ) * T + D3Data.qD2| ≤ 1 / 4 :=
    (abs_add_le _ _).trans ((add_le_add (pm b3 ht) b2).trans (by norm_num))
  obtain ⟨g4, h4⟩ := fmaE m f1 ft f0 e1 et e0 b1 ht b0 (by norm_num)
  replace h4 : |val (fma64M m (f64w D3Data.wD1) t (f64w D3Data.wD0)) - (D3Data.qD1 * T + D3Data.qD0)| ≤
    1 / 2 ^ 55 := h4.trans (by norm_num)
  have k4 : |(D3Data.qD1 : ℝ) * T + D3Data.qD0| ≤ 1 / 200 :=
    (abs_add_le _ _).trans ((add_le_add (pm b1 ht) b0).trans (by norm_num))
  obtain ⟨g5, h5⟩ := fmaE m g2 g3 g4 h2 h3 h4 k2 k3 k4 (by norm_num)
  refine ⟨g5, ?_⟩
  rw [show D3Data.poly T = T * T * (D3Data.qD3 * T + D3Data.qD2) + (D3Data.qD1 * T + D3Data.qD0) by
    unfold D3Data.poly; ring]
  exact h5.trans (by norm_num)

/-- **`t = M·R[j] - 1`** by one FMA. -/
private theorem d3t_err (m : Mode) {sg r : Binary64} (fs : Fin64 sg) (fr : Fin64 r) {j : ℕ}
    (hR : CbR (val r) j) (h1 : 1 + (j : ℝ) / 128 ≤ val sg) (h2 : val sg ≤ 1 + ((j : ℝ) + 1) / 128)
    (hs2 : val sg ≤ 2) :
    Fin64 (fma64M m sg r (f64w wNeg1)) ∧
    |val (fma64M m sg r (f64w wNeg1)) - (val sg * val r - 1)| ≤ 1 / 2 ^ 59 := by
  have hn := mr_near hR h1 h2
  have hj : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
  obtain ⟨fo, vo⟩ := of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)
  have vo' : val (f64w wNeg1) = -1 := by rw [vo]; norm_num
  obtain ⟨f, e, -⟩ := rm_fma m fs fr fo (A := 2) (B := 1) (C := 1)
    (abs_le.2 ⟨by linarith only [h1, hj], hs2⟩)
    (abs_le.2 ⟨by linarith only [hR.r1], hR.r2⟩) (by rw [vo']; norm_num) (by norm_num)
  rw [vo', ← sub_eq_add_neg] at e
  refine ⟨f, e.trans ?_⟩
  have := mul_le_mul_of_nonneg_left hn (by norm_num [u] : (0 : ℝ) ≤ 2 * u)
  refine (add_le_add_left this _).trans ?_
  norm_num [u, η]

/-- `(G(1 + P))³` against `c·M`. -/
private theorem cube_rel3 {G Q M r c : ℝ} (hG0 : 0 ≤ G) (hM0 : 0 ≤ M) (hc : 0 ≤ c)
    (hMr : 1 - 299 / 65536 ≤ M * r) (hQ : |Q ^ 3 - M * r| ≤ 746 / 100 / 2 ^ 40)
    (gu : G ^ 3 * r ≤ c * (1 + 1 / 2 ^ 53) ^ 3) (gl : c * (1 - 1 / 2 ^ 53) ^ 3 ≤ G ^ 3 * r) :
    |(G * Q) ^ 3 - c * M| ≤ 750 / 100 / 2 ^ 40 * (c * M) := by
  have k1 : (1 + 1 / 2 ^ 53 : ℝ) ^ 3 ≤ 1 + 301 / 100 / 2 ^ 53 := by norm_num
  have k2 : 1 - 3 / 2 ^ 53 ≤ (1 - 1 / 2 ^ 53 : ℝ) ^ 3 := by norm_num
  have gu' : G ^ 3 * r ≤ c * (1 + 301 / 100 / 2 ^ 53) := gu.trans (mul_le_mul_of_nonneg_left k1 hc)
  have gl' : c * (1 - 3 / 2 ^ 53) ≤ G ^ 3 * r := (mul_le_mul_of_nonneg_left k2 hc).trans gl
  have hG3 : 0 ≤ G ^ 3 := by positivity
  have hX : G ^ 3 * (1 - 299 / 65536) ≤ c * M * (1 + 301 / 100 / 2 ^ 53) := by
    have a1 := mul_le_mul_of_nonneg_left hMr hG3
    have a2 := mul_le_mul_of_nonneg_right gu' hM0
    linarith only [a1, a2]
  have e1 : (G * Q) ^ 3 - c * M = G ^ 3 * (Q ^ 3 - M * r) + M * (G ^ 3 * r - c) := by ring
  have h1 : |G ^ 3 * (Q ^ 3 - M * r)| ≤ G ^ 3 * (746 / 100 / 2 ^ 40) := by
    rw [abs_mul, abs_of_nonneg hG3]; exact mul_le_mul_of_nonneg_left hQ hG3
  have h2 : |M * (G ^ 3 * r - c)| ≤ M * (c * (301 / 100 / 2 ^ 53)) := by
    rw [abs_mul, abs_of_nonneg hM0]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [abs_le]; constructor <;> linarith only [gu', gl', hc]
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have hcM : 0 ≤ c * M := mul_nonneg hc hM0
  linarith only [h1, h2, hX, hcM]

/-- From cubes to values. -/
private theorem of_cubes {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : |A ^ 3 - B ^ 3| ≤ 750 / 100 / 2 ^ 40 * B ^ 3) : |A - B| ≤ 26 / 10 / 2 ^ 40 * B := by
  have hB3 : 0 < B ^ 3 := by positivity
  have hAB : 99 / 100 * B ≤ A := by
    by_contra hlt
    have hp := pow_lt_pow_left₀ (lt_of_not_ge hlt) hA.le (by norm_num : (3 : ℕ) ≠ 0)
    rw [mul_pow] at hp
    have hl := (abs_le.1 h).1
    linarith only [hl, hB3, hp]
  have hcpos : (0 : ℝ) < 297 / 100 * B ^ 2 := by positivity
  have hcle : 297 / 100 * B ^ 2 ≤ A ^ 2 + A * B + B ^ 2 := by
    have h1 := mul_le_mul hAB hAB (by positivity) hA.le
    have h2 := mul_le_mul_of_nonneg_right hAB hB.le
    have h3 := sq_nonneg B
    linarith only [h1, h2, h3]
  refine (abs_sub_le_of_cubes hcpos hcle).trans ?_
  rw [div_le_iff₀ hcpos]
  have e : 26 / 10 / 2 ^ 40 * B * (297 / 100 * B ^ 2) = 26 * 297 / 1000 / 2 ^ 40 * B ^ 3 := by ring
  rw [e]
  linarith only [h, hB3]

/-- **`G·(1 + P)` near `∛(2^i·M)`.** -/
private theorem d3_core (m : Mode) {sg r gb : Binary64} (fs : Fin64 sg) (fr : Fin64 r)
    {i j : ℕ} (hR : CbR (val r) j) (hG : CbG (val r) (val gb) i)
    (h1 : 1 + (j : ℝ) / 128 ≤ val sg) (h2 : val sg ≤ 1 + ((j : ℝ) + 1) / 128) (hs2 : val sg ≤ 2) :
    Fin64 (d3Poly m (fma64M m sg r (f64w wNeg1))) ∧
    |val (d3Poly m (fma64M m sg r (f64w wNeg1)))| ≤ 1 / 100 ∧
    |val gb * (1 + val (d3Poly m (fma64M m sg r (f64w wNeg1)))) - cbrt (2 ^ i * val sg)| ≤
      26 / 10 / 2 ^ 40 * cbrt (2 ^ i * val sg) := by
  obtain ⟨ft, et⟩ := d3t_err m fs fr hR h1 h2 hs2
  have hMr := mr_near hR h1 h2
  set t := fma64M m sg r (f64w wNeg1)
  have hMr' := abs_le.1 hMr
  have et' := abs_le.1 et
  have t1 : -(29901 / 6553600 : ℝ) ≤ val t := by linarith only [et'.1, hMr'.1]
  have t2 : val t ≤ 29901 / 6553600 := by linarith only [et'.2, hMr'.2]
  obtain ⟨fP, eP⟩ := d3Poly_err m ft (abs_le.2 ⟨by linarith only [t1], by linarith only [t2]⟩)
  have hc := D3Data.poly_cube t1 t2
  set P := val (d3Poly m t)
  set p := D3Data.poly (val t)
  -- `p` is small: its cube is
  have hp : |p| ≤ 9 / 1000 := by
    have hc' := abs_le.1 hc
    rw [abs_le]
    constructor
    · by_contra hlt
      have hlt := not_le.1 hlt
      by_cases h0 : 0 ≤ 1 + p
      · have := pow_le_pow_left₀ h0 (by linarith only [hlt] : 1 + p ≤ 991 / 1000) 3
        norm_num at this; linarith only [this, hc'.1, t1]
      · have : (1 + p) ^ 3 ≤ 0 := by
          have h3 := mul_nonneg (mul_self_nonneg (1 + p)) (neg_nonneg.2 (not_le.1 h0).le)
          linarith only [h3, show (1 + p) ^ 3 = -((1 + p) * (1 + p) * -(1 + p)) by ring]
        linarith only [this, hc'.1, t1]
    · by_contra hlt
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1009 / 1000)
        (by linarith only [not_le.1 hlt] : 1009 / 1000 ≤ 1 + p) 3
      norm_num at this; linarith only [this, hc'.2, t2]
  have hP : |P| ≤ 1 / 100 := by
    have := abs_le_of_sub eP; linarith only [this, hp]
  refine ⟨fP, hP, ?_⟩
  have hP' := abs_le.1 hP
  have hp' := abs_le.1 hp
  -- `(1 + P)³` near `M·r`
  have hQ : |(1 + P) ^ 3 - val sg * val r| ≤ 746 / 100 / 2 ^ 40 := by
    have e1 : |(1 + P) ^ 3 - (1 + p) ^ 3| ≤ 1 / 2 ^ 50 * 4 := by
      rw [show (1 + P) ^ 3 - (1 + p) ^ 3 = (P - p) * ((1 + P) ^ 2 + (1 + P) * (1 + p) + (1 + p) ^ 2) by
        ring]
      refine pm eP ?_
      rw [abs_le]; constructor <;> nlinarith only [hP'.1, hP'.2, hp'.1, hp'.2]
    have e2 := abs_sub_le ((1 + P) ^ 3) ((1 + p) ^ 3) (val sg * val r)
    have e3 := abs_sub_le ((1 + p) ^ 3) (1 + val t) (val sg * val r)
    rw [show 1 + val t - val sg * val r = val t - (val sg * val r - 1) by ring] at e3
    linarith only [e1, e2, e3, hc, et]
  have hj : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
  have M0 : 0 < val sg := by linarith only [h1, hj]
  have c0 : (0 : ℝ) < 2 ^ i := by positivity
  have hcube := cube_rel3 hG.g0.le M0.le c0.le (by linarith only [hMr'.1]) hQ hG.gu hG.gl
  have hB3 : cbrt (2 ^ i * val sg) ^ 3 = 2 ^ i * val sg := cbrt_pow3 _
  rw [← hB3] at hcube
  exact of_cubes (mul_pos hG.g0 (by linarith only [hP'.1])) (cbrt_pos (mul_pos c0 M0)) hcube

/-- The last FMA and the triangle. -/
private theorem last3 {y T A B K σ : ℝ} (hσ : |σ| = 1) (hK : 2 ^ (-50 : ℤ) ≤ K) (hB : 1 ≤ B)
    (hA0 : 0 ≤ A) (hT : T = σ * (K * B))
    (hy : |y - σ * (K * A)| ≤ 2 * u * |σ * (K * A)| + 2 * η)
    (hAB : |A - B| ≤ 26 / 10 / 2 ^ 40 * B) : |y - T| ≤ 3 / 2 ^ 40 * |T| := by
  have hK0 : 0 < K := lt_of_lt_of_le (two_zpow_pos _) hK
  have hZ : |T| = K * B := by rw [hT, abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
  rw [hZ]
  have h1 : |σ * (K * A)| = K * A := by rw [abs_mul, hσ, one_mul, abs_of_nonneg (by positivity)]
  rw [h1] at hy
  have h2 : |σ * (K * A) - T| = K * |A - B| := by
    rw [hT, ← mul_sub, ← mul_sub, abs_mul, hσ, one_mul, abs_mul, abs_of_pos hK0]
  have h3 : K * |A - B| ≤ K * (26 / 10 / 2 ^ 40 * B) := mul_le_mul_of_nonneg_left hAB hK0.le
  have hA : K * A ≤ K * B * (1 + 26 / 10 / 2 ^ 40) := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hAB).2 hK0.le
    linarith only [this]
  have hKB : 2 ^ (-50 : ℤ) ≤ K * B := by
    have := mul_le_mul_of_nonneg_left hB hK0.le
    linarith only [this, hK]
  have hη : 2 * η ≤ 1 / 2 ^ 53 * 2 ^ (-50 : ℤ) := by norm_num [η]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at hy
  have hKB0 : 0 ≤ K * B := by positivity
  have := abs_sub_le y (σ * (K * A)) T
  rw [h2] at this
  generalize (2 : ℝ) ^ (-50 : ℤ) = p at hKB hη
  linarith only [this, hy, h3, hA, hKB, hη, hKB0]

/-- **The kernel's error**, on the binary64 word of `x`. -/
theorem d3_err (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    Fin64 (uY m (bits32 x)) ∧
      |val (uY m (bits32 x)) - cbrt (Mathri.F32.val x)| ≤ 3 / 2 ^ 40 * |cbrt (Mathri.F32.val x)| := by
  have h0 : Mathri.F32.val x ≠ 0 := (Mathri.F32.val_word_sign x hx).2.2.1 (by omega)
  have hfin := (Mathri.F32.fin_iff_word x).1 hx
  obtain ⟨w1, w2, w3⟩ := d3_words (Mathri.F32.bits32_lt x) h1 (by omega) (ext_word m hx h1)
  unfold uY
  rw [w1, w2, w3]
  clear w1 w2 w3
  obtain ⟨hw, hE1, hE2, -, hv⟩ := dec m hx h0
  set w := ExecFloat.Binary.toNatBits (extM m x)
  obtain ⟨hRl, hGl, ht⟩ := cbTabOK_spec Data.tabOK
  set E := w % 2 ^ 63 / 2 ^ 52 with hEd
  set j := w % 2 ^ 52 / 2 ^ 45 with hjd
  have hj : j < 128 := by omega
  obtain ⟨fr, hR, hti⟩ := ht j hj
  set i := (E - 573) % 3 with hid
  obtain ⟨hgE, fg, hG⟩ := hti i (by omega)
  set q := (E - 573) / 3 with hqd
  have hq1 : 100 ≤ q := by omega
  have hq2 : q ≤ 192 := by omega
  rw [cbR_eq hw hRl, cbScale_eq hw hE1 hE2 hGl hgE]
  obtain ⟨fs, vs⟩ := cbSig_spec hw
  have hM1 : 1 + (j : ℝ) / 128 ≤ val (cbSig (BitVec.ofNat 64 w)) := by
    have h : ((2 ^ 52 + j * 2 ^ 45 : ℕ) : ℝ) ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + j * 2 ^ 45 ≤ 2 ^ 52 + w % 2 ^ 52)
    rw [vs, le_div_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  have hM2 : val (cbSig (BitVec.ofNat 64 w)) ≤ 1 + ((j : ℝ) + 1) / 128 := by
    have h : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) ≤ ((2 ^ 52 + (j + 1) * 2 ^ 45 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + w % 2 ^ 52 ≤ 2 ^ 52 + (j + 1) * 2 ^ 45)
    rw [vs, div_le_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  have hM3 : val (cbSig (BitVec.ofNat 64 w)) ≤ 2 := by
    have : ((j : ℝ) + 1) ≤ 128 := by exact_mod_cast hj
    linarith only [hM2, this]
  obtain ⟨fP, bP, hcore⟩ := d3_core m fs fr hR hG hM1 hM2 hM3
  set gw := (Data.G.getD (128 * i + j) 0).toNat
  have hs : (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 ∨ (if w < 2 ^ 63 then 0 else 2 ^ 63) = 2 ^ 63 := by
    split_ifs
    exacts [.inl rfl, .inr rfl]
  obtain ⟨fsc, vsc⟩ := scale_val (s := if w < 2 ^ 63 then 0 else 2 ^ 63) hgE hq1 hq2 hs
  have hσ : (if (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 then (1 : ℝ) else -1) =
      if w < 2 ^ 63 then 1 else -1 := by
    by_cases h : w < 2 ^ 63
    · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right (by norm_num), ite_eq_right h]
  rw [hσ, ← (g_val hgE).2] at vsc
  set σ : ℝ := if w < 2 ^ 63 then 1 else -1
  set sc := (ExecFloat.Binary.ofNatBits (gw + q * 2 ^ 52 - 150 * 2 ^ 52 + if w < 2 ^ 63 then 0 else 2 ^ 63) :
    Binary64)
  unfold d3Y
  set Pc := d3Poly m (fma64M m (cbSig (BitVec.ofNat 64 w))
    (ExecFloat.Binary.ofNatBits (Data.R.getD j 0).toNat) (f64w wNeg1))
  set G := val (ExecFloat.Binary.ofNatBits gw : Binary64)
  set M := val (cbSig (BitVec.ofNat 64 w))
  set K : ℝ := 2 ^ ((q : ℤ) - 150)
  have hK : 2 ^ (-50 : ℤ) ≤ K := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hK2 : K ≤ 2 ^ 42 := by
    rw [show (2 : ℝ) ^ 42 = 2 ^ (42 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hK0 : 0 < K := (two_zpow_pos _).trans_le hK
  have hσ1 : |σ| = 1 := abs_sgn _
  have hsc : |val sc| ≤ 2 ^ 43 := by
    rw [vsc, abs_mul, hσ1, one_mul, abs_of_nonneg (mul_nonneg hG.g0.le hK0.le)]
    have := mul_le_mul hG.g2 hK2 hK0.le (by norm_num)
    linarith only [this]
  obtain ⟨fy, ey, -⟩ := rm_fma m fsc fP fsc hsc bP hsc (by norm_num)
  refine ⟨fy, ?_⟩
  have hscP : val sc * val Pc + val sc = σ * (K * (G * (1 + val Pc))) := by rw [vsc]; ring
  rw [hscP] at ey
  have hT : cbrt (Mathri.F32.val x) = σ * (K * cbrt (2 ^ i * M)) := by
    rw [hv, wordAbs_split3 hE1, ← vs, cbrt_sgn, cbrt_mul, cbrt_two_zpow_three]
    ring
  have hB : 1 ≤ cbrt (2 ^ i * M) := by
    have h1 : cbrt 1 = 1 := cbrt_eq_of_pow3 (by norm_num)
    rw [← h1]
    refine cbrt_le_cbrt ?_
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hj0 : (0 : ℝ) ≤ j / 128 := by positivity
    have hM : 1 ≤ M := le_trans (by linarith only [hj0]) hM1
    nlinarith only [this, hM]
  exact last3 hσ1 hK hB (mul_nonneg hG.g0.le (by linarith only [(abs_le.1 bP).1])) hT ey hcore

end Mathri.Cbrt.F32
