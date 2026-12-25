/-
The kernel of the first stage of the correctly rounded binary64 `tan` and `tanpi`: the quotient of two
rows of the table on the same polynomials, started before the rows are ready. With a row
`sh + sl ≈ sin a`, `ch + cl ≈ cos a`, the reduced argument `rh + rl` and its rounding `r`:

    (s, sl') = the kernel of `sin` at the row;  (c, cl') = the same at the row turned by a quarter
    sA ≈ sin X, cA ≈ cos X, to about 2^-34 (`tqApx`)
    q0 = sA/cA;  inv = fma(q0, sA, cA)      1/c = c + s·(s/c), as s² + c² = 1
    rr = fma(-q0, c, s) + fma(-q0, cl', sl')

`tan X` is `q0 + rr·inv` within `292·2^-69`, relatively (`tqQ_spec`), and one `fma` rounds it.
-/
module

public import Mathri.Tan.F64.CR.QuickReal
public import Mathri.Sin.F64.CR.QuickKernel
public import Mathri.Sin.F64.CR.Quick
import Mathri.Tan.F64.CR.QuickQuot

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

def wtA3 : Nat := 0xbfc5554c9dd2dc4b
def wtE : Nat := 0x3c24000000000000

private theorem tq_consts :
    Fin64 (ExecFloat.Binary.ofNatBits wtA3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wtA3 : Binary64) = (tqA3 : ℝ) :=
  of_decodes (by decide +kernel)

/-- One row in few operations: `C·sin ρ + S·cos ρ` to about `2^-34`. -/
def tqApx (S C r : Binary64) : Binary64 :=
  let z := r * r
  let r3 := r * z
  let q1 := ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wqC4) (ExecFloat.Binary.ofNatBits wNH)
  let v1 := ExecFloat.Binary.fma r3 (ExecFloat.Binary.ofNatBits wtA3) r
  ExecFloat.Binary.fma C v1 (ExecFloat.Binary.fma (S * z) q1 S)

/-- The quotient of a row: `(q0, rr, inv)`. -/
def tqQ (sh sl ch cl rh rl r : Binary64) : Binary64 × Binary64 × Binary64 :=
  let vc := qkPoly r rl
  let s := qkSide sh sl ch cl rh vc.1 vc.2
  let c := qkSide ch cl (-sh) (-sl) rh vc.1 vc.2
  let sA := tqApx sh ch r
  let cA := tqApx ch (-sh) r
  let q0 := sA / cA
  (q0, ExecFloat.Binary.fma (-q0) c.1 s.1 + ExecFloat.Binary.fma (-q0) c.2 s.2,
    ExecFloat.Binary.fma q0 sA cA)

theorem tqApx_spec {S C r : Binary64} {Sr Cr ρ : ℝ} (fS : Fin64 S) (fC : Fin64 C) (fr : Fin64 r)
    (hS : |val S| ≤ 1) (hC : |val C| ≤ 1) (hSr : |val S - Sr| ≤ 1 / 2 ^ 51 * |Sr|)
    (hCr : |val C - Cr| ≤ 1 / 2 ^ 51) (hρ1 : |ρ| ≤ 1 / 81)
    (hr : |val r - ρ| ≤ 3 / 2 * (1 / 9007199254740992) * |ρ| + 1 / 2 ^ 190) :
    Fin64 (tqApx S C r) ∧ |val (tqApx S C r) - (Sr * Real.cos ρ + Cr * Real.sin ρ)| ≤
      5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |Sr| + 1 / 2 ^ 180 := by
  obtain ⟨fA, vA⟩ := tq_consts
  obtain ⟨⟨fC4, vC4⟩, -⟩ := qk_coeffs
  obtain ⟨-, -, -, -, ⟨fNH, vNH⟩⟩ := d1PHF_consts
  replace vNH : val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 := by rw [vNH]; norm_num
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have br : |val r| ≤ 1 := by have := abs_le_of_sub hr; linarith only [this, hρ1]
  have bA : |val (ExecFloat.Binary.ofNatBits wtA3 : Binary64)| ≤ 1 := by
    rw [vA]; unfold tqA3; push_cast; norm_num [abs_le]
  have b4 : |val (ExecFloat.Binary.ofNatBits wqC4 : Binary64)| ≤ 1 := by
    rw [vC4]; unfold qkC4; push_cast; norm_num [abs_le]
  have bN : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  obtain ⟨fz, ez, bz⟩ := rn_mul fr fr br br (by norm_num)
  obtain ⟨f3, e3, g3⟩ := rn_mul fr fz br bz (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := rn_fma fz fC4 fNH bz b4 bN (by norm_num)
  obtain ⟨fv, ev, bv⟩ := rn_fma f3 fA fr g3 bA br (by norm_num)
  obtain ⟨fg, eg, bg⟩ := rn_mul fS fz hS bz (by norm_num)
  obtain ⟨fb, eb, bb⟩ := rn_fma fg fq1 fS bg bq1 hS (by norm_num)
  obtain ⟨fR, eR, -⟩ := rn_fma fC fv fb hC bv bb (by norm_num)
  rw [vC4, vNH] at eq1; rw [vA] at ev
  exact ⟨fR, tq_apx rfl h1 hr (weaken_η ez) (weaken_η e3) (weaken_η eq1) (weaken_η ev)
    (weaken_η eg) (weaken_η eb) (weaken_η eR) hC hSr hCr⟩

private theorem big_le {v : ℝ} (h : |v| ≤ 2 ^ 70) : |v| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- One rounded division by a nonzero `b`. -/
private theorem tq_div {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (h : |val a / val b| ≤ 2 ^ 70) : Fin64 (a / b) ∧
      |val (a / b) - val a / val b| ≤ 1 / 9007199254740992 * |val a / val b| + 1 / 2 ^ 200 := by
  have hf := div_fin ha hb hb0 (big_le h)
  refine ⟨hf, ?_⟩
  rw [div_val hb hf]; exact weaken_η (roundAt_err _)

/-- What the kernel asks of a row and a reduced argument `ρ = rh + rl` near `r0`, where
`X = Kπ/128 + r0` up to the period: a weak bound of the reduction's error that holds for every
input. -/
structure TqIn (sh sl ch cl rh rl r : Binary64) (k : ℤ) (X r0 : ℝ) : Prop where
  fsh : Fin64 sh
  fsl : Fin64 sl
  fch : Fin64 ch
  fcl : Fin64 cl
  frh : Fin64 rh
  frl : Fin64 rl
  fr : Fin64 r
  rowS : SinOK (val sh) (val sl) (Real.sin (k * Real.pi / 128))
  rowC : SinOK (val ch) (val cl) (Real.cos (k * Real.pi / 128))
  tS : |val sh + val sl - Real.sin (k * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.sin (k * Real.pi / 128)|
  tC : |val ch + val cl - Real.cos (k * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.cos (k * Real.pi / 128)|
  hh : |val rh| ≤ 1 / 80
  hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|
  hρ1 : |val rh + val rl| ≤ 1 / 81
  hl : |val rl| ≤ 1 / 2
  hr : |val r - (val rh + val rl)| ≤
    3 / 2 * (1 / 9007199254740992) * |val rh + val rl| + 1 / 2 ^ 190
  hr0 : |r0| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)
  hsX : Real.sin X = Real.sin (k * Real.pi / 128 + r0)
  hcX : Real.cos X = Real.cos (k * Real.pi / 128 + r0)
  hs0 : 1 / 2 ^ 61 ≤ |Real.sin X|
  hc0 : 1 / 2 ^ 61 ≤ |Real.cos X|
  hD : |val rh + val rl - r0| ≤ 1 / 2 ^ 12 * (|Real.sin X| * |Real.cos X|)

/-- The high part of a row against its value. -/
private theorem tq_hi {a b A : ℝ} (hb : |b| ≤ 1 / 2 ^ 52 * |a|) (h : |a + b - A| ≤ 1 / 2 ^ 100 * |A|) :
    |a - A| ≤ 1 / 2 ^ 51 * |A| := by
  have h1 := abs_le_of_sub h
  have h2 : |a| ≤ |a + b| + |b| := by have := abs_sub (a + b) b; rwa [add_sub_cancel_right] at this
  rw [show a - A = (a + b - A) - b by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [h, h1, h2, hb, abs_nonneg a, abs_nonneg A]

/-- The approximations' errors, weighted by the other side. -/
private theorem tq_wt {s c S C ρ D sA cA e : ℝ} (hm0 : 1 / 2 ^ 63 ≤ |s| * |c|)
    (hW : |S| * |c| + |C| * |s| ≤ 303 / 100 * (|s| * |c|)) (h15 : |s| + |c| ≤ 3 / 2)
    (hρ : |ρ| * (|s| + |c|) ≤ 103 / 100 * (|s| * |c|)) (hD0 : 0 ≤ D) (hD : D ≤ e * (|s| * |c|))
    (hs : |sA - s| ≤ 5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |S| + 1 / 2 ^ 180 + D)
    (hc : |cA - c| ≤ 5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |C| + 1 / 2 ^ 180 + D) :
    |sA - s| * |c| + |cA - c| * |s| ≤ (53 / 10 ^ 12 + 3 / 2 * e) * (|s| * |c|) := by
  have hs0 := abs_nonneg s
  have hc0 := abs_nonneg c
  have k1 := mul_le_mul_of_nonneg_right hs hc0
  have k2 := mul_le_mul_of_nonneg_right hc hs0
  have k3 := mul_le_mul_of_nonneg_left h15 hD0
  linarith only [k1, k2, k3, hW, h15, hρ, hD, hm0]

private theorem tq_m0 {s c : ℝ} (hs0 : 1 / 2 ^ 61 ≤ |s|) (hc0 : 1 / 2 ^ 61 ≤ |c|)
    (h1le : 1 ≤ |s| + |c|) : 1 / 2 ^ 63 ≤ |s| * |c| := by
  have hsp := abs_nonneg s
  rcases le_total |s| (1 / 2) with h | h
  · have := mul_le_mul hs0 (show 1 / 2 ≤ |c| by linarith only [h, h1le]) (by norm_num) hsp
    exact le_trans (by norm_num) this
  · have := mul_le_mul h hc0 (by norm_num) hsp
    exact le_trans (by norm_num) this

private theorem tq_rho {s c ρ r0 : ℝ} (hsp : 0 < |s|) (hcp : 0 < |c|)
    (hsc : |s| + |c| ≤ 1 + |s| * |c|) (hr1 : |r0| ≤ 123 / 10000)
    (h15 : |s| + |c| ≤ 3 / 2) (hrm : 99 / 100 * |r0| ≤ |s| * |c|) (hm0 : 1 / 2 ^ 63 ≤ |s| * |c|)
    (hD : |ρ - r0| ≤ 1 / 2 ^ 12 * (|s| * |c|)) :
    |ρ| * (|s| + |c|) ≤ 103 / 100 * (|s| * |c|) := by
  have hD0 := abs_nonneg (ρ - r0)
  have k0 := abs_le_of_sub (le_refl |ρ - r0|)
  have k1 := mul_le_mul_of_nonneg_right k0 (add_nonneg hsp.le hcp.le)
  have k2 := mul_le_mul_of_nonneg_left hsc (abs_nonneg r0)
  have k3 := mul_le_mul_of_nonneg_right hr1 (mul_nonneg hsp.le hcp.le)
  have k4 := mul_le_mul_of_nonneg_left h15 hD0
  linarith only [k1, k2, k3, k4, hrm, hm0, hD]

private theorem tq_part {a b y e : ℝ} (h : |a + b - y| ≤ e) (h2 : |b| ≤ 2) (h3 : |y| ≤ 1)
    (h4 : e ≤ 1) : |a| ≤ 4 := by
  have k1 := abs_le_of_sub h
  have k2 : |a| ≤ |a + b| + |b| := by have := abs_sub (a + b) b; rwa [add_sub_cancel_right] at this
  linarith only [k1, k2, h2, h3, h4]

/-- One `fma` of the remainder. -/
private theorem tq_fma {q0 a b : Binary64} (fq : Fin64 q0) (bq : |val q0| ≤ 2 ^ 62) (fa : Fin64 a)
    (fb : Fin64 b) (ha : |val a| ≤ 4) (hb : |val b| ≤ 4) :
    Fin64 (ExecFloat.Binary.fma (-q0) a b) ∧ |val (ExecFloat.Binary.fma (-q0) a b)| ≤ 2 ^ 66 ∧
      |val (ExecFloat.Binary.fma (-q0) a b) - (val b - val q0 * val a)| ≤
        1 / 9007199254740992 * |val b - val q0 * val a| + 1 / 2 ^ 200 := by
  have k : |val b - val q0 * val a| ≤ 2 ^ 65 := by
    have := pm bq ha
    refine (abs_sub _ _).trans ?_; linarith only [this, hb]
  have e : val (-q0) * val a + val b = val b - val q0 * val a := by rw [val_neg fq]; ring
  have f := fma_fin (neg_fin fq) fa fb (by rw [e]; exact big_le (k.trans (by norm_num)))
  have he : |val (ExecFloat.Binary.fma (-q0) a b) - (val b - val q0 * val a)| ≤
      1 / 9007199254740992 * |val b - val q0 * val a| + 1 / 2 ^ 200 := by
    rw [fma_val f, e]; exact weaken_η (roundAt_err _)
  refine ⟨f, ?_, he⟩
  have := abs_le_of_sub he; linarith only [this, k]

set_option maxHeartbeats 1000000 in
/-- The kernel from its sides (`ss`, `cc`) and approximations (`sA`, `cA`) on: the quotient and the
remainder. `S`, `C`: the row; `P`, `Q`: the sine and cosine at the reduced argument `ρ = rh + rl`,
`L = rl`; `s`, `c`: those of `X`. -/
private theorem tq_core {ss1 ss2 cc1 cc2 sA cA : Binary64} {S C P Q s c L ρ r0 : ℝ}
    (fs1 : Fin64 ss1) (fs2 : Fin64 ss2) (fc1 : Fin64 cc1) (fc2 : Fin64 cc2) (fsA : Fin64 sA)
    (fcA : Fin64 cA) (hS1 : |S| ≤ 1) (hC1 : |C| ≤ 1) (hs1 : |s| ≤ 1) (hc1 : |c| ≤ 1)
    (hs0 : 1 / 2 ^ 61 ≤ |s|) (hc0 : 1 / 2 ^ 61 ≤ |c|) (hrm : 99 / 100 * |r0| ≤ |s| * |c|)
    (hW : |S| * |c| + |C| * |s| ≤ 303 / 100 * (|s| * |c|)) (hsc : |s| + |c| ≤ 1 + |s| * |c|)
    (hm1 : |s| * |c| ≤ 1 / 2) (h1le : 1 ≤ |s| + |c|) (h11 : s * s + c * c = 1) (hr1 : |r0| ≤ 123 / 10000)
    (hρ1 : |ρ| ≤ 1 / 81) (hl : |L| ≤ 1 / 2) (hD : |ρ - r0| ≤ 1 / 2 ^ 12 * (|s| * |c|))
    (hds : |P - s| ≤ |ρ - r0|) (hdc : |Q - c| ≤ |ρ - r0|)
    (hsA : |val sA - P| ≤ 5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |S| + 1 / 2 ^ 180)
    (hcA : |val cA - Q| ≤ 5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |C| + 1 / 2 ^ 180)
    (hsv : |val ss1 + val ss2 - P| ≤ 1 / 9007199254740992 * (563 / 100 * (|S| * (ρ * ρ)) +
      221 / 100 * (|ρ| * (ρ * ρ)) + 41 / 10 * |L|) + 1 / 2 ^ 97 * (|S| + |ρ|) + 1 / 2 ^ 170)
    (hsl : |val ss2| ≤ 502 / 1000 * (|S| * (ρ * ρ)) + 168 / 1000 * (|ρ| * (ρ * ρ)) +
      101 / 100 * |L| + 1 / 2 ^ 47 * (|S| + |ρ|) + 1 / 2 ^ 170)
    (hcv : |val cc1 + val cc2 - Q| ≤ 1 / 9007199254740992 * (563 / 100 * (|C| * (ρ * ρ)) +
      221 / 100 * (|ρ| * (ρ * ρ)) + 41 / 10 * |L|) + 1 / 2 ^ 97 * (|C| + |ρ|) + 1 / 2 ^ 170)
    (hcl : |val cc2| ≤ 502 / 1000 * (|C| * (ρ * ρ)) + 168 / 1000 * (|ρ| * (ρ * ρ)) +
      101 / 100 * |L| + 1 / 2 ^ 47 * (|C| + |ρ|) + 1 / 2 ^ 170)
    {q0 rr inv : Binary64} (eq0 : q0 = sA / cA) (einv : inv = ExecFloat.Binary.fma q0 sA cA)
    (err' : rr = ExecFloat.Binary.fma (-q0) cc1 ss1 + ExecFloat.Binary.fma (-q0) cc2 ss2) :
    Fin64 q0 ∧ Fin64 rr ∧ Fin64 inv ∧ |s - val q0 * c| ≤ 1 / 2 ^ 9 * |s| ∧ |val q0| ≤ 2 ^ 62 ∧
      (|ρ - r0| ≤ 9 / 2 ^ 69 * (|s| * |c|) → |L| ≤ 11 / 10 / 2 ^ 14 * (|s| * |c|) →
        |val q0 + val rr * val inv - s / c| ≤ 292 / 2 ^ 69 * |s / c| ∧
        |val rr * val inv| ≤ 1 / 2 ^ 32 * |s / c|) := by
  have hX0 := mul_self_nonneg ρ
  have hX1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hsp : 0 < |s| := lt_of_lt_of_le (by norm_num) hs0
  have hcp : 0 < |c| := lt_of_lt_of_le (by norm_num) hc0
  have h15 : |s| + |c| ≤ 3 / 2 := by linarith only [hsc, hm1]
  have hm0 := tq_m0 hs0 hc0 h1le
  have hD0 := abs_nonneg (ρ - r0)
  have hρ := tq_rho hsp hcp hsc hr1 h15 hrm hm0 hD
  have ds : |val sA - s| ≤ 5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |S| + 1 / 2 ^ 180 + |ρ - r0| := by
    rw [show val sA - s = (val sA - P) + (P - s) by ring]
    exact (abs_add_le _ _).trans (add_le_add hsA hds)
  have dc : |val cA - c| ≤ 5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |C| + 1 / 2 ^ 180 + |ρ - r0| := by
    rw [show val cA - c = (val cA - Q) + (Q - c) by ring]
    exact (abs_add_le _ _).trans (add_le_add hcA hdc)
  have hwt := fun e (he : |ρ - r0| ≤ e * (|s| * |c|)) => tq_wt hm0 hW h15 hρ hD0 he ds dc
  have hcA' : ∀ d : ℝ, |val sA - s| * |c| + |val cA - c| * |s| ≤ d * (|s| * |c|) →
      |val cA - c| ≤ d * |c| := fun d h => by
    have k := mul_nonneg (abs_nonneg (val sA - s)) hcp.le
    exact le_of_mul_le_mul_right (by linarith only [h, k]) hsp
  have w0 := hwt _ hD
  have w1 := hcA' _ w0
  -- the divisions
  have hcAl : 1 / 2 * |c| ≤ |val cA| := by
    have := abs_sub_abs_le_abs_sub c (val cA); rw [abs_sub_comm] at this
    linarith only [this, w1, hcp]
  have hcAp : 0 < |val cA| := by linarith only [hcAl, hcp]
  have hcA0 : val cA ≠ 0 := abs_pos.1 hcAp
  have bsA : |val sA| ≤ 2 := by
    have := abs_le_of_sub ds
    linarith only [this, hs1, hρ1, hS1, hD, hm1]
  have bcA : |val cA| ≤ 2 := by
    have := abs_le_of_sub dc
    linarith only [this, hc1, hρ1, hC1, hD, hm1]
  obtain ⟨fq, hq⟩ := tq_div fsA fcA hcA0 (by
    rw [abs_div, div_le_iff₀ hcAp]; linarith only [bsA, hcAl, hc0])
  rw [← eq0] at fq hq
  have hs62 : 1 / 2 ^ 62 ≤ |s| := le_trans (by norm_num) hs0
  have hc62 : 1 / 2 ^ 62 ≤ |c| := le_trans (by norm_num) hc0
  obtain ⟨g0, -⟩ := tq_q0 (inv := 1 / val cA) (e := 0) (by norm_num) (by norm_num) hs62 hc62 w1 w0 hc1 hq
    le_rfl (by rw [sub_self, abs_zero, zero_mul])
  have g0' : |s - val q0 * c| ≤ 1 / 2 ^ 9 * |s| :=
    g0.trans (mul_le_mul_of_nonneg_right (by norm_num) hsp.le)
  have bq : |val q0| ≤ 2 ^ 62 := by
    have k1 := abs_sub_abs_le_abs_sub (val q0 * c) s
    rw [abs_sub_comm, abs_mul] at k1
    have k2 := mul_le_mul_of_nonneg_left hc0 (abs_nonneg (val q0))
    linarith only [k1, k2, g0', hs1]
  have fi : Fin64 inv := by
    rw [einv]
    have := pm bq bsA
    exact fma_fin fq fsA fcA (big_le ((abs_add_le _ _).trans (by linarith only [this, bcA])))
  have ei : |val inv - (val q0 * val sA + val cA)| ≤
      1 / 9007199254740992 * |val q0 * val sA + val cA| + 1 / 2 ^ 200 := by
    rw [einv] at fi ⊢; rw [fma_val fi]; exact weaken_η (roundAt_err _)
  -- the remainder
  have hL1 : |L| ≤ 1 / 2 := hl
  have hSX : |S| * (ρ * ρ) ≤ 1 := by
    have := mul_le_mul hS1 hX1 hX0 (by norm_num); linarith only [this]
  have hCX : |C| * (ρ * ρ) ≤ 1 := by
    have := mul_le_mul hC1 hX1 hX0 (by norm_num); linarith only [this]
  have hρX : |ρ| * (ρ * ρ) ≤ 1 := by
    have := mul_le_mul hρ1 hX1 hX0 (by norm_num); linarith only [this]
  have bs2 : |val ss2| ≤ 2 := by linarith only [hsl, hSX, hρX, hL1, hS1, hρ1]
  have bc2 : |val cc2| ≤ 2 := by linarith only [hcl, hCX, hρX, hL1, hC1, hρ1]
  have hsr : |val ss1 + val ss2 - s| ≤ 1 / 9007199254740992 * (563 / 100 * (|S| * (ρ * ρ)) +
      221 / 100 * (|ρ| * (ρ * ρ)) + 41 / 10 * |L|) + 1 / 2 ^ 97 * (|S| + |ρ|) + 1 / 2 ^ 170 +
        |ρ - r0| := by
    rw [show val ss1 + val ss2 - s = (val ss1 + val ss2 - P) + (P - s) by ring]
    exact (abs_add_le _ _).trans (add_le_add hsv hds)
  have hcr : |val cc1 + val cc2 - c| ≤ 1 / 9007199254740992 * (563 / 100 * (|C| * (ρ * ρ)) +
      221 / 100 * (|ρ| * (ρ * ρ)) + 41 / 10 * |L|) + 1 / 2 ^ 97 * (|C| + |ρ|) + 1 / 2 ^ 170 +
        |ρ - r0| := by
    rw [show val cc1 + val cc2 - c = (val cc1 + val cc2 - Q) + (Q - c) by ring]
    exact (abs_add_le _ _).trans (add_le_add hcv hdc)
  have bs1 : |val ss1| ≤ 4 := tq_part hsr bs2 hs1
    (by linarith only [hSX, hρX, hL1, hS1, hρ1, hD, hm1])
  have bc1 : |val cc1| ≤ 4 := tq_part hcr bc2 hc1
    (by linarith only [hCX, hρX, hL1, hC1, hρ1, hD, hm1])
  obtain ⟨fe1, be1, ee1⟩ := tq_fma fq bq fc1 fs1 bc1 bs1
  obtain ⟨fe2, be2, ee2⟩ := tq_fma fq bq fc2 fs2 (bc2.trans (by norm_num)) (bs2.trans (by norm_num))
  have frr := add_fin fe1 fe2 (big_le ((abs_add_le _ _).trans (by linarith only [be1, be2])))
  have err := weaken_η (roundAt_err (val (ExecFloat.Binary.fma (-q0) cc1 ss1) +
    val (ExecFloat.Binary.fma (-q0) cc2 ss2)))
  rw [← add_val frr] at err
  rw [← err'] at frr err
  refine ⟨fq, frr, fi, g0', bq, fun hD9 hL9 => ?_⟩
  have w2 := hwt _ hD9
  have hκ : |val sA * val sA + val cA * val cA - 1| ≤ 4 / 10 ^ 12 := by
    have d1 : |val sA - s| ≤ 7 / 10 ^ 13 := by linarith only [ds, hρ1, hS1, hD9, hm1]
    have d2 : |val cA - c| ≤ 7 / 10 ^ 13 := by linarith only [dc, hρ1, hC1, hD9, hm1]
    have p1 := pm d1 d1
    have p2 := pm d2 d2
    have p3 := pm hs1 d1
    have p4 := pm hc1 d2
    rw [show val sA * val sA + val cA * val cA - 1 = (val sA - s) * (val sA - s) +
      (val cA - c) * (val cA - c) + (s * (val sA - s) + s * (val sA - s)) +
        (c * (val cA - c) + c * (val cA - c)) by linear_combination h11]
    have q1 := abs_add4 ((val sA - s) * (val sA - s)) ((val cA - c) * (val cA - c))
      (s * (val sA - s) + s * (val sA - s)) (c * (val cA - c) + c * (val cA - c))
    have q2 := abs_add_le (s * (val sA - s)) (s * (val sA - s))
    have q3 := abs_add_le (c * (val cA - c)) (c * (val cA - c))
    linarith only [q1, q2, q3, p1, p2, p3, p4]
  have hi := tq_inv hcAp bcA (by norm_num) hκ hq ei
  obtain ⟨g1, g2⟩ := tq_q0 (by norm_num) (by norm_num) hs62 hc62 (hcA' _ w2) w2 hc1 hq (by norm_num) hi
  have g1' : |s - val q0 * c| ≤ 1 / 2 ^ 33 * |s| :=
    g1.trans (mul_le_mul_of_nonneg_right (by norm_num) hsp.le)
  have M1 := tq_rows hX0 hX1 hm0 hrm hr1 hW hsc hm1 hD9 hL9 hsr hcr
  have M2 := tq_rem hX0 hX1 hm0 hc1 hW h15 hρ hL9 hsl hcl g1' M1 (by norm_num) ee1 ee2 err
  obtain ⟨r1, r2⟩ := tq_main hcp g1' (g2.trans (by norm_num)) M1 M2 (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨r1.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), r2⟩

/-- **The kernel.** Every value is finite, `q0` is within `2^-9` of `tan X`, relatively, and where
the reduction is precise (`9·2^-69`, relative to `|sin X·cos X|`) `q0 + rr·inv` is within
`292·2^-69`. -/
theorem tqQ_spec {sh sl ch cl rh rl r : Binary64} {k : ℤ} {X r0 : ℝ}
    (H : TqIn sh sl ch cl rh rl r k X r0) :
    Fin64 (tqQ sh sl ch cl rh rl r).1 ∧ Fin64 (tqQ sh sl ch cl rh rl r).2.1 ∧
      Fin64 (tqQ sh sl ch cl rh rl r).2.2 ∧
      |Real.sin X - val (tqQ sh sl ch cl rh rl r).1 * Real.cos X| ≤ 1 / 2 ^ 9 * |Real.sin X| ∧
      |val (tqQ sh sl ch cl rh rl r).1| ≤ 2 ^ 62 ∧
      (|val rh + val rl - r0| ≤ 9 / 2 ^ 69 * (|Real.sin X| * |Real.cos X|) →
        |val rl| ≤ 11 / 10 / 2 ^ 14 * (|Real.sin X| * |Real.cos X|) →
        |val (tqQ sh sl ch cl rh rl r).1 + val (tqQ sh sl ch cl rh rl r).2.1 *
            val (tqQ sh sl ch cl rh rl r).2.2 - Real.sin X / Real.cos X| ≤
          292 / 2 ^ 69 * |Real.sin X / Real.cos X| ∧
        |val (tqQ sh sl ch cl rh rl r).2.1 * val (tqQ sh sl ch cl rh rl r).2.2| ≤
          1 / 2 ^ 32 * |Real.sin X / Real.cos X|) := by
  obtain ⟨fsh, fsl, fch, fcl, frh, frl, fr, ⟨hSH, hSL, hsh0, -⟩, ⟨hCH, hCL, hch0, -⟩, tS, tC, hh, hrh0,
    hρ1, hl, hr, hr0, hsX, hcX, hs0, hc0, hD⟩ := H
  obtain ⟨hrm, hW, hsc, hm1, h1le⟩ := tq_cell k hr0 rfl rfl hsX hcX rfl rfl
  have hS1 := Real.abs_sin_le_one (k * Real.pi / 128)
  have hC1 := Real.abs_cos_le_one (k * Real.pi / 128)
  have hc1 := Real.abs_cos_le_one X
  have hs1 := Real.abs_sin_le_one X
  obtain ⟨fv, fc, c1, c2, v1, v2⟩ := qkPoly_spec fr frl hρ1 (hl.trans (by norm_num)) hr
  have hsa : Real.sin (k * Real.pi / 128 + (val rh + val rl)) =
      Real.sin (k * Real.pi / 128) * Real.cos (val rh + val rl) +
        Real.cos (k * Real.pi / 128) * Real.sin (val rh + val rl) := Real.sin_add _ _
  have hca : Real.cos (k * Real.pi / 128 + (val rh + val rl)) =
      Real.cos (k * Real.pi / 128) * Real.cos (val rh + val rl) +
        -Real.sin (k * Real.pi / 128) * Real.sin (val rh + val rl) := by rw [Real.cos_add]; ring
  have hds := Real.abs_sin_sub_sin_le (k * Real.pi / 128 + (val rh + val rl)) (k * Real.pi / 128 + r0)
  have hdc := Real.abs_cos_sub_cos_le (k * Real.pi / 128 + (val rh + val rl)) (k * Real.pi / 128 + r0)
  rw [← hsX, show k * Real.pi / 128 + (val rh + val rl) - (k * Real.pi / 128 + r0) =
    val rh + val rl - r0 by ring, hsa] at hds
  rw [← hcX, show k * Real.pi / 128 + (val rh + val rl) - (k * Real.pi / 128 + r0) =
    val rh + val rl - r0 by ring, hca] at hdc
  -- the two rows
  have hCL' : |val cl| ≤ 1 / 2 ^ 52 := hCL.trans (by linarith only [hCH])
  have hSL' : |val (-sl)| ≤ 1 / 2 ^ 52 := by
    rw [val_neg fsl, abs_neg]; exact hSL.trans (by linarith only [hSH])
  have tC' : |val ch + val cl - Real.cos (k * Real.pi / 128)| ≤ 1 / 2 ^ 100 :=
    tC.trans (by linarith only [hC1])
  have tS' : |val (-sh) + val (-sl) - -Real.sin (k * Real.pi / 128)| ≤ 1 / 2 ^ 100 := by
    rw [val_neg fsh, val_neg fsl, show -val sh + -val sl - -Real.sin (k * Real.pi / 128) =
      -(val sh + val sl - Real.sin (k * Real.pi / 128)) by ring, abs_neg]
    exact tS.trans (by linarith only [hS1])
  have hch0' : val ch = 0 ∨ 1 / 256 ≤ |val ch| := hch0.imp id fun h => le_trans (by norm_num) h
  have hsh0' : val (-sh) = 0 ∨ 1 / 256 ≤ |val (-sh)| := by
    rw [val_neg fsh, neg_eq_zero, abs_neg]; exact hsh0.imp id fun h => le_trans (by norm_num) h
  have hnS : |-Real.sin (k * Real.pi / 128)| ≤ 1 := by rwa [abs_neg]
  have hnSH : |val (-sh)| ≤ 1 := by rwa [val_neg fsh, abs_neg]
  obtain ⟨fs1, fs2, hsv, hsl⟩ := qkSide_spec fsh fsl fch fcl frh fv fc hS1 hC1 hSH hCH hSL hCL' tS tC'
    hch0' hsh0 hh hrh0 rfl hρ1 hl c1 c2 v1 v2
  obtain ⟨fc1, fc2, hcv, hcl⟩ := qkSide_spec fch fcl (neg_fin fsh) (neg_fin fsl) frh fv fc hC1 hnS hCH
    hnSH hCL hSL' tC tS' hsh0' hch0 hh hrh0 rfl hρ1 hl c1 c2 v1 v2
  -- the approximations
  have hiS := tq_hi hSL tS
  have hiC := tq_hi hCL tC
  obtain ⟨fsA, hsA⟩ := tqApx_spec fsh fch fr hSH hCH hiS
    (hiC.trans (by linarith only [hC1])) hρ1 hr
  obtain ⟨fcA, hcA⟩ := tqApx_spec fch (neg_fin fsh) fr hCH hnSH hiC
    (Cr := -Real.sin (k * Real.pi / 128)) (by
      rw [val_neg fsh, show -val sh - -Real.sin (k * Real.pi / 128) =
        -(val sh - Real.sin (k * Real.pi / 128)) by ring, abs_neg]
      exact hiS.trans (by linarith only [hS1])) hρ1 hr
  unfold tqQ
  dsimp only
  have hr1 : |r0| ≤ 123 / 10000 := by have := Real.pi_lt_d4; linarith only [hr0, this]
  have h11 : Real.sin X * Real.sin X + Real.cos X * Real.cos X = 1 := by
    rw [← sq, ← sq]; exact Real.sin_sq_add_cos_sq X
  exact tq_core fs1 fs2 fc1 fc2 fsA fcA hS1 hC1 hs1 hc1 hs0 hc0 hrm hW hsc hm1 h1le h11 hr1 hρ1 hl hD hds hdc
    hsA hcA hsv hsl hcv hcl rfl rfl rfl

end Mathri.Tan
