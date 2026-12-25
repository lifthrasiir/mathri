/-
Proof of the first stage of the correctly rounded binary64 `exp` (`Mathri.Exp.quickEFn`): it returns
`RN(e^x)` whenever its rounding test passes, with no axiom (`quickEFn_spec`, given a correctly
rounded second stage). `q` is within `2.94·2^-63` of `(e^z - 1) + tr`, `z = x - k·log 2/512`:
`1.434` for the polynomial, half a unit for each of the roundings of `r`, of `r + tr` and of `q`
(`quickEQ_round`); then `t + t·q` is within `3.64·2^-63·t` of `e^x` (`Mathri.Exp2.quickV_err`).
-/
module

public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Exp.Spec
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp.F64.Red
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickPoly
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `|z| ≤ log 2/512·(1/2 + 2^-29)`. -/
private def ρE : ℚ := 67691 / 10 ^ 8

/-- The polynomial with the program's coefficients. -/
theorem quickE_poly {z : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8) :
    |z + z ^ 2 * (1 / 2 + z * (750599952838479 / 4503599627370496 +
        z * (6004799503160661 / 144115188075855872))) - (Real.exp z - 1)| ≤ 1435 / 1000 / 2 ^ 63 := by
  have h : quickPolyOK 1 1 ρE (1435 / 1000 / 2 ^ 63) 1 (1 / 2) (750599952838479 / 4503599627370496)
      (6004799503160661 / 144115188075855872) = true := by decide +kernel
  have := quickApprox h (L := 1) (by simp) (z := z) (by unfold ρE; push_cast; exact hz)
  rw [mul_one] at this
  push_cast at this
  rwa [show z + z ^ 2 * (1 / 2 + z * (750599952838479 / 4503599627370496 +
      z * (6004799503160661 / 144115188075855872))) = z * (1 + 1 / 2 * z +
        750599952838479 / 4503599627370496 * z ^ 2 +
        6004799503160661 / 144115188075855872 * z ^ 3) by ring]

private theorem quickEQ_real {r z tr c3 c4 w a p s q E : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8)
    (hrz : |r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) (hr : |r| ≤ 1 / 1024) (hc3 : |c3| ≤ 1 / 5)
    (hc4 : |c4| ≤ 1 / 20)
    (ew : |w - r * r| ≤ 1 / 2 ^ 74 + 1 / 2 ^ 200) (ea : |a - (r * c4 + c3)| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200)
    (ep : |p - (r * a + 1 / 2)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200)
    (es : |s - (r + tr)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200) (eq : |q - (w * p + s)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200)
    (hE : |z + z ^ 2 * (1 / 2 + z * (c3 + z * c4)) - E| ≤ 1435 / 1000 / 2 ^ 63) :
    |q - (E + tr)| ≤ 294 / 100 / 2 ^ 63 := by
  have hrr : |r * r| ≤ 1 / 1024 * (1 / 1024) := pm hr hr
  have hzz : |z| ≤ 1 / 1024 := hz.trans (by norm_num)
  have ha0 : |r * c4 + c3| ≤ 1 / 1024 * (1 / 20) + 1 / 5 :=
    (abs_add_le _ _).trans (add_le_add (pm hr hc4) hc3)
  have ha : |a| ≤ 1 / 4 := by have := abs_le_of_sub ea; linarith only [this, ha0]
  have hp0 : |r * a + 1 / 2| ≤ 1 / 1024 * (1 / 4) + 1 / 2 :=
    (abs_add_le _ _).trans (add_le_add (pm hr ha) (by norm_num))
  have hp : |p| ≤ 501 / 1000 := by have := abs_le_of_sub ep; linarith only [this, hp0]
  -- the polynomial's factor against that at `z`
  have m1 := pm hr ea
  have m2 : |(r - z) * (r * c4 + c3 + z * c4)| ≤
      (1 / 2 ^ 64 + 1 / 2 ^ 97) * (1 / 1024 * (1 / 20) + 1 / 5 + 1 / 1024 * (1 / 20)) :=
    pm hrz ((abs_add_le _ _).trans (add_le_add ha0 (pm hzz hc4)))
  have eP : |p - (1 / 2 + z * (c3 + z * c4))| ≤ 1 / 2 ^ 53 := by
    have e : p - (1 / 2 + z * (c3 + z * c4)) = (p - (r * a + 1 / 2)) + r * (a - (r * c4 + c3)) +
        (r - z) * (r * c4 + c3 + z * c4) := by ring
    rw [e]
    have a1 := abs_add_le ((p - (r * a + 1 / 2)) + r * (a - (r * c4 + c3)))
      ((r - z) * (r * c4 + c3 + z * c4))
    have a2 := abs_add_le (p - (r * a + 1 / 2)) (r * (a - (r * c4 + c3)))
    linarith only [a1, a2, ep, m1, m2]
  have hrz2 : |r + z| ≤ 1 / 512 := by
    have := abs_add_le r z; linarith only [this, hr, hzz]
  have n1 := pm ew hp
  have n2 := pm (pm hrz hrz2) hp
  have n3 := pm (pm hzz hzz) eP
  have e : q - (E + tr) = (q - (w * p + s)) + (s - (r + tr)) + (r - z) +
      ((w - r * r) * p + (r - z) * (r + z) * p + z * z * (p - (1 / 2 + z * (c3 + z * c4)))) +
      (z + z ^ 2 * (1 / 2 + z * (c3 + z * c4)) - E) := by ring
  rw [e]
  have a1 := abs_add_le ((q - (w * p + s)) + (s - (r + tr)) + (r - z) +
      ((w - r * r) * p + (r - z) * (r + z) * p + z * z * (p - (1 / 2 + z * (c3 + z * c4)))))
      (z + z ^ 2 * (1 / 2 + z * (c3 + z * c4)) - E)
  have a2 := abs_add4 (q - (w * p + s)) (s - (r + tr)) (r - z)
      ((w - r * r) * p + (r - z) * (r + z) * p + z * z * (p - (1 / 2 + z * (c3 + z * c4))))
  have a3 := abs_add_le ((w - r * r) * p + (r - z) * (r + z) * p)
      (z * z * (p - (1 / 2 + z * (c3 + z * c4))))
  have a4 := abs_add_le ((w - r * r) * p) ((r - z) * (r + z) * p)
  linarith only [a1, a2, a3, a4, eq, es, hrz, n1, n2, n3, hE]

theorem wQC_spec : Fin64 (d64 wQC2) ∧ val (d64 wQC2) = 1 / 2 ∧ Fin64 (d64 wQC3) ∧
    val (d64 wQC3) = 750599952838479 / 4503599627370496 ∧ Fin64 (d64 wQC4) ∧
    val (d64 wQC4) = 6004799503160661 / 144115188075855872 := by
  have h2 := of_decodes (w := wQC2) (q := 1 / 2) (by decide +kernel)
  have h3 := of_decodes (w := wQC3) (q := 750599952838479 / 4503599627370496) (by decide +kernel)
  have h4 := of_decodes (w := wQC4) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
  push_cast at h2 h3 h4
  exact ⟨h2.1, h2.2, h3.1, h3.2, h4.1, h4.2⟩

/-- `q` against `(e^z - 1) + tr`, for `r` within half a unit of `z`. -/
theorem quickEQ_round {r tr : Binary64} {z : ℝ} (fr : Fin64 r) (ftr : Fin64 tr)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrz : |val r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97)
    (htr : |val tr| ≤ 1 / 2 ^ 53) :
    Fin64 (quickEQF r tr) ∧
      |val (quickEQF r tr) - ((Real.exp z - 1) + val tr)| ≤ 294 / 100 / 2 ^ 63 := by
  obtain ⟨f2, v2, f3, v3, f4, v4⟩ := wQC_spec
  have hr' : |val r| ≤ 6770 / 10 ^ 7 := by
    have := abs_le_of_sub hrz; linarith only [this, hz]
  have hr : |val r| ≤ 1 / 1024 := hr'.trans (by norm_num)
  have b2 : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 wQC3)| ≤ 1 / 5 := by rw [v3]; norm_num [abs_le]
  have b4 : |val (d64 wQC4)| ≤ 1 / 20 := by rw [v4]; norm_num [abs_le]
  obtain ⟨gw, -, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨ga, -, aa⟩ := rn_fma fr f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gp, -, ap⟩ := rn_fma fr ga f2 hr aa b2 (by norm_num)
  obtain ⟨gs, -, as⟩ := rn_add fr ftr hr htr (by norm_num)
  obtain ⟨gq, -, -⟩ := rn_fma gw gp gs aw ap as (by norm_num)
  have ew := rnd_lt (v := val r * val r) 20 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gw] at ew
  have hA : |val r * val (d64 wQC4) + val (d64 wQC3)| ≤ 1 / 2 ^ 1 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr b4) b3).trans (by norm_num))
  have ea := rnd_lt 1 (by norm_num) hA
  rw [← fma_val ga] at ea
  set a := ExecFloat.Binary.fma r (d64 wQC4) (d64 wQC3)
  have ha : |val a| ≤ 3 / 5 := by
    have := abs_le_of_sub ea; norm_num at this hA ⊢; linarith only [this, hA]
  have hP : |val r * val a + val (d64 wQC2)| ≤ 502 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr ha) b2).trans (by norm_num))
  have ep := rnd_lt 0 (by norm_num) (hP.trans (by norm_num))
  rw [← fma_val gp] at ep
  set p := ExecFloat.Binary.fma r a (d64 wQC2)
  have hp : |val p| ≤ 503 / 1000 := by
    have := abs_le_of_sub ep; norm_num at this hP ⊢; linarith only [this, hP]
  have hs0 : |val r + val tr| ≤ 6771 / 10 ^ 7 :=
    (abs_add_le _ _).trans ((add_le_add hr' htr).trans (by norm_num))
  have es := rnd_lt 10 (by norm_num) (hs0.trans (by norm_num))
  rw [← add_val gs] at es
  have hs : |val (r + tr)| ≤ 6772 / 10 ^ 7 := by
    have := abs_le_of_sub es; norm_num at this hs0 ⊢; linarith only [this, hs0]
  have hw : |val (r * r)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub ew; have h2 := pm hr hr; norm_num at this h2 ⊢; linarith only [this, h2]
  have hQ : |val (r * r) * val p + val (r + tr)| ≤ 1 / 2 ^ 10 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw hp) hs).trans (by norm_num))
  have eq := rnd_lt 10 (by norm_num) hQ
  rw [← fma_val gq] at eq
  refine ⟨gq, ?_⟩
  rw [v4, v3] at ea; rw [v2] at ep
  exact quickEQ_real hz hrz hr (by norm_num [abs_le]) (by norm_num [abs_le]) ew ea ep es eq
    (quickE_poly hz)

/-! ## The constants of the reduction -/

theorem wQ_red : Fin64 (d64 wQInv) ∧ val (d64 wQInv) = 3248660424278399 / 4398046511104 ∧
    Fin64 (d64 wQL2H) ∧ val (d64 wQL2H) = ((6243314768165359 : ℕ) : ℝ) / 2 ^ (10 + 52) ∧
    Fin64 (d64 wQL2L) ∧ val (d64 wQL2L) = 7525737178955839 / 166153499473114484112975882535043072 := by
  have h1 := of_decodes (w := wQInv) (q := 3248660424278399 / 4398046511104) (by decide +kernel)
  have h2 := of_decodes (w := wQL2H) (q := 6243314768165359 / 4611686018427387904) (by decide +kernel)
  have h3 := of_decodes (w := wQL2L) (q := 7525737178955839 / 166153499473114484112975882535043072)
    (by decide +kernel)
  push_cast at h1 h2 h3
  exact ⟨h1.1, h1.2, h2.1, by rw [h2.2]; norm_num, h3.1, h3.2⟩

/-- `quickERed` with the exact `x - n·H` before the last step (`stepRedH`). -/
theorem quickERedH {x S : Binary64} {b : ℤ} (hx : Fin64 x) (hxa : |val x| ≤ 700) (fS : Fin64 S)
    (vS : val S = 6755399441055744 + b) (hb : |b| ≤ 2 ^ 20) :
    let s := ExecFloat.Binary.fma x (d64 wQInv) S
    let r := ExecFloat.Binary.fma (-(s - S)) (d64 wQL2L)
      (ExecFloat.Binary.fma (-(s - S)) (d64 wQL2H) x)
    ∃ n : ℤ, |(n : ℝ)| ≤ 517101 ∧ (Fin64 (-(s - S)) ∧ val (-(s - S)) = -n ∧
        Fin64 (ExecFloat.Binary.fma (-(s - S)) (d64 wQL2H) x) ∧
        |val (ExecFloat.Binary.fma (-(s - S)) (d64 wQL2H) x) - (val x - n * (Real.log 2 / 512)) -
          n * (7525737178955839 / 166153499473114484112975882535043072)| ≤ 1 / 2 ^ 98) ∧ Fin64 r ∧
      |val r - (val x - n * (Real.log 2 / 512))| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97 ∧
      |val x - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8 ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + b + n := by
  intro s r
  obtain ⟨f1, v1, f2, v2, f3, v3⟩ := wQ_red
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2
  have l1' : (235865763225513294137944142764154484399 / 2 ^ 128 : ℝ) ≤ L := by
    have := l1; unfold Mathri.Real.ln2Lo at this; push_cast at this; exact this
  have l2' : L ≤ (235865763225513294137944142764154484401 / 2 ^ 128 : ℝ) := by
    have := l2; unfold Mathri.Real.ln2Hi at this; push_cast at this; exact this
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) l1'
  have hinv : |3248660424278399 / 4398046511104 - 1 / (L / 512)| ≤ 1 / 2 ^ 42 := by
    rw [one_div_div, abs_le]
    constructor
    · have : 512 / L ≤ 3248660424278399 / 4398046511104 + 1 / 2 ^ 42 := by
        rw [div_le_iff₀ hL0]; norm_num at l1' ⊢; linarith only [l1']
      linarith only [this]
    · have : 3248660424278399 / 4398046511104 - 1 / 2 ^ 42 ≤ 512 / L := by
        rw [le_div_iff₀ hL0]; norm_num at l2' ⊢; linarith only [l2']
      linarith only [this]
  have hC : |val (d64 wQInv)| ≤ 73867 / 100 := by rw [v1]; norm_num [abs_le]
  obtain ⟨n, hn, hH, fr, hrz, hz, hm⟩ := stepRedH (Λ := L / 512) (N := 517100) (g := 10) hx f1 fS f2 f3 vS
    v2 v3 hb (by norm_num) (by positivity) (by norm_num at l1' ⊢; linarith only [l1'])
    (by norm_num at l2' ⊢; linarith only [l2']) ((pm hxa hC).trans (by norm_num)) (by norm_num)
    (by
      rw [show val x * val (d64 wQInv) - val x / (L / 512) =
        val x * (3248660424278399 / 4398046511104 - 1 / (L / 512)) by rw [v1]; ring]
      exact (pm hxa hinv).trans (by norm_num))
    (by norm_num [abs_of_pos])
    (by
      have : |((6243314768165359 : ℕ) : ℝ) / 2 ^ (10 + 52) +
          7525737178955839 / 166153499473114484112975882535043072 - L / 512| ≤ 1 / 2 ^ 118 := by
        rw [abs_le]; norm_num at l1' l2' ⊢; constructor <;> linarith only [l1', l2']
      refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num))
  refine ⟨n, hn.trans (by norm_num), hH, fr, hrz, hz.trans ?_, hm⟩
  norm_num at l2' ⊢; linarith only [l2']

/-- **The reduction of `exp`'s first stage** on `|x| ≤ 700`, for the shifter `1.5·2^52 + b`. -/
theorem quickERedW {x S : Binary64} {b : ℤ} (hx : Fin64 x) (hxa : |val x| ≤ 700) (fS : Fin64 S)
    (vS : val S = 6755399441055744 + b) (hb : |b| ≤ 2 ^ 20) :
    let s := ExecFloat.Binary.fma x (d64 wQInv) S
    let r := ExecFloat.Binary.fma (-(s - S)) (d64 wQL2L)
      (ExecFloat.Binary.fma (-(s - S)) (d64 wQL2H) x)
    ∃ n : ℤ, |(n : ℝ)| ≤ 517101 ∧ Fin64 r ∧
      |val r - (val x - n * (Real.log 2 / 512))| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97 ∧
      |val x - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8 ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + b + n := by
  intro s r
  obtain ⟨n, h1, -, h2⟩ := quickERedH hx hxa fS vS hb
  exact ⟨n, h1, h2⟩

/-- **The reduction of `exp`'s first stage** on `|x| ≤ 620`, for the shifter `1.5·2^52 + b` (for
`expm1`, `sinh` and `cosh`). -/
theorem quickERed {x S : Binary64} {b : ℤ} (hx : Fin64 x) (hxa : |val x| ≤ 620) (fS : Fin64 S)
    (vS : val S = 6755399441055744 + b) (hb : |b| ≤ 2 ^ 20) :
    let s := ExecFloat.Binary.fma x (d64 wQInv) S
    let r := ExecFloat.Binary.fma (-(s - S)) (d64 wQL2L)
      (ExecFloat.Binary.fma (-(s - S)) (d64 wQL2H) x)
    ∃ n : ℤ, |(n : ℝ)| ≤ 458001 ∧ Fin64 r ∧
      |val r - (val x - n * (Real.log 2 / 512))| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97 ∧
      |val x - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8 ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + b + n := by
  intro s r
  obtain ⟨n, -, h2, h3, h4, h5⟩ := quickERedW hx (hxa.trans (by norm_num)) fS vS hb
  refine ⟨n, ?_, h2, h3, h4, h5⟩
  have hL := Real.log_two_gt_d9
  have h := abs_sub_abs_le_abs_sub (n * (Real.log 2 / 512)) (val x)
  rw [abs_sub_comm, abs_mul, abs_of_pos (by linarith only [hL] : 0 < Real.log 2 / 512)] at h
  have h0 := abs_nonneg (n : ℝ)
  nlinarith only [h, h4, hxa, hL, h0]

/-! ## The kernel -/

/-- `e^z - 1` for a reduced `z`. -/
theorem quickEE {z : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8) : |Real.exp z - 1| ≤ 678 / 1000000 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := z) (hz.trans (by norm_num))
  have h2 : z ^ 2 ≤ (67691 / 10 ^ 8) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [show Real.exp z - 1 = (Real.exp z - 1 - z) + z by ring]
  refine (abs_add_le _ _).trans ?_
  norm_num at h1 h2 hz ⊢; linarith only [h1, h2, hz]

/-- **The kernel**: `V = t + t·q` is within `3.64·2^-63·t` of `e^x`. -/
theorem quickETQ_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 (quickETQ T x).1 ∧ Fin64 (quickETQ T x).2 ∧
      (2 : ℝ) ^ (-1013 : ℤ) ≤ val (quickETQ T x).1 ∧ val (quickETQ T x).1 ≤ 2 ^ (1013 : ℤ) ∧
      |val (quickETQ T x).2| ≤ 1 / 1000 ∧
      |val (quickETQ T x).1 * val (quickETQ T x).2 + val (quickETQ T x).1 - Real.exp (val x)| ≤
        364 / 100 / 2 ^ 63 * val (quickETQ T x).1 := by
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨n, hn, fr, hrz, hz, hmod⟩ := quickERedW (b := 0) hx hxa.le fS (by rw [vS]; norm_num)
    (by norm_num)
  rw [add_zero] at hmod
  have hnZ : |n| ≤ 517101 := by rw [← Int.cast_abs] at hn; exact_mod_cast hn
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  obtain ⟨k, j, h, tr, hj, hnk, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    quickT_specW hT _ n (by omega) (by omega) hmod
  unfold quickETQ
  dsimp only
  set s := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52)
  set r := ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2L)
    (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H) x)
  set v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  set z := val x - n * (Real.log 2 / 512) with hzd
  obtain ⟨fq, hq⟩ := quickEQ_round fr ftr hz hrz (by rw [vtr]; exact htr)
  rw [vtr] at hq
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := quickV_err hk h1 htr hTj (quickEE hz) hq (by norm_num)
  have hX : Real.exp (val x) = 2 ^ k * 2 ^ ((j : ℝ) / 512) * (1 + (Real.exp z - 1)) := by
    have hL := Mathri.Real.log2_pos
    have hxe : val x = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 + z := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [hzd, this]; ring
    rw [hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]; ring
  have vt' : val (quickTF T v) = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨ft, fq, ?_, ?_, hqa, ?_⟩
  · rw [vt']
    have : (2 : ℝ) ^ (-1013 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk1
    nlinarith only [this, h1, hk]
  · rw [vt']
    have h3 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (1013 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num), zpow_one] at h3
    nlinarith only [h3, h2, hk]
  · rw [vt', hX]
    refine hV.trans (le_of_eq ?_)
    norm_num

/-! ## The whole function -/

theorem zpow_le_exp {n : ℤ} {X : ℝ} (h : n * Real.log 2 ≤ X) : (2 : ℝ) ^ n ≤ Real.exp X := by
  rw [← Real.exp_log (two_zpow_pos n), Real.log_zpow]; exact Real.exp_le_exp.2 h

theorem exp_le_zpow {n : ℤ} {X : ℝ} (h : X ≤ n * Real.log 2) : Real.exp X ≤ (2 : ℝ) ^ n := by
  rw [← Real.exp_log (two_zpow_pos n), Real.log_zpow]; exact Real.exp_le_exp.2 h

private theorem wordAbs_quickE : wordAbs wQuickHiE.toNat = 637 := by
  change wordAbs 0x4083e80000000000 = 637
  unfold wordAbs; norm_num

/-- **`exp` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem quickEFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1D}
    {rest : Fn1D} (hS : ExpSpec64CR slow.run)
    (hR : ExpSpec64CR rest.run) (slowName name : String) :
    ExpSpec64CR (quickEFn T slow slowName rest name).run := by
  rw [show (quickEFn T slow slowName rest name).run = quickEF T slow.run rest.run from
    funext (quickEFn_run T slow slowName rest name)]
  have hcr := hS.1
  obtain ⟨hcr', hhi, hlo, hnan, hinf, hninf⟩ := hR
  have hslow : ∀ x : Binary64, (Fin64 x → 637 ≤ |val x|) → quickEF T slow.run rest.run x = rest.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quickE _ _ hx
  have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quickEF
    rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quickE
      (fun x => quickEndF wQuickC (quickETQ T x).1 (quickETQ T x).2 (slow.run x)) rest.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, -, hq, hV⟩ := quickETQ_spec hT hx (hxa.trans (by norm_num))
      have hL' := Real.log_two_gt_d9
      obtain ⟨h1, h2⟩ := quick_low (m := -990) (M := 1001) ((two_zpow_pos _).trans_le h1) hq hV
        (by norm_num) (zpow_le_exp (by push_cast; linarith only [(abs_lt.1 hxa).1, hL']))
        (exp_le_zpow (by push_cast; linarith only [(abs_lt.1 hxa).2, hL']))
      exact quickEnd_spec (c := 1 / 2 ^ 7) (ε := 364 / 100 / 2 ^ 63) (by decide +kernel)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ft fq h1 h2 hq
        (by push_cast; exact hV) (hcr x hx h1024)
    · rw [he]; exact hcr' x hx h1024
  · rw [hslow x (fun _ => le_abs.2 (.inl (by linarith only [h, hL])))]; exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by linarith only [h, hL])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Exp
