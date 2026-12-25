/-
Proof of the first stages of the correctly rounded binary64 `sinh` and `cosh`
(`Mathri.Sinh.quickSinhFn`, `quickCoshFn`): they return `RN(sinh x)` and `RN(cosh x)` whenever their
rounding test passes, with no axiom (`quickSinhFn_spec`, `quickCoshFn_spec`, given a correctly
rounded second stage). With `S = tp + tm ≈ cosh x`, in units of `2^-63·S`:

* `tp + tp·qp` and `tm + tm·qm` are within `3.43·tp` and `3.43·tm` of `e^x/2` and `e^-x/2`
  (`quickHF_spec`), and `tp ± tm` are exact, multiples of `2^-47` below `32`;
* the roundings of `tm·qm` and of `l` cost `1.40`, that of `l ± g` `0.70`; the test's half width `g`
  is `5.56`.
-/
module

public import Mathri.Sinh.F64.CR.HypQuickFn
public import Mathri.Sinh.Spec
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The polynomials -/

private theorem hypP_real {r z σ w e o p : ℝ} (hσ : σ * σ = 1) (hσ1 : |σ| ≤ 1)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrz : |r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) (hr : |r| ≤ 6770 / 10 ^ 7)
    (ew : |w - r * r| ≤ 1 / 2 ^ 74 + 1 / 2 ^ 200)
    (ee : |e - (w * rC4 + 1 / 2)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200)
    (eo : |o - rC3 * r| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200)
    (ep : |p - (e + σ * o)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200) :
    |p - (1 / 2 + σ * z * (rC3 + σ * z * rC4))| ≤ 3 / 2 ^ 54 := by
  have c3 : |rC3| ≤ 1 / 5 := by unfold rC3; norm_num [abs_le]
  have c4 : |rC4| ≤ 1 / 20 := by unfold rC4; norm_num [abs_le]
  have hs : |r + z| ≤ 1355 / 10 ^ 6 := (abs_add_le _ _).trans (by linarith only [hr, hz])
  have m1 := pm hσ1 eo
  have m2 := pm ew c4
  have m3 := pm (pm hrz hs) c4
  have m4 := pm (pm hσ1 c3) hrz
  have h : p - (1 / 2 + σ * z * (rC3 + σ * z * rC4)) =
      ((p - (e + σ * o)) + (e - (w * rC4 + 1 / 2)) + σ * (o - rC3 * r) + (w - r * r) * rC4) +
        ((r - z) * (r + z) * rC4 + σ * rC3 * (r - z)) - (σ * σ - 1) * (z * z * rC4) := by ring
  rw [h, hσ, sub_self, zero_mul, sub_zero]
  have a1 := abs_add_le ((p - (e + σ * o)) + (e - (w * rC4 + 1 / 2)) + σ * (o - rC3 * r) +
    (w - r * r) * rC4) ((r - z) * (r + z) * rC4 + σ * rC3 * (r - z))
  have a2 := abs_add4 (p - (e + σ * o)) (e - (w * rC4 + 1 / 2)) (σ * (o - rC3 * r))
    ((w - r * r) * rC4)
  have a3 := abs_add_le ((r - z) * (r + z) * rC4) (σ * rC3 * (r - z))
  linarith only [a1, a2, a3, ep, ee, m1, m2, m3, m4]

private theorem hypP_round (sub : Bool) {r : Binary64} {z : ℝ} (fr : Fin64 r)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrz : |val r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) :
    let σ : ℝ := if sub then -1 else 1
    Fin64 (quickHPF sub r) ∧ |val (quickHPF sub r)| ≤ 503 / 1000 ∧
      |val (quickHPF sub r) - (1 / 2 + σ * z * (rC3 + σ * z * rC4))| ≤ 3 / 2 ^ 54 := by
  intro σ
  obtain ⟨f2, v2, f3, v3, f4, v4⟩ := wQC_spec
  have hr : |val r| ≤ 6770 / 10 ^ 7 := by have := abs_le_of_sub hrz; linarith only [this, hz]
  have b2 : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 wQC3)| ≤ 17 / 100 := by rw [v3]; norm_num [abs_le]
  have b4 : |val (d64 wQC4)| ≤ 1 / 20 := by rw [v4]; norm_num [abs_le]
  obtain ⟨gw, -, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨ge, -, ae⟩ := rn_fma gw f4 f2 aw b4 b2 (by norm_num)
  obtain ⟨go, -, ao⟩ := rn_mul f3 fr b3 hr (by norm_num)
  have ew := rnd_lt (v := val r * val r) 20 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gw] at ew
  have hw : |val (r * r)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub ew; have h2 := pm hr hr; norm_num at this h2 ⊢; linarith only [this, h2]
  have hE : |val (r * r) * val (d64 wQC4) + val (d64 wQC2)| ≤ 501 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw b4) b2).trans (by norm_num))
  have ee := rnd_lt 0 (by norm_num) (hE.trans (by norm_num))
  rw [← fma_val ge] at ee
  have hO : |val (d64 wQC3) * val r| ≤ 116 / 10 ^ 6 := (pm b3 hr).trans (by norm_num)
  have eo := rnd_lt 13 (by norm_num) (hO.trans (by norm_num))
  rw [← mul_val go] at eo
  set e := ExecFloat.Binary.fma (r * r) (d64 wQC4) (d64 wQC2)
  set o := d64 wQC3 * r
  have he : |val e| ≤ 5011 / 10000 := by
    have := abs_le_of_sub ee; norm_num at this hE ⊢; linarith only [this, hE]
  have ho : |val o| ≤ 117 / 10 ^ 6 := by
    have := abs_le_of_sub eo; norm_num at this hO ⊢; linarith only [this, hO]
  have ee' : |val e - (val (r * r) * rC4 + 1 / 2)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200 := by
    rw [v4, v2] at ee; norm_num at ee ⊢; exact ee
  have eo' : |val o - rC3 * val r| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200 := by
    rw [v3] at eo; change |val o - 750599952838479 / 4503599627370496 * val r| ≤ _
    refine eo.trans (by norm_num)
  cases sub
  · obtain ⟨gp, -, -⟩ := rn_add ge go he ho (by norm_num)
    have hS : |val e + val o| ≤ 502 / 1000 :=
      (abs_add_le _ _).trans ((add_le_add he ho).trans (by norm_num))
    have ep := rnd_lt 0 (by norm_num) (hS.trans (by norm_num))
    rw [← add_val gp] at ep
    refine ⟨gp, ?_, ?_⟩
    · change |val (e + o)| ≤ _
      have := abs_le_of_sub ep; norm_num at this hS ⊢; linarith only [this, hS]
    · refine hypP_real (σ := 1) (by norm_num) (by norm_num) hz hrz hr ew ee' eo' ?_
      rw [one_mul]; exact ep
  · obtain ⟨gp, -, -⟩ := rn_sub ge go he ho (by norm_num)
    have hS : |val e - val o| ≤ 502 / 1000 :=
      (abs_sub _ _).trans ((add_le_add he ho).trans (by norm_num))
    have ep := rnd_lt 0 (by norm_num) (hS.trans (by norm_num))
    rw [← sub_val gp] at ep
    refine ⟨gp, ?_, ?_⟩
    · change |val (e - o)| ≤ _
      have := abs_le_of_sub ep; norm_num at this hS ⊢; linarith only [this, hS]
    · refine hypP_real (σ := -1) (by norm_num) (by norm_num) hz hrz hr ew ee' eo' ?_
      rw [neg_one_mul, ← sub_eq_add_neg]; exact ep

/-- `q` from `s ≈ ρ + lam·(1 + ρ)`, for either sign. -/
private theorem hypQ_end {r s p : Binary64} {ρ z lam l : ℝ} (fr : Fin64 r) (fs : Fin64 s) (fp : Fin64 p)
    (hρ : val r * val r = ρ * ρ) (hr : |val r| ≤ 6770 / 10 ^ 7) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hrz : |ρ - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) (hlam : |lam| ≤ 1 / 2 ^ 42) (hp : |val p| ≤ 503 / 1000)
    (ep : |val p - (1 / 2 + z * (rC3 + z * rC4))| ≤ 3 / 2 ^ 54)
    (el : |l - lam * (1 + ρ)| ≤ 1 / 2 ^ 90) (es : |val s - (ρ + l)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200)
    (hs : |val s| ≤ 6772 / 10 ^ 7) :
    Fin64 (ExecFloat.Binary.fma (r * r) p s) ∧ |val (ExecFloat.Binary.fma (r * r) p s) -
      (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ 3425 / 1000 / 2 ^ 63 := by
  obtain ⟨gw, -, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨gq, -, -⟩ := rn_fma gw fp fs aw hp hs (by norm_num)
  have ew := rnd_lt (v := val r * val r) 20 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gw] at ew
  have hw : |val (r * r)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub ew; have h2 := pm hr hr; norm_num at this h2 ⊢; linarith only [this, h2]
  have hQ : |val (r * r) * val p + val s| ≤ 1 / 2 ^ 10 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw hp) hs).trans (by norm_num))
  have eq := rnd_lt 10 (by norm_num) hQ
  rw [← fma_val gq] at eq
  rw [hρ] at ew
  exact ⟨gq, quickHQ_real hz hrz hlam ew ep hp el es eq⟩

private theorem hypQ_plus {r lam : Binary64} {z : ℝ} (fr : Fin64 r) (fl : Fin64 lam)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrz : |val r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97)
    (hlam : |val lam| ≤ 1 / 2 ^ 42) :
    let q := ExecFloat.Binary.fma (r * r) (quickHPF false r) (r + ExecFloat.Binary.fma lam r lam)
    Fin64 q ∧ |val q - (Real.exp z - 1 + val lam * (1 + (Real.exp z - 1)))| ≤
      3425 / 1000 / 2 ^ 63 := by
  have hr : |val r| ≤ 6770 / 10 ^ 7 := by have := abs_le_of_sub hrz; linarith only [this, hz]
  obtain ⟨fp, hp, ep⟩ := hypP_round false fr hz hrz
  simp only [Bool.false_eq_true, ite_false, one_mul] at ep
  obtain ⟨gl, -, al⟩ := rn_fma fl fr fl hlam hr hlam (by norm_num)
  have hL : |val lam * val r + val lam| ≤ 1 / 2 ^ 41 :=
    (abs_add_le _ _).trans ((add_le_add (pm hlam hr) hlam).trans (by norm_num))
  have el := rnd_lt 41 (by norm_num) hL
  rw [← fma_val gl] at el
  have hl : |val (ExecFloat.Binary.fma lam r lam)| ≤ 1 / 2 ^ 40 := by
    have := abs_le_of_sub el; norm_num at this hL ⊢; linarith only [this, hL]
  obtain ⟨gs, -, -⟩ := rn_add fr gl hr hl (by norm_num)
  have hs0 : |val r + val (ExecFloat.Binary.fma lam r lam)| ≤ 6771 / 10 ^ 7 :=
    (abs_add_le _ _).trans ((add_le_add hr hl).trans (by norm_num))
  have es := rnd_lt 10 (by norm_num) (hs0.trans (by norm_num))
  rw [← add_val gs] at es
  refine hypQ_end fr gs fp rfl hr hz hrz hlam hp ep (el := ?_) es ?_
  · rw [show val lam * (1 + val r) = val lam * val r + val lam by ring]; exact el.trans (by norm_num)
  · have := abs_le_of_sub es; norm_num at this hs0 ⊢; linarith only [this, hs0]

private theorem hypQ_minus {r lam : Binary64} {z : ℝ} (fr : Fin64 r) (fl : Fin64 lam)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrz : |val r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97)
    (hlam : |val lam| ≤ 1 / 2 ^ 42) :
    let q := ExecFloat.Binary.fma (r * r) (quickHPF true r) (ExecFloat.Binary.fma (-lam) r lam - r)
    Fin64 q ∧ |val q - (Real.exp (-z) - 1 + val lam * (1 + (Real.exp (-z) - 1)))| ≤
      3425 / 1000 / 2 ^ 63 := by
  have hr : |val r| ≤ 6770 / 10 ^ 7 := by have := abs_le_of_sub hrz; linarith only [this, hz]
  obtain ⟨fp, hp, ep⟩ := hypP_round true fr hz hrz
  simp only [ite_true, neg_one_mul] at ep
  have hlam' : |val (-lam)| ≤ 1 / 2 ^ 42 := by rw [val_neg fl, abs_neg]; exact hlam
  obtain ⟨gl, -, al⟩ := rn_fma (neg_fin fl) fr fl hlam' hr hlam (by norm_num)
  have hL : |val (-lam) * val r + val lam| ≤ 1 / 2 ^ 41 :=
    (abs_add_le _ _).trans ((add_le_add (pm hlam' hr) hlam).trans (by norm_num))
  have el := rnd_lt 41 (by norm_num) hL
  rw [← fma_val gl] at el
  have hl : |val (ExecFloat.Binary.fma (-lam) r lam)| ≤ 1 / 2 ^ 40 := by
    have := abs_le_of_sub el; norm_num at this hL ⊢; linarith only [this, hL]
  obtain ⟨gs, -, -⟩ := rn_sub gl fr hl hr (by norm_num)
  have hs0 : |val (ExecFloat.Binary.fma (-lam) r lam) - val r| ≤ 6771 / 10 ^ 7 :=
    (abs_sub _ _).trans ((add_le_add hl hr).trans (by norm_num))
  have es := rnd_lt 10 (by norm_num) (hs0.trans (by norm_num))
  rw [← sub_val gs] at es
  refine hypQ_end (ρ := -val r) (l := val (ExecFloat.Binary.fma (-lam) r lam)) fr gs fp (by ring) hr
    (by rw [abs_neg]; exact hz) (by rw [show -val r - -z = -(val r - z) by ring, abs_neg]; exact hrz)
    hlam hp ep ?_ ?_ ?_
  · rw [show val lam * (1 + -val r) = val (-lam) * val r + val lam by rw [val_neg fl]; ring]
    exact el.trans (by norm_num)
  · rw [show -val r + val (ExecFloat.Binary.fma (-lam) r lam) =
      val (ExecFloat.Binary.fma (-lam) r lam) - val r by ring]; exact es
  · have := abs_le_of_sub es; norm_num at this hs0 ⊢; linarith only [this, hs0]

/-! ## The kernel -/

private theorem wQSHb_spec : Fin64 (d64 wQSHb) ∧ val (d64 wQSHb) = 6755399441055744 + ((-512 : ℤ) : ℝ) := by
  have := of_decodes (w := wQSHb) (q := 6755399441055232) (by decide +kernel)
  refine ⟨this.1, by rw [this.2]; norm_num⟩

/-- What the kernel gives for one of the exponentials, `X` with `e^X`. -/
private def Half (t q : Binary64) (X : ℝ) : Prop :=
  Fin64 t ∧ Fin64 q ∧ 0 < val t ∧ val t ≤ 16 ∧ (∃ a : ℤ, val t = a / 2 ^ 47) ∧
    |val q| ≤ 679 / 10 ^ 6 ∧
    |val t * val q + val t - Real.exp X| ≤ 343 / 100 / 2 ^ 63 * val t

private theorem half_of {t q : Binary64} {X z h lam A : ℝ} {n k m : ℤ} {j : ℕ} (ft : Fin64 t)
    (fq : Fin64 q) (vt : val t = h * 2 ^ k) (hm : h = m / 2 ^ 41) (h1 : 1 ≤ h) (h2 : h ≤ 1998 / 1000)
    (hlam : |lam| ≤ 1 / 2 ^ 42) (hA : A = 2 ^ ((j : ℝ) / 512))
    (hT : |h * (1 + lam) - A| ≤ h * (1 + lam) / 2 ^ 74) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hzX : z = X - n * (Real.log 2 / 512)) (hn : n = 512 * k + j) (hk1 : -6 ≤ k) (hk2 : k ≤ 3)
    (hq : |val q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ 3425 / 1000 / 2 ^ 63) :
    Half t q X := by
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := quickHV_err hk h1 hlam hT hz hq
  have vt' : val t = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨ft, fq, ?_, ?_, ?_, hqa, ?_⟩
  · rw [vt']; exact mul_pos hk (by linarith only [h1])
  · rw [vt']
    have : (2 : ℝ) ^ k ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    norm_num at this ⊢; nlinarith only [this, h2, hk]
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + 6 by omega)
    refine ⟨m * 2 ^ i, ?_⟩
    rw [vt, hm, show k = (i : ℤ) - 6 by omega, zpow_sub₀ (by norm_num), zpow_natCast]
    push_cast; norm_num; ring
  · rw [vt', quickExp hzX hn, ← hA]; exact hV

/-- **The kernel**: `e^x/2` and `e^-x/2`. -/
private theorem quickHF_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 34 / 10) :
    Half (quickHF T x).1.1 (quickHF T x).1.2 (val x - Real.log 2) ∧
      Half (quickHF T x).2.1 (quickHF T x).2.2 (-val x - Real.log 2) := by
  obtain ⟨fS, vS⟩ := wQSHb_spec
  obtain ⟨n, -, fr, hrz, hz, hmod⟩ := quickERed (b := -512) hx (hxa.trans (by norm_num)) fS vS
    (by norm_num)
  obtain ⟨n1, n2⟩ := abs_le.1 (quickN (N := 2512) hxa hz (by norm_num))
  have hw := toNatBits_lt64 (ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb))
  unfold quickHF
  dsimp only
  set w := ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb))
  set r := ExecFloat.Binary.fma (-(ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb) - d64 wQSHb))
    (d64 wQL2L) (ExecFloat.Binary.fma
      (-(ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb) - d64 wQSHb)) (d64 wQL2H) x)
  have hu : 0xfffffffffffffc00#64 - BitVec.ofNat 64 w = BitVec.ofNat 64 (2 ^ 65 - 1024 - w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  obtain ⟨k, j, h, lam, m, hj, hnk, hm, ft, ftr, vt, vtr, h1, h2, hlam, hTj⟩ :=
    quickTH_spec hT hs w (n - 512) (by omega) (by omega) (by omega)
  obtain ⟨k', j', h', lam', m', hj', hnk', hm', ft', ftr', vt', vtr', h1', h2', hlam', hTj'⟩ :=
    quickTH_spec hT hs (2 ^ 65 - 1024 - w) (-n - 512) (by omega) (by omega) (by omega)
  rw [hu]
  constructor
  · obtain ⟨fq, hq⟩ := hypQ_plus fr ftr hz hrz (by rw [vtr]; exact hlam)
    rw [vtr] at hq
    exact half_of ft fq vt hm h1 h2 hlam rfl hTj hz (by push_cast; ring) hnk (by omega) (by omega) hq
  · obtain ⟨fq, hq⟩ := hypQ_minus fr ftr' hz hrz (by rw [vtr']; exact hlam')
    rw [vtr'] at hq
    exact half_of ft' fq vt' hm' h1' h2' hlam' rfl hTj' (by rw [abs_neg]; exact hz)
      (by push_cast; ring) hnk' (by omega) (by omega) hq

/-! ## The sums and the rounding test -/

private theorem grid47 {a b : ℝ} (ha : ∃ i : ℤ, a = i / 2 ^ 47) (hb : ∃ i : ℤ, b = i / 2 ^ 47)
    (h : |a + b| ≤ 32) : OnGrid (a + b) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have e : a + b = ((i + j : ℤ) : ℝ) * 2 ^ (-47 : ℤ) := by
    rw [hi, hj, show (2 : ℝ) ^ (-47 : ℤ) = 1 / 2 ^ 47 by norm_num]; push_cast; ring
  rw [e] at h ⊢
  refine onGrid_of_int _ _ ?_ (by norm_num)
  rw [abs_mul, abs_of_pos (two_zpow_pos _), show (2 : ℝ) ^ (-47 : ℤ) = 1 / 2 ^ 47 by norm_num] at h
  have : |((i + j : ℤ) : ℝ)| < 2 ^ 53 := by norm_num at h ⊢; linarith only [h]
  rw [← Int.cast_abs] at this; exact_mod_cast this

private theorem wQuickG_spec : Fin64 (d64 wQuickG) ∧ val (d64 wQuickG) = 89 / 2 ^ 67 := by
  have := of_decodes (w := wQuickG) (q := 89 / 2 ^ 67) (by decide +kernel)
  push_cast at this; exact this

/-- **The end of the first stages.** -/
private theorem quickHEnd_spec {S h l z : Binary64} {Y : ℝ} (fS : Fin64 S) (fh : Fin64 h) (fl : Fin64 l)
    (hS1 : 99 / 100 ≤ val S) (hS2 : val S ≤ 32) (hh : |val h| ≤ val S)
    (hl : |val l| ≤ 68 / 10 ^ 5 * val S)
    (hV : |val h + val l - Y| ≤ 4825 / 1000 / 2 ^ 63 * val S)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (quickHEndF S h l z) ∧ val (quickHEndF S h l z) = Model.roundAt fmt Y := by
  obtain ⟨fG, vG⟩ := wQuickG_spec
  have hS0 : 0 < val S := by linarith only [hS1]
  have aS : |val S| ≤ 32 := by rw [abs_of_pos hS0]; exact hS2
  have ah : |val h| ≤ 32 := hh.trans hS2
  have al : |val l| ≤ 1 := hl.trans (by linarith only [hS2])
  have aG : |val (d64 wQuickG)| ≤ 1 / 2 ^ 60 := by rw [vG]; norm_num [abs_of_pos]
  unfold quickHEndF
  dsimp only
  obtain ⟨fg, eg, -⟩ := rn_mul fS fG aS aG (by norm_num)
  have eg' := weaken_η eg
  rw [vG, abs_of_nonneg (mul_nonneg hS0.le (by norm_num))] at eg'
  set g := S * d64 wQuickG
  obtain ⟨g1, g2⟩ := abs_le.1 eg'
  have hg1 : 5562 / 1000 / 2 ^ 63 * val S ≤ val g := by norm_num at g1 ⊢; linarith only [g1, hS1]
  have hg2 : val g ≤ 5563 / 1000 / 2 ^ 63 * val S := by norm_num at g2 ⊢; linarith only [g2, hS1]
  have ag : |val g| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hg1, hS0])]; norm_num at hg2 ⊢; linarith only [hg2, hS2]
  obtain ⟨fm, em, am⟩ := rn_sub fl fg al ag (by norm_num)
  obtain ⟨fp, ep, ap⟩ := rn_add fl fg al ag (by norm_num)
  have hlg : |val l| + |val g| ≤ 681 / 10 ^ 6 * val S := by
    rw [abs_of_nonneg (by linarith only [hg1, hS0] : 0 ≤ val g)]
    norm_num at hg2 hl ⊢; linarith only [hg2, hl, hS0]
  have em' : |val (l - g) - (val l - val g)| ≤ 7 / 10 / 2 ^ 63 * val S := by
    have h1 := weaken_η em
    have h2 := (abs_sub (val l) (val g)).trans hlg
    norm_num at h1 h2 ⊢; linarith only [h1, h2, hS1]
  have ep' : |val (l + g) - (val l + val g)| ≤ 7 / 10 / 2 ^ 63 * val S := by
    have h1 := weaken_η ep
    have h2 := (abs_add_le (val l) (val g)).trans hlg
    norm_num at h1 h2 ⊢; linarith only [h1, h2, hS1]
  obtain ⟨gy, -, -⟩ := rn_add fh fl ah al (by norm_num)
  obtain ⟨ga, -, -⟩ := rn_add fh fm ah am (by norm_num)
  obtain ⟨gb, -, -⟩ := rn_add fh fp ah ap (by norm_num)
  split_ifs with hc
  · refine ⟨gy, ?_⟩
    rw [add_val gy]
    have m2 := (abs_le.1 em').2
    have p1 := (abs_le.1 ep').1
    obtain ⟨V1, V2⟩ := abs_le.1 hV
    exact quickSqueeze gb (fun _ => add_val ga) (add_val gb) hc
      (by norm_num at m2 hg1 ⊢; linarith only [m2, hg1, hS0])
      (by norm_num at p1 hg1 ⊢; linarith only [p1, hg1, hS0])
      (by norm_num at m2 hg1 V2 ⊢; linarith only [m2, hg1, V2, hS0])
      (by norm_num at p1 hg1 V1 ⊢; linarith only [p1, hg1, V1, hS0])
  · exact hz

/-- The products: `l = RN(tp·qp + RN(σ·tm·qm))`. -/
private theorem hypL_real {a b m l tp qp tm qm : ℝ} (ha : a = tp * qp) (hb : |b| = |tm * qm|)
    (h1 : 0 < tp) (h2 : 0 < tm) (h3 : 98 / 100 ≤ tp + tm) (hp : |qp| ≤ 679 / 10 ^ 6)
    (hq : |qm| ≤ 679 / 10 ^ 6)
    (em : |m - b| ≤ 1 / 9007199254740992 * |b| + 1 / 2 ^ 200)
    (el : |l - (a + m)| ≤ 1 / 9007199254740992 * |a + m| + 1 / 2 ^ 200) :
    |l - (a + b)| ≤ 1394 / 1000 / 2 ^ 63 * (tp + tm) ∧ |l| ≤ 68 / 10 ^ 5 * (tp + tm) := by
  have ha' : |a| ≤ tp * (679 / 10 ^ 6) := by rw [ha]; exact pm (abs_of_pos h1).le hp
  have hb' : |b| ≤ tm * (679 / 10 ^ 6) := by rw [hb]; exact pm (abs_of_pos h2).le hq
  have hm : |m| ≤ |b| + (1 / 9007199254740992 * |b| + 1 / 2 ^ 200) := abs_le_of_sub em
  have ham := abs_add_le a m
  have e : l - (a + b) = (l - (a + m)) + (m - b) := by ring
  have hE : |l - (a + b)| ≤ 1394 / 1000 / 2 ^ 63 * (tp + tm) := by
    rw [e]; refine (abs_add_le _ _).trans ?_
    norm_num at em el hm ha' hb' ⊢; linarith only [em, el, hm, ham, ha', hb', h1, h2, h3]
  refine ⟨hE, ?_⟩
  have := abs_le_of_sub hE
  have hab := abs_add_le a b
  norm_num at this ha' hb' ⊢; linarith only [this, hab, ha', hb', h1, h2]

/-- `S ≥ 0.99`, as it is near `cosh x`. -/
private theorem hypS_ge {tp qp tm qm X : ℝ} (h1 : 0 < tp) (h2 : 0 < tm)
    (hp : |qp| ≤ 679 / 10 ^ 6) (hq : |qm| ≤ 679 / 10 ^ 6)
    (hP : |tp * qp + tp - Real.exp (X - Real.log 2)| ≤ 343 / 100 / 2 ^ 63 * tp)
    (hM : |tm * qm + tm - Real.exp (-X - Real.log 2)| ≤ 343 / 100 / 2 ^ 63 * tm) :
    99 / 100 ≤ tp + tm := by
  have hc : 1 ≤ Real.exp (X - Real.log 2) + Real.exp (-X - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num), ← add_div, ← Real.cosh_eq]
    exact Real.one_le_cosh X
  have m1 := mul_le_mul_of_nonneg_left (abs_le.1 hp).2 h1.le
  have m2 := mul_le_mul_of_nonneg_left (abs_le.1 hq).2 h2.le
  have a1 := (abs_le.1 hP).1
  have a2 := (abs_le.1 hM).1
  norm_num at a1 a2 m1 m2 ⊢; linarith only [a1, a2, m1, m2, hc, h1, h2]

private theorem exp_half (X : ℝ) : Real.exp (X - Real.log 2) = Real.exp X / 2 := by
  rw [Real.exp_sub, Real.exp_log (by norm_num)]

/-- **The kernel of `sinh`** on the first stage's range. -/
theorem quickSinhV {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 34 / 10) :
    Fin64 (quickHS T x) ∧ Fin64 (quickSh T x) ∧ Fin64 (quickSl T x) ∧ 99 / 100 ≤ val (quickHS T x) ∧
      val (quickHS T x) ≤ 32 ∧ |val (quickSh T x)| ≤ val (quickHS T x) ∧
      |val (quickSl T x)| ≤ 68 / 10 ^ 5 * val (quickHS T x) ∧
      |val (quickSh T x) + val (quickSl T x) - Real.sinh (val x)| ≤
        4825 / 1000 / 2 ^ 63 * val (quickHS T x) := by
  obtain ⟨⟨fp, fqp, p0, p1, pg, hqp, hP⟩, ⟨fm, fqm, m0, m1, mg, hqm, hM⟩⟩ := quickHF_spec hT hs hx hxa
  unfold quickHS quickSh quickSl
  set tp := (quickHF T x).1.1
  set qp := (quickHF T x).1.2
  set tm := (quickHF T x).2.1
  set qm := (quickHF T x).2.2
  have hS := hypS_ge p0 m0 hqp hqm hP hM
  have ap : |val tp| ≤ 16 := by rw [abs_of_pos p0]; exact p1
  have am : |val tm| ≤ 16 := by rw [abs_of_pos m0]; exact m1
  have hSa : |val tp + val tm| ≤ 32 := by rw [abs_of_pos (by linarith only [p0, m0])]; linarith only [p1, m1]
  have fS : Fin64 (tp + tm) := (rn_add fp fm ap am (by norm_num)).1
  have vS : val (tp + tm) = val tp + val tm := by
    rw [add_val fS, roundAt_of_onGrid (grid47 pg mg hSa)]
  have hDa : |val tp + -val tm| ≤ 32 := by
    rw [abs_le]; constructor <;> linarith only [p0, p1, m0, m1]
  have fD : Fin64 (tp - tm) := (rn_sub fp fm ap am (by norm_num)).1
  have vD : val (tp - tm) = val tp - val tm := by
    rw [sub_val fD, sub_eq_add_neg, roundAt_of_onGrid (grid47 pg (by
      obtain ⟨i, hi⟩ := mg; exact ⟨-i, by rw [hi]; push_cast; ring⟩) hDa)]
  obtain ⟨gm, em, amq⟩ := rn_mul fm fqm am hqm (by norm_num)
  have vn : val (-(tm * qm)) = -val (tm * qm) := val_neg gm
  have amq' : |val (-(tm * qm))| ≤ 2 * (16 * (679 / 10 ^ 6)) + 1 := by rw [vn, abs_neg]; exact amq
  obtain ⟨gl, el, -⟩ := rn_fma fp fqp (neg_fin gm) ap hqp amq' (by norm_num)
  obtain ⟨hl1, hl2⟩ := hypL_real (a := val tp * val qp) (b := -(val tm * val qm))
    (m := val (-(tm * qm))) rfl (abs_neg _) p0 m0 (by linarith only [hS]) hqp hqm
    (by rw [vn, show -val (tm * qm) - -(val tm * val qm) = -(val (tm * qm) - val tm * val qm) by ring,
          abs_neg, abs_neg]; exact weaken_η em) (weaken_η el)
  refine ⟨fS, fD, gl, by rw [vS]; exact hS, by rw [vS]; linarith only [p1, m1],
    by rw [vD, vS, abs_le]; constructor <;> linarith only [p0, m0], by rw [vS]; exact hl2, ?_⟩
  rw [vD, vS, Real.sinh_eq, sub_div, ← exp_half, ← exp_half]
  set l := ExecFloat.Binary.fma tp qp (-(tm * qm))
  have e : val tp - val tm + val l - (Real.exp (val x - Real.log 2) - Real.exp (-val x - Real.log 2)) =
      (val l - (val tp * val qp + -(val tm * val qm))) +
      ((val tp * val qp + val tp - Real.exp (val x - Real.log 2)) -
        (val tm * val qm + val tm - Real.exp (-val x - Real.log 2))) := by ring
  rw [e]
  have a1 := abs_add_le (val l - (val tp * val qp + -(val tm * val qm)))
      ((val tp * val qp + val tp - Real.exp (val x - Real.log 2)) -
        (val tm * val qm + val tm - Real.exp (-val x - Real.log 2)))
  have a2 := abs_sub (val tp * val qp + val tp - Real.exp (val x - Real.log 2))
        (val tm * val qm + val tm - Real.exp (-val x - Real.log 2))
  linarith only [a1, a2, hl1, hP, hM, p0, m0]

theorem quickSinhF_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x z : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 34 / 10)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt (Real.sinh (val x))) :
    Fin64 (quickSinhF T x z) ∧
      val (quickSinhF T x z) = Model.roundAt fmt (Real.sinh (val x)) := by
  obtain ⟨fS, fh, fl, h1, h2, hh, hl, hV⟩ := quickSinhV hT hs hx hxa
  exact quickHEnd_spec fS fh fl h1 h2 hh hl hV hz

/-- **The kernel of `cosh`** on the first stage's range. -/
theorem quickCoshV {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 34 / 10) :
    Fin64 (quickHS T x) ∧ Fin64 (quickCl T x) ∧ 99 / 100 ≤ val (quickHS T x) ∧
      val (quickHS T x) ≤ 32 ∧ |val (quickCl T x)| ≤ 68 / 10 ^ 5 * val (quickHS T x) ∧
      |val (quickHS T x) + val (quickCl T x) - Real.cosh (val x)| ≤
        4825 / 1000 / 2 ^ 63 * val (quickHS T x) := by
  obtain ⟨⟨fp, fqp, p0, p1, pg, hqp, hP⟩, ⟨fm, fqm, m0, m1, mg, hqm, hM⟩⟩ := quickHF_spec hT hs hx hxa
  unfold quickHS quickCl
  set tp := (quickHF T x).1.1
  set qp := (quickHF T x).1.2
  set tm := (quickHF T x).2.1
  set qm := (quickHF T x).2.2
  have hS := hypS_ge p0 m0 hqp hqm hP hM
  have ap : |val tp| ≤ 16 := by rw [abs_of_pos p0]; exact p1
  have am : |val tm| ≤ 16 := by rw [abs_of_pos m0]; exact m1
  have hSa : |val tp + val tm| ≤ 32 := by rw [abs_of_pos (by linarith only [p0, m0])]; linarith only [p1, m1]
  have fS : Fin64 (tp + tm) := (rn_add fp fm ap am (by norm_num)).1
  have vS : val (tp + tm) = val tp + val tm := by
    rw [add_val fS, roundAt_of_onGrid (grid47 pg mg hSa)]
  obtain ⟨gm, em, amq⟩ := rn_mul fm fqm am hqm (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_fma fp fqp gm ap hqp amq (by norm_num)
  obtain ⟨hl1, hl2⟩ := hypL_real (a := val tp * val qp) (b := val tm * val qm)
    (m := val (tm * qm)) rfl rfl p0 m0 (by linarith only [hS]) hqp hqm (weaken_η em) (weaken_η el)
  refine ⟨fS, gl, by rw [vS]; exact hS, by rw [vS]; linarith only [p1, m1],
    by rw [vS]; exact hl2, ?_⟩
  rw [vS, Real.cosh_eq, add_div, ← exp_half, ← exp_half]
  set l := ExecFloat.Binary.fma tp qp (tm * qm)
  have e : val tp + val tm + val l - (Real.exp (val x - Real.log 2) + Real.exp (-val x - Real.log 2)) =
      (val l - (val tp * val qp + val tm * val qm)) +
      ((val tp * val qp + val tp - Real.exp (val x - Real.log 2)) +
        (val tm * val qm + val tm - Real.exp (-val x - Real.log 2))) := by ring
  rw [e]
  have a1 := abs_add_le (val l - (val tp * val qp + val tm * val qm))
      ((val tp * val qp + val tp - Real.exp (val x - Real.log 2)) +
        (val tm * val qm + val tm - Real.exp (-val x - Real.log 2)))
  have a2 := abs_add_le (val tp * val qp + val tp - Real.exp (val x - Real.log 2))
        (val tm * val qm + val tm - Real.exp (-val x - Real.log 2))
  linarith only [a1, a2, hl1, hP, hM, p0, m0]

theorem quickCoshF_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x z : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 34 / 10)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt (Real.cosh (val x))) :
    Fin64 (quickCoshF T x z) ∧
      val (quickCoshF T x z) = Model.roundAt fmt (Real.cosh (val x)) := by
  obtain ⟨fS, fl, h1, h2, hl, hV⟩ := quickCoshV hT hs hx hxa
  exact quickHEnd_spec fS fS fl h1 h2 (abs_of_nonneg (by linarith only [h1])).le hl hV hz

/-! ## The whole functions -/

theorem wordAbs_hyp : wordAbs wQuickLoS.toNat = 1 / 16 ∧ wordAbs wQuickLoC.toNat = 1 / 2 ^ 26 ∧
    wordAbs wQuickHiH.toNat = 7656119366529843 / 2251799813685248 := by
  change wordAbs 0x3fb0000000000000 = 1 / 16 ∧ wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 ∧
    wordAbs 0x400b333333333333 = 7656119366529843 / 2251799813685248
  unfold wordAbs; norm_num

/-- Past the overflow threshold `|x|` is out of the first stages. -/
theorem hyp_big {X : ℝ} (h : (2 : ℝ) ^ 1024 ≤ Real.cosh X) :
    7656119366529843 / 2251799813685248 ≤ |X| := by
  by_contra hc
  rw [not_le] at hc
  have h4 : |X| ≤ 4 := hc.le.trans (by norm_num)
  have h1 : Real.cosh X ≤ Real.exp |X| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -|X| ≤ |X| by linarith only [abs_nonneg X])
    linarith only [this]
  have h2 : Real.exp |X| ≤ 3 ^ 4 := by
    have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    calc Real.exp |X| ≤ Real.exp (4 * 1) := Real.exp_le_exp.2 (by linarith only [h4])
      _ = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le h3 4
  have h5 : (2 : ℝ) ^ 7 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  norm_num at h5 h2; linarith only [h, h1, h2, h5]

/-- **`sinh` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem quickSinhFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : SinhSpec64CR slow.run)
    (slowName name : String) : SinhSpec64CR (quickSinhFn T slow slowName name).run := by
  rw [funext (quickSinhFn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hlo, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, -, wH⟩ := wordAbs_hyp
  have hslow : ∀ x : Binary64,
      (Fin64 x → |val x| < 1 / 16 ∨ 7656119366529843 / 2251799813685248 ≤ |val x|) →
      quickShellF wQuickLoS wQuickHiH (fun x => quickSinhF T x (slow.run x)) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h => ?_⟩
  · rcases quickShell_ge (lo := wQuickLoS) (by decide) (by decide) (by decide) wL wH
      (fun x => quickSinhF T x (slow.run x)) slow.run x with ⟨-, -, hxa, he⟩ | he
    · rw [he]; exact quickSinhF_spec hT hs hx (hxa.le.trans (by norm_num)) (hcr x hx hb)
    · rw [he]; exact hcr x hx hb
  · rw [hslow x (fun _ => .inr (hyp_big (h.trans (Real.sinh_lt_cosh _).le)))]; exact hhi x hx h
  · rw [hslow x (fun _ => .inr (by
      have h' : (2 : ℝ) ^ 1024 ≤ Real.sinh (-val x) := by rw [Real.sinh_neg]; linarith only [h]
      have := hyp_big (h'.trans (Real.sinh_lt_cosh _).le)
      rwa [abs_neg] at this))]
    exact hlo x hx h
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

/-- **`cosh` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem quickCoshFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : CoshSpec64CR slow.run)
    (slowName name : String) : CoshSpec64CR (quickCoshFn T slow slowName name).run := by
  rw [funext (quickCoshFn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hnan, hinf, hninf⟩ := hS
  obtain ⟨-, wL, wH⟩ := wordAbs_hyp
  have hslow : ∀ x : Binary64,
      (Fin64 x → |val x| < 1 / 2 ^ 26 ∨ 7656119366529843 / 2251799813685248 ≤ |val x|) →
      quickShellF wQuickLoC wQuickHiH (fun x => quickCoshF T x (slow.run x)) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_ge (lo := wQuickLoC) (by decide) (by decide) (by decide) wL wH
      (fun x => quickCoshF T x (slow.run x)) slow.run x with ⟨-, -, hxa, he⟩ | he
    · rw [he]; exact quickCoshF_spec hT hs hx (hxa.le.trans (by norm_num)) (hcr x hx hb)
    · rw [he]; exact hcr x hx hb
  · rw [hslow x (fun _ => .inr (hyp_big h))]; exact hhi x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Sinh
