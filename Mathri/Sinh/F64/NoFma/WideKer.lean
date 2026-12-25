/-
The two exponentials of the FMA-free `sinh` and `cosh` on tables: the kernel of the first stages of
`_cr` (`Mathri.Sinh.quickHF`) with each `fma(a, b, c)` as `a·b + c` and the reduction of
`Mathri.Sinh.nfRed_spec`, on `|x| ≤ 620`:

    e = r²·C4 + 1/2;  o = C3·r
    qp = r²·(e + o) + (r + (lp·r + lp))       tp + tp·qp ≈ e^x/2
    qm = r²·(e - o) + ((lm - lm·r) - r)       tm + tm·qm ≈ e^-x/2

A product rounded on its own moves the result by less than `2^-70`: the real estimates of the kernel
with FMA (`hypP_real`, `quickHQ_real`, `quickHV_err`) hold for values shifted by what the products
round off, and give `3.44·2^-63` relatively where they give 3.43 (`nfHF_spec`).
-/
module

public import Mathri.Sinh.F64.NoFma.WideRed
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Sinh.F64.CR.HypQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `e ± o`. -/
def nfHPF (sub : Bool) (r : Binary64) : Binary64 :=
  let e := r * r * d64 wQC4 + d64 wQC2
  let o := d64 wQC3 * r
  if sub then e - o else e + o

/-- The kernel: `(tp, qp, tm, qm)`. -/
def nfHF (T : List (BitVec 64)) (x : Binary64) : (Binary64 × Binary64) × (Binary64 × Binary64) :=
  let r := nfRR x
  let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (nfRS x))
  let u := 0xfffffffffffffc00#64 - v
  let lp := quickTrF T v
  let lm := quickTrF T u
  ((quickTF T v, r * r * nfHPF false r + (r + (lp * r + lp))),
    (quickTF T u, r * r * nfHPF true r + ((lm - lm * r) - r)))

/-! ## The polynomials -/

/-- `e ± o`, less what the product in `e` rounds off. -/
private theorem nfP_round (sub : Bool) {r : Binary64} {z : ℝ} (fr : Fin64 r)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrz : |val r - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) :
    let σ : ℝ := if sub then -1 else 1
    Fin64 (nfHPF sub r) ∧ |val (nfHPF sub r)| ≤ 503 / 1000 ∧ ∃ δ : ℝ, |δ| ≤ 1 / 2 ^ 76 ∧
      |val (nfHPF sub r) - δ| ≤ 503 / 1000 ∧
      |val (nfHPF sub r) - δ - (1 / 2 + σ * z * (rC3 + σ * z * rC4))| ≤ 3 / 2 ^ 54 := by
  intro σ
  obtain ⟨f2, v2, f3, v3, f4, v4⟩ := wQC_spec
  have hr : |val r| ≤ 6770 / 10 ^ 7 := by have := abs_le_of_sub hrz; linarith only [this, hz]
  have b2 : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 wQC3)| ≤ 17 / 100 := by rw [v3]; norm_num [abs_le]
  have b4 : |val (d64 wQC4)| ≤ 1 / 20 := by rw [v4]; norm_num [abs_le]
  obtain ⟨gw, -, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  have ew := rnd_lt (v := val r * val r) 20 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gw] at ew
  have hw : |val (r * r)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub ew; have h2 := pm hr hr; norm_num at this h2 ⊢; linarith only [this, h2]
  obtain ⟨g1, -, -⟩ := rn_mul gw f4 hw b4 (by norm_num)
  have e1 := rnd_lt (v := val (r * r) * val (d64 wQC4)) 23 (by norm_num) ((pm hw b4).trans (by norm_num))
  rw [← mul_val g1] at e1
  have h1 : |val (r * r * d64 wQC4)| ≤ 1 / 2 ^ 22 := by
    have := abs_le_of_sub e1; have h2 := pm hw b4; norm_num at this h2 ⊢; linarith only [this, h2]
  obtain ⟨ge, -, -⟩ := rn_add g1 f2 h1 b2 (by norm_num)
  obtain ⟨go, -, ao⟩ := rn_mul f3 fr b3 hr (by norm_num)
  have hE : |val (r * r * d64 wQC4) + val (d64 wQC2)| ≤ 501 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add h1 b2).trans (by norm_num))
  have ee := rnd_lt 0 (by norm_num) (hE.trans (by norm_num))
  rw [← add_val ge] at ee
  have hO : |val (d64 wQC3) * val r| ≤ 116 / 10 ^ 6 := (pm b3 hr).trans (by norm_num)
  have eo := rnd_lt 13 (by norm_num) (hO.trans (by norm_num))
  rw [← mul_val go] at eo
  set e := r * r * d64 wQC4 + d64 wQC2
  set o := d64 wQC3 * r
  have he : |val e| ≤ 5011 / 10000 := by
    have := abs_le_of_sub ee; norm_num at this hE ⊢; linarith only [this, hE]
  have ho : |val o| ≤ 117 / 10 ^ 6 := by
    have := abs_le_of_sub eo; norm_num at this hO ⊢; linarith only [this, hO]
  set δ := val (r * r * d64 wQC4) - val (r * r) * val (d64 wQC4) with hδ
  have hδa : |δ| ≤ 1 / 2 ^ 76 := e1.trans (by norm_num)
  have ee' : |val e - δ - (val (r * r) * rC4 + 1 / 2)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200 := by
    have q : val e - δ - (val (r * r) * rC4 + 1 / 2) =
        val e - (val (r * r * d64 wQC4) + val (d64 wQC2)) := by
      rw [hδ, v4, v2]; unfold rC4; ring
    rw [q]; exact ee.trans (by norm_num)
  have eo' : |val o - rC3 * val r| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200 := by
    rw [v3] at eo; change |val o - 750599952838479 / 4503599627370496 * val r| ≤ _
    refine eo.trans (by norm_num)
  have fin : ∀ {p : ℝ}, |p| ≤ 5024 / 10000 → |p| ≤ 503 / 1000 ∧ |p - δ| ≤ 503 / 1000 := fun h =>
    ⟨h.trans (by norm_num), (abs_sub _ _).trans (by norm_num at hδa ⊢; linarith only [h, hδa])⟩
  cases sub
  · obtain ⟨gp, -, -⟩ := rn_add ge go he ho (by norm_num)
    have hS : |val e + val o| ≤ 502 / 1000 :=
      (abs_add_le _ _).trans ((add_le_add he ho).trans (by norm_num))
    have ep := rnd_lt 0 (by norm_num) (hS.trans (by norm_num))
    rw [← add_val gp] at ep
    obtain ⟨p1, p2⟩ := fin (p := val (e + o)) (by
      have := abs_le_of_sub ep; norm_num at this hS ⊢; linarith only [this, hS])
    refine ⟨gp, p1, δ, hδa, p2, ?_⟩
    refine hypP_real (σ := 1) (e := val e - δ) (by norm_num) (by norm_num) hz hrz hr ew ee' eo' ?_
    rw [one_mul]
    exact le_of_eq_of_le (congrArg _ (show val (e + o) - δ - (val e - δ + val o) =
      val (e + o) - (val e + val o) by ring)) ep
  · obtain ⟨gp, -, -⟩ := rn_sub ge go he ho (by norm_num)
    have hS : |val e - val o| ≤ 502 / 1000 :=
      (abs_sub _ _).trans ((add_le_add he ho).trans (by norm_num))
    have ep := rnd_lt 0 (by norm_num) (hS.trans (by norm_num))
    rw [← sub_val gp] at ep
    obtain ⟨p1, p2⟩ := fin (p := val (e - o)) (by
      have := abs_le_of_sub ep; norm_num at this hS ⊢; linarith only [this, hS])
    refine ⟨gp, p1, δ, hδa, p2, ?_⟩
    refine hypP_real (σ := -1) (e := val e - δ) (by norm_num) (by norm_num) hz hrz hr ew ee' eo' ?_
    rw [neg_one_mul]
    exact le_of_eq_of_le (congrArg _ (show val (e - o) - δ - (val e - δ + -val o) =
      val (e - o) - (val e - val o) by ring)) ep

/-- `q` from `s ≈ ρ + lam·(1 + ρ)`, for either sign; `z` is within `2^-77` of `Z`. -/
private theorem nfQ_end {r s p : Binary64} {ρ z Z lam l δ : ℝ} (fr : Fin64 r) (fs : Fin64 s) (fp : Fin64 p)
    (hρ : val r * val r = ρ * ρ) (hr : |val r| ≤ 6770 / 10 ^ 7) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hZ : |Z| ≤ 67691 / 10 ^ 8) (hzZ : |z - Z| ≤ 1 / 2 ^ 77)
    (hrz : |ρ - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) (hlam : |lam| ≤ 1 / 2 ^ 42) (hp : |val p| ≤ 503 / 1000)
    (hδ : |δ| ≤ 1 / 2 ^ 76) (hp' : |val p - δ| ≤ 503 / 1000)
    (ep : |val p - δ - (1 / 2 + z * (rC3 + z * rC4))| ≤ 3 / 2 ^ 54)
    (el : |l - lam * (1 + ρ)| ≤ 1 / 2 ^ 90) (es : |val s - (ρ + l)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200)
    (hs : |val s| ≤ 6772 / 10 ^ 7) :
    Fin64 (r * r * p + s) ∧ ∃ Δ : ℝ, |Δ| ≤ 1 / 2 ^ 70 ∧ |val (r * r * p + s) - Δ -
      (Real.exp Z - 1 + lam * (1 + (Real.exp Z - 1)))| ≤ 3425 / 1000 / 2 ^ 63 := by
  obtain ⟨gw, -, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  have ew := rnd_lt (v := val r * val r) 20 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gw] at ew
  have hw : |val (r * r)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub ew; have h2 := pm hr hr; norm_num at this h2 ⊢; linarith only [this, h2]
  obtain ⟨g1, -, -⟩ := rn_mul gw fp hw hp (by norm_num)
  have hwp := pm hw hp
  have e1 := rnd_lt (v := val (r * r) * val p) 19 (by norm_num) (hwp.trans (by norm_num))
  rw [← mul_val g1] at e1
  have h1 : |val (r * r * p)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub e1; norm_num at this hwp ⊢; linarith only [this, hwp]
  obtain ⟨gq, -, -⟩ := rn_add g1 fs h1 hs (by norm_num)
  have hQ : |val (r * r * p) + val s| ≤ 1 / 2 ^ 10 :=
    (abs_add_le _ _).trans ((add_le_add h1 hs).trans (by norm_num))
  have eq := rnd_lt 10 (by norm_num) hQ
  rw [← add_val gq] at eq
  rw [hρ] at ew
  set q := r * r * p + s
  set w := val (r * r)
  set δ' := val (r * r * p) - w * val p with hδ'
  have key := quickHQ_real (q := val q - δ' - w * δ) hz hrz hlam ew ep hp' el es (by
    rw [show val q - δ' - w * δ - (w * (val p - δ) + val s) = val q - (val (r * r * p) + val s) by
      rw [hδ']; ring]
    exact eq.trans (by norm_num))
  -- the target at `Z`
  have hE : |Real.exp z - Real.exp Z| ≤ 1 / 2 ^ 75 := by
    have h1 : |Real.exp (z - Z) - 1| ≤ 2 * |z - Z| := Real.abs_exp_sub_one_le (hzZ.trans (by norm_num))
    have h2 : |Real.exp Z| ≤ 1002 / 1000 := by
      have := quickEE hZ; have h3 := abs_le_of_sub this; rw [abs_one] at h3
      norm_num at h3 ⊢; linarith only [h3]
    have e : Real.exp z - Real.exp Z = Real.exp Z * (Real.exp (z - Z) - 1) := by
      rw [mul_sub, ← Real.exp_add]; ring_nf
    rw [e]; refine (pm h2 (h1.trans (mul_le_mul_of_nonneg_left hzZ (by norm_num)))).trans ?_
    norm_num
  refine ⟨gq, δ' + w * δ + (1 + lam) * (Real.exp z - Real.exp Z), ?_, le_of_eq_of_le ?_ key⟩
  · have a1 := abs_add_le (δ' + w * δ) ((1 + lam) * (Real.exp z - Real.exp Z))
    have a2 := abs_add_le δ' (w * δ)
    have m1 := pm hw hδ
    have m2 := pm ((abs_add_le 1 lam).trans (add_le_add (le_of_eq abs_one) hlam)) hE
    norm_num [-abs_mul] at e1 m1 m2 ⊢; linarith only [a1, a2, m1, m2, e1]
  · congr 1; ring

/-- What the kernel gives for one of the exponentials, `X` with `e^X`. -/
def NfHalf (t q : Binary64) (X : ℝ) : Prop :=
  Fin64 t ∧ Fin64 q ∧ 0 < val t ∧ val t ≤ 2 ^ 900 ∧ |val q| ≤ 680 / 10 ^ 6 ∧
    |val t * val q + val t - Real.exp X| ≤ 344 / 100 / 2 ^ 63 * val t

private theorem nfHalf_of {t q : Binary64} {X Z h lam A Δ : ℝ} {n k : ℤ} {j : ℕ} (ft : Fin64 t)
    (fq : Fin64 q) (vt : val t = h * 2 ^ k) (h1 : 1 ≤ h) (h2 : h ≤ 1998 / 1000)
    (hlam : |lam| ≤ 1 / 2 ^ 42) (hA : A = 2 ^ ((j : ℝ) / 512))
    (hT : |h * (1 + lam) - A| ≤ h * (1 + lam) / 2 ^ 74) (hZ : |Z| ≤ 67691 / 10 ^ 8)
    (hZX : Z = X - n * (Real.log 2 / 512)) (hn : n = 512 * k + j) (hk2 : k ≤ 899)
    (hΔ : |Δ| ≤ 1 / 2 ^ 70)
    (hq : |val q - Δ - (Real.exp Z - 1 + lam * (1 + (Real.exp Z - 1)))| ≤ 3425 / 1000 / 2 ^ 63) :
    NfHalf t q X := by
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := quickHV_err hk h1 hlam hT hZ hq
  have vt' : val t = 2 ^ k * h := by rw [vt, mul_comm]
  have ht0 : 0 < val t := by rw [vt']; exact mul_pos hk (by linarith only [h1])
  refine ⟨ft, fq, ht0, ?_, ?_, ?_⟩
  · rw [vt']
    have a1 : (2 : ℝ) ^ k ≤ 2 ^ (899 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    have a2 := mul_le_mul a1 (h2.trans (by norm_num : (1998 / 1000 : ℝ) ≤ 2)) (by linarith only [h1])
      (two_zpow_pos 899).le
    refine a2.trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ (899 : ℤ) = 2 ^ 899 from by norm_cast, ← pow_succ]
  · have := abs_add_le (val q - Δ) Δ
    rw [sub_add_cancel] at this
    norm_num at hΔ ⊢; linarith only [this, hqa, hΔ]
  · rw [← vt', hA, ← quickExp hZX hn] at hV
    have m := pm (abs_of_pos ht0).le hΔ
    have := abs_add_le (val t * (val q - Δ) + val t - Real.exp X) (val t * Δ)
    rw [show val t * (val q - Δ) + val t - Real.exp X + val t * Δ =
      val t * val q + val t - Real.exp X by ring] at this
    norm_num [-abs_mul] at m hV ⊢; linarith only [this, m, hV, ht0]

/-- **The kernel.** Below `1` the two values are multiples of `2^-47`, at most 16. -/
theorem nfHF_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 620) :
    NfHalf (nfHF T x).1.1 (nfHF T x).1.2 (val x - Real.log 2) ∧
      NfHalf (nfHF T x).2.1 (nfHF T x).2.2 (-val x - Real.log 2) ∧
      (|val x| ≤ 34 / 10 → val (nfHF T x).1.1 ≤ 16 ∧ (∃ a : ℤ, val (nfHF T x).1.1 = a / 2 ^ 47) ∧
        val (nfHF T x).2.1 ≤ 16 ∧ ∃ a : ℤ, val (nfHF T x).2.1 = a / 2 ^ 47) := by
  obtain ⟨n, z, hN, fr, hrz, hzZ, hz, hZ, hmod⟩ := nfRed_spec hx hxa
  obtain ⟨n1, n2⟩ : -458001 ≤ n ∧ n ≤ 458001 := by
    obtain ⟨a, b⟩ := abs_le.1 hN
    exact ⟨by have : ((-458001 : ℤ) : ℝ) ≤ n := by push_cast; exact a
              exact_mod_cast this, by exact_mod_cast b⟩
  have hw := toNatBits_lt64 (nfRS x)
  have hr : |val (nfRR x)| ≤ 6770 / 10 ^ 7 := by have := abs_le_of_sub hrz; linarith only [this, hz]
  unfold nfHF
  dsimp only
  set w := ExecFloat.Binary.toNatBits (nfRS x)
  set r := nfRR x
  have hu : 0xfffffffffffffc00#64 - BitVec.ofNat 64 w = BitVec.ofNat 64 (2 ^ 65 - 1024 - w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  obtain ⟨k, j, h, lam, m, hj, hnk, hm, ft, ftr, vt, vtr, h1, h2, hlam, hTj⟩ :=
    quickTH_spec hT hs w (n - 512) (by omega) (by omega) (by omega)
  obtain ⟨k', j', h', lam', m', hj', hnk', hm', ft', ftr', vt', vtr', h1', h2', hlam', hTj'⟩ :=
    quickTH_spec hT hs (2 ^ 65 - 1024 - w) (-n - 512) (by omega) (by omega) (by omega)
  rw [hu]
  -- `l = lam·r ± lam`
  have line : ∀ {lm : Binary64} {ℓ : ℝ}, Fin64 lm → val lm = ℓ → |ℓ| ≤ 1 / 2 ^ 42 →
      Fin64 (lm * r) ∧ |val (lm * r)| ≤ 1 / 2 ^ 51 ∧ |val (lm * r) - ℓ * val r| ≤ 1 / 2 ^ 100 := by
    intro lm ℓ f v hl
    obtain ⟨g, -, -⟩ := rn_mul (A := 1 / 2 ^ 42) f fr (by rw [v]; exact hl) hr (by norm_num)
    have hp := pm hl hr
    have e := rnd_lt (v := val lm * val r) 52 (by norm_num) (by rw [v]; exact hp.trans (by norm_num))
    rw [← mul_val g, v] at e
    have := abs_le_of_sub e
    refine ⟨g, ?_, e.trans (by norm_num)⟩
    norm_num [-abs_mul] at this hp ⊢; linarith only [this, hp]
  refine ⟨?_, ?_, fun hx3 => ?_⟩
  · obtain ⟨fp, hp, δ, hδ, hp', ep⟩ := nfP_round false fr hz hrz
    simp only [Bool.false_eq_true, ite_false, one_mul] at ep
    obtain ⟨g1, a1, e1⟩ := line ftr vtr hlam
    set lp := quickTrF T (BitVec.ofNat 64 w)
    have hlp : |val lp| ≤ 1 / 2 ^ 42 := by rw [vtr]; exact hlam
    obtain ⟨g2, -, -⟩ := rn_add g1 ftr a1 hlp (by norm_num)
    have hL : |val (lp * r) + val lp| ≤ 1 / 2 ^ 41 :=
      (abs_add_le _ _).trans ((add_le_add a1 hlp).trans (by norm_num))
    have e2 := rnd_lt 41 (by norm_num) hL
    rw [← add_val g2] at e2
    have hl : |val (lp * r + lp)| ≤ 1 / 2 ^ 40 := by
      have := abs_le_of_sub e2; norm_num at this hL ⊢; linarith only [this, hL]
    obtain ⟨g3, -, -⟩ := rn_add fr g2 hr hl (by norm_num)
    have hs0 : |val r + val (lp * r + lp)| ≤ 6771 / 10 ^ 7 :=
      (abs_add_le _ _).trans ((add_le_add hr hl).trans (by norm_num))
    have es := rnd_lt 10 (by norm_num) (hs0.trans (by norm_num))
    rw [← add_val g3] at es
    obtain ⟨fq, Δ, hΔ, hq⟩ := nfQ_end (ρ := val r) (lam := lam) (l := val (lp * r + lp)) fr g3 fp rfl hr
      hz hZ hzZ hrz hlam hp hδ hp' ep (by
        rw [show val (lp * r + lp) - lam * (1 + val r) = (val (lp * r + lp) - (val (lp * r) + val lp)) +
          (val (lp * r) - lam * val r) by rw [vtr]; ring]
        exact (abs_add_le _ _).trans ((add_le_add e2 e1).trans (by norm_num))) es (by
        have := abs_le_of_sub es; norm_num at this hs0 ⊢; linarith only [this, hs0])
    exact nfHalf_of ft fq vt h1 h2 hlam rfl hTj hZ (by push_cast; ring) hnk (by omega) hΔ hq
  · obtain ⟨fp, hp, δ, hδ, hp', ep⟩ := nfP_round true fr hz hrz
    simp only [ite_true, neg_one_mul] at ep
    obtain ⟨g1, a1, e1⟩ := line ftr' vtr' hlam'
    set lm := quickTrF T (BitVec.ofNat 64 (2 ^ 65 - 1024 - w))
    have hlm : |val lm| ≤ 1 / 2 ^ 42 := by rw [vtr']; exact hlam'
    obtain ⟨g2, -, -⟩ := rn_sub ftr' g1 hlm a1 (by norm_num)
    have hL : |val lm - val (lm * r)| ≤ 1 / 2 ^ 41 :=
      (abs_sub _ _).trans ((add_le_add hlm a1).trans (by norm_num))
    have e2 := rnd_lt 41 (by norm_num) hL
    rw [← sub_val g2] at e2
    have hl : |val (lm - lm * r)| ≤ 1 / 2 ^ 40 := by
      have := abs_le_of_sub e2; norm_num at this hL ⊢; linarith only [this, hL]
    obtain ⟨g3, -, -⟩ := rn_sub g2 fr hl hr (by norm_num)
    have hs0 : |val (lm - lm * r) - val r| ≤ 6771 / 10 ^ 7 :=
      (abs_sub _ _).trans ((add_le_add hl hr).trans (by norm_num))
    have es := rnd_lt 10 (by norm_num) (hs0.trans (by norm_num))
    rw [← sub_val g3] at es
    obtain ⟨fq, Δ, hΔ, hq⟩ := nfQ_end (ρ := -val r) (z := -z) (Z := -(val x - n * (Real.log 2 / 512)))
      (lam := lam') (l := val (lm - lm * r)) fr g3 fp (by ring) hr (by rw [abs_neg]; exact hz)
      (by rw [abs_neg]; exact hZ) (by rw [← neg_sub_neg, neg_neg, neg_neg, abs_sub_comm]; exact hzZ)
      (by rw [show -val r - -z = -(val r - z) by ring, abs_neg]; exact hrz) hlam' hp hδ hp' ep (by
        rw [show val (lm - lm * r) - lam' * (1 + -val r) = (val (lm - lm * r) - (val lm - val (lm * r))) -
          (val (lm * r) - lam' * val r) by rw [vtr']; ring]
        exact (abs_sub _ _).trans ((add_le_add e2 e1).trans (by norm_num)))
      (by rw [show -val r + val (lm - lm * r) = val (lm - lm * r) - val r by ring]; exact es) (by
        have := abs_le_of_sub es; norm_num at this hs0 ⊢; linarith only [this, hs0])
    exact nfHalf_of ft' fq vt' h1' h2' hlam' rfl hTj' (by rw [abs_neg]; exact hZ)
      (by push_cast; ring) hnk' (by omega) hΔ hq
  · obtain ⟨m1, m2⟩ := abs_le.1 (quickN (N := 2512) hx3 hZ (by norm_num))
    have grid : ∀ {h : ℝ} {k m : ℤ}, h = m / 2 ^ 41 → 1 ≤ h → h ≤ 1998 / 1000 → -6 ≤ k → k ≤ 3 →
        h * 2 ^ k ≤ 16 ∧ ∃ a : ℤ, h * 2 ^ k = a / 2 ^ 47 := by
      intro h k m hm h1 h2 hk1 hk2
      refine ⟨?_, ?_⟩
      · have : (2 : ℝ) ^ k ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
        exact (mul_le_mul h2 this (two_zpow_pos k).le (by norm_num)).trans (by norm_num)
      · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + 6 by omega)
        refine ⟨m * 2 ^ i, ?_⟩
        rw [hm, show k = (i : ℤ) - 6 by omega, zpow_sub₀ (by norm_num), zpow_natCast]
        push_cast; norm_num; ring
    obtain ⟨p1, p2⟩ := grid hm h1 h2 (k := k) (by omega) (by omega)
    obtain ⟨q1, q2⟩ := grid hm' h1' h2' (k := k') (by omega) (by omega)
    rw [vt, vt']
    exact ⟨p1, p2, q1, q2⟩

end Mathri.Sinh
