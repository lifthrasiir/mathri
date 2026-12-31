/-
The programs of `asinpi_pN` and `acospi_pN` on `x·S(x²)` without FMA in the directed modes
(`Mathri.Atanpi.F64.AnyMode.NoFma.Pn.asinpiFn`, …): with a table that passes, the fast path and the tiny
arguments are faithful (the tight programs) or within `2^p` ulp (the loose ones); every other input
takes the faithful program.
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.Pn.Mul
public import Mathri.Atanpi.F64.AnyMode.NoFma.Pn.Fn
public import Mathri.Atanpi.F64.AnyMode.NoFma.Spec
public import Mathri.Atanpi.Spec64
import Mathri.Real.ArcsinTaylor
import Mathri.Atan.F64.Geo.Tier
import Mathri.Atan.F64.SpecReal
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.Atanpi.F64.AnyMode.NoFma.Small
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma.Pn

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Atan Mathri.Atan.Geo Mathri.ArcGeo Mathri.Atanpi
  Mathri.Atanpi.F64.AnyMode Mathri.Atan.F64.AnyMode.NoFma.Pn FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2 (quickShellF)
open Mathri.Exp (quickShell_ge)
open _root_.Real

set_option exponentiation.threshold 2000

/-! ## The programs in the mode `m` -/

theorem ivFixIR_evalM {Γ : List Ty} (m : Mode) (h l : Binary64) (ρ : Env Γ) :
    ivFixIR.evalM m pool (.cons l (.cons h ρ)) = fixDD m (ivMulN m h l).1 (ivMulN m h l).2 := by
  simp only [ivFixIR, Exp.evalM, ivMulNIR_evalM, Env.pushT, List.reverseAux]
  exact fixDDIR_evalM ..

private theorem zero64 : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
  have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem kerNIR_mulIv {cs : List Col} {os : List SL.Op} (m : Mode) (x : Binary64) :
    (kerNIR true cs os (mulIvIR _)).evalM m pool (.cons x .nil) =
      ExecFloat.Binary.mul ((kerM m cs os x).getD 0 (SL.word 0)) (ExecFloat.Binary.ofNatBits wIvH) m := by
  obtain ⟨τ, h1, h2⟩ := kerNIR_evalM (cs := cs) (os := os) m (mulIvIR _) x
  rw [h1]
  simp only [mulIvIR, Exp.evalM, SL.varIR_evalM, SL.vals_runEnvM, h2]
  rfl

/-! ## The values are good -/

/-- What the alternative of `asinpi` must give on a finite `x`: the faithful program, or a good
value. -/
def AsinpiGood (m : Mode) (p : ℤ) (g x : Binary64) : Prop :=
  g = ansF m x ∨ (|val x| < 1 ∧ Near g (asinpiR (val x)) p ∧ (val x = 0 → g = x))

def AcospiGood (m : Mode) (p : ℤ) (g x : Binary64) : Prop :=
  g = ancF m x ∨ (|val x| < 1 ∧ Near g (acospiR (val x)) p)

private theorem hi_word : wordAbs wHiS.toNat = 16351 / 16384 := by
  change wordAbs 0x3fefef8000000000 = _; unfold wordAbs; norm_num

private theorem in_range {x : Binary64} (h2 : |val x| < 16351 / 16384) :
    |val x| < 1 ∧ |val x| ≤ 1 ∧ val x ^ 2 ≤ xMax true := by
  refine ⟨h2.trans (by norm_num), h2.le.trans (by norm_num), ?_⟩
  simp only [xMax, ↓reduceIte]
  rw [← sq_abs]
  have := mul_self_le_mul_self (abs_nonneg _) h2.le
  rw [← sq] at this; norm_num at this ⊢; linarith only [this]

private theorem acos_big {x : ℝ} (h : |x| < 16351 / 16384) : 1 / 2 ^ 8 ≤ Real.arccos x := by
  have h1 : |x| ≤ 1 := h.le.trans (by norm_num)
  obtain ⟨a, b⟩ := abs_le.1 h1
  have c := Real.cos_arccos a b
  have k := Real.one_sub_sq_div_two_le_cos (x := Real.arccos x)
  rw [c] at k
  have f0 := Real.arccos_nonneg x
  have x2 := (le_abs_self x).trans_lt h
  by_contra hc
  have := mul_self_lt_mul_self f0 (not_le.1 hc)
  rw [← sq, ← sq] at this
  norm_num at this k x2
  linarith only [this, k, x2]

private theorem asinpi_range (fast slow : Binary64 → Binary64) (x : Binary64) :
    Fin64 x ∧ 1 / 2 ^ 60 ≤ |val x| ∧ |val x| < 16351 / 16384 ∧
        quickShellF wLoP wHiS fast slow x = fast x ∨ quickShellF wLoP wHiS fast slow x = slow x := by
  rcases quickShell_ge (lo := wLoP) (hi := wHiS) (Lo := 1 / 2 ^ 27) (by decide) (by decide) (by decide)
    (by change wordAbs 0x3e40000000000000 = _; unfold wordAbs; norm_num) hi_word fast slow x with
    ⟨a, b, c, d⟩ | e
  · exact .inl ⟨a, le_trans (by norm_num) b, c, d⟩
  · exact .inr e

private theorem acospi_range (fast slow : Binary64 → Binary64) (x : Binary64) :
    Fin64 x ∧ 1 / 2 ^ 60 ≤ |val x| ∧ |val x| < 16351 / 16384 ∧
        quickShellF wLoCP wHiS fast slow x = fast x ∨ quickShellF wLoCP wHiS fast slow x = slow x := by
  rcases quickShell_ge (lo := wLoCP) (hi := wHiS) (Lo := 1 / 2 ^ 53) (by decide) (by decide) (by decide)
    (by change wordAbs 0x3ca0000000000000 = _; unfold wordAbs; norm_num) hi_word fast slow x with
    ⟨a, b, c, d⟩ | e
  · exact .inl ⟨a, le_trans (by norm_num) b, c, d⟩
  · exact .inr e

private theorem tiny_bound {x : Binary64} (fx : Fin64 x)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLoP.toNat) :
    |val x| ≤ 1 / 2 ^ 27 := by
  rw [word64_abs_toNat, show wLoP.toNat = 0x3e40000000000000 from rfl] at h
  have k := word_cmp fx (c := 0x3e40000000000000) (by norm_num)
  have ew : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
  rw [← ew]; exact (k.1 h).le

/-- Below `2^-27`, `x` is within `2^-55` of `arcsin x`, relatively. -/
private theorem asin_close {x : ℝ} (h : |x| ≤ 1 / 2 ^ 27) :
    |x - arcsin x| ≤ |arcsin x| / 2 ^ 55 ∧ |x| ≤ |arcsin x| := by
  have big := abs_le_arcsin (h.trans (by norm_num))
  refine ⟨?_, big⟩
  have pos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 ^ 27 → |t - arcsin t| ≤ t / 2 ^ 55 := by
    intro t t0 t1
    rcases t0.eq_or_lt with rfl | tp
    · simp
    obtain ⟨a, b⟩ := Mathri.Real.arcsin_taylor3 tp (t1.trans (by norm_num))
    have p3 : t ^ 3 ≤ t / 2 ^ 54 := by
      have := pow_le_pow_left₀ t0 t1 2
      have := mul_le_mul_of_nonneg_left this t0
      rw [show t ^ 3 = t * t ^ 2 by ring]
      exact this.trans (le_of_eq (by ring))
    have p5 : t ^ 5 ≤ t / 2 ^ 108 := by
      have := pow_le_pow_left₀ t0 t1 4
      have := mul_le_mul_of_nonneg_left this t0
      rw [show t ^ 5 = t * t ^ 4 by ring]
      exact this.trans (le_of_eq (by ring))
    have p30 : 0 ≤ t ^ 3 := pow_nonneg t0 3
    rw [abs_sub_comm, abs_le]
    constructor <;> linarith only [a, b, p3, p5, p30, t0]
  have k : |x - arcsin x| ≤ |x| / 2 ^ 55 := by
    rcases le_total 0 x with x0 | x0
    · rw [abs_of_nonneg x0] at h ⊢; exact pos x x0 h
    · rw [abs_of_nonpos x0] at h ⊢
      have := pos (-x) (neg_nonneg.2 x0) h
      rwa [arcsin_neg, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm] at this
  exact k.trans (div_le_div_of_nonneg_right big (by positivity))

private theorem asinpi_linear {y : ℝ} (hy : 0 ≤ y) (hs : y ≤ 1 / 2 ^ 27) :
    |y - arcsin y| ≤ arcsin y / 2 ^ 55 := by
  have h := (asin_close (x := y) (by rwa [abs_of_nonneg hy])).1
  rwa [abs_of_nonneg (arcsin_nonneg.2 hy)] at h

/-- The tiny arm of the tight `asinpi`. -/
private theorem asinpi_tiny {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (fx : Fin64 x) (hx : |val x| ≤ 1 / 2 ^ 27) :
    AsinpiGood m 0 (tinyIR.evalM m pool (.cons x .nil)) x := by
  rw [tinyIR, truncMulIR_evalM]
  have h := iv_small arcsin_neg hm fx hx (asinpi_linear (abs_nonneg _) hx)
  exact .inr ⟨hx.trans_lt (by norm_num), near_weaken h le_rfl, fun z => (iv_small_zero m fx z).1⟩

/-- `mul y wIvH` for a `y` within `1/D` of `v`. -/
private theorem mulIv_near (m : Mode) {y : Binary64} {v : ℝ} (fy : Fin64 y) (hy : |val y - v| ≤ |v| / 2 ^ 34)
    (lo : 1 / 2 ^ 900 ≤ |v|) (up : |v| ≤ 4) {p : ℤ} (hp : 20 ≤ p) :
    Near (ExecFloat.Binary.mul y (ExecFloat.Binary.ofNatBits wIvH) m) (v / π) p := by
  have c := of_decodes (w := wIvH) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  have vC : val (ExecFloat.Binary.ofNatBits wIvH : Binary64) = 5734161139222659 / 2 ^ 54 := by
    rw [c.2]; push_cast; ring
  have hC : |(5734161139222659 : ℝ) / 2 ^ 54 - 1 / π| ≤ 1 / 2 ^ 50 := by
    have h1 := pi_gt_d20
    have h2 := pi_lt_d20
    have hp' : 0 < π := pi_pos
    have e : (5734161139222659 : ℝ) / 2 ^ 54 - 1 / π = (5734161139222659 / 2 ^ 54 * π - 1) / π := by
      field_simp
    rw [e, abs_le, le_div_iff₀ hp', div_le_iff₀ hp']
    norm_num at h1 h2 ⊢
    constructor <;> linarith only [h1, h2]
  have q1 : 318 / 1000 ≤ 1 / π := by
    rw [le_div_iff₀ pi_pos]; linarith only [pi_lt_d4]
  have v0 := abs_nonneg v
  have by' : |val y| ≤ |v| * (101 / 100) := by
    have := abs_sub_abs_le_abs_sub (val y) v
    linarith only [this, hy, v0]
  have C0 : (0 : ℝ) ≤ val (ExecFloat.Binary.ofNatBits wIvH : Binary64) := by rw [vC]; positivity
  have C1 : val (ExecFloat.Binary.ofNatBits wIvH : Binary64) ≤ 319 / 1000 := by rw [vC]; norm_num
  have b : |val y * val (ExecFloat.Binary.ofNatBits wIvH : Binary64)| ≤ |v| * (33 / 100) := by
    rw [abs_mul, abs_of_nonneg C0]
    have := mul_le_mul by' C1 C0 (by positivity)
    linarith only [this, v0]
  have big : |v| * (33 / 100) ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans (by linarith only [up] : |v| * (33 / 100) ≤ 2 ^ 2) ?_
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, e⟩ := mulM_err m fy c.1 (b.trans big)
  have eta : 2 * η ≤ |v| / 2 ^ 90 := by
    have h1 : 2 * η ≤ 1 / 2 ^ 900 / 2 ^ 90 := by
      have : (2 : ℝ) * η = 1 / 2 ^ 1074 := by unfold η; rw [pow_succ]; ring
      rw [this, div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact h1.trans (div_le_div_of_nonneg_right lo (by positivity))
  have u53 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rw [u53] at e
  have eR : v / π = v * (1 / π) := by ring
  have aR : |v / π| = |v| * (1 / π) := by rw [eR, abs_mul, abs_of_pos (one_div_pos.2 pi_pos)]
  have lowR : |v| * (318 / 1000) ≤ |v / π| := by
    rw [aR]; exact mul_le_mul_of_nonneg_left q1 v0
  refine near_of_rel (D := 2 ^ 33) (q := 20) f ?_ (by norm_num) (by norm_num) hp
  have c1 : |(val y - v) * val (ExecFloat.Binary.ofNatBits wIvH : Binary64)| ≤
      |v| / 2 ^ 34 * (319 / 1000) := by
    rw [abs_mul, abs_of_nonneg C0]; exact mul_le_mul hy C1 C0 (by positivity)
  have c2 : |v * (val (ExecFloat.Binary.ofNatBits wIvH : Binary64) - 1 / π)| ≤ |v| / 2 ^ 50 := by
    rw [abs_mul, vC]
    exact (mul_le_mul_of_nonneg_left hC v0).trans (le_of_eq (by ring))
  set C := val (ExecFloat.Binary.ofNatBits wIvH : Binary64)
  set r := val (ExecFloat.Binary.mul y (ExecFloat.Binary.ofNatBits wIvH) m)
  have t := abs_add_le (r - val y * C) ((val y - v) * C + v * (C - 1 / π))
  rw [show r - val y * C + ((val y - v) * C + v * (C - 1 / π)) = r - v / π by rw [eR]; ring] at t
  have t2 := abs_add_le ((val y - v) * C) (v * (C - 1 / π))
  push_cast
  linarith only [t, t2, c1, c2, e, b, eta, lowR, v0]

private theorem asinpi_tinyLo {m : Mode} {p : ℤ} (hp : 20 ≤ p) {x : Binary64}
    (fx : Fin64 x) (hx : |val x| ≤ 1 / 2 ^ 27) :
    AsinpiGood m p (tinyLoIR.evalM m pool (.cons x .nil)) x := by
  simp only [tinyLoIR, Exp.evalM, Env.get]
  obtain ⟨f, h⟩ := iv_small_lo arcsin_neg m fx hx (asinpi_linear (abs_nonneg _) hx)
  refine .inr ⟨hx.trans_lt (by norm_num), ⟨f, h.trans ?_⟩, fun z => (iv_small_zero m fx z).2⟩
  refine mul_le_mul_of_nonneg_right ?_ ((two_zpow_pos _).trans_le (ulp64_ge_min _)).le
  exact le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ (20 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) hp)

theorem asinpi_good {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {cs : List Col}
    (hl : cs.length = 10) (hT : TabOKc Asin4.A (rowOK8M Asin4.A (2 ^ 55)) cs)
    {x : Binary64} (fx : Fin64 x) {g : Binary64}
    (hg : g = quickShellF wLoP wHiS
      (fun x => fixDD m
        (ivMulN m ((kerM m cs asinOps x).getD 20 (SL.word 0)) ((kerM m cs asinOps x).getD 0 (SL.word 0))).1
        (ivMulN m ((kerM m cs asinOps x).getD 20 (SL.word 0)) ((kerM m cs asinOps x).getD 0 (SL.word 0))).2)
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoP.toNat then tinyIR.evalM m pool (.cons x .nil) else ansF m x) x) :
    AsinpiGood m 0 g x := by
  rw [hg]
  rcases asinpi_range _ _ x with ⟨-, h0, h2, e⟩ | e <;> rw [e]
  · obtain ⟨lt, h1, hx⟩ := in_range h2
    refine .inr ⟨lt, near_weaken (ivFix_spec hm
      (ker8M (A := Asin4.A) m ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl hl hT fx h0 h1 hx)) le_rfl, fun z => ?_⟩
    rw [z, abs_zero] at h0; norm_num at h0
  · change AsinpiGood m 0 (if _ then _ else _) x
    split_ifs with t
    · exact asinpi_tiny hm fx (tiny_bound fx t)
    · exact .inl rfl

theorem asinpiLo_good {m : Mode} {cs : List Col} (hl : cs.length = 6)
    (hT : TabOKc Asin4.A (rowOK4M Asin4.A (2 ^ 35)) cs) {p : ℤ} (hp : 20 ≤ p)
    {x : Binary64} (fx : Fin64 x) {g : Binary64}
    (hg : g = quickShellF wLoP wHiS
      (fun x => ExecFloat.Binary.mul ((kerM m cs ops4n x).getD 0 (SL.word 0))
        (ExecFloat.Binary.ofNatBits wIvH) m)
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoP.toNat then tinyLoIR.evalM m pool (.cons x .nil) else ansF m x) x) :
    AsinpiGood m p g x := by
  rw [hg]
  rcases asinpi_range _ _ x with ⟨-, h0, h2, e⟩ | e <;> rw [e]
  · obtain ⟨lt, h1, hx⟩ := in_range h2
    obtain ⟨f, k⟩ := ker4M (A := Asin4.A) m ⟨rfl, rfl⟩ rfl Asin4.ok hl hT fx h0 h1 hx
    have av := abs_le_arcsin h1
    have v4 : |arcsin (val x)| ≤ 4 := abs_le.2
      ⟨by linarith only [neg_pi_div_two_le_arcsin (val x), pi_le_four],
        by linarith only [arcsin_le_pi_div_two (val x), pi_le_four]⟩
    refine .inr ⟨lt, mulIv_near m f ?_ (le_trans (le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0) av) v4 hp, fun z => ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) k
      push_cast; norm_num
    · rw [z, abs_zero] at h0; norm_num at h0
  · change AsinpiGood m p (if _ then _ else _) x
    split_ifs with t
    · exact asinpi_tinyLo hp fx (tiny_bound fx t)
    · exact .inl rfl

/-- The tiny arm of `acospi` is the faithful program's. -/
private theorem acospi_tiny {m : Mode} {x : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLoCP.toNat) :
    ancNear m x = ancF m x := by
  unfold ancF
  exact (ite_eq_left (show (bits64 x &&& 0x7fffffffffffffff#64).toNat <
    (0x3ca0000000000000#64).toNat from h)).symm

theorem acospi_good {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {cs : List Col}
    (hl : cs.length = 10) (hT : TabOKc Asin4.A (rowOK8cM Asin4.A (3 * 2 ^ 53)) cs)
    {x : Binary64} (fx : Fin64 x) {g : Binary64}
    (hg : g = quickShellF wLoCP wHiS
      (fun x => fixDD m
        (ivMulN m ((kerM m cs acosOps x).getD 4 (SL.word 0)) ((kerM m cs acosOps x).getD 0 (SL.word 0))).1
        (ivMulN m ((kerM m cs acosOps x).getD 4 (SL.word 0)) ((kerM m cs acosOps x).getD 0 (SL.word 0))).2)
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoCP.toNat then ancNear m x else ancF m x) x) : AcospiGood m 0 g x := by
  rw [hg]
  rcases acospi_range _ _ x with ⟨-, h0, h2, e⟩ | e <;> rw [e]
  · obtain ⟨lt, h1, hx⟩ := in_range h2
    exact .inr ⟨lt, near_weaken (ivFix_spec hm
      (ker8cM (A := Asin4.A) m ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl hl hT fx h0 h1 hx (acos_big h2))) le_rfl⟩
  · change AcospiGood m 0 (if _ then _ else _) x
    split_ifs with t
    · exact .inl (acospi_tiny t)
    · exact .inl rfl

theorem acospiLo_good {m : Mode} {cs : List Col} (hl : cs.length = 6)
    (hT : TabOKc Asin4.A (rowOK4cM Asin4.A (2 ^ 34)) cs) {p : ℤ} (hp : 20 ≤ p)
    {x : Binary64} (fx : Fin64 x) {g : Binary64}
    (hg : g = quickShellF wLoCP wHiS
      (fun x => ExecFloat.Binary.mul ((kerM m cs ops4nc x).getD 0 (SL.word 0))
        (ExecFloat.Binary.ofNatBits wIvH) m)
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoCP.toNat then ancNear m x else ancF m x) x) : AcospiGood m p g x := by
  rw [hg]
  rcases acospi_range _ _ x with ⟨-, h0, h2, e⟩ | e <;> rw [e]
  · obtain ⟨lt, h1, hx⟩ := in_range h2
    obtain ⟨f, k⟩ := ker4cM (A := Asin4.A) m ⟨rfl, rfl⟩ rfl Asin4.ok hl hT fx h0 h1 hx
    have big := acos_big h2
    have f0 := Real.arccos_nonneg (val x)
    have v4 : |arccos (val x)| ≤ 4 := by
      rw [abs_of_nonneg f0]; exact (Real.arccos_le_pi _).trans Real.pi_le_four
    have lo : 1 / 2 ^ 900 ≤ |arccos (val x)| := by
      rw [abs_of_nonneg f0]
      exact le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) big
    refine .inr ⟨lt, mulIv_near m f ?_ lo v4 hp⟩
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) k
    norm_num
  · change AcospiGood m p (if _ then _ else _) x
    split_ifs with t
    · exact .inl (acospi_tiny t)
    · exact .inl rfl

/-! ## What a certified program with such an alternative keeps -/

theorem asinpi_alt {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AsinpiSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x, Fin64 x →
      AsinpiGood m p (g.runM m x) x)
    (m : Mode) (hm : m.InC) : AsinpiSpec64 (f.runAlt64 g wAnfInf m) p := by
  have H := asinpi_alt_nf_spec hp hf "mathri_asinpi_full_any_nf" m hm
  have key : ∀ x, f.runAlt64 g wAnfInf m x =
        f.runAlt64 (ansFn "mathri_asinpi_full_any_nf") wAnfInf m x ∨
      (|val x| < 1 ∧ Near (f.runAlt64 g wAnfInf m x) (asinpiR (val x)) p ∧
        (val x = 0 → f.runAlt64 g wAnfInf m x = x) ∧ Fin64 x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · have fx := (anf_inf_cond.1 h.2)
      rcases hg m (hm.resolve_left h.1) x fx with e | ⟨a, b, c⟩
      · exact .inl (e.trans (ansFn_runM ..).symm)
      · exact .inr ⟨a, b, c, fx⟩
    · exact .inl rfl
  have q1 : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have q2 : Fin64 (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) = -1 := by
    have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  obtain ⟨h1, ⟨h2, h3, h4, h5⟩⟩ := H
  refine ⟨fun x hx hx1 => ?_, ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩⟩
  · rcases key x with e | ⟨-, k, -⟩
    · rw [e]; exact h1 x hx hx1
    · exact k
  · rcases key x with e | ⟨a, -, -, fx⟩
    · rw [e]; exact h2 x hx
    · exact absurd ⟨fx, a.le⟩ hx
  · rcases key x with e | ⟨-, -, c, -⟩
    · rw [e]; exact h3 x hx h0
    · exact c h0
  · rcases key (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) with e | ⟨a, -⟩
    · rw [e]; exact h4
    · rw [q1.2, abs_one] at a; exact absurd a (lt_irrefl _)
  · rcases key (ExecFloat.Binary.ofNatBits 0xbff0000000000000) with e | ⟨a, -⟩
    · rw [e]; exact h5
    · rw [q2.2, abs_neg, abs_one] at a; exact absurd a (lt_irrefl _)

theorem acospi_alt {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AcospiSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x, Fin64 x →
      AcospiGood m p (g.runM m x) x)
    (m : Mode) (hm : m.InC) : AcospiSpec64 (f.runAlt64 g wAnfInf m) p := by
  have H := acospi_alt_nf_spec hp hf "mathri_acospi_full_any_nf" m hm
  have key : ∀ x, f.runAlt64 g wAnfInf m x =
        f.runAlt64 (ancFn "mathri_acospi_full_any_nf") wAnfInf m x ∨
      (|val x| < 1 ∧ Near (f.runAlt64 g wAnfInf m x) (acospiR (val x)) p ∧ Fin64 x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · have fx := (anf_inf_cond.1 h.2)
      rcases hg m (hm.resolve_left h.1) x fx with e | ⟨a, b⟩
      · exact .inl (e.trans (ancFn_runM ..).symm)
      · exact .inr ⟨a, b, fx⟩
    · exact .inl rfl
  obtain ⟨h1, h2⟩ := H
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · rcases key x with e | ⟨-, k, -⟩
    · rw [e]; exact h1 x hx hx1
    · exact k
  · rcases key x with e | ⟨a, -, fx⟩
    · rw [e]; exact h2 x hx
    · exact absurd ⟨fx, a.le⟩ hx

end Mathri.Atanpi.F64.AnyMode.NoFma.Pn
