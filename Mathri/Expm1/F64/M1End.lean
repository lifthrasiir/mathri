/-
Proofs of the ends of the fast paths that the binary64 `b^x - 1` share (`Mathri.Expm1.F64.M1Fn`), for
a kernel within `ε·t` of `b^x` whose `t - 1` is exact (`M1OK`):

* `m1CREnd_spec`: the rounding test, for `D ≥ ε + 2^-64`;
* `m1P_faithful`: with no test, faithful where `ε·t` is at most `2^-54·|Y|`;
* `m1InEnds_spec`: the neighbour test, for `D` above `ε` and the rounding of `t·q ± w`, where `D·t` is
  below a quarter of half a unit of `t - 1`
  (`m1In_pre`, `m1In_post`: what does not depend on how the ends round);
* `m1OK_small`: those two conditions, from a lower bound on `|Y|` (`expm1_ge`);
* `m1Shell`, `m1Shell_out`: the inputs of a fast path, `lo ≤ |x| < hi`, and `slow` on the others.
-/
module

public import Mathri.Expm1.F64.M1Fn
public import Mathri.F64.Ops
public import Mathri.F64.Scale
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.NbrS
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the kernel promises for `Y = b^x - 1`: `t + t·q` within `ε·t` of `b^x`, `t - 1` exact. -/
structure M1OK (t q : Binary64) (Y ε : ℝ) : Prop where
  ft : Fin64 t
  fq : Fin64 q
  t1 : 1 / 2 ^ 13 ≤ val t
  t2 : val t ≤ 2 ^ 12
  grid : OnGrid (val t - 1)
  hq : |val q| ≤ 679 / 10 ^ 6
  hV : |val t * val q + val t - (Y + 1)| ≤ ε * val t

private theorem one_spec : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact_mod_cast this

/-- `A = t - 1`. -/
theorem m1SubOne {t : Binary64} (ft : Fin64 t) (t0 : 0 < val t) (t2 : val t ≤ 2 ^ 12)
    (hg : OnGrid (val t - 1)) :
    Fin64 (t - d64 wOne64) ∧ val (t - d64 wOne64) = val t - 1 ∧ |val (t - d64 wOne64)| ≤ 2 ^ 13 := by
  obtain ⟨f1, v1⟩ := one_spec
  have hta : |val t| ≤ 2 ^ 12 := by rw [abs_of_pos t0]; exact t2
  have fA := (rn_sub ft f1 hta (by rw [v1, abs_one]) (by norm_num)).1
  have vA : val (t - d64 wOne64) = val t - 1 := by rw [sub_exact fA (by rw [v1]; exact hg), v1]
  refine ⟨fA, vA, ?_⟩
  rw [vA, abs_le]; constructor <;> norm_num at t2 ⊢ <;> linarith only [t0, t2]

/-- **The rounding test.** -/
theorem m1CREnd_spec {D : ℕ} {d ε : ℚ} (hD : decodes D d = true)
    (hd : ε + 1 / 2 ^ 64 + 1 / 2 ^ 90 ≤ d) (hd2 : |d| ≤ 1 / 2 ^ 60) {t q z : Binary64} {Y : ℝ}
    (h : M1OK t q Y ε) (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (m1CREnd D t q z) ∧ val (m1CREnd D t q z) = Model.roundAt fmt Y := by
  obtain ⟨ft, fq, t1, t2, hg, hq, hV⟩ := h
  have ht0 : 0 < val t := lt_of_lt_of_le (by norm_num) t1
  obtain ⟨fD, vD⟩ := of_decodes hD
  have hd' : (ε : ℝ) + 1 / 2 ^ 64 + 1 / 2 ^ 90 ≤ d := by
    have := (Rat.cast_le (K := ℝ)).2 hd; push_cast at this; exact this
  have hDa : |val (d64 D)| ≤ 1 / 2 ^ 60 := by
    rw [show val (d64 D) = d from vD]
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  have hta : |val t| ≤ 2 ^ 12 := by rw [abs_of_pos ht0]; exact t2
  obtain ⟨fA, vA, hAa⟩ := m1SubOne ft ht0 t2 hg
  unfold m1CREnd
  dsimp only
  set A := t - d64 wOne64
  obtain ⟨fm, -, am⟩ := rn_sub fq fD hq hDa (by norm_num)
  obtain ⟨fp, -, ap⟩ := rn_add fq fD hq hDa (by norm_num)
  have em := rnd_lt (v := val q - val (d64 D)) 10 (by norm_num)
    ((abs_sub _ _).trans ((add_le_add hq hDa).trans (by norm_num)))
  have ep := rnd_lt (v := val q + val (d64 D)) 10 (by norm_num)
    ((abs_add_le _ _).trans ((add_le_add hq hDa).trans (by norm_num)))
  rw [← sub_val fm, show val (d64 D) = d from vD] at em
  rw [← add_val fp, show val (d64 D) = d from vD] at ep
  obtain ⟨gy, -, -⟩ := rn_fma ft fq fA hta hq hAa (by norm_num)
  obtain ⟨ga, -, -⟩ := rn_fma ft fm fA hta am hAa (by norm_num)
  obtain ⟨gb, -, -⟩ := rn_fma ft fp fA hta ap hAa (by norm_num)
  split_ifs with h
  · refine ⟨gy, ?_⟩
    rw [fma_val gy]
    have hm2 := (abs_le.1 em).2
    have hp1 := (abs_le.1 ep).1
    have hr : (1 : ℝ) / 2 ^ (10 + 54) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 64 + 1 / 2 ^ 90 := by norm_num
    have hε : 0 ≤ (ε : ℝ) := by
      by_contra hc
      have := mul_neg_of_neg_of_pos (not_le.1 hc) ht0
      linarith only [(abs_nonneg _).trans hV, this]
    have m1 : val (q - d64 D) ≤ val q - ε := by linarith only [hm2, hd', hr]
    have m2 : val q + ε ≤ val (q + d64 D) := by linarith only [hp1, hd', hr]
    have k1 := mul_le_mul_of_nonneg_left m1 ht0.le
    have k2 := mul_le_mul_of_nonneg_left m2 ht0.le
    have k3 := mul_nonneg hε ht0.le
    obtain ⟨V1, V2⟩ := abs_le.1 hV
    exact quickSqueeze gb (fun _ => fma_val ga) (fma_val gb) h
      (by linarith only [k1, k3]) (by linarith only [k2, k3])
      (by rw [vA]; linarith only [k1, V2]) (by rw [vA]; linarith only [k2, V1])
  · exact hz

/-- **With no test**: faithful where the kernel's error is at most `2^-54·|Y|`. -/
theorem m1P_faithful {t q : Binary64} {Y ε : ℝ} (h : M1OK t q Y ε)
    (hY : ε * val t ≤ |Y| / 2 ^ 54) :
    Fin64 (ExecFloat.Binary.fma t q (t - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma t q (t - d64 wOne64)) - Y| ≤ ulp Y := by
  obtain ⟨ft, fq, t1, t2, hg, hq, hV⟩ := h
  have ht0 : 0 < val t := lt_of_lt_of_le (by norm_num) t1
  have hta : |val t| ≤ 2 ^ 12 := by rw [abs_of_pos ht0]; exact t2
  obtain ⟨fA, vA, hAa⟩ := m1SubOne ft ht0 t2 hg
  obtain ⟨gy, -, -⟩ := rn_fma ft fq fA hta hq hAa (by norm_num)
  refine ⟨gy, ?_⟩
  rw [fma_val gy, vA]
  refine faithful ?_
  rw [show val t * val q + (val t - 1) - Y = val t * val q + val t - (Y + 1) by ring]
  have := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [hV, hY, this]

private theorem η_small : η ≤ 1 / 2 ^ 200 := η_le

/-- One end's `t·q + c` for `c = ±w`. -/
private theorem inF {t q c : Binary64} {W : ℝ} (ft : Fin64 t) (fq : Fin64 q) (fc : Fin64 c)
    (t0 : 0 < val t) (t2 : val t ≤ 2 ^ 12) (hq : |val q| ≤ 679 / 10 ^ 6) (hc : |val c| ≤ W)
    (hW : W ≤ 1) :
    Fin64 (ExecFloat.Binary.fma t q c) ∧
      |val (ExecFloat.Binary.fma t q c) - (val t * val q + val c)| ≤
        (679 / 10 ^ 6 * val t + W) / 2 ^ 53 + 1 / 2 ^ 200 := by
  have hta : |val t| ≤ 2 ^ 12 := by rw [abs_of_pos t0]; exact t2
  obtain ⟨ff, ef, -⟩ := rn_fma ft fq fc hta hq (hc.trans hW) (by norm_num)
  refine ⟨ff, ef.trans ?_⟩
  have h1 : |val t * val q + val c| ≤ 679 / 10 ^ 6 * val t + W := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hc)
    rw [abs_mul, abs_of_pos t0, mul_comm]
    exact mul_le_mul_of_nonneg_right hq t0.le
  rw [u_val]
  linarith only [h1, η_small]

/-- What the neighbour test knows before its ends: `A = t - 1`, and `I`, half a unit of `A`, whose
double `nbrHalf` is `I·(1 - κ/2^53)`. -/
theorem m1In_pre {K : BitVec 64} {κ : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + κ) (hκ0 : 0 < κ)
    (hκ : κ ≤ 2 ^ 20) {d ε c : ℝ} {t q : Binary64} {Y : ℝ} (hc : 679 / 10 ^ 6 ≤ c)
    (hd : ε + c / 2 ^ 53 ≤ d) (h : M1OK t q Y ε)
    (hA : d * val t ≤ 2499 / 10000 / 2 ^ 54 * |val t - 1|) :
    0 ≤ ε ∧ 0 < val t ∧ Fin64 (t - d64 wOne64) ∧ val (t - d64 wOne64) = val t - 1 ∧
      |val (t - d64 wOne64)| ≤ 2 ^ 13 ∧ 407 / 10 ^ 5 * val t ≤ |val (t - d64 wOne64)| ∧
      Fin64 (nbrHalf K (t - d64 wOne64)) ∧ ∃ i : ℤ, (0 : ℝ) < 2 ^ i ∧
      val (nbrHalf K (t - d64 wOne64)) = 2 ^ i * (1 - κ / 2 ^ 53) ∧
      d * val t ≤ 2499 / 10000 * 2 ^ i ∧ (2 : ℝ) ^ i ≤ 1 / 2 ^ 40 ∧ (2 : ℝ) ^ i ≤ val t / 2 ^ 39 ∧
      1 / 2 ^ 76 ≤ (2 : ℝ) ^ i := by
  obtain ⟨ft, fq, t1, t2, hg, hq, hV⟩ := h
  have ht0 : 0 < val t := lt_of_lt_of_le (by norm_num) t1
  obtain ⟨fA, vA, hAa⟩ := m1SubOne ft ht0 t2 hg
  set A := t - d64 wOne64
  rw [← vA] at hA
  have hε : 0 ≤ ε := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) ht0
    linarith only [(abs_nonneg _).trans hV, this]
  have hAt : 407 / 10 ^ 5 * val t ≤ |val A| := by
    have h1 : 679 / 10 ^ 6 / 2 ^ 53 ≤ d := by
      have := div_le_div_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 2 ^ 53)
      linarith only [this, hd, hε]
    have := mul_le_mul_of_nonneg_right h1 ht0.le
    norm_num at this hA ⊢; linarith only [this, hA, ht0]
  have hA1 : 1 / 2 ^ 22 ≤ |val A| := by
    refine le_trans ?_ hAt
    norm_num at t1 ⊢; linarith only [t1]
  obtain ⟨fw0, i, vw0, i1, i2⟩ := nbrHalf_spec hK hκ0
    (hκ.trans (by norm_num)) fA ((zpow_le_zpow_right₀ (by norm_num) (by norm_num :
      (-900 : ℤ) ≤ -22)).trans (by norm_num at hA1 ⊢; exact hA1))
  have hi := two_zpow_pos i
  refine ⟨hε, ht0, fA, vA, hAa, hAt, fw0, i, hi, vw0, ?_⟩
  set I : ℝ := 2 ^ i
  refine ⟨by linarith only [hA, i2], ?_, ?_, ?_⟩
  · norm_num at i1 hAa ⊢; linarith only [i1, hAa]
  · have : |val A| ≤ val t + 1 := by
      rw [vA, abs_le]; constructor <;> linarith only [ht0]
    norm_num at i1 t1 this ⊢; linarith only [i1, t1, this]
  · norm_num at i2 hA1 ⊢; linarith only [i2, hA1]

/-- The ends `A + f` and `A + g`, `f` and `g` within `E` of `t·q ∓ (I·(1 - κ/2^53) - d·t)`, enclose
strictly when they pass the test. -/
theorem m1In_post {t q A f g : Binary64} {Y ε d E κ : ℝ} {i : ℤ} (h : M1OK t q Y ε)
    (ht0 : 0 < val t) (fA : Fin64 A) (vA : val A = val t - 1) (hAa : |val A| ≤ 2 ^ 13)
    (hAt : 407 / 10 ^ 5 * val t ≤ |val A|) (hi : (0 : ℝ) < 2 ^ i) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2 ^ 20)
    (hdt : d * val t ≤ 2499 / 10000 * 2 ^ i) (ff : Fin64 f) (fg : Fin64 g)
    (ef : |val f - (val t * val q - (2 ^ i * (1 - κ / 2 ^ 53) - d * val t))| ≤ E)
    (eg : |val g - (val t * val q + (2 ^ i * (1 - κ / 2 ^ 53) - d * val t))| ≤ E)
    (hfa : |val f| ≤ 7 / 10 ^ 4 * val t) (hga : |val g| ≤ 7 / 10 ^ 4 * val t)
    (hE : ε * val t + E < 2 ^ i * (κ / 2 ^ 53) + d * val t) (hn : nbrOKS (A + f) (A + g)) :
    EnclX (A + f) (A + g) Y := by
  obtain ⟨-, -, t1, t2, -, -, hV⟩ := h
  have hA1 : 1 / 2 ^ 22 ≤ |val A| := by
    refine le_trans ?_ hAt
    norm_num at t1 ⊢; linarith only [t1]
  have hb : (7 : ℝ) / 10 ^ 4 * val t ≤ 4 := by norm_num at t2 ⊢; linarith only [t2]
  obtain ⟨fl, el, -⟩ := rn_add fA ff hAa (hfa.trans hb) (by norm_num)
  obtain ⟨fh, -, -⟩ := rn_add fA fg hAa (hga.trans hb) (by norm_num)
  set I : ℝ := 2 ^ i with hI
  refine (nbrS_core (V := val t * val q + val A) (w := I * (1 - κ / 2 ^ 53) - d * val t)
    (δ := κ / 2 ^ 53 + d * val t / I) (e := ε * val t) (i := i) (ε := E)
    fl fh ?_ hn (add_val fl) (add_val fh) ?_ ?_ ?_ ?_ ?_ ?_).1
  · have h1 := abs_sub_abs_le_abs_sub (val A) (-val f)
    rw [abs_neg, sub_neg_eq_add] at h1
    have h2 := abs_sub_abs_le_abs_sub (val A + val f) (val (A + f))
    rw [abs_sub_comm] at h2
    have h3 : |val A + val f| ≤ 2 ^ 14 := (abs_add_le _ _).trans (by
      norm_num at hAa ⊢; linarith only [hAa, hfa, hb])
    rw [u_val] at el
    have h5 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h6 := η_small
    norm_num at h5 h6 hA1 h3 hAt hfa ⊢
    norm_num at el
    linarith only [h1, h2, h3, h5, h6, hA1, el, hAt, hfa]
  · rw [show val A + val f - (val t * val q + val A - (I * (1 - κ / 2 ^ 53) - d * val t)) =
      val f - (val t * val q - (I * (1 - κ / 2 ^ 53) - d * val t)) by ring]
    exact ef
  · rw [show val A + val g - (val t * val q + val A + (I * (1 - κ / 2 ^ 53) - d * val t)) =
      val g - (val t * val q + (I * (1 - κ / 2 ^ 53) - d * val t)) by ring]
    exact eg
  · change _ = I * _
    field_simp; ring
  · have : d * val t / I ≤ 2499 / 10000 := (div_le_iff₀ hi).2 hdt
    norm_num at this hκ ⊢; linarith only [this, hκ]
  · rw [vA, show val t * val q + (val t - 1) - Y = val t * val q + val t - (Y + 1) by ring]
    exact hV
  · have e : (κ / 2 ^ 53 + d * val t / I) * I = I * (κ / 2 ^ 53) + d * val t := by field_simp
    change _ < _ * I
    rw [e]; exact hE

/-- **The neighbour test**: the ends enclose strictly when they pass. -/
theorem m1InEnds_spec {D : ℕ} {d ε : ℚ} (hD : decodes D d = true)
    (hd : ε + 6791 / 10000000 / 2 ^ 53 ≤ d) (hd0 : 0 < d) (hd2 : d ≤ 1 / 2 ^ 60) {t q : Binary64}
    {Y : ℝ} (h : M1OK t q Y ε) (hA : d * val t ≤ 2499 / 10000 / 2 ^ 54 * |val t - 1|)
    (hn : nbrOKS (m1InEnds D t q).1 (m1InEnds D t q).2) :
    EnclX (m1InEnds D t q).1 (m1InEnds D t q).2 Y := by
  obtain ⟨fD, vD⟩ := of_decodes hD
  have vD : val (d64 D) = d := vD
  have hd' : (ε : ℝ) + 6791 / 10000000 / 2 ^ 53 ≤ d := by
    have := (Rat.cast_le (K := ℝ)).2 hd; push_cast at this; exact this
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd2' : (d : ℝ) ≤ 1 / 2 ^ 60 := by
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  obtain ⟨-, ht0, fA, vA, hAa, hAt, fw0, i, hi, vw0, hdt, hI1, hIt, hIlo⟩ :=
    m1In_pre (K := wNbrM) (κ := 1) (by decide) (by norm_num) (by norm_num) (by norm_num) hd' h hA
  have h' := h
  obtain ⟨ft, fq, t1, t2, hg, hq, hV⟩ := h'
  unfold m1InEnds at hn ⊢
  dsimp only at hn ⊢
  set A := t - d64 wOne64
  rw [Nat.cast_one] at vw0
  have hdt0 : 0 < (d : ℝ) * val t := mul_pos hd0' ht0
  set I : ℝ := 2 ^ i with hI
  -- `w`
  have hta : |val t| ≤ 2 ^ 12 := by rw [abs_of_pos ht0]; exact t2
  have hw0a : |val (nbrHalf wNbrM A)| ≤ 1 := by
    rw [vw0, abs_of_nonneg (mul_nonneg hi.le (by norm_num))]
    norm_num at hI1 ⊢; linarith only [hI1, hi]
  obtain ⟨fw, ew, -⟩ := rn_fma (B := 1 / 2 ^ 60) ft (neg_fin fD) fw0 hta
    (by rw [val_neg fD, vD, abs_neg, abs_of_pos hd0']; exact hd2') hw0a (by norm_num)
  rw [val_neg fD, vD, vw0, u_val] at ew
  have fwd : Fin64 (m1W D t A) := fw
  have ew : |val (m1W D t A) - (val t * -(d : ℝ) + I * (1 - 1 / 2 ^ 53))| ≤
      I / 2 ^ 53 + 1 / 2 ^ 200 := by
    refine ew.trans ?_
    have : |val t * -(d : ℝ) + I * (1 - 1 / 2 ^ 53)| ≤ I := by
      rw [abs_le]; constructor <;> norm_num at hdt ⊢ <;> linarith only [hdt, hdt0, hi]
    linarith only [this, η_small]
  set w := m1W D t A
  obtain ⟨w1, w2⟩ := abs_le.1 ew
  have hη : (1 : ℝ) / 2 ^ 200 ≤ I / 2 ^ 100 := by norm_num at hIlo ⊢; linarith only [hIlo]
  have hwa : |val w| ≤ 2 * I := by
    rw [abs_le]; constructor <;> norm_num at w1 w2 hdt hη ⊢ <;>
      linarith only [w1, w2, hdt, hdt0, hi, hη]
  -- the two ends
  obtain ⟨ff, ef⟩ := inF (W := 2 * I) ft fq (neg_fin fwd) ht0 t2 hq (by rw [val_neg fwd, abs_neg]; exact hwa)
    (by norm_num at hI1 ⊢; linarith only [hI1])
  obtain ⟨fg, eg⟩ := inF (W := 2 * I) ft fq fwd ht0 t2 hq hwa (by norm_num at hI1 ⊢; linarith only [hI1])
  rw [val_neg fwd] at ef
  set f := ExecFloat.Binary.fma t q (-w)
  set g := ExecFloat.Binary.fma t q w
  obtain ⟨f1, f2⟩ := abs_le.1 ef
  obtain ⟨g1, g2⟩ := abs_le.1 eg
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  obtain ⟨wa1, wa2⟩ := abs_le.1 hwa
  have herr : (679 / 10 ^ 6 * val t + 2 * I) / 2 ^ 53 + 1 / 2 ^ 200 + (I / 2 ^ 53 + 1 / 2 ^ 200) ≤
      6791 / 10000000 / 2 ^ 53 * val t + I / 2 ^ 53 * (1 - 1 / 2 ^ 20) := by
    norm_num at hIt hη ⊢; linarith only [hIt, hη, hi, ht0]
  refine m1In_post (κ := 1) (d := d) (E := 6791 / 10000000 / 2 ^ 53 * val t + I / 2 ^ 53 * (1 - 1 / 2 ^ 20))
    h ht0 fA vA hAa hAt hi (by norm_num) (by norm_num) hdt ff fg ?_ ?_ ?_ ?_ ?_ hn
  · refine le_trans ?_ herr
    rw [abs_le]; constructor <;> linarith only [f1, f2, w1, w2]
  · refine le_trans ?_ herr
    rw [abs_le]; constructor <;> linarith only [g1, g2, w1, w2]
  · rw [abs_le]; constructor <;> norm_num at f1 f2 m1 m2 hIt hη ⊢ <;>
      linarith only [f1, f2, m1, m2, wa1, wa2, hIt, hη, hi, ht0]
  · rw [abs_le]; constructor <;> norm_num at g1 g2 m1 m2 hIt hη ⊢ <;>
      linarith only [g1, g2, m1, m2, wa1, wa2, hIt, hη, hi, ht0]
  · have := mul_le_mul_of_nonneg_right hd' ht0.le
    change _ < I * _ + _
    linarith only [this, hi]

/-! ## The condition on `|Y|` -/

/-- `a·t ≤ b·|Y|` wherever `|Y| ≥ c`, from the numbers at `c`. -/
theorem m1OK_small {t q : Binary64} {Y ε a b c : ℝ} (h : M1OK t q Y ε) (hε : ε ≤ 1 / 2 ^ 50)
    (hc : c ≤ |Y|) (hc0 : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * (1001 / 1000) * (1 + c) ≤ b * c) : a * val t ≤ b * |Y| := by
  obtain ⟨-, -, t1, -, -, hq, hV⟩ := h
  have ht0 : 0 < val t := lt_of_lt_of_le (by norm_num) t1
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have hε' := mul_le_mul_of_nonneg_right hε ht0.le
  have ht : val t ≤ 1001 / 1000 * (Y + 1) := by
    have h1 := (abs_le.1 hm).1
    have h2 := (abs_le.1 hV).2
    norm_num at h1 h2 hε' ⊢; linarith only [h1, h2, hε', ht0]
  have h1 := mul_le_mul_of_nonneg_left ht ha
  refine h1.trans ?_
  rcases le_abs.1 hc with h2 | h2
  · rw [abs_of_nonneg (hc0.le.trans h2)]
    have hk : 0 ≤ b - a * (1001 / 1000) := by
      by_contra hk
      have := mul_neg_of_neg_of_pos (not_le.1 hk) hc0
      linarith only [this, hab, ha]
    have := mul_le_mul_of_nonneg_left h2 hk
    linarith only [this, hab]
  · have h3 : a * (1001 / 1000 * (Y + 1)) ≤ a * (1001 / 1000) := by
      have := mul_nonneg ha (by linarith only [h2, hc0] : 0 ≤ -Y)
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left hc hb
    have h5 := mul_nonneg ha hc0.le
    linarith only [h3, h4, hab, h5]

/-- `|t - 1|` against `|Y|`. -/
theorem m1OK_sub {t q : Binary64} {Y ε : ℝ} (h : M1OK t q Y ε) (hε : ε ≤ 1 / 2 ^ 50) :
    |Y| - 7 / 10 ^ 4 * val t ≤ |val t - 1| := by
  obtain ⟨-, -, t1, -, -, hq, hV⟩ := h
  have ht0 : 0 < val t := lt_of_lt_of_le (by norm_num) t1
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have hε' := mul_le_mul_of_nonneg_right hε ht0.le
  have h1 : |Y| ≤ |val t - 1| + |val t * val q| + |val t * val q + val t - (Y + 1)| := by
    have a1 := abs_add_le ((val t - 1) + val t * val q) (-(val t * val q + val t - (Y + 1)))
    have a2 := abs_add_le (val t - 1) (val t * val q)
    rw [abs_neg, show (val t - 1) + val t * val q + -(val t * val q + val t - (Y + 1)) = Y by ring]
      at a1
    linarith only [a1, a2]
  linarith only [h1, hm, hε', hV, ht0]

/-- `|e^z - 1| ≥ z0 - z0²` from `|z| ≥ z0` on. -/
theorem expm1_ge {z z0 : ℝ} (h0 : 0 ≤ z0) (h1 : z0 ≤ 1) (hz : z0 ≤ |z|) :
    z0 - z0 ^ 2 ≤ |Real.exp z - 1| := by
  rcases le_abs.1 hz with h | h
  · have := Real.add_one_le_exp z
    refine le_trans ?_ (le_abs_self _)
    linarith only [this, h, sq_nonneg z0]
  · have h2 : Real.exp z ≤ Real.exp (-z0) := Real.exp_le_exp.2 (by linarith only [h])
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -z0)
      (by rw [abs_neg, abs_of_nonneg h0]; exact h1))).2
    rw [neg_sq] at h3
    refine le_trans ?_ (neg_le_abs _)
    linarith only [h2, h3]

/-! ## The whole programs -/

/-- The word of `|x|` in `[lo, hi)`: what the shell needs of its two words. -/
structure M1Rng (lo hi : BitVec 64) (Lo Hi : ℝ) : Prop where
  h1 : 2 ^ 52 ≤ lo.toNat
  h2 : lo.toNat ≤ hi.toNat
  h3 : hi.toNat < 2047 * 2 ^ 52
  hLo : wordAbs lo.toNat = Lo
  hHi : wordAbs hi.toNat = Hi

/-- The shell with a result of any type: `fast` on `Lo ≤ |x| < Hi`, or `slow`. -/
theorem m1Shell {α : Type} {lo hi : BitVec 64} {Lo Hi : ℝ} (R : M1Rng lo hi Lo Hi)
    (fast slow : Binary64 → α) (x : Binary64) :
    Fin64 x ∧ Lo ≤ |val x| ∧ |val x| < Hi ∧ quickShellF lo hi fast slow x = fast x ∨
      quickShellF lo hi fast slow x = slow x := by
  obtain ⟨h1, h2, h3, hLo, hHi⟩ := R
  unfold quickShellF
  split_ifs with h
  · refine .inl ?_
    rw [BitVec.toNat_sub, BitVec.toNat_sub, word64_abs_toNat] at h
    have ha : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
    have hax : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat ∧
        ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat := by omega
    have hw := toNatBits_lt64 x
    have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have b1 := (word_cmp hf (h1.trans h2)).1 hax.1
    have b2 := word_ge hf h1 hax.2
    rw [hHi] at b1; rw [hLo] at b2
    exact ⟨hf, b2, b1, rfl⟩
  · exact .inr rfl

theorem m1Shell_out {α : Type} {lo hi : BitVec 64} {Lo Hi : ℝ} (R : M1Rng lo hi Lo Hi)
    (fast slow : Binary64 → α) {x : Binary64} (hx : Fin64 x → |val x| < Lo ∨ Hi ≤ |val x|) :
    quickShellF lo hi fast slow x = slow x :=
  (m1Shell R fast slow x).resolve_left fun h =>
    (hx h.1).elim (fun a => absurd h.2.1 (not_le.2 a)) (fun a => absurd h.2.2.1 (not_lt.2 a))

end Mathri.Expm1
