/-
The ends of `Mathri.Pow.F32.FastEnds` are right where their flag is `0`: `endCR_spec`, `farCR_spec` (`RN(2^X)`),
`endPN_spec`, `farPN_spec` (within `2^p` ulp), `endIN_spec`, `farIN_spec` (the binary32 neighbours).
-/
module

public import Mathri.Pow.F32.FastEnds
import Mathri.Pow.F32.IN.Ends
import Mathri.Pow.F32.Shell
import Mathri.F32.Cut
import Mathri.F32.EFT
import Mathri.F32.RoundNear
import Mathri.F32.Interval
import Mathri.F32.EndsX
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem flag_zero {a : Prop} [Decidable a] (h : (if a then 0#64 else 1#64) = 0#64) : a := by
  split_ifs at h with h1
  · exact h1
  · exact absurd h (by decide)

private theorem word1 : ((1#64 : BitVec 64) = 0#64) → False := by decide

/-- `E` rounded is `RN(2^X)`. -/
theorem endCR_spec {X : ℝ} {e : Binary64} (H : EOK (1 / 2 ^ 38) X e) (h : fkFlagC e = 0#64) :
    RN32 (rndF e) ((2 : ℝ) ^ X) := by
  have gt := gate_spec H.fin H.lo H.err (of_decide_eq_true (flag_zero h))
  have e0 : 0 < val e := (two_zpow_pos _).trans_le H.lo
  obtain ⟨fz, vz⟩ := rnd_spec H.fin (by rw [abs_of_pos e0]; exact H.hi)
  refine ⟨fun _ => ⟨fz, by rw [vz, gt]⟩, fun g => absurd g (not_le.2 ?_)⟩
  rw [abs_of_pos (Mathri.Real.two_rpow_pos _), ovf32_def]
  have a := (abs_le.1 H.err).1
  have b := H.hi
  rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_cast] at b
  linarith only [a, b]

private theorem ulp_low (v : ℝ) : 1 / 2 ^ 149 ≤ F32.ulp v := by
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
  rw [hu]
  exact le_trans (le_of_eq (by norm_num)) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc)

/-- The real-number part of `endPN_spec`: `e` against `V`, `U` the ulp of `V`, `Q = 2^p`. -/
private theorem pn_real {e V U Q ρ r : ℝ} (V0 : 0 < V) (hU : V / 2 ^ 24 ≤ U) (hU' : 1 / 2 ^ 149 ≤ U)
    (h1 : ρ ≤ 1 / 128) (h2 : 102 / 100 * (ρ + 1 / 2 ^ 23) ≤ Q / 2 ^ 24) (ρ0 : 0 ≤ ρ) (Q1 : 1 ≤ Q)
    (e0 : 0 < e) (he : |e - V| ≤ ρ * e) (hr : |r - e| ≤ 1 / 2 ^ 24 * e + 1 / 2 ^ 150) :
    |r - V| ≤ Q * U ∧ e ≤ V + Q * U := by
  have a := abs_le.1 (he.trans (mul_le_mul_of_nonneg_right h1 e0.le))
  have eV : e ≤ 101 / 100 * V := by linarith only [a.2, V0]
  have k1 := mul_le_mul_of_nonneg_left eV (by positivity : 0 ≤ ρ + 1 / 2 ^ 23)
  have k2 := mul_le_mul_of_nonneg_right h2 V0.le
  have k3 := mul_le_mul_of_nonneg_left hU (by linarith only [Q1] : 0 ≤ Q)
  have k4 := mul_nonneg ρ0 V0.le
  have k5 := mul_nonneg ρ0 e0.le
  have t := abs_sub_le r e V
  have b := (abs_le.1 he).2
  refine ⟨?_, by linarith only [b, k1, k2, k3, k4, k5, V0, e0]⟩
  rcases le_or_gt (1 / 2 ^ 126) V with g | g
  · linarith only [t, hr, he, k1, k2, k3, k4, V0, g, e0, a.1]
  · -- below the normal numbers half of `2^p` ulp is for the last rounding
    have m1 := mul_le_mul_of_nonneg_left hU' (by linarith only [Q1] : 0 ≤ Q)
    have m2 := mul_le_mul_of_nonneg_left g.le (by linarith only [Q1] : 0 ≤ Q)
    linarith only [t, hr, he, k1, k2, k4, V0, g, m1, m2, Q1, e0]

/-- `E` rounded is within `2^p` ulp of `2^X`. -/
theorem endPN_spec {ρ X : ℝ} {p : ℤ} {e : Binary64} (H : EPN ρ X e) (hp : PNok ρ p) :
    Close32 (rndF e) ((2 : ℝ) ^ X) p := by
  have e0 := H.pos
  have he := H.err
  have V0 := Mathri.Real.two_rpow_pos X
  have hu := F32.ulp_ge ((2 : ℝ) ^ X)
  rw [abs_of_pos V0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  have hu' := ulp_low ((2 : ℝ) ^ X)
  have ρ0 : 0 ≤ ρ := by
    by_contra hc
    linarith only [mul_neg_of_neg_of_pos (not_le.1 hc) e0, he, abs_nonneg (val e - (2 : ℝ) ^ X)]
  have hinf : 0 < (2 : ℝ) ^ X → infOf32 ((2 : ℝ) ^ X) = ExecFloat.Binary.ofNatBits 0x7f800000 := fun h => by
    unfold infOf32; rw [ite_eq_right (not_lt.2 h.le)]
  generalize (2 : ℝ) ^ X = V at *
  have r := (Model.abs_roundAt_sub_le F32.fmt (val e)).trans (F32.halfUlp_le (val e))
  rw [F32.u_eq, F32.η_eq, abs_of_pos e0] at r
  have main : |Model.roundAt F32.fmt (val e) - V| ≤ 2 ^ p * F32.ulp V ∧ val e ≤ V + 2 ^ p * F32.ulp V := by
    rcases hp with ⟨h0, h1⟩ | ⟨h1, h2⟩
    · have e1 := he.trans (mul_le_mul_of_nonneg_right h1 e0.le)
      have a := (abs_le.1 e1).2
      have u0 : 0 ≤ F32.ulp V := le_trans (by positivity) hu
      have q := le_mul_of_one_le_left u0 (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) h0)
      exact ⟨(F32.faithful (by linarith only [e1, a, hu, V0])).trans q, by linarith only [a, hu, q, V0]⟩
    · refine pn_real V0 (by linarith only [hu]) hu' h1 h2 ρ0 ?_ e0 he (r.trans (by norm_num))
      have : (1 : ℝ) < 2 ^ p := by linarith only [h2, ρ0]
      exact this.le
  rcases lt_or_ge (val e) 340282356779733661637539395458142568448 with g | g
  · obtain ⟨fz, vz⟩ := rnd_spec_ovf H.fin e0.le g
    exact .inl ⟨fz, by rw [vz]; exact main.1⟩
  · refine .inr ⟨by rw [rnd_inf H.fin g, hinf V0], ?_⟩
    rw [abs_of_pos V0, max32_def]
    refine lt_of_lt_of_le ?_ (g.trans main.2)
    norm_num

/-! ### Off the range -/

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (d64 w) ∧ val (d64 w) = q := of_decodes h

private theorem two_ge {X : ℝ} {k : ℤ} (h : (k : ℝ) ≤ X) : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ X := by
  have := Mathri.Real.two_rpow_le h; rwa [Mathri.Real.two_rpow_int] at this

private theorem two_le {X : ℝ} {k : ℤ} (h : X ≤ (k : ℝ)) : (2 : ℝ) ^ X ≤ (2 : ℝ) ^ k := by
  have := Mathri.Real.two_rpow_le h; rwa [Mathri.Real.two_rpow_int] at this

private theorem zero32 : F32.Fin32 (w32 0) ∧ F32.val (w32 0) = 0 := by
  have := of_toRat32' (v := w32 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem inf_pos (X : ℝ) : infOf32 ((2 : ℝ) ^ X) = w32 0x7f800000 := by
  unfold infOf32; rw [ite_eq_right (not_lt.2 (Mathri.Real.two_rpow_pos X).le)]

/-- A tiny result rounds to `0`. -/
theorem low_rn {X : ℝ} (h : X ≤ -151) : RN32 (w32 0) ((2 : ℝ) ^ X) := by
  have V0 := Mathri.Real.two_rpow_pos X
  have V1 := two_le (X := X) (k := -151) (by rw [show ((-151 : ℤ) : ℝ) = -151 by norm_num]; exact h)
  refine ⟨fun _ => ⟨zero32.1, ?_⟩, fun g => absurd g (not_le.2 ?_)⟩
  · have := F32.roundAt_eq_of_near (z := (2 : ℝ) ^ X) (N := 0) (K := -149) (F32.roundAt_mul_of_le _ le_rfl)
      (by rw [Int.cast_zero, zero_mul]; exact F32.onGrid_zero)
      (by rw [Int.cast_zero, zero_mul, sub_zero, abs_of_pos V0]; refine V1.trans_lt ?_; norm_num)
    rw [zero32.2, this]; norm_num
  · rw [abs_of_pos V0, ovf32_def]; refine V1.trans_lt ?_; norm_num

theorem low_close {X : ℝ} {p : ℤ} (hp : 0 ≤ p) (h : X ≤ -151) : Close32 (w32 0) ((2 : ℝ) ^ X) p := by
  have V0 := Mathri.Real.two_rpow_pos X
  have V1 := two_le (X := X) (k := -151) (by rw [show ((-151 : ℤ) : ℝ) = -151 by norm_num]; exact h)
  refine .inl ⟨zero32.1, ?_⟩
  rw [zero32.2, zero_sub, abs_neg, abs_of_pos V0]
  have u := ulp_low ((2 : ℝ) ^ X)
  refine (V1.trans (le_trans (by norm_num) u)).trans (le_mul_of_one_le_left (le_trans (by positivity) u) ?_)
  exact one_le_zpow₀ (by norm_num) hp

theorem low_in {X : ℝ} (h : X ≤ -151) : F32.EnclX (w32 0) (w32 1) ((2 : ℝ) ^ X) := by
  have V0 := Mathri.Real.two_rpow_pos X
  have V1 := two_le (X := X) (k := -151) (by rw [show ((-151 : ℤ) : ℝ) = -151 by norm_num]; exact h)
  have o := of_toRat32' (v := w32 1) (q := 1 / 2 ^ 149) (by decide +kernel)
  refine enclX_step (L := 0) (by norm_num) (by rw [zero32.2]; exact V0) (.inr ?_)
  rw [o.2]; refine V1.trans_lt ?_; norm_num

theorem high_rn {X : ℝ} (h : 128 ≤ X) : RN32 (w32 0x7f800000) ((2 : ℝ) ^ X) := by
  have V1 := two_ge (X := X) (k := 128) (by rw [show ((128 : ℤ) : ℝ) = 128 by norm_num]; exact h)
  have V2 : ovf32 ≤ |(2 : ℝ) ^ X| := by
    rw [abs_of_pos (Mathri.Real.two_rpow_pos X), ovf32_def]; refine le_trans ?_ V1; norm_num
  exact ⟨fun g => absurd g (not_lt.2 V2), fun _ => (inf_pos X).symm⟩

theorem high_close {X : ℝ} {p : ℤ} (h : 128 ≤ X) : Close32 (w32 0x7f800000) ((2 : ℝ) ^ X) p := by
  have V1 := two_ge (X := X) (k := 128) (by rw [show ((128 : ℤ) : ℝ) = 128 by norm_num]; exact h)
  have u := ulp_low ((2 : ℝ) ^ X)
  refine .inr ⟨(inf_pos X).symm, ?_⟩
  rw [abs_of_pos (Mathri.Real.two_rpow_pos X), max32_def]
  refine lt_of_lt_of_le ?_ (le_add_of_le_of_nonneg V1
    (mul_nonneg (two_zpow_pos p).le (le_trans (by positivity) u)))
  norm_num

theorem high_in {X : ℝ} (h : 128 ≤ X) : F32.EnclX (w32 0x7f7fffff) (w32 0x7f800000) ((2 : ℝ) ^ X) := by
  have V1 := two_ge (X := X) (k := 128) (by rw [show ((128 : ℤ) : ℝ) = 128 by norm_num]; exact h)
  have o := of_toRat32' (v := w32 0x7f7fffff) (q := 2 ^ 128 - 2 ^ 104) (by decide +kernel)
  refine enclX_step (L := 0x7f7fffff) (by norm_num) ?_ (.inl (by norm_num))
  rw [o.2]; refine lt_of_lt_of_le ?_ V1; norm_num

/-- `X` against a bound of `t`. -/
private theorem x_le {X t c d : ℝ} (hX : |X - t| ≤ 1 / 40000 * |t|) (h : t ≤ c) (hc : c ≤ 0)
    (hd : c * (39999 / 40000) ≤ d) : X ≤ d := by
  rw [abs_of_nonpos (h.trans hc)] at hX
  linarith only [(abs_le.1 hX).2, h, hd]

private theorem x_ge {X t c d : ℝ} (hX : |X - t| ≤ 1 / 40000 * |t|) (h : c ≤ t) (hc : 0 ≤ c)
    (hd : d ≤ c * (39999 / 40000)) : d ≤ X := by
  rw [abs_of_nonneg (hc.trans h)] at hX
  linarith only [(abs_le.1 hX).1, h, hd]

private theorem wU_spec : Fin64 (d64 wU) ∧ val (d64 wU) = -303 / 2 := by
  have := cst (w := wU) (q := -303 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩
private theorem wO_spec : Fin64 (d64 wO) ∧ val (d64 wO) = 257 / 2 := by
  have := cst (w := wO) (q := 257 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩
private theorem w0_spec : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := cst (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Outside the range of the `pN`. -/
theorem farPN_spec {X : ℝ} {t : Binary64} {p : ℤ} (hp : 0 ≤ p) (ft : Fin64 t)
    (hX : |X - val t| ≤ 1 / 40000 * |val t|) (h : ¬ rng loA szA t = true) :
    Close32 (farPNv t).1 ((2 : ℝ) ^ X) p := by
  have h' : ¬ (-19584 / 128 + 1 / 256 ≤ val t ∧ val t ≤ 16512 / 128 - 3 / 256) := fun g =>
    h (decide_eq_true (range_of ft (a := -19584) (by norm_num) (by decide) (by decide)
      (by push_cast; exact g.1) (by rw [show szA.toNat = 36096 from rfl]; push_cast; linarith only [g.2])))
  unfold farPNv
  split_ifs with g
  · have g := (lt_iff ft w0_spec.1).1 (of_decide_eq_true g)
    rw [w0_spec.2] at g
    have : val t ≤ -152 := by
      by_contra hc
      exact h' ⟨by linarith only [not_le.1 hc], by linarith only [g]⟩
    exact low_close hp (x_le hX this (by norm_num) (by norm_num))
  · have g : 0 ≤ val t := by
      by_contra hc
      exact g (decide_eq_true ((lt_iff ft w0_spec.1).2 (by rw [w0_spec.2]; exact not_le.1 hc)))
    have : 1285 / 10 ≤ val t := by
      by_contra hc
      exact h' ⟨by linarith only [g], by linarith only [not_le.1 hc]⟩
    exact high_close (x_ge hX this (by norm_num) (by norm_num))

/-- `E` itself lies below `2^-126`. -/
private theorem sub_low {X : ℝ} {ρ : ℝ} {e : Binary64} (H : EPN ρ X e) (hρ : ρ ≤ 9 / 10 / 2 ^ 38)
    (hX : X ≤ -126 - 1 / 2048) : val e < 2 ^ (-126 : ℤ) ∧
      |val (e + d64 0x3810000000000000) - (val e + 2 ^ (-126 : ℤ))| ≤ 1 / 2 ^ 38 * val (e + d64 0x3810000000000000) := by
  obtain ⟨fe, e0, he⟩ := H
  have M : Fin64 (d64 0x3810000000000000) ∧ val (d64 0x3810000000000000) = 2 ^ (-126 : ℤ) := by
    have := cst (w := 0x3810000000000000) (q := 1 / 2 ^ 126) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have p := two_zpow_pos (-126)
  have p1 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have V1 : (2 : ℝ) ^ X ≤ 2 ^ (-126 : ℤ) * (1 - 1 / 4096) := by
    refine (Mathri.Real.two_rpow_le hX).trans ?_
    rw [show (-126 - 1 / 2048 : ℝ) = ((-126 : ℤ) : ℝ) + -(1 / 2048) by push_cast; ring, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    have a := Real.add_one_le_exp (1 / 2048 * Real.log 2)
    rw [← Mathri.Real.two_rpow_eq] at a
    have l := Real.log_two_gt_d9
    rw [Real.rpow_neg (by norm_num)]
    refine inv_le_of_inv_le₀ (by norm_num) (le_trans ?_ (le_trans (by linarith only [l] : (1 + 6 / 20480 : ℝ) ≤ _) a))
    norm_num
  have he' := abs_le.1 (he.trans (mul_le_mul_of_nonneg_right (hρ.trans (by norm_num : _ ≤ (1 / 2 ^ 20 : ℝ))) e0.le))
  have g1 : val e < 2 ^ (-126 : ℤ) := by
    have g := he'.2
    generalize (2 : ℝ) ^ (-126 : ℤ) = A at *
    linarith only [g, V1, p]
  refine ⟨g1, ?_⟩
  obtain ⟨f, er, -⟩ := rn_add (A := 1) (B := 1) fe M.1 (by rw [abs_of_pos e0]; linarith only [g1, p1])
    (by rw [M.2, abs_of_pos p]; exact p1) (by norm_num)
  have ev := weaken_η er
  rw [M.2, abs_of_pos (by linarith only [e0, p] : 0 < val e + (2 : ℝ) ^ (-126 : ℤ))] at ev
  have k : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 70 * 2 ^ (-126 : ℤ) := by norm_num
  generalize (2 : ℝ) ^ (-126 : ℤ) = A at *
  linarith only [ev, (abs_le.1 ev).1, k, e0, p]

/-- A subnormal result, with `2^-126` added. -/
private theorem sub_add {X : ℝ} {ρ : ℝ} {e : Binary64} (H : EPN ρ X e) (hρ : ρ ≤ 9 / 10 / 2 ^ 38)
    (hX : X ≤ -126 - 1 / 2048) : (2 : ℝ) ^ X < 2 ^ (-126 : ℤ) ∧
      Fin64 (e + d64 0x3810000000000000) ∧ (2 : ℝ) ^ (-126 : ℤ) ≤ val (e + d64 0x3810000000000000) ∧
        val (e + d64 0x3810000000000000) ≤ 2 ^ (127 : ℤ) ∧
          |val (e + d64 0x3810000000000000) - ((2 : ℝ) ^ X + 2 ^ (-126 : ℤ))| ≤
            1 / 2 ^ 38 * val (e + d64 0x3810000000000000) := by
  obtain ⟨fe, e0, he⟩ := H
  have M : Fin64 (d64 0x3810000000000000) ∧ val (d64 0x3810000000000000) = 2 ^ (-126 : ℤ) := by
    have := cst (w := 0x3810000000000000) (q := 1 / 2 ^ 126) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have V1 : (2 : ℝ) ^ X < 2 ^ (-126 : ℤ) := by
    rw [← Mathri.Real.two_rpow_int]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith only [hX])
  have he' := abs_le.1 (he.trans (mul_le_mul_of_nonneg_right (hρ.trans (by norm_num : _ ≤ (1 / 2 : ℝ))) e0.le))
  have eb : val e ≤ 2 * 2 ^ (-126 : ℤ) := by linarith only [he'.2, V1]
  have p := two_zpow_pos (-126)
  have p1 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  obtain ⟨f, er, b⟩ := rn_add (A := 2) (B := 1) fe M.1 (by rw [abs_of_pos e0]; linarith only [eb, p1])
    (by rw [M.2, abs_of_pos p]; exact p1) (by norm_num)
  have ev := weaken_η er
  have o : OnGrid ((2 : ℝ) ^ (-126 : ℤ)) := by
    have := onGrid_of_int 1 (-126) (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul] at this
  have lo := Model.roundAt_mono fmt (show (2 : ℝ) ^ (-126 : ℤ) ≤ val e + val (d64 0x3810000000000000) by
    rw [M.2]; linarith only [e0])
  rw [roundAt_of_onGrid o, ← add_val f] at lo
  rw [M.2] at ev
  rw [abs_of_pos (by linarith only [e0, p] : 0 < val e + (2 : ℝ) ^ (-126 : ℤ))] at ev
  have a := abs_le.1 ev
  have q : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 70 * 2 ^ (-126 : ℤ) := by norm_num
  refine ⟨V1, f, lo, ?_, ?_⟩
  · refine le_trans ?_ (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num) : (1 : ℝ) ≤ 2 ^ (127 : ℤ))
    have : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 8 := by norm_num
    have a2 := a.2
    generalize (2 : ℝ) ^ (-126 : ℤ) = A at *
    linarith only [a2, eb, this, q]
  · have t := abs_add_le (val (e + d64 0x3810000000000000) - (val e + 2 ^ (-126 : ℤ))) (val e - (2 : ℝ) ^ X)
    rw [show val (e + d64 0x3810000000000000) - (val e + 2 ^ (-126 : ℤ)) + (val e - (2 : ℝ) ^ X) =
      val (e + d64 0x3810000000000000) - ((2 : ℝ) ^ X + 2 ^ (-126 : ℤ)) by ring] at t
    have r := he.trans (mul_le_mul_of_nonneg_right hρ e0.le)
    have a1 := a.1
    generalize (2 : ℝ) ^ (-126 : ℤ) = A at *
    linarith only [t, r, ev, a1, e0, p, q]

section
variable {X ρ : ℝ} {t e : Binary64} (ft : Fin64 t) (hX : |X - val t| ≤ 1 / 40000 * |val t|)
include ft hX

/-- `t` where a subnormal result is computed. -/
private theorem sub_t (h : rng loS szS t = true) : X ≤ -126 - 1 / 2048 ∧ rng loA szA t = true := by
  obtain ⟨h1, h2⟩ := range_to ft (a := -19392) (by norm_num) (by decide) (by decide) (of_decide_eq_true h)
  rw [show szS.toNat = 3264 from rfl] at h2
  push_cast at h1 h2
  refine ⟨x_le hX (h2.trans (by norm_num : _ ≤ (-126 - 1 / 256 : ℝ))) (by norm_num) (by norm_num), ?_⟩
  exact decide_eq_true (range_of ft (a := -19584) (by norm_num) (by decide) (by decide)
    (by push_cast; linarith only [h1]) (by rw [show szA.toNat = 36096 from rfl]; push_cast; linarith only [h2]))

theorem farCR_spec {nf : Bool} {T : List (BitVec 64)} {P : Binary64 → Binary64} (hρ : ρ ≤ 9 / 10 / 2 ^ 38)
    (hE : rng loA szA t = true → EPN ρ X (fkEP P T t nf)) (h : (farCRv P T t nf).2.1 = 0#64) :
    RN32 (farCRv P T t nf).1 ((2 : ℝ) ^ X) := by
  unfold farCRv at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · obtain ⟨x1, x2⟩ := sub_t ft hX h1
    obtain ⟨v, f, b1, b2, b3⟩ := sub_add (hE x2) hρ x1
    have V0 := Mathri.Real.two_rpow_pos X
    obtain ⟨g1, g2⟩ := sub_low (hE x2) hρ x1
    refine ⟨fun _ => subRN V0 v (hE x2).fin (hE x2).pos g1 b1 f g2 b3 (of_decide_eq_true (flag_zero h)),
      fun g => absurd g (not_le.2 ?_)⟩
    rw [abs_of_pos V0, ovf32_def]
    refine v.trans ?_
    norm_num
  · have g := (lt_iff ft wU_spec.1).1 (of_decide_eq_true h2)
    rw [wU_spec.2] at g
    exact low_rn (x_le hX g.le (by norm_num) (by norm_num))
  · have g := (lt_iff wO_spec.1 ft).1 (of_decide_eq_true h3)
    rw [wO_spec.2] at g
    exact high_rn (x_ge hX g.le (by norm_num) (by norm_num))
  · exact (word1 h).elim

/-- A result off the range, by the word of `t`. -/
private theorem sat_spec (h : (satIN (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t))).2.2.1 = 0#64) :
    F32.EnclX (satIN (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t))).1
      (satIN (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t))).2.1 ((2 : ℝ) ^ X) := by
  have hw := toNatBits_lt64 t
  obtain ⟨s1, s2, -, -⟩ := val_word_sign t ft
  have big : ∀ {c : BitVec 64} {C : ℝ}, 2 ^ 52 ≤ c.toNat → wordAbs c.toNat = C →
      c.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat → C ≤ |val t| := by
    intro c C h0 hC g
    rw [word64_abs_toNat] at g
    rw [← hC]
    exact ((word_cmp ft (c := c.toNat) (by omega)).2.2 g).le
  unfold satIN at h ⊢
  simp only at h ⊢
  have g := of_decide_eq_true (flag_zero h)
  clear h
  by_cases hs : (0x8000000000000000#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)).toNat
  · have hd := decide_eq_true hs
    rw [ite_eq_left hd] at g ⊢
    rw [ite_eq_left hd]
    have a := big (C := 303 / 2) (by decide) (by
      change wordAbs 0x4062f00000000000 = 303 / 2; unfold wordAbs; norm_num) g
    rw [show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at hs
    rw [abs_of_nonpos (s2 hs.le)] at a
    exact low_in (x_le hX (by linarith only [a] : val t ≤ -303 / 2) (by norm_num) (by norm_num))
  · have hd : ¬ decide ((0x8000000000000000#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)).toNat) = true :=
      fun g => hs (of_decide_eq_true g)
    rw [ite_eq_right hd] at g ⊢
    rw [ite_eq_right hd]
    have a := big (C := 257 / 2) (by decide) (by
      change wordAbs 0x4060100000000000 = 257 / 2; unfold wordAbs; norm_num) g
    rw [show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at hs
    have t0 : 0 ≤ val t := by
      rcases Nat.lt_or_eq_of_le (not_lt.1 hs) with e | e
      · exact s1 e
      · -- `-0`, which `a` excludes
        exfalso
        have := (val_word_sign t ft).2.2.2 (by omega)
        rw [this, abs_zero] at a; norm_num at a
    rw [abs_of_nonneg t0] at a
    exact high_in (x_ge hX a (by norm_num) (by norm_num))

theorem farIN_spec {nf : Bool} {T : List (BitVec 64)} {P : Binary64 → Binary64} (hρ : ρ ≤ 9 / 10 / 2 ^ 38)
    (hE : rng loA szA t = true → EPN ρ X (fkEP P T t nf)) (h : (farINv P T t nf).2.2.1 = 0#64) :
    F32.EnclX (farINv P T t nf).1 (farINv P T t nf).2.1 ((2 : ℝ) ^ X) := by
  unfold farINv at h ⊢
  split_ifs at h ⊢ with h1
  · obtain ⟨x1, x2⟩ := sub_t ft hX h1
    obtain ⟨v, f, b1, b2, b3⟩ := sub_add (hE x2) hρ x1
    exact subEnds v f b1 b2 b3 (of_decide_eq_true (flag_zero h))
  · exact sat_spec ft hX h

/-! ### The neighbours -/

omit hX in
private theorem abs_t : val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&&
    0x7fffffffffffffff#64).toNat : Binary64) = |val t| ∧ Fin64 (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat : Binary64) := by
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 t),
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [e, ← abs_eq_word]
  exact ⟨val_abs ft, abs_fin ft⟩

omit ft in
/-- The neighbours of `1`. -/
private theorem near_in (h0 : val t ≠ 0) (h1 : |val t| < 1 / 2 ^ 30) :
    (val t < 0 → F32.EnclX (w32 0x3f7fffff) (w32 0x3f800000) ((2 : ℝ) ^ X)) ∧
      (¬ val t < 0 → F32.EnclX (w32 0x3f800000) (w32 0x3f800001) ((2 : ℝ) ^ X)) := by
  have o0 := of_toRat32' (v := w32 0x3f7fffff) (q := 1 - 1 / 2 ^ 24) (by decide +kernel)
  have o1 := of_toRat32' (v := w32 0x3f800000) (q := 1) (by decide +kernel)
  have o2 := of_toRat32' (v := w32 0x3f800001) (q := 1 + 1 / 2 ^ 23) (by decide +kernel)
  have hX' := abs_le.1 hX
  have aX : |X| ≤ 1 / 2 ^ 29 := by
    have := abs_sub_abs_le_abs_sub X (val t)
    linarith only [this, hX, h1]
  have n := abs_le.1 (pow_near (d := X) (aX.trans (by norm_num)))
  constructor
  · intro g
    rw [abs_of_neg g] at hX'
    have X0 : X < 0 := by linarith only [hX'.2, g]
    refine enclX_step (L := 0x3f7fffff) (by norm_num) ?_ (.inr ?_)
    · rw [o0.2]; push_cast; linarith only [n.1, aX]
    · rw [o1.2, Rat.cast_one]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) X0
  · intro g
    have g : 0 < val t := lt_of_le_of_ne (not_lt.1 g) (Ne.symm h0)
    rw [abs_of_pos g] at hX'
    have X0 : 0 < X := by linarith only [hX'.1, g]
    refine enclX_step (L := 0x3f800000) (by norm_num) ?_ (.inr ?_)
    · rw [o1.2, Rat.cast_one]; exact Real.one_lt_rpow (by norm_num) X0
    · rw [o2.2]; push_cast; linarith only [n.2, aX]

omit ft hX in
private theorem nbr_lt : nbr 0x3feffffff0000000#64 = (w32 0x3f7fffff, w32 0x3f800000, 0#64, ()) := by
  decide +kernel
omit ft hX in
private theorem nbr_gt : nbr 0x3ff0000010000000#64 = (w32 0x3f800000, w32 0x3f800001, 0#64, ()) := by
  decide +kernel

/-- The neighbours enclose `2^X`. -/
theorem endIN_spec (h0 : val t ≠ 0) (H : EOK (1 / 2 ^ 38) X e) (h : (nbr (wNear e t)).2.2.1 = 0#64) :
    F32.EnclX (nbr (wNear e t)).1 (nbr (wNear e t)).2.1 ((2 : ℝ) ^ X) := by
  have w30 : Fin64 (d64 0x3e10000000000000) ∧ val (d64 0x3e10000000000000) = 1 / 2 ^ 30 := by
    have := cst (w := 0x3e10000000000000) (q := 1 / 2 ^ 30) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨va, fa⟩ := abs_t ft
  unfold wNear at h ⊢
  split_ifs at h ⊢ with h1 h2
  · have g := (lt_iff fa w30.1).1 (of_decide_eq_true h1)
    rw [va, w30.2] at g
    have g2 := (lt_iff ft w0_spec.1).1 (of_decide_eq_true h2)
    rw [w0_spec.2] at g2
    rw [nbr_lt]; exact (near_in hX h0 g).1 g2
  · have g := (lt_iff fa w30.1).1 (of_decide_eq_true h1)
    rw [va, w30.2] at g
    rw [nbr_gt]
    exact (near_in hX h0 g).2 fun g2 => h2 (decide_eq_true ((lt_iff ft w0_spec.1).2 (by rw [w0_spec.2]; exact g2)))
  · exact F32.cut_pos H.fin H.lo H.hi H.err (of_decide_eq_true (flag_zero h))

end

end Mathri.Pow.F32.Fast
