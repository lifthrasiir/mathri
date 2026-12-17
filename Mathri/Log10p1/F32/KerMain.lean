/-
The binary32 `log10p1` kernel from `|x| = 2^-13` up, in any rounding mode (`l1Main_spec`): within
`3·2^-50·|F|` of `|F| = |log10(1 + x)|` (`Mathri.TMD.asinhfCellB`).

With `a = |x|`, `D = 1 - a` for `x < 0` and `1` otherwise, `U = a/D`: `1 + U` is `1 + x` or
`1/(1 + x)`, so `log(1 + U) = |log(1 + x)|`. `d = rnd(D)` and `u = rnd(a/d)` are within `2.01·2^-52`
of `U`, relatively (`div_step`, `rn_step`), which costs `2.01·2^-52` of `log(1 + U)` (`log_step`);
the logarithm `L(u)` adds `6.5·2^-52` (`Mathri.Asinh.cpLog_spec`), the product by `C1` one
rounding and `C1` itself `2^-56` against `1/ln 10`: about `4.3·2^-52·log(1 + U)`, below
`3·2^-50·log(1 + U)/ln 10`.
-/
module

public import Mathri.Log10p1.F32.KerTinyM
public import Mathri.Asinh.F32.CR.CellPoly.Ker
public import Mathri.Asinh.F32.CR.CellPoly.TMD
import Mathri.Asinh.F32.AnyMode.Arg
import Mathri.Asinh.F32.Red
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Ops
import Mathri.F64.Mode
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

local notation "vM" => (1 / 2 ^ 52 + 1 / 2 ^ 500 : ℝ)

/-- The sign test of the programs: `ux < sgnW ux` exactly when `x < 0`. -/
theorem sgnW_lt {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (F32.wordOf x).toNat < (sgnW (F32.wordOf x)).toNat ↔ F32.val x < 0 := by
  have hw := F32.bits32_lt x
  have hnf : ExecFloat.Binary.toNatBits x ≠ 0xffffffff := by
    intro h
    have := (F32.fin_iff_word x).1 hx
    rw [h] at this; exact this (by norm_num)
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  have e : (sgnW (F32.wordOf x)).toNat =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0 else 2 ^ 32 - 1 := by
    unfold sgnW
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, F32.wordOf_toNat]
    split_ifs with h
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; simp
    · rw [Nat.shiftRight_eq_div_pow,
        show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 by omega]
      simp
  rw [e, F32.wordOf_toNat]
  split_ifs with h
  · constructor
    · intro hh; omega
    · intro hh; have := s1 h; linarith only [this, hh]
  · constructor
    · intro _; exact lt_of_le_of_ne (s2 (by omega)) h0
    · intro _; omega

/-- The bound of the axiom from the error of the logarithm. -/
private theorem fin_comb {y L G R c1 : ℝ} (hG : 1 / 2 ^ 14 ≤ G) (hR1 : 4342944819 / 10 ^ 10 ≤ R)
    (hc : |c1 - R| ≤ 1 / 2 ^ 56) (hc1 : c1 = 3911776933737095 / 9007199254740992)
    (hL : |L - G| ≤ 87 / 10 / 2 ^ 52 * G)
    (hy : |y - L * c1| ≤ vM * |L * c1|) :
    |y - G * R| ≤ Mathri.TMD.asinhfCellB (G * R) := by
  unfold Mathri.TMD.asinhfCellB
  have hG0 : 0 < G := lt_of_lt_of_le (by norm_num) hG
  have hL1 := abs_le.1 hL
  have hLp : 0 ≤ L := by nlinarith only [hL1.1, hG0]
  have hLu : L ≤ (1 + 87 / 10 / 2 ^ 52) * G := by linarith only [hL1.2]
  have hc0 : 0 < c1 := by rw [hc1]; norm_num
  have e1 : |L * c1| ≤ (1 + 87 / 10 / 2 ^ 52) * G * c1 := by
    rw [abs_of_nonneg (mul_nonneg hLp hc0.le)]
    exact mul_le_mul_of_nonneg_right hLu hc0.le
  have t1 := abs_sub_le y (L * c1) (G * c1)
  have t2 := abs_sub_le y (G * c1) (G * R)
  have k1 : |L * c1 - G * c1| ≤ 87 / 10 / 2 ^ 52 * G * c1 := by
    rw [← sub_mul, abs_mul, abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_right hL hc0.le
  have k2 : |G * c1 - G * R| ≤ G * (1 / 2 ^ 56) := by
    rw [← mul_sub, abs_mul, abs_of_pos hG0]
    exact mul_le_mul_of_nonneg_left hc hG0.le
  have k3 : vM * |L * c1| ≤ vM * ((1 + 87 / 10 / 2 ^ 52) * G * c1) :=
    mul_le_mul_of_nonneg_left e1 (by norm_num)
  have k4 : 3 / 2 ^ 50 * (G * (4342944819 / 10 ^ 10)) ≤ 3 / 2 ^ 50 * (G * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1 hG0.le) (by norm_num)
  subst hc1
  nlinarith only [t1, t2, hy, k1, k2, k3, k4, hG0]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The kernel from `2^-13` up** in any mode. -/
theorem l1Main_spec (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {x : Binary32}
    (hx : F32.Fin32 x) (h1 : -1 < F32.val x) (hlo : 1 / 2 ^ 13 ≤ |F32.val x|) :
    Fin64 (l1Ker m W (F32.wordOf x)) ∧
      abs (val (l1Ker m W (F32.wordOf x)) - |l10p1 (F32.val x)|) ≤
        Mathri.TMD.asinhfCellB |l10p1 (F32.val x)| := by
  have h0 : F32.val x ≠ 0 := by
    intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  obtain ⟨af, av, -⟩ := cp_absW hx
  have hc := cp_cmpW hx (c := 0x39000000) (by norm_num)
  rw [w13, ← F32.ax_toNat] at hc
  have hs : ¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wTiny).toNat := by
    have e : (BitVec.ofNat 32 wTiny).toNat = 0x39000000 := rfl
    rw [e]; intro hn; have := hc.1 hn; linarith only [this, hlo]
  unfold l1Ker l1KerM
  rw [ite_eq_right hs]
  obtain ⟨fa, va⟩ := extM_spec m af
  rw [av] at va
  generalize extM m (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat) = ad at fa va
  have hsg := sgnW_lt hx h0
  set t := F32.val x with htd
  set A := |t| with hA
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hlo
  have hA2 : A < 2 ^ 128 := by
    have h := F32.abs_val_le_max hx
    have hm : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [h, hm]
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hv0 : (0 : ℝ) ≤ vM := by norm_num
  have hv : vM ≤ 1 / 2 ^ 50 := by norm_num
  -- the denominator: `d` within `vM` of `D`, `D` and `U = A/D`
  obtain ⟨D, d, fd, hDp, hD1, hd, hd1, hUlo, hUhi, hlog, hdd⟩ : ∃ (D : ℝ) (d : Binary64), Fin64 d ∧
      0 < D ∧ D ≤ 1 ∧ |val d - D| ≤ 1 * vM * D ∧ val d ≤ 1 ∧ 1 / 2 ^ 13 ≤ A / D ∧ A / D ≤ 2 ^ 128 ∧
      Real.log (1 + A / D) = |Real.log (1 + t)| ∧
      (if (F32.wordOf x).toNat < (sgnW (F32.wordOf x)).toNat then sub64M m (f64w wOne64) ad
        else f64w wOne64) = d := by
    by_cases hn : t < 0
    · rw [ite_eq_left (hsg.2 hn)]
      have hAt : A = -t := abs_of_neg hn
      have hle : A ≤ 1 - 1 / 2 ^ 24 := by
        have hm := F32.word_cmp32 hx (c := 0x3f7fffff) (by norm_num)
        have w1m : F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold F32.wordAbs32; norm_num
        have w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
        have hm1 := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
        rw [w1m] at hm
        rw [w1] at hm1
        have hA1 : A < 1 := by rw [hAt]; linarith only [h1]
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f7fffff with h' | h'
        · exact (hm.1 h').le
        · rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with h'' | h''
          · exact (hm.2.1 (by omega)).le
          · rcases Nat.lt_or_ge 0x3f800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with k | k
            · have := hm1.2.2 k; linarith only [this, hA1]
            · have := hm1.2.1 (by omega); linarith only [this, hA1]
      obtain ⟨fs, vs⟩ := subM_spec m f1 fa (by
        rw [v1, va, abs_of_pos (by linarith only [hle])]; norm_num; linarith only [hle, hA0])
      have hD0 : 0 < 1 - A := by linarith only [hle]
      refine ⟨1 - A, _, fs, hD0, by linarith only [hA0], ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [vs, v1, va]
        have := rnM_rel' m (z := 1 - A) (by linarith only [hle])
        rw [abs_of_pos hD0] at this; linarith only [this]
      · rw [vs, v1, va]
        have g1 : Model.roundAt fmt (1 : ℝ) m = 1 := roundAtM_of_onGrid m ⟨1, 0, by norm_num,
          by norm_num, by norm_num⟩
        have := Model.roundAt_mono fmt (show 1 - A ≤ 1 by linarith only [hA0]) m
        rw [g1] at this; exact this
      · rw [le_div_iff₀ hD0]; nlinarith only [hlo, hle, hA0]
      · rw [div_le_iff₀ hD0]; nlinarith only [hle, hA0]
      · have h1t : 1 + t ≠ 0 := by linarith only [h1]
        have h1t' : 1 - -t ≠ 0 := by linarith only [h1]
        have e : 1 + A / (1 - A) = (1 + t)⁻¹ := by
          rw [hAt]; field_simp; ring
        rw [e, Real.log_inv, abs_of_neg (Real.log_neg (by linarith only [h1]) (by linarith only [hn]))]
    · push Not at hn
      have hp : 0 < t := lt_of_le_of_ne hn (Ne.symm h0)
      have hAt : A = t := abs_of_pos hp
      rw [ite_eq_right (fun h => absurd (hsg.1 h) (not_lt.2 hn))]
      refine ⟨1, _, f1, one_pos, le_rfl, by rw [v1]; norm_num, by rw [v1], by rw [div_one]; exact hlo,
        by rw [div_one]; exact hA2.le, ?_, rfl⟩
      rw [div_one, hAt, abs_of_nonneg (Real.log_nonneg (by linarith only [hn]))]
  rw [hdd]
  -- `u = a / d`
  have hU0 : 0 < A / D := div_pos hA0 hDp
  have hq := div_step (v := vM) (k1 := 0) (k2 := 1) (k' := 1 + 1 / 2 ^ 29) hA0.le hDp hv0 hv
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (p := val ad) (by rw [va]; simp) hd
  obtain ⟨d1, -⟩ := rel_bounds hDp.le hv0 hv (by norm_num) hd
  obtain ⟨q1, q2⟩ := rel_bounds hU0.le hv0 hv (by norm_num) hq
  obtain ⟨fu, vu⟩ := divM_spec m fa fd (by linarith only [d1, hDp]) (by
    rw [abs_of_nonneg (by linarith only [q1, hU0])]
    have : (2 : ℝ) ^ 130 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    nlinarith only [q2, hUhi, this])
  have hw : |val (ExecFloat.Binary.div ad d m) - A / D| ≤ (2 + 1 / 2 ^ 28) * vM * (A / D) := by
    rw [vu]
    exact rn_step hU0.le hv0 hv (by norm_num) (by norm_num) hq
      (rnM_rel' m (by linarith only [q1, hUlo]))
  obtain ⟨w1, w2⟩ := rel_bounds hU0.le hv0 hv (by norm_num) hw
  set u := ExecFloat.Binary.div ad d m with hu
  -- `u ≥ 2^-13` by monotony
  have hu13 : 1 / 2 ^ 13 ≤ val u := by
    rw [hu, vu]
    have hq13 : 1 / 2 ^ 13 ≤ val ad / val d := by
      have hdp : 0 < val d := by linarith only [d1, hDp]
      rw [va, le_div_iff₀ hdp]
      nlinarith only [hd1, hlo, hdp]
    have g13 : Model.roundAt fmt ((1 : ℝ) / 2 ^ 13) m = 1 / 2 ^ 13 :=
      roundAtM_of_onGrid m ⟨1, -13, by norm_num, by norm_num, by norm_num⟩
    have := Model.roundAt_mono fmt hq13 m
    rw [g13] at this; exact this
  have hu1 : val u ≤ 2 ^ 130 := by linarith only [w2, hUhi]
  obtain ⟨fL, eL⟩ := cpLog_spec m hF hP fu hu13 hu1
  have hl := log_step hU0 (by positivity) (by norm_num) hw
  set G := Real.log (1 + A / D) with hGd
  have hG14 : 1 / 2 ^ 14 ≤ G := by
    have := (Mathri.Real.log_bounds (show (0 : ℝ) < 1 + A / D by linarith only [hU0])).1
    have h2 : 1 / (1 + A / D) ≤ 1 / (1 + 1 / 2 ^ 13) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hUlo])
    have h3 : (1 : ℝ) / 2 ^ 14 ≤ 1 - 1 / (1 + 1 / 2 ^ 13) := by norm_num
    linarith only [this, h2, h3]
  have hδ : (2 + 1 / 2 ^ 28) * vM * (1 + 2 * ((2 + 1 / 2 ^ 28) * vM)) ≤ 21 / 10 / 2 ^ 52 := by
    norm_num
  have hl' : |Real.log (1 + val u) - G| ≤ 21 / 10 / 2 ^ 52 * G := by
    have hG0 : 0 ≤ G := by linarith only [hG14]
    exact hl.trans (mul_le_mul_of_nonneg_right hδ hG0)
  -- the logarithm and the argument together
  set L := cpLogM m W u with hLd
  have hLG : |val L - G| ≤ 87 / 10 / 2 ^ 52 * G := by
    have a1 := abs_le.1 hl'
    have hlu : Real.log (1 + val u) ≤ (1 + 21 / 10 / 2 ^ 52) * G := by linarith only [a1.2]
    have k : 13 / 2 / 2 ^ 52 * Real.log (1 + val u) ≤ 13 / 2 / 2 ^ 52 * ((1 + 21 / 10 / 2 ^ 52) * G) :=
      mul_le_mul_of_nonneg_left hlu (by norm_num)
    have t3 := abs_sub_le (val L) (Real.log (1 + val u)) G
    nlinarith only [t3, eL, hl', k, hG14]
  -- the product by `C1`
  obtain ⟨fc, vc⟩ := c1_spec
  obtain ⟨k1, -, -, -, r1, r2⟩ := coeffs_near
  have hLG' := abs_le.1 hLG
  have hLp : G / 2 ≤ val L := by linarith only [hLG'.1, hG14]
  have hc1v : (c1Q : ℝ) = 3911776933737095 / 9007199254740992 := by unfold c1Q; push_cast; ring
  have hLc : 1 / 2 ^ 500 ≤ val L * val (f64w wC1) := by
    rw [vc, hc1v]; nlinarith only [hLp, hG14]
  have hLh : |val L * val (f64w wC1)| ≤ 2 ^ (1023 : ℤ) := by
    have hG2 : G ≤ 2 ^ 130 := by
      have := (Mathri.Real.log_bounds (show (0 : ℝ) < 1 + A / D by linarith only [hU0])).2
      linarith only [this, hUhi]
    rw [vc, hc1v, abs_of_pos (by rw [vc, hc1v] at hLc; linarith only [hLc])]
    have h2 : (2 : ℝ) ^ 140 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hL2 : val L ≤ 2 ^ 132 := by linarith only [hLG'.2, hG2, hG14]
    nlinarith only [h2, hL2, hLp, hG14]
  obtain ⟨fy, vy⟩ := mulM_spec m fL fc hLh
  refine ⟨fy, ?_⟩
  have hy : |val (ExecFloat.Binary.mul L (f64w wC1) m) - val L * val (f64w wC1)| ≤
      vM * |val L * val (f64w wC1)| := by
    rw [vy]; exact rnM_rel' m hLc
  have hFG : |l10p1 t| = G * (1 / Real.log 10) := by
    rw [l10p1_eq, abs_mul, ← hlog, abs_of_pos (show (0 : ℝ) < 1 / Real.log 10 by linarith only [r1])]
  rw [hFG]
  rw [vc] at hy
  exact fin_comb hG14 r1 k1 (by unfold c1Q; push_cast; ring) hLG hy

end Mathri.Log10p1
