/-
The fast path of the binary64 `log2` and `log10` (`Mathri.Log.F64.CR.FastFn`, another base than `e`)
rounds correctly on every normal `x ≠ 1`, given that the slow path does (`lfLg_spec`).

With `L = log b` and `G(v) = (log(1 + v) - v)/L`, `log x / L` is `s + v/L + lo + G(v)` but for the error
of the tables (`Mathri.Log.LFRed`), and `v/L` is `t + (v·C0h - t) + v·C0l`, the second exact by the FMA.
-/
module

public import Mathri.Log.F64.CR.FastLn
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The rest `a` in base `b`, on real numbers. -/
theorem lg_rest {L v c0h c0l t tl lo m a : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hv : |v| ≤ 23 / 4000) (hc : |(c0h + c0l) * L - 1| ≤ 1 / 2 ^ 99) (hl : |c0l| ≤ 1 / 2 ^ 53)
    (h0 : 4 / 10 ≤ c0h) (h1 : c0h ≤ 3 / 2) (ht : Rnd t (v * c0h)) (htl : tl = v * c0h - t)
    (hm : Rnd m (v * c0l + lo)) (ha : Rnd a (tl + m)) :
    |a| ≤ |v| / 2 ^ 51 + 2 * |lo| + 1 / 2 ^ 198 ∧
      |t + a - (v / L + lo)| ≤ |v| / 2 ^ 97 + |lo| / 2 ^ 50 + 1 / 2 ^ 198 ∧
      |t| * L ≤ (1 + 1 / 2 ^ 50) * |v| + 1 / 2 ^ 198 ∧ 39 / 100 * |v| ≤ |t| + 1 / 2 ^ 200 ∧
      |t| ≤ 1 := by
  have hL0 : 0 < L := by linarith only [hL1]
  have v0 := abs_nonneg v
  have l0 := abs_nonneg lo
  have hvc : |v * c0h| = |v| * c0h := by rw [abs_mul, abs_of_nonneg (by linarith only [h0] : 0 ≤ c0h)]
  have m1 := mul_le_mul_of_nonneg_left h1 v0
  have m0 := mul_le_mul_of_nonneg_left h0 v0
  rw [Rnd, hvc] at ht
  have htl' : |tl| ≤ |v| * (3 / 2) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [htl, abs_sub_comm]; linarith only [ht, m1]
  have bl : |v * c0l| ≤ |v| / 2 ^ 53 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hl v0; linarith only [this]
  have bm : |v * c0l + lo| ≤ |v| / 2 ^ 53 + |lo| := by
    have := abs_add_le (v * c0l) lo; linarith only [this, bl]
  obtain ⟨em, bm'⟩ := hm.abs_le bm
  have ba : |tl + m| ≤ |v| / 2 ^ 51 * (3 / 4) + 3 / 2 * |lo| + 1 / 2 ^ 199 := by
    have := abs_add_le tl m; linarith only [this, htl', bm', v0, l0]
  obtain ⟨ea, ba'⟩ := ha.abs_le ba
  have hvL : |v * (c0h + c0l) - v / L| ≤ |v| / 2 ^ 98 := by
    have e : v * (c0h + c0l) - v / L = v * ((c0h + c0l) * L - 1) / L := by field_simp
    rw [e, abs_div, abs_of_pos hL0, abs_mul, div_le_iff₀ hL0]
    have h2 := mul_le_mul_of_nonneg_left hc v0
    have h3 := mul_le_mul_of_nonneg_left hL1 v0
    linarith only [h2, h3, v0]
  have hts := abs_sub_abs_le_abs_sub t (v * c0h)
  have hts' := abs_sub_abs_le_abs_sub (v * c0h) t
  rw [abs_sub_comm (v * c0h) t] at hts'
  rw [hvc] at hts hts'
  refine ⟨by linarith only [ba', v0, l0], ?_, ?_, by linarith only [hts', ht, m0, m1],
    by linarith only [hts, ht, m1, hv]⟩
  · have e : t + a - (v / L + lo) = (a - (tl + m)) + (m - (v * c0l + lo)) + (v * (c0h + c0l) - v / L) := by
      rw [htl]; ring
    rw [e]
    have a1 := abs_add_le ((a - (tl + m)) + (m - (v * c0l + lo))) (v * (c0h + c0l) - v / L)
    have a2 := abs_add_le (a - (tl + m)) (m - (v * c0l + lo))
    linarith only [a1, a2, ea, em, hvL, v0, l0]
  · -- `c0h·L` is at most `1 + 2^-51`
    have hcL : c0h * L ≤ 1 + 1 / 2 ^ 51 := by
      have h2 := (abs_le.1 hc).2
      have h3 := mul_le_mul_of_nonneg_right ((neg_le_abs c0l).trans hl) hL0.le
      linarith only [h2, h3, hL2]
    have h4 : |t| ≤ |v| * c0h * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by linarith only [hts, ht]
    have h5 := mul_le_mul_of_nonneg_right h4 hL0.le
    have h6 := mul_le_mul_of_nonneg_left hcL v0
    linarith only [h5, h6, v0, hL2]

/-- **The operations of the base**, on an exact `v` and a small `lo`: `t = v·C0h` and
`a = (v·C0h - t) + fma(v, C0l, lo)`, with `t + a` close to `v/L + lo`. -/
theorem lfLg_ops {P : LFWords} {L : ℝ} {Llo Lhi ch cl c0h c0l : ℚ}
    (hI : LFInst P L Llo Lhi ch cl c0h c0l) {v lo : Binary64} (fv : Fin64 v) (flo : Fin64 lo)
    (hv : |val v| ≤ 23 / 4000) (v0 : val v = 0 ∨ 1 / 2 ^ 60 ≤ |val v|) (hlo1 : |val lo| ≤ 1) :
    Fin64 (v * d64 P.c0h) ∧
      Fin64 (ExecFloat.Binary.fma v (d64 P.c0h) (-(v * d64 P.c0h)) +
        ExecFloat.Binary.fma v (d64 P.c0l) lo) ∧
      Rnd (val (v * d64 P.c0h)) (val v * c0h) ∧
      |val (ExecFloat.Binary.fma v (d64 P.c0h) (-(v * d64 P.c0h)) +
        ExecFloat.Binary.fma v (d64 P.c0l) lo)| ≤ |val v| / 2 ^ 51 + 2 * |val lo| + 1 / 2 ^ 198 ∧
      |val (v * d64 P.c0h) + val (ExecFloat.Binary.fma v (d64 P.c0h) (-(v * d64 P.c0h)) +
        ExecFloat.Binary.fma v (d64 P.c0l) lo) - (val v / L + val lo)| ≤
          |val v| / 2 ^ 97 + |val lo| / 2 ^ 50 + 1 / 2 ^ 198 ∧
      |val (v * d64 P.c0h)| * L ≤ (1 + 1 / 2 ^ 50) * |val v| + 1 / 2 ^ 198 ∧
      39 / 100 * |val v| ≤ |val (v * d64 P.c0h)| + 1 / 2 ^ 200 ∧ |val (v * d64 P.c0h)| ≤ 1 ∧
      (val (v * d64 P.c0h) = 0 ∨ 1 / 2 ^ 100 ≤ |val (v * d64 P.c0h)|) := by
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, hcl, hc0, hc1⟩ := lfBase_spec hI.base hI.hL
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨-, d3⟩, d4⟩ := hd
  obtain ⟨fc, vc⟩ := of_decodes d3
  obtain ⟨fl, vl⟩ := of_decodes d4
  have big : ∀ {x : ℝ}, |x| ≤ 4 → |x| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  -- the operations
  have hc0' : |val (d64 P.c0h)| ≤ 3 / 2 := by
    rw [vc, abs_of_nonneg (by linarith only [hc0])]; exact hc1
  have b1 : |val (v) * val (d64 P.c0h)| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul hv hc0' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨ft, vt⟩ := mul_ok fv fc (big (by linarith only [b1]))
  have rt : Rnd (val (v * d64 P.c0h)) (val (v) * val (d64 P.c0h)) := by
    rw [Rnd, vt]; exact rn_err _
  have bt : |val (v * d64 P.c0h)| ≤ 2 := by have := (rt.abs_le b1).2; linarith only [this]
  have g1 : OnGrid (val (v) * val (d64 P.c0h) + val (-(v * d64 P.c0h))) := by
    rw [val_neg ft, vt]
    rcases v0 with h0 | h0
    · rw [h0, zero_mul, roundAt_of_onGrid onGrid_zero, neg_zero, add_zero]; exact onGrid_zero
    · have := onGrid_neg (mul_err_onGrid (Ea := -60) (Eb := -2) (onGrid_val fv) (onGrid_val fc)
        (by rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact h0)
        (by rw [vc, abs_of_nonneg (by linarith only [hc0])]; norm_num; linarith only [hc0])
        (by norm_num))
      rwa [neg_sub, sub_eq_add_neg] at this
  have ftl : Fin64 (ExecFloat.Binary.fma (v) (d64 P.c0h) (-(v * d64 P.c0h))) :=
    fma_fin fv fc (neg_fin ft) (big64 (big (by
      rw [val_neg ft]
      have := abs_sub (val (v) * val (d64 P.c0h)) (val (v * d64 P.c0h))
      rw [← sub_eq_add_neg]; linarith only [this, b1, bt])))
  have vtl := fma_exact ftl g1
  rw [val_neg ft, ← sub_eq_add_neg] at vtl
  have b2 : |val (v) * val (d64 P.c0l) + val (lo)| ≤ 2 := by
    have := abs_add_le (val (v) * val (d64 P.c0l)) (val (lo))
    rw [abs_mul, vl] at this
    have m := mul_le_mul hv hcl (abs_nonneg _) (by norm_num)
    rw [vl]; linarith only [this, m, hlo1]
  have fm : Fin64 (ExecFloat.Binary.fma (v) (d64 P.c0l) (lo)) :=
    fma_fin fv fl flo (big64 (big (by linarith only [b2])))
  have rm : Rnd (val (ExecFloat.Binary.fma (v) (d64 P.c0l) (lo)))
      (val (v) * val (d64 P.c0l) + val (lo)) := by rw [Rnd, fma_val fm]; exact rn_err _
  obtain ⟨fa, va⟩ := add_ok ftl fm (by
    have h2 := (rm.abs_le b2).2
    have h3 := abs_sub (val (v) * val (d64 P.c0h)) (val (v * d64 P.c0h))
    rw [vtl]
    exact (abs_add_le _ _).trans (by linarith only [h2, h3, b1, bt]))
  have ra := rn_err (val (ExecFloat.Binary.fma (v) (d64 P.c0h) (-(v * d64 P.c0h))) +
    val (ExecFloat.Binary.fma (v) (d64 P.c0l) (lo)))
  rw [← va] at ra
  rw [vc] at rt vtl
  rw [vl] at rm
  obtain ⟨c1, c2, c3, c4, c5⟩ := lg_rest hL1 hL2 hv hc hcl hc0 hc1 rt vtl rm ra
  refine ⟨ft, fa, rt, c1, c2, c3, c4, c5, ?_⟩
  rcases v0 with h0 | h0
  · left; rw [vt, h0, zero_mul]; exact roundAt_of_onGrid onGrid_zero
  · right; linarith only [c4, h0]

/-- The rest `a` of the fast path in another base. -/
def lfA (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (lfV P x) (d64 P.c0h) (-(lfV P x * d64 P.c0h)) +
    ExecFloat.Binary.fma (lfV P x) (d64 P.c0l) (lfLo P x)

/-- The front in another base, `x ≠ 1`. -/
theorem lfLg_front {P : LFWords} {L : ℝ} (hP : LFAll P L) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1) :
    LFFront L (lfV P x) (lfS P x) (lfV P x * d64 P.c0h) (lfA P x) (Real.log (val x) / L) := by
  obtain ⟨⟨_, _, _, _, _, _, hI⟩, -⟩ := hP
  obtain ⟨k, r, h⟩ := lfRed_spec hI hx hn
  obtain ⟨hL1, hL2, -⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hlog := h.hlog
  have hv := h.hv
  have fv := h.fv
  have flo := h.flo
  have hlo1 : |val (lfLo P x)| ≤ 1 := by
    rcases h.hs with ⟨-, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0]; norm_num
    · linarith only [l1, h.hsb]
  obtain ⟨ft, fa, -, c1, c2, c3, c4, c5, ht0⟩ := lfLg_ops hI fv flo hv h.v0 hlo1
  unfold lfA
  set v := lfV P x
  set t := v * d64 P.c0h
  set a := ExecFloat.Binary.fma v (d64 P.c0h) (-t) + ExecFloat.Binary.fma v (d64 P.c0l) (lfLo P x)
  have hYe : ∀ s t a l : ℝ, s + t + a + lfG L (val v) - Real.log (val x) / L =
      (t + a - (val v / L + l)) + ((s + l) * L - (k * Real.log 2 - Real.log r)) / L := by
    intro s t a l; rw [hlog, lfG]; field_simp; ring
  rcases h.hs with ⟨s0, l0, hk, hv0⟩ | ⟨s1, l1, e1⟩
  · have hv1 : 1 / 2 ^ 53 ≤ |val v| := by
      refine hv0.resolve_left fun h0 => h1 ?_
      have hl : Real.log (val x) = 0 := by rw [hlog, hk, h0]; simp
      exact Real.eq_one_of_pos_of_log_eq_zero (lt_of_lt_of_le (two_zpow_pos _) hn) hl
    rw [l0, abs_zero] at c1 c2
    refine ⟨fv, h.fs, ft, fa, hv, h.hsg, h.hsb, c5, ht0, ?_, ?_, ?_, lfFront_hvM hv (.inl ?_)⟩
    · rw [s0, zero_add]; linarith only [c4, hv1]
    · rw [s0, zero_add]; linarith only [c4, hv1, c1]
    rotate_left
    · rw [s0, zero_add]
      have c6 : 38 / 100 * |val v| ≤ |val t| := by linarith only [c4, hv1]
      have := mul_le_mul c6 hL1 (by norm_num) (abs_nonneg _)
      linarith only [this, abs_nonneg (val v)]
    · refine no_kappa ?_
      rw [hYe _ _ _ 0, s0, hk, zero_add]
      simp only [zero_add, add_zero, zero_mul, sub_zero, zero_div] at c2 ⊢
      linarith only [c2, c4, hv1]
  · have hs2 : 32 / 10000 ≤ |val (lfS P x)| := by
      have := mul_le_mul_of_nonneg_left hL2 (abs_nonneg (val (lfS P x))); linarith only [this, s1]
    have hts : |val t| ≤ 3 / 4 * |val (lfS P x)| := by
      have : |val t| * L ≤ 3 / 4 * |val (lfS P x)| * L := by linarith only [c3, hv, s1]
      exact le_of_mul_le_mul_right this hL0
    have hM : |val (lfS P x)| / 4 ≤ |val (lfS P x) + val t| := by
      have := abs_sub_abs_le_abs_sub (val (lfS P x)) (-val t)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, hts]
    refine ⟨fv, h.fs, ft, fa, hv, h.hsg, h.hsb, c5, ht0, by linarith only [hM, hs2],
      by linarith only [hM, l1, hs2, c1, hv], ?_,
      lfFront_hvM hv (.inr ?_)⟩
    rotate_left
    · have := mul_le_mul_of_nonneg_right hM hL0.le
      linarith only [this, s1]
    refine no_kappa ?_
    rw [hYe _ _ _ (val (lfLo P x))]
    have h2 : |((val (lfS P x) + val (lfLo P x)) * L - (k * Real.log 2 - Real.log r)) / L| ≤
        |val (lfS P x)| / 2 ^ 75 := by
      rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg (val (lfS P x)))
      linarith only [this, e1, abs_nonneg (val (lfS P x))]
    have h3 := abs_add_le (val t + val a - (val v / L + val (lfLo P x)))
      (((val (lfS P x) + val (lfLo P x)) * L - (k * Real.log 2 - Real.log r)) / L)
    linarith only [h2, h3, c2, hv, hM, hs2, l1]

/-- Another base, `x ≠ 1`. -/
theorem lfLg_spec {P : LFWords} {L : ℝ} (hP : LFAll P L) {x slow : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≠ 1)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.log (val x) / L)) :
    Fin64 (lfLg P x slow) ∧ val (lfLg P x slow) = Model.roundAt fmt (Real.log (val x) / L) := by
  have hF := lfLg_front hP hx hn h1
  obtain ⟨-, ⟨_, _, _, _, _, _, _, _, _, hQ⟩⟩ := hP
  exact lfEnd_front hQ hF hs

end Mathri.Log
