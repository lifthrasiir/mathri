/-
The ends of the interval versions of `log1pf`, `log2p1f` and `log10p1f` on the kernel `LK` at `1 + x`
(`Mathri.Log1p.F32.CR.LK.Arms`), from `|x| = 2^-7` on, for the neighbour test of `Mathri.F32.Nbr`, in
round-to-nearest:

    r = the kernel at 1 + x                       r ≤ Y ≤ r + 2^-38
    w0 = 2^i·(1 - 2^-10)                          2^i half a binary32 unit of r's binade
    lo = (float)(r - (w0 - 2^-38));  hi = (float)(r + w0)

The ends are those of the middle `r + 2^-39` of the bracket and the half width `w0 - 2^-39`, so the
test gives away the width of the bracket and `2^-10` of a unit, no more (`lpInEnds_spec`).
-/
module

public import Mathri.Log.F32.CR.LK.OnePlus
public import Mathri.F32.Nbr
public import Mathri.F32.NbrIR
public import Mathri.F32.DualIn
public import Mathri.IR.Cold
import Mathri.Log.F32.CR.LK.Err
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F32.EFT
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `24·2^52 + δ·2^53` for `δ = 2^-10`. -/
def wNbrLP : BitVec 64 := 0x0180080000000000#64

/-! ## The Lean model -/

/-- The ends from the lower end `r` of the bracket. -/
def lpInEnds (r : Binary64) : Binary32 × Binary32 :=
  (rndF (r - (nbrHalf wNbrLP r - f64w wBr)), rndF (r + nbrHalf wNbrLP r))

/-! ## The ends -/

/-- **The ends of the bracket** enclose strictly when they pass the neighbour test. -/
theorem lpInEnds_spec {r : Binary64} {Y : ℝ} (fr : Fin64 r) (hb : |val r| ≤ 180)
    (h1 : val r + 1 / 2 ^ 43 ≤ Y) (h2 : Y ≤ val r + 1 / 2 ^ 38 - 1 / 2 ^ 43) (hY : 1 / 2 ^ 10 ≤ |Y|)
    (ht : F32.nbrOK32 (lpInEnds r).1 (lpInEnds r).2) :
    F32.EnclX (lpInEnds r).1 (lpInEnds r).2 Y := by
  have hr : 1 / 2 ^ 11 ≤ |val r| := by
    have := abs_sub_abs_le_abs_sub Y (val r)
    have h3 : |Y - val r| ≤ 1 / 2 ^ 38 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    linarith only [this, h3, hY]
  have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val r| := by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-11 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-11 : ℤ) = 1 / 2 ^ 11 by norm_num] at this
    exact this.trans hr
  obtain ⟨fw, i, vw, i1, i2⟩ := nbrHalf_spec' (k := 24) (by norm_num) (K := wNbrLP) (D := 2 ^ 43)
    (by decide) (by norm_num) (by norm_num) fr h900
  have vw' : val (nbrHalf wNbrLP r) = 2 ^ i * (1 - 1 / 2 ^ 10) := by rw [vw]; norm_num
  have hq := two_zpow_pos i
  norm_num at i2
  have hq1 : 1 / 2 ^ 36 ≤ (2 : ℝ) ^ i := by linarith only [i2, hr]
  have hq2 : (2 : ℝ) ^ i ≤ 1 / 2 ^ 16 := by linarith only [i1, hb]
  obtain ⟨fB, vB⟩ := of_decodes (w := wBr) (q := 1 / 2 ^ 38) (by decide +kernel)
  push_cast at vB
  unfold lpInEnds at ht ⊢
  dsimp only at ht ⊢
  set w := nbrHalf wNbrLP r
  have bw : 0 ≤ val w ∧ val w ≤ 1 / 2 ^ 16 := by
    rw [vw']; constructor <;> linarith only [hq, hq2]
  have bB : val (f64w wBr) = 1 / 2 ^ 38 := vB
  -- the binary64 ends
  obtain ⟨f1, v1⟩ := sub_ok fw fB (by
    rw [bB, abs_le]; constructor <;> linarith only [bw.1, bw.2])
  have e1 := rn_err (val w - val (f64w wBr))
  rw [← v1, bB] at e1
  have b1 : |val w - 1 / 2 ^ 38| ≤ 1 / 2 ^ 16 := by
    rw [abs_le]; constructor <;> linarith only [bw.1, bw.2]
  have c1 := abs_sub_abs_le_abs_sub (val (w - f64w wBr)) (val w - 1 / 2 ^ 38)
  have b2 : |val (w - f64w wBr)| ≤ 1 / 2 ^ 15 := by linarith only [c1, e1, b1]
  have a1 := abs_sub (val r) (val (w - f64w wBr))
  have a2 := abs_add_le (val r) (val w)
  rw [abs_of_nonneg bw.1] at a2
  obtain ⟨f2, v2⟩ := sub_ok fr f1 (by linarith only [a1, hb, b2])
  obtain ⟨f3, v3⟩ := add_ok fr fw (by linarith only [a2, hb, bw.2])
  have e2 := rn_err (val r - val (w - f64w wBr))
  have e3 := rn_err (val r + val w)
  rw [← v2] at e2
  rw [← v3] at e3
  set A := val (r - (w - f64w wBr))
  set B := val (r + w)
  have hA : |A - (val r + 1 / 2 ^ 39 - (val w - 1 / 2 ^ 39))| ≤ 1 / 2 ^ 45 := by
    have e : A - (val r + 1 / 2 ^ 39 - (val w - 1 / 2 ^ 39)) =
        (A - (val r - val (w - f64w wBr))) + -(val (w - f64w wBr) - (val w - 1 / 2 ^ 38)) := by ring
    rw [e]
    have := abs_add_le (A - (val r - val (w - f64w wBr))) (-(val (w - f64w wBr) - (val w - 1 / 2 ^ 38)))
    rw [abs_neg] at this
    linarith only [this, e1, e2, a1, hb, b1, b2]
  have hB : |B - (val r + 1 / 2 ^ 39 + (val w - 1 / 2 ^ 39))| ≤ 1 / 2 ^ 45 := by
    rw [show val r + 1 / 2 ^ 39 + (val w - 1 / 2 ^ 39) = val r + val w by ring]
    linarith only [e3, a2, hb, bw.2]
  have hAr : |A - val r| ≤ 1 / 2 ^ 14 := by
    obtain ⟨p1, p2⟩ := abs_le.1 hA
    rw [abs_le]; constructor <;> linarith only [p1, p2, bw.1, bw.2]
  have bA : |A| ≤ 181 := by
    have := abs_sub_abs_le_abs_sub A (val r); linarith only [this, hAr, hb]
  have bB' : |B| ≤ 181 := by
    have := abs_sub_abs_le_abs_sub B (val r + val w); linarith only [this, e3, a2, hb, bw.2]
  -- the binary32 ends
  have hmax : ∀ {z : Binary64}, Fin64 z → |val z| ≤ 181 →
      F32.Fin32 (rndF z) ∧ F32.val (rndF z) = Model.roundAt F32.fmt (val z) := fun fz hz =>
    rnd_spec_max fz (hz.trans (by rw [F32.posMax_eq]; norm_num))
  obtain ⟨g1, u1⟩ := hmax f2 bA
  obtain ⟨g2, u2⟩ := hmax f3 bB'
  have hn : (2 : ℝ) ^ (-126 : ℤ) ≤ |F32.val (rndF (r - (w - f64w wBr)))| := by
    have hs : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 2 ^ 12 := by
      rw [show (1 : ℝ) / 2 ^ 12 = 2 ^ (-12 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine hs.trans ?_
    have hA0 : 1 / 2 ^ 12 ≤ |A| := by
      have := abs_sub_abs_le_abs_sub (val r) A
      rw [abs_sub_comm] at this
      have p : 1 / 2 ^ 24 * |val r| ≤ |val r| := by linarith only [abs_nonneg (val r)]
      obtain ⟨p1, p2⟩ := abs_le.1 hA
      have q : |A - val r| ≤ |val r| / 2 ^ 23 := by
        have hw : val w ≤ |val r| / 2 ^ 24 := by rw [vw']; linarith only [i1, hq]
        rw [abs_le]; constructor <;> linarith only [p1, p2, bw.1, hw, hr]
      linarith only [this, q, hr]
    have G : ∀ n : ℤ, |n| ≤ 2 ^ 24 → F32.OnGrid ((n : ℝ) * 2 ^ (-12 : ℤ)) := fun n hn =>
      F32.onGrid_of_int_le n _ hn (by norm_num)
    have z12 : (2 : ℝ) ^ (-12 : ℤ) = 1 / 2 ^ 12 := by norm_num
    rw [u1]
    rcases le_abs.1 hA0 with h | h
    · have k := F32.round_nearest (G 1 (by norm_num)) A
      rw [z12] at k; push_cast at k
      rw [abs_of_nonpos (by linarith only [h] : 1 * (1 / 2 ^ 12) - A ≤ 0)] at k
      have := (abs_le.1 k).1
      exact le_abs.2 (.inl (by linarith only [this]))
    · have k := F32.round_nearest (G (-1) (by norm_num)) A
      rw [z12] at k; push_cast at k
      rw [abs_of_nonneg (by linarith only [h] : 0 ≤ -1 * (1 / 2 ^ 12) - A)] at k
      have := (abs_le.1 k).2
      exact le_abs.2 (.inr (by linarith only [this]))
  refine (F32.nbr32_core (i := i) (δ := 1 - (val w - 1 / 2 ^ 39) / 2 ^ i) (V := val r + 1 / 2 ^ 39)
    (w := val w - 1 / 2 ^ 39) (e := 1 / 2 ^ 39 - 1 / 2 ^ 43) g1 g2 hn ht u1 u2 hA hB ?_ ?_ ?_ ?_).1
  · field_simp; ring
  · have : 3 / 4 ≤ (val w - 1 / 2 ^ 39) / 2 ^ i := by
      rw [le_div_iff₀ hq, vw']; linarith only [hq1]
    linarith only [this]
  · rw [abs_le]; constructor <;> linarith only [h1, h2]
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hq.ne', vw']; linarith only [hq]

/-- **The ends around `λ·log(1 + x)`**, from a bracket of the logarithm at `RN(1 + x)`. -/
theorem lkInEnds_log {W : Words} {lam : ℝ} (h : OK lam W) {x : Binary32} {r : Binary64} (ht : opTest x = true)
    (fr : Fin64 r) (hb : |val r| ≤ 180)
    (k1 : val r + 3 / 2 ^ 44 ≤ lam * Real.log (val (opArg .nearest x)))
    (k2 : lam * Real.log (val (opArg .nearest x)) ≤ val r + 1 / 2 ^ 38 - 3 / 2 ^ 44)
    (hn : F32.nbrOK32 (lpInEnds r).1 (lpInEnds r).2) :
    F32.EnclX (lpInEnds r).1 (lpInEnds r).2 (lam * Real.log (1 + F32.val x)) := by
  obtain ⟨fa, ea, a1, a2, h7⟩ := opArg_dom .nearest ht
  have h1 := (opTest_spec ht).2.1
  have hV : 0 < 1 + F32.val x := by linarith only [h1]
  have hn' := log_near hV (by norm_num) ea
  have hl : |lam| ≤ 3 / 2 := abs_le.2 ⟨by linarith only [h.lam0], h.lam1⟩
  have hd : |lam * Real.log (val (opArg .nearest x)) - lam * Real.log (1 + F32.val x)| ≤ 1 / 2 ^ 48 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul hl hn' (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  refine lpInEnds_spec fr hb (by linarith only [k1, d2]) (by linarith only [k2, d1]) ?_ hn
  have h8 := Mathri.Log1p.log1p_abs_ge h1 (by norm_num) h7 (by norm_num)
  rw [abs_mul, abs_of_pos (by linarith only [h.lam0] : 0 < lam)]
  have := mul_le_mul h.lam0 h8 (by norm_num) (by linarith only [h.lam0])
  exact le_trans (by norm_num) this

/-! ## Running an interval program -/

set_option linter.unusedTactic false in
theorem evalM_rn (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) :
    e.evalP pool ρ = e.evalM .nearest pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

theorem in_run_of {f : Fn1I} {x : Binary32} {r : Binary32 × Binary32}
    (h : f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (r.1, r.2, ())) :
    f.run x = r := by
  unfold Fn1I.run Exp.eval
  dsimp only
  rw [h]

end Mathri.Log.LK
