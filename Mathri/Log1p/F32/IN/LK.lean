/-
The interval versions of `log1pf`, `log2p1f` and `log10p1f` with FMA: the kernel `LK` at `1 + x` of
their correctly rounded functions (`Mathri.Log.F32.CR.LK.OnePlus`) with the neighbour test of
`Mathri.F32.Nbr`, in round-to-nearest:

    if 2^-7 ≤ |x| and -1 < x < ∞
      r = the kernel at 1 + x                       r ≤ Y ≤ r + 2^-38
      w0 = 2^i·(1 - 2^-10)                          2^i half a binary32 unit of r's binade
      lo = (float)(r - (w0 - 2^-38));  hi = (float)(r + w0)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else slow(x)

The ends are those of the middle `r + 2^-39` of the bracket and the half width `w0 - 2^-39`, so the
test gives away the width of the bracket and `2^-10` of a unit, no more (`lkInEnds_spec`). `slow`, a
whole interval version proved in every mode, is called cold, and runs in the other modes.
The fast path needs no axiom.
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
def wNbrLK : BitVec 64 := 0x0180080000000000#64

/-! ## The Lean model -/

/-- The ends from the lower end `r` of the bracket. -/
def lkInEnds (r : Binary64) : Binary32 × Binary32 :=
  (rndF (r - (nbrHalf wNbrLK r - f64w wBr)), rndF (r + nbrHalf wNbrLK r))

/-- The function in round-to-nearest, around `slow`. -/
def lkInF (W : Words) (slow : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if opTest x = true then F32.nbrSel32 (lkInEnds (lkKerM .nearest W (opArg .nearest x))) (slow x)
  else slow x

/-! ## The ends -/

/-- **The ends of the bracket** enclose strictly when they pass the neighbour test. -/
theorem lkInEnds_spec {r : Binary64} {Y : ℝ} (fr : Fin64 r) (hb : |val r| ≤ 180)
    (h1 : val r + 1 / 2 ^ 43 ≤ Y) (h2 : Y ≤ val r + 1 / 2 ^ 38 - 1 / 2 ^ 43) (hY : 1 / 2 ^ 10 ≤ |Y|)
    (ht : F32.nbrOK32 (lkInEnds r).1 (lkInEnds r).2) :
    F32.EnclX (lkInEnds r).1 (lkInEnds r).2 Y := by
  have hr : 1 / 2 ^ 11 ≤ |val r| := by
    have := abs_sub_abs_le_abs_sub Y (val r)
    have h3 : |Y - val r| ≤ 1 / 2 ^ 38 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    linarith only [this, h3, hY]
  have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val r| := by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-11 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-11 : ℤ) = 1 / 2 ^ 11 by norm_num] at this
    exact this.trans hr
  obtain ⟨fw, i, vw, i1, i2⟩ := nbrHalf_spec' (k := 24) (by norm_num) (K := wNbrLK) (D := 2 ^ 43)
    (by decide) (by norm_num) (by norm_num) fr h900
  have vw' : val (nbrHalf wNbrLK r) = 2 ^ i * (1 - 1 / 2 ^ 10) := by rw [vw]; norm_num
  have hq := two_zpow_pos i
  norm_num at i2
  have hq1 : 1 / 2 ^ 36 ≤ (2 : ℝ) ^ i := by linarith only [i2, hr]
  have hq2 : (2 : ℝ) ^ i ≤ 1 / 2 ^ 16 := by linarith only [i1, hb]
  obtain ⟨fB, vB⟩ := of_decodes (w := wBr) (q := 1 / 2 ^ 38) (by decide +kernel)
  push_cast at vB
  unfold lkInEnds at ht ⊢
  dsimp only at ht ⊢
  set w := nbrHalf wNbrLK r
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

/-- **The fast path on `x`**, from a slow one that encloses strictly. -/
theorem lkInF_spec {W : Words} {lam : ℝ} (h : OK lam W) {slow : Binary32 → Binary32 × Binary32}
    {x : Binary32} (h1 : -1 < F32.val x)
    (hs : F32.EnclX (slow x).1 (slow x).2 (lam * Real.log (1 + F32.val x))) :
    F32.EnclX (lkInF W slow x).1 (lkInF W slow x).2 (lam * Real.log (1 + F32.val x)) := by
  unfold lkInF
  split_ifs with ht
  · refine F32.nbrSel32_enclX (fun hn => ?_) hs
    obtain ⟨fa, ea, a1, a2, h7⟩ := opArg_dom .nearest ht
    obtain ⟨fr, hb, k1, k2⟩ := lkKerM_spec .nearest h fa a1 a2
    have hV : 0 < 1 + F32.val x := by linarith only [h1]
    have hn' := log_near hV (by norm_num) ea
    have hl : |lam| ≤ 3 / 2 := abs_le.2 ⟨by linarith only [h.lam0], h.lam1⟩
    have hd : |lam * Real.log (val (opArg .nearest x)) - lam * Real.log (1 + F32.val x)| ≤ 1 / 2 ^ 48 := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul hl hn' (abs_nonneg _) (by norm_num)
      exact this.trans (by norm_num)
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    refine lkInEnds_spec fr hb (by linarith only [k1, d2]) (by linarith only [k2, d1]) ?_ hn
    have h8 := Mathri.Log1p.log1p_abs_ge h1 (by norm_num) h7 (by norm_num)
    rw [abs_mul, abs_of_pos (by linarith only [h.lam0] : 0 < lam)]
    have := mul_le_mul h.lam0 h8 (by norm_num) (by linarith only [h.lam0])
    exact le_trans (by norm_num) this
  · exact hs

/-- Off the test the function is `slow`. -/
theorem lkInF_else (W : Words) (slow : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ -1 < F32.val x ∧ F32.val x ≠ 0)) : lkInF W slow x = slow x := by
  unfold lkInF
  rw [ite_eq_right (fun ht => h (opTest_spec ht))]

/-! ## The program -/

/-- The program in round-to-nearest: `g` its slow path, printed as the cold function `cold`. -/
def lkInRnFn (W : Words) (g : Fn1I) (cold name : String) : Fn1I :=
  ⟨name, .let_ (.bits (v# 0)) (.ite (.expect opTestIR true)
    -- r: [ux, x]
    (.let_ (lkKerIR W (.add64 (.f64 wOne64) (.ext (v# 1))))
    -- w0: [r, ux, x]
    (.let_ (nbrHalfIR wNbrLK (v# 0))
    -- lo: [w0, r, ux, x], hi: [lo, w0, r, ux, x]
    (.let_ (.rnd (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wBr))))
    (.let_ (.rnd (.add64 (v# 2) (v# 1)))
    (.ite (.expect (.eq (.or (.and (.iadd (.isub (.bits (v# 0)) (.bits (v# 1))) (.word 1#32))
        (.word 0xfffffffd#32))
        (.shr (.xor (.bits (v# 1)) (.bits (v# 0))) 23)) (.word 0#32)) true)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) (g.cold cold (v# 5)))))))
    (g.cold cold (v# 1)))⟩

/-- The program: the other modes run `g`. -/
def lkInFn (W : Words) (g : Fn1I) (cold name : String) : Fn1I :=
  F32.dualInFn name (lkInRnFn W g cold name) ⟨cold, g.cold cold (v# 0)⟩

set_option linter.unusedTactic false in
private theorem evalM_rn (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) :
    e.evalP pool ρ = e.evalM .nearest pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

private theorem run_of {f : Fn1I} {x : Binary32} {r : Binary32 × Binary32}
    (h : f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (r.1, r.2, ())) :
    f.run x = r := by
  unfold Fn1I.run Exp.eval
  dsimp only
  rw [h]

theorem lkInRnFn_run (W : Words) (g : Fn1I) (cold name : String) (x : Binary32) :
    (lkInRnFn W g cold name).run x = lkInF W g.run x := by
  have hc : ∀ {Γ : List Ty} (y : Exp Γ .f32) (ρ : Env Γ),
      y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (g.cold cold y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ((g.run x).1, (g.run x).2, ()) := fun y ρ h => by rw [Fn1I.cold_eval, h]
  refine run_of ?_
  unfold lkInRnFn
  have ht : (opTestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil) : Env [.u32, .f32])) =
      opTest x := by
    simp only [opTestIR, Exp.evalP, Env.get, decide_eq_true_eq]; rfl
  have hk : (lkKerIR W (.add64 (.f64 wOne64) (.ext (v# 1)))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil) : Env [.u32, .f32]) =
        lkKerM .nearest W (opArg .nearest x) := by
    rw [evalM_rn, lkKerIR_evalM]; rfl
  have hu : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = wordF x := rfl
  simp only [Exp.evalP, Env.get, hu, ht, hk]
  unfold lkInF
  by_cases h : opTest x = true
  · rw [ite_eq_left h, ite_eq_left h]
    generalize lkKerM .nearest W (opArg .nearest x) = r
    rw [hc (v# 5) _ (by simp only [Exp.evalP, Env.get])]
    simp only [nbrHalfIR, Exp.evalP, Env.get, decide_eq_true_eq]
    unfold F32.nbrSel32 F32.nbrOK32 lkInEnds nbrHalf rndF f64w
    dsimp only
    split_ifs <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]
    exact hc _ _ (by simp only [Exp.evalP, Env.get])

/-- **The program keeps a promise in every mode** that `lkInF` keeps around `g` in round-to-nearest,
and `g` in every mode. -/
theorem lkInFn_spec (P : (Binary32 → Binary32 × Binary32) → Prop) {W : Words} {g : Fn1I}
    (cold name : String) (hf : P (lkInF W g.run)) (hg : ∀ m, P (g.runM m)) (m : Mode) :
    P ((lkInFn W g cold name).runM m) := by
  refine F32.dualInFn_spec P name ?_ (fun m _ => ?_) m
  · rwa [show (lkInRnFn W g cold name).run = lkInF W g.run from funext (lkInRnFn_run W g cold name)]
  · exact hg m

end Mathri.Log.LK
