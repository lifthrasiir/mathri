/-
The binary32 `logf_in`, `log2f_in` and `log10f_in` with a fast path: the kernel `LK` of the correctly
rounded functions (`Mathri.Log.F32.CR.LK.Fn`) and the binary32 neighbour test (`Mathri.F32.Nbr`).

    if 0 < x < ∞ and the rounding mode is round-to-nearest
      y  = the kernel                          y ≤ log_b x ≤ y + 2^-38 (`lkKerM_spec`)
      w  = 2^i·(1 - 2^-20) - 2^-38             2^i half a binary32 unit of y
      lo = (float)(y - w);  hi = (float)(y + w)
      [lo, hi] if |y| ≥ 2^-10 and they are adjacent, with one sign and exponent, else slow(x)
    else slow(x)

The bracket `2^-38` of the kernel is taken off `w`, so the test fails on few inputs but those near `1`,
where `|y| < 2^-10`. `slow` is a whole interval version, for every rounding mode, called cold. The fast
path needs no axiom; the exact results (`1`, the powers of the base) fail the test.
-/
module

public import Mathri.Log.F32.CR.LK.Spec
public import Mathri.Log.F32.CR.LK.NoFma
public import Mathri.F32.Nbr
public import Mathri.IR.ModeIn
public import Mathri.IR.Cold
import Mathri.F32.EFT
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.Log2.F32.Spec
import Mathri.Log2.F32.Red
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `24·2^52 + δ·2^53` for `δ = 2^-20`. -/
def wNbrQ : BitVec 64 := 0x0180000200000000#64

/-! ## The model -/

section
variable (m : Mode)

/-- `w`, from the kernel value. -/
def lkInW (y : Binary64) : Binary64 := sub64M m (nbrHalf wNbrQ y) (f64w wBr)

/-- The ends. -/
def lkQEnds (y : Binary64) : Binary32 × Binary32 :=
  (rndM m (sub64M m y (lkInW m y)), rndM m (add64M m y (lkInW m y)))

/-- The test: the ends are neighbours, and `|y| ≥ 2^-10`, by its exponent. -/
def lkInOK (y : Binary64) (lo hi : Binary32) : Prop :=
  (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits hi) -
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits lo) + 1#32) &&& 0xfffffffd#32) |||
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits lo) ^^^
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits hi)) >>> 23)) |||
    ((((bits64 y &&& 0x7ff0000000000000#64) - 0x3f50000000000000#64) >>> 63).setWidth 32) = 0#32

instance (y : Binary64) (lo hi : Binary32) : Decidable (lkInOK y lo hi) := by
  unfold lkInOK; infer_instance

/-- The ends where they pass, else `z`. -/
def lkInSel (y : Binary64) (z : Binary32 × Binary32) : Binary32 × Binary32 :=
  if lkInOK y (lkQEnds m y).1 (lkQEnds m y).2 then lkQEnds m y else z

/-- The kernel with FMA, or without (`nf`). -/
def lkKerB (W : Words) (nf : Bool) (v : Binary64) : Binary64 := if nf then lkKerNM m W v else lkKerM m W v

/-- The whole function around the slow `g`. -/
def lkInF (nf : Bool) (W : Words) (g : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if m = .nearest then
    if lkPos x = true then lkInSel m (lkKerB m W nf (extM m x)) (g x) else (lkEnd x, lkEnd x)
  else g x

end

/-! ## The program -/

/-- The ends of `y` (variable 0) where they pass the test, `slow` in the context
`[hi, lo, w, e, y, …]` elsewhere. -/
def lkInEndIR {Γ : List Ty} (slow : Exp (.f32 :: .f32 :: .f64 :: .u64 :: .f64 :: Γ) (.tup [.f32, .f32])) :
    Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "lo, hi: y - w and y + w rounded, w about half a binary32 ulp of y less the error of y") <|
  -- e: [y, …]
  .let_ "e" (.and (.bits64 (v# 0)) (.word 0x7ff0000000000000#64))
  -- w: [e, y, …]
  (.let_ "w" (.sub64 (.ofBits64 (.isub (v# 0) (.word wNbrQ))) (.f64 wBr))
  -- lo: [w, e, y, …]
  (.let_ "lo" (.rnd (.sub64 (v# 2) (v# 0)))
  -- hi: [lo, w, e, y, …]
  (.let_ "hi" (.rnd (.add64 (v# 3) (v# 1)))
  -- [hi, lo, w, e, y, …]
  (.note (.rem "taken if lo and hi are neighbours in one binade and |y| >= 2^-10; else the slow function") <|
   .ite (.expect (.eq (.or (.or (.and (.iadd (.isub (.bits (v# 0)) (.bits (v# 1))) (.word 1#32))
        (.word 0xfffffffd#32)) (.shr (.xor (.bits (v# 1)) (.bits (v# 0))) 23))
      (.trunc (.shr (.isub (v# 3) (.word 0x3f50000000000000#64)) 63))) (.word 0#32)) true)
    (.tcons (v# 1) (.tcons (v# 0) .tnil)) slow))))

theorem lkInEndIR_evalM (m : Mode) {Γ : List Ty}
    {slow : Exp (.f32 :: .f32 :: .f64 :: .u64 :: .f64 :: Γ) (.tup [.f32, .f32])} (y : Binary64)
    (ρ : Env Γ) {z : Binary32 × Binary32}
    (hz : ∀ a b c d, slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d (.cons y ρ))))) = (z.1, z.2, ())) :
    (lkInEndIR slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y ρ) =
      ((lkInSel m y z).1, (lkInSel m y z).2, ()) := by
  simp only [lkInEndIR, Exp.evalM, Env.get, decide_eq_true_eq, hz]
  change (if lkInOK y (lkQEnds m y).1 (lkQEnds m y).2 then
    ((lkQEnds m y).1, (lkQEnds m y).2, ()) else (z.1, z.2, ())) = _
  unfold lkInSel
  split_ifs <;> rfl

/-- The kernel at `v`, with FMA or without. -/
def lkKerBIR (nf : Bool) (W : Words) {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then lkKerNIR W v else lkKerIR W v

/-- The special results, on `[ux, x]`, in line and with no flag. -/
def lkInRestIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x = 0: -inf; x = +inf: +inf; x < 0 or NaN: NaN") <|
  .let_ "y" (.ofBits (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0xff800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0x7f800000#32) (.word 0x7fc00000#32))))
    (.tcons (v# 0) (.tcons (v# 0) .tnil))

theorem lkInRestIR_evalM (m : Mode) (x : Binary32) :
    lkInRestIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) =
      (lkEnd x, lkEnd x, ()) := by
  simp only [lkInRestIR, lkEnd, Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

/-- The program: in round-to-nearest the fast path, with `g` its slow path, printed as the cold function
`cold`; in the other modes `g` in line, so that its SPMD version keeps the lanes together. -/
def lkInFn (nf : Bool) (W : Words) (g : Fn1I) (cold name : String) : Fn1I :=
  ⟨name, .note (.rem "round to nearest: the kernel and its two ends; other modes: the slow program") <|
    .ite (.expect .isRn true)
    (.let_ "ux" (.bits (v# 0))
      (.ite (.expect lkPosIR true)
        (.let_ "y" (lkKerBIR nf W (.ext (v# 1))) (lkInEndIR (g.cold cold (v# 6))))
        lkInRestIR))
    g.body⟩

private theorem cold_evalM (m : Mode) (g : Fn1I) (name : String) {Γ : List Ty} (x : Exp Γ .f32)
    (ρ : Env Γ) : (g.cold name x).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((g.runM m (x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (g.runM m (x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := rfl

/-- The arm of round-to-nearest. -/
private theorem lkInRn_evalM (nf : Bool) (m : Mode) (W : Words) (g : Fn1I) (cold : String) (x : Binary32) :
    (Exp.let_ "ux" (.bits (v# 0)) (.ite (.expect lkPosIR true)
        (.let_ "y" (lkKerBIR nf W (.ext (v# 1))) (lkInEndIR (g.cold cold (v# 6))))
        lkInRestIR)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((if lkPos x = true then lkInSel m (lkKerB m W nf (extM m x)) (g.runM m x) else (lkEnd x, lkEnd x)).1,
        (if lkPos x = true then lkInSel m (lkKerB m W nf (extM m x)) (g.runM m x) else (lkEnd x, lkEnd x)).2, ()) := by
  have hp : lkPosIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) =
      lkPos x := rfl
  have hb : ∀ {t : Ty} (b : Exp [.u32, .f32] t),
      (Exp.let_ "ux" (.bits (v# 0)) b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) := fun b => rfl
  have hk : (lkKerBIR nf W (.ext (v# 1)) : Exp [.u32, .f32] .f64).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) =
        lkKerB m W nf (extM m x) := by
    cases nf
    · exact lkKerIR_evalM m W _ _
    · exact lkKerNIR_evalM m W _ _
  rw [hb]
  simp only [Exp.evalM, hp, hk]
  split_ifs
  · rw [lkInEndIR_evalM m (z := g.runM m x) _ _ (fun a b c d => by
      rw [cold_evalM]; simp only [Exp.evalM, Env.get])]
  · rw [lkInRestIR_evalM]

theorem lkInFn_runM (nf : Bool) (m : Mode) (W : Words) (g : Fn1I) (cold name : String) (x : Binary32) :
    (lkInFn nf W g cold name).runM m x = lkInF m nf W (g.runM m) x := by
  have h0 : (lkInFn nf W g cold name).runM m x =
      (((lkInFn nf W g cold name).body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
        ((lkInFn nf W g cold name).body.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons x .nil)).2.1) := rfl
  have hi : ∀ (r : Note) (a b : Exp [.f32] (.tup [.f32, .f32])),
      (Exp.note r (.ite (.expect .isRn true) a b)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        if m = .nearest then a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
        else b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := fun r a b => by
    simp only [Exp.evalM, decide_eq_true_eq]
  rw [h0]
  unfold lkInFn lkInF
  dsimp only
  rw [hi]
  split_ifs with h1 h2
  · rw [lkInRn_evalM, ite_eq_left h2]
  · rw [lkInRn_evalM, ite_eq_right h2]
  · rfl

/-! ## The error -/

/-- `|y| ≥ 2^-10` from the exponent. -/
private theorem expo_ge {y : Binary64} (fy : Fin64 y)
    (h : ((((bits64 y &&& 0x7ff0000000000000#64) - 0x3f50000000000000#64) >>> 63).setWidth 32) = 0#32) :
    1 / 2 ^ 10 ≤ |val y| := by
  have hw := toNatBits_lt64 y
  by_contra hc
  rw [not_le] at hc
  have hcm := word_cmp fy (c := 1013 * 2 ^ 52) (by norm_num)
  have hv : wordAbs (1013 * 2 ^ 52) = 1 / 2 ^ 10 := by unfold wordAbs; norm_num
  rw [hv] at hcm
  have hlt : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1013 * 2 ^ 52 := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits y % 2 ^ 63) (1013 * 2 ^ 52) with g | g | g
    · exact g
    · exact absurd (hcm.2.1 g) hc.ne
    · exact absurd (hcm.2.2 g) (not_lt.2 hc.le)
  have hm : (bits64 y &&& 0x7ff0000000000000#64).toNat =
      ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 * 2 ^ 52 := by
    rw [show bits64 y = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) from rfl, BitVec.toNat_and,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7ff0000000000000#64).toNat = (2 ^ 11 - 1) <<< 52 from rfl]
    generalize ExecFloat.Binary.toNatBits y = n
    have : n &&& ((2 ^ 11 - 1) <<< 52) = ((n >>> 52) &&& (2 ^ 11 - 1)) <<< 52 := by
      rw [Nat.shiftLeft_and_distrib]
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases hk : 52 ≤ k
      · simp [hk, Nat.add_sub_cancel' hk]
      · simp [hk]
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_sub, hm,
    Nat.shiftRight_eq_div_pow, show (0x3f50000000000000#64).toNat = 1013 * 2 ^ 52 from rfl,
    show (0#32).toNat = 0 from rfl] at h1
  omega

/-- The width against the bracket, on real numbers, `U = 2^i`. -/
private theorem lkIn_width {U H w δ : ℝ} (hH0 : 1 / 2 ^ 10 ≤ H) (hH1 : H ≤ 180) (h1 : U * 2 ^ 24 ≤ H)
    (h2 : H < U * 2 ^ 25)
    (hw : |w - (U * (1 - 1 / 2 ^ 20) - 1 / 2 ^ 38)| ≤ |U * (1 - 1 / 2 ^ 20) - 1 / 2 ^ 38| / 2 ^ 53 +
      1 / 2 ^ 200) (hδ : δ = 1 - w / U) :
    0 < U ∧ w = U * (1 - δ) ∧ δ ≤ 1 / 4 ∧ 0 ≤ w ∧ w ≤ U ∧
      (1 / 2 ^ 38 - 1 / 2 ^ 43) + 1 / 2 ^ 44 < δ * U := by
  have hU : 1 / 2 ^ 35 < U := by linarith only [hH0, h2]
  have hU0 : 0 < U := lt_trans (by norm_num) hU
  have hU1 : U ≤ 1 / 2 ^ 16 := by linarith only [h1, hH1]
  rw [abs_of_nonneg (a := U * (1 - 1 / 2 ^ 20) - 1 / 2 ^ 38) (by linarith only [hU])] at hw
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have e1 : δ * U = U - w := by rw [hδ]; field_simp
  refine ⟨hU0, by linarith only [e1], ?_, by linarith only [w1, hU], by linarith only [w2, hU], ?_⟩
  · have : δ * U ≤ 1 / 4 * U := by rw [e1]; linarith only [w1, hU]
    exact le_of_mul_le_mul_right this hU0
  · rw [e1]; linarith only [w2, hU, hU1]

/-- **The ends enclose strictly** where they pass the test. -/
theorem lkQEnds_spec {y : Binary64} {Y : ℝ} (fy : Fin64 y) (hy : |val y| ≤ 180)
    (h1 : val y + 1 / 2 ^ 43 ≤ Y) (h2 : Y ≤ val y + 1 / 2 ^ 38 - 1 / 2 ^ 43)
    (ht : lkInOK y (lkQEnds .nearest y).1 (lkQEnds .nearest y).2) :
    F32.EnclX (lkQEnds .nearest y).1 (lkQEnds .nearest y).2 Y := by
  obtain ⟨ht, he⟩ := BitVec.or_eq_zero_iff.1 ht
  have hy0 := expo_ge fy he
  have ht : F32.nbrOK32 (lkQEnds .nearest y).1 (lkQEnds .nearest y).2 := ht
  have p900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 10 := by
    rw [show (1 : ℝ) / 2 ^ 10 = 2 ^ (-10 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fu, i, vu, i1, i2⟩ := nbrHalf_spec' (k := 24) (by norm_num) (K := wNbrQ) (D := 2 ^ 33)
    (by decide) (by norm_num) (by norm_num) fy (p900.trans hy0)
  have vu' : val (nbrHalf wNbrQ y) = 2 ^ i * (1 - 1 / 2 ^ 20) := by rw [vu]; norm_num
  obtain ⟨fb, vb⟩ := of_decodes (w := wBr) (q := 1 / 2 ^ 38) (by decide +kernel)
  push_cast at vb
  have hi := two_zpow_pos i
  have hU : (2 : ℝ) ^ i ≤ 1 := by linarith only [i1, hy]
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 12 → |x| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  obtain ⟨fw, vw⟩ := sub_ok fu fb (big (by
    rw [vu', vb, abs_le]; constructor <;> linarith only [hi, hU]))
  have rw' := rn_err (val (nbrHalf wNbrQ y) - val (f64w wBr))
  rw [← vw, vu', vb] at rw'
  have hends : lkQEnds .nearest y = (rndF (y - (nbrHalf wNbrQ y - f64w wBr)),
      rndF (y + (nbrHalf wNbrQ y - f64w wBr))) := rfl
  rw [hends] at ht ⊢
  dsimp only at ht ⊢
  set w := nbrHalf wNbrQ y - f64w wBr
  obtain ⟨-, e2, d1, w0, w1, hlast⟩ := lkIn_width hy0 hy i1 i2 rw' rfl
  have hwa : |val w| ≤ 1 := by rw [abs_of_nonneg w0]; exact w1.trans hU
  have hw2 : |val w| ≤ |val y| / 2 ^ 24 := by rw [abs_of_nonneg w0]; linarith only [w1, i1]
  have s1 := (abs_sub (val y) (val w)).trans (add_le_add hy hwa)
  have s2 := (abs_add_le (val y) (val w)).trans (add_le_add hy hwa)
  obtain ⟨g1, v1⟩ := sub_ok fy fw (big (s1.trans (by norm_num)))
  obtain ⟨g2, v2⟩ := add_ok fy fw (big (s2.trans (by norm_num)))
  have r1 := rn_err (val y - val w)
  have r2 := rn_err (val y + val w)
  rw [← v1] at r1
  rw [← v2] at r2
  have r1' : |val (y - w) - (val y - val w)| ≤ 1 / 2 ^ 44 := by linarith only [r1, s1]
  have r2' : |val (y + w) - (val y + val w)| ≤ 1 / 2 ^ 44 := by linarith only [r2, s2]
  have hmax : ∀ z : Binary64, Fin64 z → |val z| ≤ 200 →
      F32.Fin32 (rndF z) ∧ F32.val (rndF z) = Model.roundAt F32.fmt (val z) := fun z fz hz =>
    rnd_spec_max fz (hz.trans (by rw [F32.posMax_eq]; norm_num))
  obtain ⟨k1, u1⟩ := hmax _ g1 (by
    have := abs_le_of_sub r1'; linarith only [this, s1])
  obtain ⟨k2, u2⟩ := hmax _ g2 (by
    have := abs_le_of_sub r2'; linarith only [this, s2])
  refine (F32.nbr32_core (δ := 1 - val w / 2 ^ i) (V := val y) (w := val w)
    (e := 1 / 2 ^ 38 - 1 / 2 ^ 43) (ε := 1 / 2 ^ 44) (i := i) k1 k2 ?_ ht u1 u2 r1' r2' e2 d1 ?_
    hlast).1
  · -- `lo` is close to `y`
    have a1 : 1 / 2 ^ 11 ≤ |val (y - w)| := by
      have b1 := abs_sub_abs_le_abs_sub (val y) (val w)
      have b2 := abs_sub_abs_le_abs_sub (val y - val w) (val (y - w))
      rw [abs_sub_comm (val y - val w)] at b2
      linarith only [b1, b2, r1', hw2, hy0]
    have b3 := (Model.abs_roundAt_sub_le F32.fmt (val (y - w))).trans (F32.halfUlp_le _)
    rw [← u1, F32.u_eq, F32.η_eq] at b3
    have b4 := abs_sub_abs_le_abs_sub (val (y - w)) (F32.val (rndF (y - w)))
    rw [abs_sub_comm] at b4
    have p126 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 2 ^ 20 := by
      rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine p126.trans ?_
    norm_num at b3 ⊢
    linarith only [a1, b3, b4]
  · rw [abs_le]; constructor <;> linarith only [h1, h2]

/-- **The kernel's bracket**, with FMA or without. -/
theorem lkKerB_spec (nf : Bool) (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v : Binary64}
    (fv : Fin64 v) (h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (h2 : val v < (2 : ℝ) ^ (129 : ℤ)) :
    Fin64 (lkKerB m W nf v) ∧ |val (lkKerB m W nf v)| ≤ 180 ∧
      val (lkKerB m W nf v) + 1 / 2 ^ 43 ≤ lam * Real.log (val v) ∧
      lam * Real.log (val v) ≤ val (lkKerB m W nf v) + 1 / 2 ^ 38 - 1 / 2 ^ 43 := by
  cases nf
  · obtain ⟨f, b, k1, k2⟩ := lkKerM_spec m h fv h1 h2
    have e : (1 : ℝ) / 2 ^ 43 ≤ 1 / 2 ^ 42 := by norm_num
    exact ⟨f, b, by change val (lkKerM m W v) + _ ≤ _; linarith only [k1, e],
      by change _ ≤ val (lkKerM m W v) + _ - _; linarith only [k2, e]⟩
  · exact lkKerNM_spec m h fv h1 h2

/-- **On a positive finite input**, in every mode, given a slow path that encloses. -/
theorem lkInF_pos (nf : Bool) (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {g : Binary32 → Binary32 × Binary32}
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x)
    (hg : F32.EnclX (g x).1 (g x).2 (lam * Real.log (F32.val x))) :
    F32.EnclX (lkInF m nf W g x).1 (lkInF m nf W g x).2 (lam * Real.log (F32.val x)) := by
  unfold lkInF
  split_ifs with h2 h1
  · subst h2
    obtain ⟨fv, vv⟩ := extM_spec .nearest hx
    have lo := Mathri.Log2.f32_pos_ge hx hpos
    have hi := F32.abs_val_lt x hx
    rw [abs_of_pos hpos] at hi
    rw [← vv] at lo hi
    obtain ⟨fy, hy, k1, k2⟩ := lkKerB_spec nf .nearest h fv
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans lo)
      (hi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    rw [vv] at k1 k2
    unfold lkInSel
    split_ifs with h3
    · exact lkQEnds_spec fy hy k1 k2 h3
    · exact hg
  · exact absurd (lkPos_iff.2 ⟨hx, hpos⟩) h1
  · exact hg

/-- **The special inputs**. -/
theorem lkInF_ends (nf : Bool) (m : Mode) (W : Words) {g : Binary32 → Binary32 × Binary32}
    (h : Mathri.Log2.Log2SpecEnds32In g) : Mathri.Log2.Log2SpecEnds32In (lkInF m nf W g) := by
  by_cases hm : m = .nearest
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ends_of_lkEnd (g := lkEnd) fun _ _ => rfl
    have he : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ 0 < F32.val x) → lkInF m nf W g x = (lkEnd x, lkEnd x) :=
      fun x hx => by
        unfold lkInF
        rw [ite_eq_left hm, ite_eq_right fun h => hx (lkPos_iff.1 h)]
    refine ⟨fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_⟩
    · rw [he x fun h => by rw [h0] at h; exact lt_irrefl _ h.2, h1 x hx h0]
    · rw [he x fun h => lt_asymm h0 h.2]; exact ⟨h2 x hx h0, h2 x hx h0⟩
    · rw [he x fun hf => ?_]
      · exact ⟨h3 x hx, h3 x hx⟩
      · have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
        exact Bool.false_ne_true (this.symm.trans hf.1)
    · rw [he _ fun h => absurd h.1 (by decide), h4]
    · rw [he _ fun h => absurd h.1 (by decide)]; exact ⟨h5, h5⟩
  · rw [show lkInF m nf W g = g from funext fun x => by unfold lkInF; rw [ite_eq_right hm]]
    exact h

/-- **The program in every mode**, for `F = λ·log`. -/
theorem lkInFn_spec (nf : Bool) (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {F : ℝ → ℝ}
    (hF : ∀ X, F X = lam * Real.log X) {g : Fn1I}
    (hg : (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x →
      F32.EnclX (g.runM m x).1 (g.runM m x).2 (F (F32.val x))) ∧
      Mathri.Log2.Log2SpecEnds32In (g.runM m)) (cold name : String) :
    (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x →
      F32.EnclX ((lkInFn nf W g cold name).runM m x).1 ((lkInFn nf W g cold name).runM m x).2 (F (F32.val x))) ∧
      Mathri.Log2.Log2SpecEnds32In ((lkInFn nf W g cold name).runM m) := by
  rw [show (lkInFn nf W g cold name).runM m = lkInF m nf W (g.runM m) from
    funext (lkInFn_runM nf m W g cold name)]
  refine ⟨fun x hx hpos => ?_, lkInF_ends nf m W hg.2⟩
  have := hg.1 x hx hpos
  rw [hF] at this ⊢
  exact lkInF_pos nf m h hx hpos this

end Mathri.Log.LK
