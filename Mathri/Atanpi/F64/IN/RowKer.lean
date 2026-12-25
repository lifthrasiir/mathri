/-
The first stage of `asinpi_cr` and `acospi_cr` (`Mathri.Atan.asinRkK`, `acosRkK` on the table over `π`)
for the interval versions. Its error is relative to the multiplier `M` of the row's polynomial (`a`
below `1/2`, `√(2·(1 - a))` from there on), not to the result, and so is the margin of the test: with
`h` half a unit of `s`, less a 2^12th part, and `mm ≈ M`,

    w = fma(mm, -c, h),  lo = s + (L - w),  hi = s + (L + w)

`RowNear s L mm f` states the bounds (`asinpi_near`, `acospi_near`); `rowNear_encl`: the ends enclose
`f` strictly when they pass the neighbour test.
-/
module

public import Mathri.Atan.F64.CR.RowFn
public import Mathri.Atanpi.F64.CR.RowGen
public import Mathri.Atanpi.Spec64
public import Mathri.F64.NbrIR
public import Mathri.IR.Cold
public import Mathri.Atanpi.F64.IN.Quick
import Mathri.Atan.F64.CR.RowSpec
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.FnEval
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The margin -/

/-- `-c`, `c = 625·2^-71`: over the kernel's error over `M` and that of `L ± w`. -/
def wMarg : Nat := 0xbc13880000000000

/-- `53·2^52 + 2^41`: `nbrHalf` is half a unit less a 2^12th part. -/
def wNbr12 : BitVec 64 := 0x0350020000000000#64

/-- `w`. -/
def rowW (s mm : Binary64) : Binary64 := ExecFloat.Binary.fma mm (d64 wMarg) (nbrHalf wNbr12 s)

/-- The ends. -/
def rowEnds (s L mm : Binary64) : Binary64 × Binary64 :=
  (s + (L - rowW s mm), s + (L + rowW s mm))

/-- `s + L` is near `f` and `mm` near the multiplier `M`; `ω = 0` where the result has no constant. -/
def RowNear (s L mm : Binary64) (f : ℝ) : Prop :=
  Fin64 s ∧ Fin64 L ∧ Fin64 mm ∧ 1 / 2 ^ 60 ≤ |f| ∧ |f| ≤ 1 ∧ ∃ M ω : ℝ, 0 ≤ M ∧ 0 ≤ ω ∧ ω ≤ 8 * |f| ∧
    1 / Real.pi * M ≤ 2 * |f| ∧ |val mm - M| ≤ M / 2 ^ 50 + 1 / 2 ^ 180 ∧
    |val s + val L - f| ≤ 1 / Real.pi * M * (1395 / 1000 / 2 ^ 61) + ω / 2 ^ 88 + 1 / 2 ^ 180 ∧
    |val L| ≤ 1 / Real.pi * M / 2 ^ 9 + ω / 2 ^ 46 + 1 / 2 ^ 180

private theorem marg : Fin64 (d64 wMarg) ∧ val (d64 wMarg) = -(625 / 2 ^ 71) := by
  have := of_decodes (w := wMarg) (q := -(625 / 2 ^ 71)) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- **The ends enclose** `f` strictly when they pass. -/
theorem rowNear_encl {s L mm : Binary64} {f : ℝ} (h : RowNear s L mm f)
    (ht : nbrOKS (rowEnds s L mm).1 (rowEnds s L mm).2) :
    EnclX (rowEnds s L mm).1 (rowEnds s L mm).2 f := by
  obtain ⟨fs, fL, fm, hf0, hf1, M, ω, hM0, hω0, hω, hMf, hmm, hE, hL⟩ := h
  obtain ⟨-, i0, i1⟩ := ip_close
  have k0 : M * (318 / 1000) ≤ 1 / Real.pi * M := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right i0 hM0
  have k1 : 1 / Real.pi * M ≤ M * (31832 / 100000) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_d4]
  set κM := 1 / Real.pi * M
  have hκ0 : 0 ≤ κM := by linarith only [k0, hM0]
  -- `s` against `f`
  have hsf : |val s - f| ≤ |f| / 64 := by
    have := abs_sub (val s + val L - f) (val L)
    rw [show val s + val L - f - val L = val s - f by ring] at this
    linarith only [this, hE, hL, hMf, hω, hf0]
  have hs1 : |f| * (63 / 64) ≤ |val s| := by
    have := abs_le_of_sub (abs_sub_comm (val s) f ▸ hsf); linarith only [this]
  have hs2 : |val s| ≤ |f| * (65 / 64) := by
    have := abs_le_of_sub hsf; linarith only [this]
  have hs900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val s| := by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 61 := by
      rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by linarith only [hs1, hf0])
  -- `h`
  obtain ⟨fh, i, vh, i2, i3⟩ := nbrHalf_spec (K := wNbr12) (D := 2 ^ 41) (by decide) (by norm_num)
    (by norm_num) fs hs900
  push_cast at vh
  have hU := two_zpow_pos i
  obtain ⟨U, hUd⟩ : ∃ U : ℝ, U = 2 ^ i := ⟨_, rfl⟩
  rw [← hUd] at vh i2 i3 hU
  -- `w`
  obtain ⟨fc, vc⟩ := marg
  have bm : |val mm| ≤ 8 := by
    have := abs_le_of_sub hmm
    rw [abs_of_nonneg hM0] at this
    linarith only [this, k0, hMf, hf1]
  have bh : |val (nbrHalf wNbr12 s)| ≤ 1 := by
    rw [vh, abs_of_nonneg (by linarith only [hU])]; linarith only [i2, hs2, hf1, hU]
  obtain ⟨fw, ew, bw⟩ := rn_fma fm fc fh bm (B := 1) (by rw [vc]; norm_num [abs_le]) bh (by norm_num)
  rw [vc, vh] at ew
  change Fin64 (rowW s mm) at fw
  change |val (rowW s mm) - _| ≤ _ at ew
  change |val (rowW s mm)| ≤ _ at bw
  replace ew := weaken_η ew
  obtain ⟨m1, m2⟩ := abs_le.1 hmm
  have hfU : |f| ≤ U * 2 ^ 55 := by linarith only [i3, hs1, hf0]
  have hMU : M ≤ U * 2 ^ 58 := by linarith only [k0, hMf, hfU, hU]
  have hηU : 1 / 2 ^ 180 ≤ U / 2 ^ 60 := by linarith only [hfU, hf0]
  have ew' : |val mm * -(625 / 2 ^ 71) + U * (1 - 2 ^ 41 / 2 ^ 53)| ≤ U * 2 := by
    rw [abs_le]; constructor <;> linarith only [m1, m2, hMU, hU, hM0, hηU]
  obtain ⟨w1, w2⟩ := abs_le.1 ew
  -- `U - w`, between `c·M` and `U/4`
  have g1 : M * (624 / 2 ^ 71) + U / 2 ^ 13 ≤ U - val (rowW s mm) := by
    linarith only [w2, ew', m1, hMU, hU, hM0, hηU]
  have g2 : U - val (rowW s mm) ≤ U / 4 := by
    linarith only [w1, ew', m2, hMU, hU, hM0, hηU]
  have bwU : |val (rowW s mm)| ≤ U := by
    rw [abs_le]; constructor <;> linarith only [g1, g2, hU, hM0]
  -- the ends
  have bL : |val L| ≤ U * 2 ^ 48 := by linarith only [hL, hMf, hω, hfU, hf0, hU]
  have bL1 : |val L| ≤ 1 := by linarith only [hL, hMf, hω, hf1]
  have bw1 : |val (rowW s mm)| ≤ 1 := by linarith only [bwU, i2, hs2, hf1, hU]
  have bs1 : |val s| ≤ 2 := by linarith only [hs2, hf1]
  obtain ⟨f1, e1, bb1⟩ := rn_sub fL fw bL1 bw1 (by norm_num)
  obtain ⟨f2, e2, bb2⟩ := rn_add fL fw bL1 bw1 (by norm_num)
  replace e1 := weaken_η e1; replace e2 := weaken_η e2
  have t1 := abs_sub (val L) (val (rowW s mm))
  have t2 := abs_add_le (val L) (val (rowW s mm))
  obtain ⟨fl, el, -⟩ := rn_add fs f1 bs1 bb1 (by norm_num)
  obtain ⟨fu, eu, -⟩ := rn_add fs f2 bs1 bb2 (by norm_num)
  have e1' : |val (L - rowW s mm) - (val L - val (rowW s mm))| ≤
      1 / 9007199254740992 * (|val L| + U) + 1 / 2 ^ 200 := by linarith only [e1, t1, bwU]
  have e2' : |val (L + rowW s mm) - (val L + val (rowW s mm))| ≤
      1 / 9007199254740992 * (|val L| + U) + 1 / 2 ^ 200 := by linarith only [e2, t2, bwU]
  have key : 1 / 9007199254740992 * (|val L| + U) + 1 / 2 ^ 200 + (κM * (1395 / 1000 / 2 ^ 61) +
      ω / 2 ^ 88 + 1 / 2 ^ 180) < U - val (rowW s mm) := by
    linarith only [g1, hL, k1, hω, hfU, hf0, hU, hM0, hηU]
  have hUw : (1 - val (rowW s mm) / U) * U = U - val (rowW s mm) := by field_simp
  refine (nbrS_core (V := val s + val L) (w := val (rowW s mm)) (i := i)
    (δ := 1 - val (rowW s mm) / U) (ε := 1 / 9007199254740992 * (|val L| + U) + 1 / 2 ^ 200)
    fl fu ?_ ht (add_val fl) (add_val fu) ?_ ?_ ?_ ?_ hE ?_).1
  · have hlo : 1 / 2 ^ 62 ≤ |val (s + (L - rowW s mm))| := by
      have b1 : |val (L - rowW s mm)| ≤ |f| / 32 := by
        have := abs_le_of_sub e1'
        have t3 := abs_sub (val L) (val (rowW s mm))
        linarith only [this, t3, bwU, hL, hMf, hω, hf0, i2, hs2, hU]
      have q1 := abs_sub_abs_le_abs_sub (val s) (-val (L - rowW s mm))
      rw [abs_neg, sub_neg_eq_add] at q1
      have q2 := abs_add_le (val s) (val (L - rowW s mm))
      have q3 := abs_sub_abs_le_abs_sub (val s + val (L - rowW s mm)) (val (s + (L - rowW s mm)))
      rw [abs_sub_comm] at q3
      have el' := weaken_η el
      linarith only [el', q1, q2, q3, b1, hs1, hs2, hf0]
    refine le_trans ?_ hlo
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [show val s + val (L - rowW s mm) - (val s + val L - val (rowW s mm)) =
      val (L - rowW s mm) - (val L - val (rowW s mm)) by ring]
    exact e1'
  · rw [show val s + val (L + rowW s mm) - (val s + val L + val (rowW s mm)) =
      val (L + rowW s mm) - (val L + val (rowW s mm)) by ring]
    exact e2'
  · rw [← hUd]; field_simp; ring
  · have : 3 / 4 ≤ val (rowW s mm) / U := by rw [le_div_iff₀ hU]; linarith only [g2]
    linarith only [this]
  · rw [← hUd, hUw]; linarith only [key]

/-! ## The kernels with their multipliers -/

/-- The multiplier, on `a = |x|`. -/
def rowM (a : Binary64) : Binary64 := if rkLo a = true then a else rkM a

section
variable {Γ : List Ty}

/-- `asinRkK` with the sign of `x` and the multiplier, on `[a, |x|'s word, x's word, …]`. -/
def asinRowIR (W : RkW) : Exp (.f64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  rkSqrtIR
  -- [nm, ml0, m0, q, oma, a]
  (.let_ (.neg64 (v# 1))
  -- [nl, nm, ml0, m0, q, oma, a]
  (.let_ (.neg64 (v# 1))
  -- [u, nl, nm, ml0, m0, q, oma, a]
  (.let_ (.ite (.lt64 (v# 6) (.f64 Atan.wHalf64)) (v# 6) (v# 5))
  -- [v, u, nl, nm, ml0, m0, q, oma, a]
  (.let_ (.ite (.lt64 (v# 7) (.f64 Atan.wHalf64)) (v# 7) (.f64 Atan.wHalf64))
  -- [m, v, u, nl, nm, ml0, m0, q, oma, a]
  (.let_ (.ite (.lt64 (v# 8) (.f64 Atan.wHalf64)) (v# 8) (v# 3))
  -- [ml, m, v, u, nl, nm, ml0, m0, q, oma, a]
  (.let_ (.ite (.lt64 (v# 9) (.f64 Atan.wHalf64)) (.f64 wZero64) (v# 3))
  -- [C, ml, m, v, u, nl, nm, …, a]
  (.let_ (.ite (.lt64 (v# 10) (.f64 Atan.wHalf64)) (.f64 wZero64) (.f64 W.wCh))
  -- [Cl, C, ml, m, v, u, nl, nm, …, a]
  (.let_ (.ite (.lt64 (v# 11) (.f64 Atan.wHalf64)) (.f64 wZero64) (.f64 W.wCl))
  -- [L, s, Cl, C, ml, m, v, u, nl, nm, ml0, m0, q, oma, a, ax, ux]
  (.unpack (rkKerIR W.T)
    (.tcons (a64SgnIR (v# 1) (v# 16)) (.tcons (a64SgnIR (v# 0) (v# 16))
      (.tcons (.ite (.lt64 (v# 14) (.f64 Atan.wHalf64)) (v# 14) (v# 11)) .tnil))))))))))))

/-- `acosRkK` with the multiplier, on `[a, x, …]`. -/
def acosRowIR (W : RkW) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  rkSqrtIR
  -- [nm0, ml0, m0, q, oma, a, x]
  (.let_ (.neg64 (v# 1))
  -- [nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ (.neg64 (v# 1))
  -- [nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ (.neg64 (v# 7))
  -- [nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 8) (.f64 wZero64)) (v# 2) (v# 4))
  -- [nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 9) (.f64 wZero64)) (v# 2) (v# 4))
  -- [hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 10) (.f64 wZero64)) (.f64 W.wDh) (.f64 wZero64))
  -- [hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 11) (.f64 wZero64)) (.f64 W.wDl) (.f64 wZero64))
  -- [u, hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 11) (.f64 Atan.wHalf64)) (v# 11) (v# 10))
  -- [v, u, hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.let_ (.ite (.lt64 (v# 12) (.f64 Atan.wHalf64)) (v# 12) (.f64 Atan.wHalf64))
  -- [m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ (.ite (.lt64 (v# 13) (.f64 Atan.wHalf64)) (v# 6) (v# 5))
  -- [ml, m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ (.ite (.lt64 (v# 14) (.f64 Atan.wHalf64)) (.f64 wZero64) (v# 5))
  -- [C, ml, m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ (.ite (.lt64 (v# 15) (.f64 Atan.wHalf64)) (.f64 W.wCh) (v# 5))
  -- [Cl, C, ml, m, v, u, hCl, hC, nl, nm, nx, …, a, x]
  (.let_ (.ite (.lt64 (v# 16) (.f64 Atan.wHalf64)) (.f64 W.wCl) (v# 5))
  -- [L, s, Cl, C, ml, m, v, u, hCl, hC, nl, nm, nx, nl0, nm0, ml0, m0, q, oma, a, x]
  (.unpack (rkKerIR W.T)
    (.tcons (v# 1) (.tcons (v# 0)
      (.tcons (.ite (.lt64 (v# 19) (.f64 Atan.wHalf64)) (v# 19) (v# 16)) .tnil)))))))))))))))))

theorem asinRowIR_eval (W : RkW) (a x : Binary64) (ax : BitVec 64) (ρ : Env Γ) :
    (asinRowIR W).evalP a64XPool (.cons a (.cons ax (.cons (bits64 x) ρ))) =
      (a64Sgn (asinRkK W a).1 x, a64Sgn (asinRkK W a).2 x, rowM a, ()) := by
  unfold asinRowIR asinRkK rowM rkLo
  rw [rkSqrtIR_eval]
  simp only [Exp.evalP, Env.get, rkKerIR_eval]
  rfl

theorem acosRowIR_eval (W : RkW) (a x : Binary64) (ρ : Env Γ) :
    (acosRowIR W).evalP a64XPool (.cons a (.cons x ρ)) =
      ((acosRkK W a x).1, (acosRkK W a x).2, rowM a, ()) := by
  unfold acosRowIR acosRkK rowM rkLo
  rw [rkSqrtIR_eval]
  simp only [Exp.evalP, Env.get, rkKerIR_eval]
  rfl

end

/-! ## The shell -/

/-- `slow`, or the ends of `P x = (s, L, mm)` when they pass. -/
def rowInF (lo len : BitVec 64) (P : Binary64 → Binary64 × Binary64 × Binary64)
    (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x - lo).toNat < len.toNat then
    nbrSelS (rowEnds (P x).1 (P x).2.1 (P x).2.2) (slow x)
  else slow x

/-- The program: `P` on `[|x|'s word, x's word, x]`. -/
def rowInIR (lo len : BitVec 64) (P : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])) (slow : Fn1DI)
    (slowName : String) : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word len)) true)
    -- [mm, L, s, ax, ux, x]
    (.unpack P
    -- [w, mm, L, s, ax, ux, x]
    (.let_ (.fma64 (v# 0) (.f64 wMarg) (nbrHalfIR wNbr12 (v# 2)))
    -- [lo, w, mm, L, s, ax, ux, x]
    (.let_ (.add64 (v# 3) (.sub64 (v# 2) (v# 0)))
    -- [hi, lo, w, mm, L, s, ax, ux, x]
    (.let_ (.add64 (v# 4) (.add64 (v# 3) (v# 1))) (nbrEndSIR (slow.cold slowName (v# 8)))))))
    (slow.cold slowName (v# 2))))

theorem rowInIR_run {lo len : BitVec 64} {P : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])}
    {p : Binary64 → Binary64 × Binary64 × Binary64} (slow : Fn1DI) (slowName name : String)
    (hP : ∀ x : Binary64, P.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = ((p x).1, (p x).2.1, (p x).2.2, ())) :
    (⟨name, rowInIR lo len P slow slowName⟩ : Fn1DI).run = rowInF lo len p slow.run := by
  funext x
  have key : (rowInIR lo len P slow slowName).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = ((rowInF lo len p slow.run x).1, (rowInF lo len p slow.run x).2, ()) := by
    unfold rowInIR rowInF
    rw [a64let_eval, a64let_eval]
    by_cases h : (absW x - lo).toNat < len.toNat
    · rw [ite_eq_left h]
      refine (a64ite_T _ ?_).trans ?_
      · exact decide_eq_true h
      · change Exp.evalP _ (Exp.let_ _ (Exp.let_ _ (Exp.let_ _ _))) (Env.pushT (P.evalP _
          (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))) _) = _
        rw [hP]
        exact nbrEndSIR_eval (z := slow.run x) (rowEnds (p x).1 (p x).2.1 (p x).2.2).1
          (rowEnds (p x).1 (p x).2.1 (p x).2.2).2 _ rfl
    · rw [ite_eq_right h]
      refine (a64ite_F _ ?_).trans ?_
      · exact decide_eq_false h
      · rfl
  unfold Fn1DI.run Exp.eval
  dsimp only
  rw [key]
  rfl

/-- Outside the range, `slow`. -/
theorem rowInF_out {lo len : BitVec 64} (P : Binary64 → Binary64 × Binary64 × Binary64)
    (slow : Binary64 → Binary64 × Binary64) {x : Binary64} (hl : lo.toNat + len.toNat ≤ 2 ^ 63)
    (h : ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat)) :
    rowInF lo len P slow x = slow x := by
  unfold rowInF
  refine ite_eq_right (fun hc => h ?_)
  rw [BitVec.toNat_sub, sp64_absW] at hc
  have := lo.isLt
  omega

/-- **An input**: the kernel near `f` on the range, a slow path that encloses `f`. -/
theorem rowInF_encl {lo len : BitVec 64} {P : Binary64 → Binary64 × Binary64 × Binary64}
    {slow : Binary64 → Binary64 × Binary64} {x : Binary64} {f : ℝ} (hl : lo.toNat + len.toNat ≤ 2 ^ 63)
    (hP : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat →
        RowNear (P x).1 (P x).2.1 (P x).2.2 f)
    (hs : EnclX (slow x).1 (slow x).2 f) :
    EnclX (rowInF lo len P slow x).1 (rowInF lo len P slow x).2 f := by
  by_cases h : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat
  · unfold rowInF
    rw [ite_eq_left (by rw [BitVec.toNat_sub, sp64_absW]; have := lo.isLt; omega)]
    exact nbrSelS_enclX (rowNear_encl (hP h.1 h.2)) hs
  · rw [rowInF_out P slow hl h]; exact hs

/-- The sign of `x` on a kernel value near `f`. -/
theorem rowNear_sgn {s L mm x : Binary64} {f : ℝ} (h : RowNear s L mm f) :
    RowNear (a64Sgn s x) (a64Sgn L x) mm
      ((if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) * f) := by
  obtain ⟨fs, fL, fm, h0, h1, M, ω, a1, a2, a3, a4, a5, hE, hL⟩ := h
  rw [sp64_sgn, sp64_sgn]
  split_ifs
  · rw [one_mul]; exact ⟨fs, fL, fm, h0, h1, M, ω, a1, a2, a3, a4, a5, hE, hL⟩
  · unfold RowNear
    rw [neg_one_mul, abs_neg]
    refine ⟨neg_fin fs, neg_fin fL, fm, h0, h1, M, ω, a1, a2, a3, a4, a5, ?_, ?_⟩
    · rw [val_neg fs, val_neg fL, show -val s + -val L - -f = -(val s + val L - f) by ring, abs_neg]
      exact hE
    · rw [val_neg fL, abs_neg]; exact hL

end Mathri.Atanpi
