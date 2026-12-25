/-
The first stage of the two-stage binary64 `atan2` and `atan2pi` (`Mathri.Atan2.F64.CR.ZFn`) without
its rounding test, for the other accuracies: any end `sel` on the kernel's `s` and `L`, and a slow
path outside the first stage's range (`z2FrameIR`, `z2Frame_cases`).

* `z2P0Fn`: `RN(s + L)`, faithful (`z2P0Fn_spec`);
* `z2InFn`: the neighbour test on `s + L` (`Mathri.F64.nbr_ab`), whose rejected inputs, about 1%, take
  the slow path as well: a strict enclosure (`z2InFn_enclX`).

Neither needs an axiom of its own.
-/
module

public import Mathri.Atan2.F64.CR.ZSpec
public import Mathri.F64.NbrIR
public import Mathri.Atan2.ColdIn
public import Mathri.F64.NbrS
import Mathri.F64.EFT
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-! ## The frame -/

/-- What follows `L, s` in the context of `sel`; `x`, `y` are `v# 9`, `v# 10`. -/
abbrev Z2Rest : List Ty := [.u64, .u64, .u64, .u64, .u64, .u64, .u64, .f64, .f64]

/-- The first stage from the distance of the logarithms, on `[d, wy, wx, uy, ux, x, y]`. -/
def z2MidSIR (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) {τ : Ty}
    (sel : Exp (.f64 :: .f64 :: Z2Rest) τ) : Exp [.u64, .u64, .u64, .u64, .u64, .f64, .f64] τ :=
  .let_ z2JIR (.let_ (.shr (.isub (v# 3) (v# 2)) 63) (.unpack (z2BodyIR W K) sel))

/-- The range tests, on `[wy, wx, uy, ux, x, y]`. -/
def z2OutSIR (G : List (BitVec 64)) (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64]))
    {τ : Ty} (sel : Exp (.f64 :: .f64 :: Z2Rest) τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) :
    Exp [.u64, .u64, .u64, .u64, .f64, .f64] τ :=
  .ite (.expect (.ult (.or (.isub (v# 1) (.word 0x2000000000000000#64))
      (.isub (v# 0) (.word 0x2000000000000000#64))) (.word 0x4000000000000000#64)) true)
    (.let_ (z2DIR G)
    (.ite (.expect (.ult (v# 0) (.word 55296#64)) true) (z2MidSIR W K sel) (slow (v# 6) (v# 5))))
    (slow (v# 5) (v# 4))

/-- The program on `[x, y]`. -/
def z2FrameIR (G : List (BitVec 64)) (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64]))
    {τ : Ty} (sel : Exp (.f64 :: .f64 :: Z2Rest) τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) : Exp [.f64, .f64] τ :=
  .let_ (.bits64 (v# 0)) (.let_ (.bits64 (v# 2))
  (.let_ (.and (v# 1) (.word 0x7fffffffffffffff#64)) (.let_ (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (z2OutSIR G W K sel slow))))

section
variable (G : List (BitVec 64)) (W : Z2W) {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])}
  {k : Z2Ker} (hK : Z2KOK K k) {τ : Ty} (sel : Exp (.f64 :: .f64 :: Z2Rest) τ)
  (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) {f : Binary64 → Binary64 → τ.denote}
  (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f64) (ρ : Env Γ),
    (slow a b).evalP a64XPool ρ = f (a.evalP a64XPool ρ) (b.evalP a64XPool ρ))
include hK hs

private theorem z2OutSIR_run (wy wx uy ux : BitVec 64) (x y : Binary64) :
    (z2OutSIR G W K sel slow).evalP a64XPool
        (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil)))))) = f y x ∨
      (z2In G wx wy ∧ ∃ g j d : BitVec 64, (z2OutSIR G W K sel slow).evalP a64XPool
          (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil)))))) =
        sel.evalP a64XPool
          (.cons (z2Body W k ux uy wx wy (z2JW (z2DW G wx wy)) ((wx - wy) >>> 63)).2
          (.cons (z2Body W k ux uy wx wy (z2JW (z2DW G wx wy)) ((wx - wy) >>> 63)).1
          (.cons g (.cons j (.cons d (.cons wy (.cons wx (.cons uy (.cons ux (.cons x
            (.cons y .nil)))))))))))) := by
  unfold z2OutSIR z2In
  by_cases h1 : ((wx - 0x2000000000000000#64) ||| (wy - 0x2000000000000000#64)).toNat < 0x4000000000000000
  · rw [a64ite_T a64XPool ?_, a64let_eval, z2DIR_eval]
    rotate_left
    · exact decide_eq_true h1
    by_cases h2 : (z2DW G wx wy).toNat < 55296
    · rw [a64ite_T a64XPool ?_]
      rotate_left
      · exact decide_eq_true h2
      refine .inr ⟨⟨h1, h2⟩, (wx - wy) >>> 63, z2JW (z2DW G wx wy), z2DW G wx wy, ?_⟩
      exact z2_unpack_eval _ _ _ (z2BodyIR_eval (Γ := [.f64, .f64]) W hK ((wx - wy) >>> 63)
        (z2JW (z2DW G wx wy)) (z2DW G wx wy) wy wx uy ux (.cons x (.cons y .nil)))
    · rw [a64ite_F a64XPool ?_]
      · exact .inl (hs _ _ _)
      · exact decide_eq_false h2
  · rw [a64ite_F a64XPool ?_]
    · exact .inl (hs _ _ _)
    · exact decide_eq_false h1

/-- **The frame**: the slow path, or `sel` on the first stage's `s` and `L`. -/
theorem z2Frame_cases (y x : Binary64) :
    (z2FrameIR G W K sel slow).eval (.cons x (.cons y .nil)) = f y x ∨
      (z2In G (absW x) (absW y) ∧ ∃ g j d wy wx uy ux : BitVec 64,
        (z2FrameIR G W K sel slow).eval (.cons x (.cons y .nil)) =
          sel.eval (.cons (z2SL G W k y x).2 (.cons (z2SL G W k y x).1 (.cons g (.cons j (.cons d
            (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil)))))))))))) := by
  rcases z2OutSIR_run G W hK sel slow hs (absW y) (absW x) (bits64 y) (bits64 x) x y with
    h | ⟨h, g, j, d, e⟩
  · exact .inl h
  · exact .inr ⟨h, g, j, d, _, _, _, _, e⟩

end

/-- The operands in the first stage's range are finite and nonzero. -/
theorem z2In_fin {G : List (BitVec 64)} {y x : Binary64} (h : z2In G (absW x) (absW y)) :
    Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 := by
  obtain ⟨h1, -⟩ := h
  rw [BitVec.toNat_or] at h1
  obtain ⟨fx, x0⟩ := z2_in_fin (Nat.left_le_or.trans_lt h1)
  obtain ⟨fy, y0⟩ := z2_in_fin (Nat.right_le_or.trans_lt h1)
  exact ⟨fy, fx, y0, x0⟩

section
variable {W : Z2W} {κ : ℝ} {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])} {k : Z2Ker}

/-- `s + L` is near `κ·atan2(y, x)`. -/
theorem z2SL_near (hI : Z2Inst W κ) (hk : Z2KerOK κ k) {y x : Binary64}
    (h : z2In z2Corr (absW x) (absW y)) :
    ZNear (19 / 10 / 2 ^ 64) (z2SL z2Corr W k y x).1 (z2SL z2Corr W k y x).2
      (κ * atan2R (val y) (val x)) := by
  obtain ⟨fy, fx, y0, x0⟩ := z2In_fin h
  obtain ⟨σ, Cs, t, h, l, c, cl, as, bs, a, b, hA, hE⟩ := z2_arg hI fy fx y0 x0 h
  rw [hE k]
  exact hk _ _ _ _ _ _ _ _ _ _ _ _ hA

/-! ## Faithful -/

/-- `s + L`, `slow` outside the first stage's range. -/
def z2P0Fn (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) (slow : Fn2D)
    (cold name : String) : Fn2D :=
  ⟨name, z2FrameIR z2Corr W K (.add64 (v# 1) (v# 0)) (slow.cold cold)⟩

/-- **The program is faithful** outside its slow path. -/
theorem z2P0Fn_spec (hI : Z2Inst W κ) (hK : Z2KOK K k) (hk : Z2KerOK κ k) (slow : Fn2D)
    (cold name : String) (y x : Binary64) :
    (z2P0Fn W K slow cold name).run y x = slow.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 ((z2P0Fn W K slow cold name).run y x) ∧
        |val ((z2P0Fn W K slow cold name).run y x) - κ * atan2R (val y) (val x)| ≤
          ulp (κ * atan2R (val y) (val x))) := by
  rcases z2Frame_cases z2Corr W hK (.add64 (v# 1) (v# 0)) (slow.cold cold) (f := slow.run)
    (fun a b ρ => slow.cold_eval cold a b ρ) y x with h | ⟨h, g, j, d, wy, wx, uy, ux, e⟩
  · exact .inl h
  · obtain ⟨fy, fx, y0, x0⟩ := z2In_fin h
    refine .inr ⟨fy, fx, y0, x0, ?_⟩
    have e2 : (z2P0Fn W K slow cold name).run y x =
      (z2SL z2Corr W k y x).1 + (z2SL z2Corr W k y x).2 := e
    rw [e2]
    obtain ⟨fs, fL, hn, hL, -, h12⟩ := z2SL_near hI hk h
    generalize (z2SL z2Corr W k y x).1 = s at *
    generalize (z2SL z2Corr W k y x).2 = L at *
    generalize κ * atan2R (val y) (val x) = F at *
    have hF := abs_nonneg F
    have hb : |val s + val L| ≤ 2 ^ (1023 : ℤ) := by
      have := abs_sub_abs_le_abs_sub (val s + val L) F
      have h13 : (2 : ℝ) ^ 13 ≤ 2 ^ (1023 : ℤ) := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h12' : (2 : ℝ) ^ 13 = 2 * 2 ^ 12 := by norm_num
      linarith only [this, hn, h12, h13, h12', hF]
    have ff := add_fin fs fL hb
    refine ⟨ff, ?_⟩
    rw [add_val ff]
    refine faithful (hn.trans ?_)
    have := ulp_ge F
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; norm_num] at this
    linarith only [this, hF]

/-! ## The enclosure -/

/-- `53·2^52 + δ·2^53` for `δ = 5/512`. -/
def z2wN : BitVec 64 := 0x0350500000000000#64

/-- The ends of `s + L` when they pass the neighbour test, `slow` otherwise and outside the first
stage's range. -/
def z2InFn (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) (slow : Fn2DI)
    (cold name : String) : Fn2DI :=
  ⟨name, z2FrameIR z2Corr W K
    (nbrABIR z2wN (.succ .zero) (.succ .zero) .zero (cold2DI slow cold (v# 13) (v# 12)))
    (cold2DI slow cold)⟩

/-- **The program**: the slow path, or a strict enclosure. -/
theorem z2InFn_cases (hI : Z2Inst W κ) (hK : Z2KOK K k) (hk : Z2KerOK κ k) (slow : Fn2DI)
    (cold name : String) (y x : Binary64) :
    (z2InFn W K slow cold name).run y x = slow.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
        EnclX ((z2InFn W K slow cold name).run y x).1 ((z2InFn W K slow cold name).run y x).2
          (κ * atan2R (val y) (val x))) := by
  rcases z2Frame_cases z2Corr W hK
    (nbrABIR z2wN (.succ .zero) (.succ .zero) .zero (cold2DI slow cold (v# 13) (v# 12)))
    (cold2DI slow cold) (f := fun y x => ((slow.run y x).1, (slow.run y x).2, ()))
    (fun a b ρ => cold2DI_eval slow cold a b ρ) y x with h | ⟨h, g, j, d, wy, wx, uy, ux, e⟩
  · refine .inl ?_
    unfold Fn2DI.run
    rw [show (z2InFn W K slow cold name).body.eval (.cons x (.cons y .nil)) = _ from h]
    rfl
  · obtain ⟨fy, fx, y0, x0⟩ := z2In_fin h
    let ρ : Env (.f64 :: .f64 :: Z2Rest) := .cons (z2SL z2Corr W k y x).2
      (.cons (z2SL z2Corr W k y x).1 (.cons g (.cons j (.cons d (.cons wy (.cons wx (.cons uy
        (.cons ux (.cons x (.cons y .nil))))))))))
    replace e := e.trans (nbrABIR_eval (z := slow.run y x)
      (slow := cold2DI slow cold (v# 13) (v# 12)) z2wN (.succ .zero) (.succ .zero) .zero ρ
      (fun a b c => rfl))
    have e2 : (z2InFn W K slow cold name).run y x =
        nbrSelS (nbrAB z2wN (z2SL z2Corr W k y x).1 (z2SL z2Corr W k y x).1 (z2SL z2Corr W k y x).2)
          (slow.run y x) := by
      unfold Fn2DI.run
      rw [show (z2InFn W K slow cold name).body.eval (.cons x (.cons y .nil)) = _ from e]
      rfl
    rw [e2]
    by_cases hn : nbrOKS (nbrAB z2wN (z2SL z2Corr W k y x).1 (z2SL z2Corr W k y x).1
        (z2SL z2Corr W k y x).2).1 (nbrAB z2wN (z2SL z2Corr W k y x).1 (z2SL z2Corr W k y x).1
        (z2SL z2Corr W k y x).2).2
    · refine .inr ⟨fy, fx, y0, x0, ?_⟩
      unfold nbrSelS
      rw [ite_eq_left hn]
      obtain ⟨fs, fL, hN, hL, h180, h12⟩ := z2SL_near hI hk h
      generalize (z2SL z2Corr W k y x).1 = s at *
      generalize (z2SL z2Corr W k y x).2 = L at *
      generalize κ * atan2R (val y) (val x) = F at *
      have hF := abs_nonneg F
      have k1 := abs_sub_abs_le_abs_sub F (val s + val L)
      rw [abs_sub_comm] at k1
      have k2 := abs_add_le (val s) (val L)
      have k3 := abs_sub_abs_le_abs_sub (val s + val L) F
      have k4 := abs_sub_abs_le_abs_sub (val s) (-val L)
      rw [sub_neg_eq_add, abs_neg] at k4
      have hs1 : |F| ≤ 1.00393 * |val s| := by linarith only [k1, k2, hN, hL, hF]
      have hs2 : |val s| ≤ 2 * |F| := by linarith only [k3, k4, hN, hL, hF]
      have hs0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val s| := by
        have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 181 := by
          rw [show (1 : ℝ) / 2 ^ 181 = 2 ^ (-181 : ℤ) by
            rw [show (-181 : ℤ) = -((181 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h2 : (1 : ℝ) / 2 ^ 181 = 1 / 2 ^ 180 / 2 := by norm_num
        refine this.trans ?_
        linarith only [h2, h180, hs1, hF]
      have hs3 : |val s| ≤ 2 ^ (1001 : ℤ) := by
        have h13 : (2 : ℝ) ^ 13 ≤ 2 ^ (1001 : ℤ) := by
          rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h12' : (2 : ℝ) ^ 13 = 2 * 2 ^ 12 := by norm_num
        linarith only [hs2, h12, h13, h12']
      refine nbr_ab (D := 5 * 2 ^ 44) (by decide) (by norm_num) (by norm_num) fs fs fL hs0
        (by linarith only [abs_nonneg (val s)]) hs3 (κ := 0.00393) (by norm_num)
        (hL.trans (by linarith only [hs1, abs_nonneg (val s)])) (ε := 1.908 / 2 ^ 64)
        (hN.trans (by linarith only [hs1, abs_nonneg (val s)])) ?_ hn
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      norm_num
    · unfold nbrSelS
      rw [ite_eq_right hn]
      exact .inl rfl

end

end Mathri.Atan2
