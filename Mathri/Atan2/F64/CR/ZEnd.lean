/-
The first stage of the two-stage binary64 `atan2` and `atan2pi` (`Mathri.Atan2.F64.CR.ZFn`) without
its rounding test, for the other accuracies: any end `sel` on the kernel's `s` and `L`, in the frame
`Mathri.Atan2.flatIR` (`z2NearIR`, `z2Near_cases`), so on operands scaled to `[2^-56, 1)`.

* `z2P0Fn`: `RN(s + L)`, faithful (`z2P0Fn_spec`);
* `z2InFn`: the neighbour test on `s + L` (`Mathri.F64.nbr_ab`), whose rejected inputs, about 1%, take
  the slow path: a strict enclosure (`z2InFn_cases`).

Neither needs an axiom of its own.
-/
module

public import Mathri.Atan2.F64.CR.ZSpec
public import Mathri.Atan2.F64.Flat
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

/-! ## The programs -/

/-- What follows `L, s` in the context of `sel`: the first stage's words and `FlatK`; `x`, `y` are
`v# 17`, `v# 18` there. -/
abbrev Z2Rest : List Ty := .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: FlatK

/-- The first stage on `[wy, wx, uy, ux, …]`. -/
def z2MidSIR (G : List (BitVec 64)) (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64]))
    {τ : Ty} (sel : Exp (.f64 :: .f64 :: Z2Rest) τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) :
    Exp (.u64 :: .u64 :: .u64 :: .u64 :: FlatK) τ :=
  .let_ (z2DIR G)
  (.ite (.expect (.ult (v# 0) (.word 55296#64)) true)
    (.let_ z2JIR (.let_ (.shr (.isub (v# 3) (v# 2)) 63) (.unpack (z2BodyIR W K) sel)))
    (slow (v# 14) (v# 13)))

/-- The first stage on the scaled words, below `k`. -/
def z2NearIR (G : List (BitVec 64)) (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64]))
    {τ : Ty} (sel : Exp (.f64 :: .f64 :: Z2Rest) τ)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) : Exp FlatK τ :=
  -- [ux, k, hi, lo, inv, ax, ay, ux, uy, x, y], [uy, ux, k, …], [wx, uy, ux, k, …]
  .let_ (v# 6) (.let_ (v# 8) (.let_ (.isub (v# 6) (v# 2)) (.let_ (.isub (v# 8) (v# 3))
    (z2MidSIR G W K sel slow))))

private theorem z2Body_congr (W : Z2W) (k : Z2Ker) {ux ux' uy uy' : BitVec 64} (wx wy j g : BitVec 64)
    (hx : ux' >>> 63 = ux >>> 63) (hy : uy' >>> 63 = uy >>> 63) :
    z2Body W k ux uy wx wy j g = z2Body W k ux' uy' wx wy j g := by
  have e : ∀ a : BitVec 64, a &&& 0x8000000000000000#64 = (a >>> 63) <<< 63 := fun a => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := by decide
    rw [h1]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one]
    by_cases h : i < 63
    · simp [h]
    · have : i = 63 := by omega
      subst this; simp
  have h1 : z2Sg ux uy g = z2Sg ux' uy' g := by
    have d : ∀ a b c m : BitVec 64, (a ^^^ b ^^^ c) &&& m = (a &&& m) ^^^ (b &&& m) ^^^ (c &&& m) := by
      intro a b c m
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases m.getLsbD i <;> rfl
    unfold z2Sg
    rw [d ux uy, d ux' uy', e ux, e uy, ← hx, ← hy, ← e ux', ← e uy']
  have h2 : z2Qi ux uy g = z2Qi ux' uy' g := by unfold z2Qi; rw [hx, hy]
  unfold z2Body
  rw [h1, h2]

section
variable (G : List (BitVec 64)) (W : Z2W) {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])}
  {k : Z2Ker} (hK : Z2KOK K k) {τ : Ty} (sel : Exp (.f64 :: .f64 :: Z2Rest) τ)
  (slow : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .f64 → Exp Γ τ) {f : Binary64 → Binary64 → τ.denote}
  (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f64) (ρ : Env Γ),
    (slow a b).evalP a64XPool ρ = f (a.evalP a64XPool ρ) (b.evalP a64XPool ρ))
include hK hs

private theorem z2MidSIR_run (wy wx uy ux k₀ : BitVec 64) (y x : Binary64) :
    (z2MidSIR G W K sel slow).evalP a64XPool
        (.cons wy (.cons wx (.cons uy (.cons ux (.cons k₀ (flatEnv y x)))))) = f y x ∨
      ((z2DW G wx wy).toNat < 55296 ∧ (z2MidSIR G W K sel slow).evalP a64XPool
          (.cons wy (.cons wx (.cons uy (.cons ux (.cons k₀ (flatEnv y x)))))) =
        sel.evalP a64XPool
          (.cons (z2Body W k ux uy wx wy (z2JW (z2DW G wx wy)) ((wx - wy) >>> 63)).2
          (.cons (z2Body W k ux uy wx wy (z2JW (z2DW G wx wy)) ((wx - wy) >>> 63)).1
          (.cons ((wx - wy) >>> 63) (.cons (z2JW (z2DW G wx wy)) (.cons (z2DW G wx wy) (.cons wy
            (.cons wx (.cons uy (.cons ux (.cons k₀ (flatEnv y x)))))))))))) := by
  unfold z2MidSIR
  rw [a64let_eval, z2DIR_eval]
  by_cases h2 : (z2DW G wx wy).toNat < 55296
  · rw [a64ite_T a64XPool ?_]
    rotate_left
    · exact decide_eq_true h2
    refine .inr ⟨h2, ?_⟩
    exact z2_unpack_eval _ _ _ (z2BodyIR_eval (Γ := FlatK) W hK ((wx - wy) >>> 63)
      (z2JW (z2DW G wx wy)) (z2DW G wx wy) wy wx uy ux (.cons k₀ (flatEnv y x)))
  · rw [a64ite_F a64XPool ?_]
    · exact .inl (hs _ _ _)
    · exact decide_eq_false h2

/-- **The program**: `rest`, the slow path, or `sel` on the first stage's `s` and `L` for operands
`y'`, `x'` with the angle of `y`, `x`. -/
theorem z2Near_cases {rest : Exp Flat τ} (hr : ∀ y x, rest.eval (flatEnv y x) = f y x) (y x : Binary64) :
    (flatIR (z2NearIR G W K sel slow) rest).eval (.cons x (.cons y .nil)) = f y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ ∃ y' x' : Binary64, z2In G (absW x') (absW y') ∧
        atan2R (val y') (val x') = atan2R (val y) (val x) ∧ ∃ g j d wy wx uy ux k₀ : BitVec 64,
        (flatIR (z2NearIR G W K sel slow) rest).eval (.cons x (.cons y .nil)) =
          sel.eval (.cons (z2SL G W k y' x').2 (.cons (z2SL G W k y' x').1 (.cons g (.cons j (.cons d
            (.cons wy (.cons wx (.cons uy (.cons ux (.cons k₀ (flatEnv y x)))))))))))) := by
  rw [flatIR_eval]
  split_ifs with h
  swap
  · exact .inl (hr y x)
  obtain ⟨fy, fx, y0, x0, y', x', -, -, -, -, eA, wy, wx, sy, sx, l1, l2, l3, l4, -⟩ := flat_near h
  have e : (z2NearIR G W K sel slow).eval (.cons (flatK (flatHi y x)) (flatEnv y x)) =
      (z2MidSIR G W K sel slow).evalP a64XPool (.cons (absW y') (.cons (absW x') (.cons (bits64 y)
        (.cons (bits64 x) (.cons (flatK (flatHi y x)) (flatEnv y x)))))) := by rw [wy, wx]; rfl
  rw [e]
  refine (z2MidSIR_run G W hK sel slow hs (absW y') (absW x') (bits64 y) (bits64 x) _ y x).imp id ?_
  rintro ⟨h2, e2⟩
  refine ⟨fy, fx, y0, x0, y', x', ⟨?_, h2⟩, eA, (absW x' - absW y') >>> 63, z2JW (z2DW G (absW x') (absW y')),
    z2DW G (absW x') (absW y'), absW y', absW x', bits64 y, bits64 x, flatK (flatHi y x), ?_⟩
  · rw [BitVec.toNat_or]
    refine Nat.or_lt_two_pow (n := 62) ?_ ?_
    · clear e e2 h h2 wy wx sy sx; bv_omega
    · clear e e2 h h2 wy wx sy sx; bv_omega
  · rw [e2]
    unfold z2SL
    rw [z2Body_congr W k (absW x') (absW y') _ _ sx sy]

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

/-- `s + L`; `rest` for the far quotients, and `slow` where the first stage has no row. -/
def z2P0Fn (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) (slow : Fn2D)
    (rest : Exp Flat .f64) (cold name : String) : Fn2D :=
  ⟨name, flatIR (z2NearIR z2Corr W K (.add64 (v# 1) (v# 0)) (slow.cold cold)) rest⟩

/-- **The program is faithful** where it is not `slow`. -/
theorem z2P0Fn_spec (hI : Z2Inst W κ) (hK : Z2KOK K k) (hk : Z2KerOK κ k) (slow : Fn2D)
    {rest : Exp Flat .f64} (hr : ∀ y x, rest.eval (flatEnv y x) = slow.run y x)
    (cold name : String) (y x : Binary64) :
    (z2P0Fn W K slow rest cold name).run y x = slow.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 ((z2P0Fn W K slow rest cold name).run y x) ∧
        |val ((z2P0Fn W K slow rest cold name).run y x) - κ * atan2R (val y) (val x)| ≤
          ulp (κ * atan2R (val y) (val x))) := by
  rcases z2Near_cases z2Corr W hK (.add64 (v# 1) (v# 0)) (slow.cold cold) (f := slow.run)
    (fun a b ρ => slow.cold_eval cold a b ρ) hr y x with
    h | ⟨fy, fx, y0, x0, y', x', h, eA, g, j, d, wy, wx, uy, ux, k₀, e⟩
  · exact .inl h
  · refine .inr ⟨fy, fx, y0, x0, ?_⟩
    have e2 : (z2P0Fn W K slow rest cold name).run y x =
      (z2SL z2Corr W k y' x').1 + (z2SL z2Corr W k y' x').2 := e
    rw [e2, ← eA]
    obtain ⟨fs, fL, hn, hL, -, h12⟩ := z2SL_near hI hk h
    generalize (z2SL z2Corr W k y' x').1 = s at *
    generalize (z2SL z2Corr W k y' x').2 = L at *
    generalize κ * atan2R (val y') (val x') = F at *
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

/-- The ends of `s + L` when they pass the neighbour test, `slow` otherwise; `rest` for the far
quotients. -/
def z2InFn (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) (slow : Fn2DI)
    (rest : Exp Flat (.tup [.f64, .f64])) (cold name : String) : Fn2DI :=
  ⟨name, flatIR (z2NearIR z2Corr W K
    (nbrABIR z2wN (.succ .zero) (.succ .zero) .zero (cold2DI slow cold (v# 21) (v# 20)))
    (cold2DI slow cold)) rest⟩

/-- **The program**: the slow path, or a strict enclosure. -/
theorem z2InFn_cases (hI : Z2Inst W κ) (hK : Z2KOK K k) (hk : Z2KerOK κ k) (slow : Fn2DI)
    {rest : Exp Flat (.tup [.f64, .f64])}
    (hr : ∀ y x, rest.eval (flatEnv y x) = slow.body.eval (.cons x (.cons y .nil)))
    (cold name : String) (y x : Binary64) :
    (z2InFn W K slow rest cold name).run y x = slow.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
        EnclX ((z2InFn W K slow rest cold name).run y x).1 ((z2InFn W K slow rest cold name).run y x).2
          (κ * atan2R (val y) (val x))) := by
  rcases z2Near_cases z2Corr W hK
    (nbrABIR z2wN (.succ .zero) (.succ .zero) .zero (cold2DI slow cold (v# 21) (v# 20)))
    (cold2DI slow cold) (f := fun y x => ((slow.run y x).1, (slow.run y x).2, ()))
    (fun a b ρ => cold2DI_eval slow cold a b ρ) (fun y x => hr y x) y x with
    h | ⟨fy, fx, y0, x0, y', x', h, eA, g, j, d, wy, wx, uy, ux, k₀, e⟩
  · refine .inl ?_
    unfold Fn2DI.run
    rw [show (z2InFn W K slow rest cold name).body.eval (.cons x (.cons y .nil)) = _ from h]
    rfl
  · let ρ : Env (.f64 :: .f64 :: Z2Rest) := .cons (z2SL z2Corr W k y' x').2
      (.cons (z2SL z2Corr W k y' x').1 (.cons g (.cons j (.cons d (.cons wy (.cons wx (.cons uy
        (.cons ux (.cons k₀ (flatEnv y x))))))))))
    replace e := e.trans (nbrABIR_eval (z := slow.run y x)
      (slow := cold2DI slow cold (v# 21) (v# 20)) z2wN (.succ .zero) (.succ .zero) .zero ρ
      (fun a b c => rfl))
    have e2 : (z2InFn W K slow rest cold name).run y x =
        nbrSelS (nbrAB z2wN (z2SL z2Corr W k y' x').1 (z2SL z2Corr W k y' x').1 (z2SL z2Corr W k y' x').2)
          (slow.run y x) := by
      unfold Fn2DI.run
      rw [show (z2InFn W K slow rest cold name).body.eval (.cons x (.cons y .nil)) = _ from e]
      rfl
    rw [e2, ← eA]
    by_cases hn : nbrOKS (nbrAB z2wN (z2SL z2Corr W k y' x').1 (z2SL z2Corr W k y' x').1
        (z2SL z2Corr W k y' x').2).1 (nbrAB z2wN (z2SL z2Corr W k y' x').1 (z2SL z2Corr W k y' x').1
        (z2SL z2Corr W k y' x').2).2
    · refine .inr ⟨fy, fx, y0, x0, ?_⟩
      unfold nbrSelS
      rw [ite_eq_left hn]
      obtain ⟨fs, fL, hN, hL, h180, h12⟩ := z2SL_near hI hk h
      generalize (z2SL z2Corr W k y' x').1 = s at *
      generalize (z2SL z2Corr W k y' x').2 = L at *
      generalize κ * atan2R (val y') (val x') = F at *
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
