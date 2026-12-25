/-
The first stage of the two-stage binary64 `atan2` and `atan2pi` (`Mathri.Atan2.F64.CR.ZFn`) in the frame
`Mathri.Atan2.flatIR`, with any end `sel` on the kernel's `s` and `L` (`z2NearIR`, `z2Near_cases`), so on
operands scaled to `[2^-56, 1)`; and the interval version, `z2InFn`: the neighbour test on `s + L`
(`Mathri.F64.nbr_ab`), whose rejected inputs, about 1%, take the slow path: a strict enclosure
(`z2InFn_cases`), with no axiom of its own.
-/
module

public import Mathri.Atan2.F64.CR.ZSpec
public import Mathri.Atan2.F64.Flat
public import Mathri.Atan2.F64.Sem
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

/-- The first stage on the scaled words, below `k`; `sel` finds `s`, `L` and `Z2Rest`, so `x`, `y` as
`v# 15`, `v# 16`. -/
def z2NearIR (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) {τ : Ty}
    (sel : Exp (.f64 :: .f64 :: Z2Rest) τ) : Exp FlatK τ :=
  -- [d, k, hi, lo, inv, ax, ay, …], [j, d, k, hi, lo, inv, ax, ay, …], [g, j, d, k, hi, lo, …]
  .let_ "d" (.note (.rem "d = lg hi - lg lo, about 1024*log2 of the ratio.")
      (.isub (z2LIR (v# 1)) (z2LIR (v# 2))))
  (.let_ "j4" z2JIR (.let_ "g" (.note (.rem "g = 1 when |y| > |x| (second octant)")
      (.shr (.isub (v# 6) (v# 7)) 63))
  -- [la, g, j, d, k, hi, lo, …], [hb, la, g, j, d, k, hi, lo, …]
  (.let_ "la" (.isub (v# 5) (v# 3))
      (.let_ "hb" (.isub (v# 5) (v# 4)) (.unpack (names := ["s", "L"]) (z2BodyIR W K) sel)))))

private theorem z2Body_congr (W : Z2W) (k : Z2Ker) {ux ux' uy uy' : BitVec 64} (lo hi j g : BitVec 64)
    (hx : ux' >>> 63 = ux >>> 63) (hy : uy' >>> 63 = uy >>> 63) :
    z2Body W k ux uy lo hi j g = z2Body W k ux' uy' lo hi j g := by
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

theorem Sem.flatLets {β : Ty → Type} (Φ : Sem β) {τ : Ty} (b : Exp Flat τ) (y x : Binary64) :
    Φ.run (flatLetsIR b) (.cons x (.cons y .nil)) = Φ.run b (flatEnv y x) := by
  unfold flatLetsIR
  rw [Φ.let_ _ _ _ rfl, Φ.let_ _ _ _ rfl, Φ.let_ _ _ _ rfl, Φ.let_ _ _ _ rfl, Φ.let_ _ _ _ rfl,
    Φ.let_ _ _ _ rfl, Φ.let_ _ _ _ rfl]
  unfold flatEnv flatLo flatHi
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

/-- The frame's program: the kernel on the scaled words, or `rest`. -/
private theorem flatIR_run {β : Ty → Type} (Φ : Sem β) {τ : Ty} (near : Exp FlatK τ) (rest : Exp Flat τ)
    (y x : Binary64) : Φ.run (flatIR near rest) (.cons x (.cons y .nil)) =
      if (flatT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat then
        Φ.run near (.cons (flatK (flatHi y x)) (flatEnv y x))
      else Φ.run rest (flatEnv y x) := by
  unfold flatIR
  rw [Φ.flatLets]
  unfold flatEnv flatT flatK
  split_ifs with h
  · rw [Φ.iteT _ _ _ _ rfl (by simp only [Exp.evalP, Env.get, decide_eq_true_eq]; exact h),
      Φ.let_ _ _ _ rfl]
    simp only [Exp.evalP, Env.get]
  · rw [Φ.iteF _ _ _ _ rfl (by simp only [Exp.evalP, Env.get, decide_eq_false_iff_not]; exact h)]

private theorem z2NearIR_run {β : Ty → Type} (Φ : Sem β) (W : Z2W)
    {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])} {k : Z2Ker} (hK : Z2KOK K k)
    (hKf : ∀ Γ, (K (Γ := Γ)).hasFail = false) {τ : Ty} (sel : Exp (.f64 :: .f64 :: Z2Rest) τ)
    (k₀ hi lo ax ay ux uy : BitVec 64) (inv : Bool) (x y : Binary64) :
    ∃ g j d hb la : BitVec 64, Φ.run (z2NearIR W K sel) (.cons k₀ (.cons hi (.cons lo (.cons inv (.cons ax
        (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil)))))))))) =
      Φ.run sel (.cons (z2Body W k ux uy (lo - k₀) (hi - k₀) (z2Idx lo hi) ((ax - ay) >>> 63)).2
        (.cons (z2Body W k ux uy (lo - k₀) (hi - k₀) (z2Idx lo hi) ((ax - ay) >>> 63)).1
        (.cons hb (.cons la (.cons g (.cons j (.cons d (.cons k₀ (.cons hi (.cons lo (.cons inv (.cons ax
        (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil))))))))))))))))) := by
  refine ⟨(ax - ay) >>> 63, z2Idx lo hi, z2LW hi - z2LW lo, hi - k₀, lo - k₀, ?_⟩
  have hB : (z2BodyIR W K).hasFail = false := by
    simp only [z2BodyIR, Exp.hasFail, hKf, Bool.or_false]
  unfold z2NearIR
  rw [Φ.let_ _ _ _ rfl, Φ.let_ _ _ _ rfl, Φ.let_ _ _ _ rfl, Φ.let_ _ _ _ rfl, Φ.let_ _ _ _ rfl]
  refine (Φ.unpack _ _ _ hB).trans ?_
  have hE := z2BodyIR_eval W hK (hi - k₀) (lo - k₀) ((ax - ay) >>> 63) (z2Idx lo hi) (z2LW hi - z2LW lo)
    k₀ hi lo ax ay ux uy inv x y
  refine (congrArg (fun v => Φ.run sel (Env.pushT (ts := [.f64, .f64]) v _)) hE).trans ?_
  rfl

/-- The scaling leaves the row alone. -/
private theorem z2Idx_scale {lo hi k : BitVec 64} (h1 : lo.toNat < 2 ^ 63) (h2 : hi.toNat < 2 ^ 63)
    (h3 : (lo - k).toNat < 2 ^ 63) (h4 : (hi - k).toNat < 2 ^ 63) (hk : k.toNat % 2 ^ 52 = 0) :
    z2Idx (lo - k) (hi - k) = z2Idx lo hi := by
  have a1 := z2_LW h1
  have a2 := z2_LW h2
  have a3 := z2_LW h3
  have a4 := z2_LW h4
  have key : z2Lg (hi - k).toNat + z2Lg lo.toNat = z2Lg hi.toNat + z2Lg (lo - k).toNat := by
    rw [BitVec.toNat_sub] at h3 h4 ⊢
    rw [BitVec.toNat_sub]
    have := k.isLt
    unfold z2Lg
    rw [show (2 ^ 64 - k.toNat + hi.toNat) % 2 ^ 64 / 2 ^ 45 % 128 = hi.toNat / 2 ^ 45 % 128 by omega,
      show (2 ^ 64 - k.toNat + lo.toNat) % 2 ^ 64 / 2 ^ 45 % 128 = lo.toNat / 2 ^ 45 % 128 by omega]
    omega
  unfold z2Idx
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, a1, a2, a3, a4]
  have b1 := (z2LW lo).isLt
  have b2 := (z2LW hi).isLt
  have b3 := (z2LW (lo - k)).isLt
  have b4 := (z2LW (hi - k)).isLt
  rw [a1] at b1
  rw [a2] at b2
  rw [a3] at b3
  rw [a4] at b4
  omega

private theorem flatK_mod (hi : BitVec 64) : (flatK hi).toNat % 2 ^ 52 = 0 := by
  unfold flatK
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (0x3fe0000000000000#64).toNat = 1022 * 2 ^ 52 from rfl]
  omega

/-- **The program**: `rest`, or `sel` on the first stage's `s` and `L` for operands `y'`, `x'` with the
angle of `y`, `x`. -/
theorem z2Near_cases {β : Ty → Type} (Φ : Sem β) (W : Z2W)
    {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])} {k : Z2Ker} (hK : Z2KOK K k)
    (hKf : ∀ Γ, (K (Γ := Γ)).hasFail = false) {τ : Ty} (sel : Exp (.f64 :: .f64 :: Z2Rest) τ)
    (rest : Exp Flat τ) (y x : Binary64) :
    Φ.run (flatIR (z2NearIR W K sel) rest) (.cons x (.cons y .nil)) = Φ.run rest (flatEnv y x) ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ ∃ y' x' : Binary64, z2In y' x' ∧
        atan2R (val y') (val x') = atan2R (val y) (val x) ∧ ∃ g j d hb la k₀ : BitVec 64,
        Φ.run (flatIR (z2NearIR W K sel) rest) (.cons x (.cons y .nil)) =
          Φ.run sel (.cons (z2SL W k y' x').2 (.cons (z2SL W k y' x').1 (.cons hb (.cons la (.cons g
            (.cons j (.cons d (.cons k₀ (flatEnv y x)))))))))) := by
  rw [flatIR_run]
  split_ifs with h
  swap
  · exact .inl rfl
  obtain ⟨fy, fx, y0, x0, y', x', -, -, -, -, eA, wy, wx, sy, sx, l1, l2, l3, l4, l5, l6, l7⟩ := flat_near h
  obtain ⟨g, j, d, hb, la, e⟩ := z2NearIR_run Φ W hK hKf sel (flatK (flatHi y x)) (flatHi y x) (flatLo y x)
    (absW x) (absW y) (bits64 x) (bits64 y) (decide ((absW x).toNat < (absW y).toNat)) x y
  have elo : flatLo y' x' = flatLo y x - flatK (flatHi y x) := by
    unfold flatLo; simp only [l5]; split_ifs <;> assumption
  have ehi : flatHi y' x' = flatHi y x - flatK (flatHi y x) := by
    conv_lhs => unfold flatHi
    simp only [l5]
    generalize hk : flatK (flatHi y x) = k₀ at wx wy ⊢
    unfold flatHi; split_ifs <;> assumption
  have hlt : ∀ a b : Binary64, (flatLo a b).toNat < 2 ^ 63 ∧ (flatHi a b).toNat < 2 ^ 63 := fun a b => by
    unfold flatLo flatHi; split_ifs <;> exact ⟨absW_lt _, absW_lt _⟩
  have hj : z2Idx (flatLo y' x') (flatHi y' x') = z2Idx (flatLo y x) (flatHi y x) := by
    have h1 := hlt y' x'
    rw [elo, ehi] at h1 ⊢
    exact z2Idx_scale (hlt y x).1 (hlt y x).2 h1.1 h1.2 (flatK_mod _)
  have hg : absW x' - absW y' = absW x - absW y := by rw [wx, wy]; clear * -; bv_omega
  refine .inr ⟨fy, fx, y0, x0, y', x', ⟨?_, ?_, ?_⟩, eA, g, j, d, hb, la, flatK (flatHi y x), ?_⟩
  · clear * - l3 l4; bv_omega
  · clear * - l1 l2; bv_omega
  · unfold flatHi flatLo; split_ifs <;> assumption
  · refine e.trans ?_
    unfold z2SL
    rw [z2Body_congr W k _ _ _ _ sx sy, hj, elo, ehi, hg]
    rfl

/-- The operands in the first stage's range are finite and nonzero. -/
private theorem z2In_fin {y x : Binary64} (h : z2In y x) : Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 := by
  obtain ⟨fx, x0⟩ := z2_in_fin h.1
  obtain ⟨fy, y0⟩ := z2_in_fin h.2.1
  exact ⟨fy, fx, y0, x0⟩

section
variable {W : Z2W} {κ : ℝ} {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])} {k : Z2Ker}

/-- `s + L` is near `κ·atan2(y, x)`. -/
theorem z2SL_near (hI : Z2Inst W κ) (hk : Z2KerOK κ k) {y x : Binary64} (h : z2In y x) :
    ZNear (19 / 10 / 2 ^ 64) (z2SL W k y x).1 (z2SL W k y x).2 (κ * atan2R (val y) (val x)) := by
  obtain ⟨fy, fx, y0, x0⟩ := z2In_fin h
  obtain ⟨σ, Cs, t, h, l, c, cl, as, bs, a, b, hA, hE⟩ := z2_arg hI fy fx y0 x0 h
  rw [hE k]
  exact hk _ _ _ _ _ _ _ _ _ _ _ _ hA

/-! ## The enclosure -/

/-- `53·2^52 + δ·2^53` for `δ = 5/512`. -/
def z2wN : BitVec 64 := 0x0350500000000000#64

/-- The ends of `s + L` when they pass the neighbour test, `slow` otherwise; `rest` for the far
quotients. -/
def z2InFn (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) (slow : Fn2DI)
    (rest : Exp Flat (.tup [.f64, .f64])) (cold name : String) : Fn2DI :=
  ⟨name, flatIR (z2NearIR W K
    (nbrABIR z2wN (.succ .zero) (.succ .zero) .zero (cold2DI slow cold (v# 19) (v# 18)))) rest⟩

/-- **The program**: the slow path, or a strict enclosure. -/
theorem z2InFn_cases (hI : Z2Inst W κ) (hK : Z2KOK K k) (hKf : ∀ Γ, (K (Γ := Γ)).hasFail = false)
    (hk : Z2KerOK κ k) (slow : Fn2DI)
    {rest : Exp Flat (.tup [.f64, .f64])}
    (hr : ∀ y x, rest.eval (flatEnv y x) = slow.body.eval (.cons x (.cons y .nil)))
    (cold name : String) (y x : Binary64) :
    (z2InFn W K slow rest cold name).run y x = slow.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
        EnclX ((z2InFn W K slow rest cold name).run y x).1 ((z2InFn W K slow rest cold name).run y x).2
          (κ * atan2R (val y) (val x))) := by
  rcases z2Near_cases Sem.eval W hK hKf
    (nbrABIR z2wN (.succ .zero) (.succ .zero) .zero (cold2DI slow cold (v# 19) (v# 18))) rest y x with
    h | ⟨fy, fx, y0, x0, y', x', h, eA, g, j, d, hb, la, k₀, e⟩
  · refine .inl ?_
    unfold Fn2DI.run
    rw [show (z2InFn W K slow rest cold name).body.eval (.cons x (.cons y .nil)) = _ from h.trans (hr y x)]
  · let ρ : Env (.f64 :: .f64 :: Z2Rest) := .cons (z2SL W k y' x').2
      (.cons (z2SL W k y' x').1 (.cons hb (.cons la (.cons g (.cons j (.cons d (.cons k₀ (flatEnv y x))))))))
    replace e := e.trans (nbrABIR_eval (z := slow.run y x)
      (slow := cold2DI slow cold (v# 19) (v# 18)) z2wN (.succ .zero) (.succ .zero) .zero ρ
      (fun a b c => rfl))
    have e2 : (z2InFn W K slow rest cold name).run y x =
        nbrSelS (nbrAB z2wN (z2SL W k y' x').1 (z2SL W k y' x').1 (z2SL W k y' x').2)
          (slow.run y x) := by
      unfold Fn2DI.run
      rw [show (z2InFn W K slow rest cold name).body.eval (.cons x (.cons y .nil)) = _ from e]
      rfl
    rw [e2, ← eA]
    by_cases hn : nbrOKS (nbrAB z2wN (z2SL W k y' x').1 (z2SL W k y' x').1
        (z2SL W k y' x').2).1 (nbrAB z2wN (z2SL W k y' x').1 (z2SL W k y' x').1
        (z2SL W k y' x').2).2
    · refine .inr ⟨fy, fx, y0, x0, ?_⟩
      unfold nbrSelS
      rw [ite_eq_left hn]
      obtain ⟨fs, fL, hN, hL, h180, h12⟩ := z2SL_near hI hk h
      generalize (z2SL W k y' x').1 = s at *
      generalize (z2SL W k y' x').2 = L at *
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
