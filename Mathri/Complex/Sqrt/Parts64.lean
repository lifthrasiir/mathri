/-
Both parts of `√z` in binary64, in magnitude: the larger one `T` by the scaled root
(`Mathri.Complex.Sqrt.Scaled`) and the other as `|y|/(2T)`, for any finite `z`, the origin included.
-/
module

public import Mathri.Complex.Sqrt.Sign64
import Mathri.F64.FastSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)
open Hypot (norm)

/-! ## The programs -/

/-- Whether both of `x, y ≥ 0` are below 1. -/
def smallE {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .bool :=
  .ite (.lt64 x (.f64 0x3ff0000000000000)) (.lt64 y (.f64 0x3ff0000000000000)) (.bconst false)

/-- The scales `c` and `d`. -/
def cE {Γ : List Ty} (s : Exp Γ .bool) : Exp Γ .f64 :=
  .ite s (.f64 0x4760000000000000) (.f64 0x3c20000000000000)
def dE {Γ : List Ty} (s : Exp Γ .bool) : Exp Γ .f64 :=
  .ite s (.f64 0x3c30000000000000) (.f64 0x41d0000000000000)

/-- `2t`, or 1 for `t = 0`. -/
def dblE {Γ : List Ty} (t : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 (.f64 0) t) (.add64 t t) (.f64 0x3ff0000000000000)

/-! ## Their values -/

def smallF (X Y : Binary64) : Bool :=
  if decide (X < ExecFloat.Binary.ofNatBits 0x3ff0000000000000) then
    decide (Y < ExecFloat.Binary.ofNatBits 0x3ff0000000000000) else false

def dblF (T : Binary64) : Binary64 :=
  if decide (zero64 < T) then T + T else ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- The smaller part of the root. -/
def oF (Y T : Binary64) : Binary64 := abs64F (Y / dblF T)

section

variable {Γ : List Ty} (ρ : Env Γ)

theorem smallE_eval (x y : Exp Γ .f64) : (smallE x y).eval ρ = smallF (x.eval ρ) (y.eval ρ) := rfl

theorem cE_eval {s : Exp Γ .bool} {b : Bool} (h : s.eval ρ = b) : (cE s).eval ρ = cF b := by
  subst h; rfl
theorem dE_eval {s : Exp Γ .bool} {b : Bool} (h : s.eval ρ = b) : (dE s).eval ρ = dF b := by
  subst h; rfl

theorem dblE_eval (t : Exp Γ .f64) : (dblE t).eval ρ = dblF (t.eval ρ) := rfl

end

/-- Binding a value. -/
theorem let_ev {nm : String} {Γ : List Ty} {s t : Ty} {e : Exp Γ s} {body : Exp (s :: Γ) t} {ρ : Env Γ}
    {a : s.denote} (h : e.eval ρ = a) : (Exp.let_ nm e body).eval ρ = body.eval (.cons a ρ) := by
  subst h; rfl

/-! ## Their errors -/

theorem smallF_ok {X Y : Binary64} (hX : Fin64 X) (hY : Fin64 Y) (px : 0 ≤ val X)
    (py : 0 ≤ val Y) : ScOk (smallF X Y) |val X| |val Y| := by
  obtain ⟨o1, o2⟩ := F64.wOne64_spec
  have l1 := F64.lt_iff hX o1
  have l2 := F64.lt_iff hY o1
  rw [o2] at l1 l2
  rw [abs_of_nonneg px, abs_of_nonneg py]
  unfold smallF
  by_cases h1 : X < ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  · rw [ite_eq_left (decide_eq_true h1)]
    by_cases h2 : Y < ExecFloat.Binary.ofNatBits 0x3ff0000000000000
    · rw [decide_eq_true h2]; exact ⟨l1.1 h1, l2.1 h2⟩
    · rw [decide_eq_false h2]; exact .inr (not_lt.1 fun h => h2 (l2.2 h))
  · rw [ite_eq_right (by simpa using h1)]; exact .inl (not_lt.1 fun h => h1 (l1.2 h))

theorem sqBig_absl (u v : ℝ) : sqBig |u| v = sqBig u v := by
  unfold sqBig Hypot.norm; rw [sq_abs, abs_abs]
theorem sqOth_absl (u v : ℝ) : sqOth |u| v = sqOth u v := by
  unfold sqOth; rw [sqBig_absl]

theorem sqBig_pos {x y : ℝ} (h0 : ¬ (x = 0 ∧ y = 0)) : 0 < sqBig x y :=
  lt_of_le_of_ne (sqBig_nonneg x y) fun h => h0 (sqBig_eq_zero h.symm)

/-- The larger part of the root of finite values is below `2^513`. -/
theorem sqBig_le {X Y : Binary64} (hX : Fin64 X) (hY : Fin64 Y) :
    sqBig (val X) (val Y) ≤ 2 ^ 513 := by
  have b1 := val_lt hX
  have b2 := val_lt hY
  have n3 := norm_le_add (val X) (val Y)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [← pow_mul, show 513 * 2 = 1024 + 2 from rfl, pow_add]
  generalize (2 : ℝ) ^ 1024 = q at *
  linarith only [b1, b2, n3, abs_nonneg (val X), abs_nonneg (val Y)]

theorem sqOth_le (x y : ℝ) : sqOth x y ≤ sqBig x y := by
  rw [← sqOth_eq]
  exact Real.sqrt_le_sqrt (by linarith [abs_nonneg x])

theorem pow_big {n : ℕ} (h : n ≤ 1023) : (2 : ℝ) ^ n ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_ofNat 2 1023]
  exact pow_le_pow_right₀ (by norm_num) h

/-- `2T` exactly. -/
theorem dblF_near {T : Binary64} {B : ℝ} (hT : Rel T B (2 * U)) (hB : 0 < B) (hB' : B ≤ 2 ^ 513) :
    Rel (dblF T) (B + B) ((2 : ℕ) * U) := by
  obtain ⟨t1, t2⟩ := hT
  have h0 := F64.zero64_spec
  have hU : 2 * U ≤ 1 / 2 := by unfold U; norm_num
  have t3 := t2
  rw [abs_of_pos hB] at t3
  obtain ⟨t4, t5⟩ := abs_le.1 t3
  have hkB := mul_le_mul_of_nonneg_right hU hB.le
  have hp : 0 < val T := by linarith only [t4, hkB, hB]
  have hf : Fin64 (T + T) := by
    refine F64.add_fin t1 t1 (le_trans ?_ (pow_big (n := 515) (by norm_num)))
    rw [abs_of_pos (add_pos hp hp), show 515 = 513 + 2 from rfl, pow_add]
    generalize (2 : ℝ) ^ 513 = q at *
    linarith only [t5, hkB, hB', hB]
  have hv : val (T + T) = val T + val T := F64.add_exact hf (by
    rw [← two_mul]; exact F64.onGrid_two_mul (F64.onGrid_val t1))
  have e : dblF T = T + T := by
    unfold dblF
    rw [ite_eq_left (decide_eq_true ((F64.lt_iff h0.1 t1).2 (by rw [h0.2]; exact hp)))]
  rw [e]
  refine ⟨hf, ?_⟩
  rw [hv, abs_of_pos (add_pos hB hB), show val T + val T - (B + B) = 2 * (val T - B) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast
  linarith only [t3]

/-- **The smaller part of the root**, within `3U` and `eta`. -/
theorem oF_near {X Y T : Binary64} (hX : Fin64 X) (hY : Fin64 Y) (py : 0 ≤ val Y)
    (hT : Rel T (sqBig (val X) (val Y)) (2 * U)) (h0 : ¬ (val X = 0 ∧ val Y = 0)) :
    Ab 3 eta (oF Y T) (sqOth (val X) (val Y)) := by
  have hB := sqBig_pos h0
  have hd := dblF_near hT hB (sqBig_le hX hY)
  have hv : sqOth (val X) (val Y) = val Y / (sqBig (val X) (val Y) + sqBig (val X) (val Y)) := by
    unfold sqOth; rw [abs_of_nonneg py]
  have := Ab.div (n := 0) (e := 0) (a := Y) (r := val Y) ⟨hY, py, by simp⟩ hd (add_pos hB hB)
    (by norm_num) le_rfl (by
      rw [← hv]
      exact ((sqOth_le _ _).trans (sqBig_le hX hY)).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by rw [zero_div]; norm_num)
  rw [← hv, zero_div, zero_mul, zero_add] at this
  obtain ⟨a1, a2⟩ := abs64F_spec this.fin
  refine ⟨a1, this.nn, ?_⟩
  unfold oF
  rw [a2]
  refine le_trans ?_ (this.err.trans (le_of_eq (by rw [zero_add eta])))
  have hn := abs_abs_sub_abs_le (val (Y / dblF T)) (sqOth (val X) (val Y))
  rwa [abs_of_nonneg this.nn] at hn

/-- `0/(2T)` is 0. -/
theorem oF_zero {Y T : Binary64} (hY : Fin64 Y) (h0 : val Y = 0) (hd : Fin64 (dblF T))
    (hd0 : val (dblF T) ≠ 0) : oF Y T = zero64 := by
  have hb : |val Y / val (dblF T)| ≤ 2 ^ (1023 : ℤ) := by rw [h0, zero_div, abs_zero]; positivity
  have f := F64.div_fin hY hd hd0 hb
  have e := F64.div_val hd f
  rw [h0, zero_div, F64.roundAt_of_onGrid F64.onGrid_zero] at e
  obtain ⟨a1, a2⟩ := abs64F_spec f
  exact (abs64F_pz _).zero a1 (by rw [a2, e, abs_zero])

theorem dblF_zero {T : Binary64} (hT : T = zero64) :
    Fin64 (dblF T) ∧ val (dblF T) ≠ 0 := by
  obtain ⟨o1, o2⟩ := F64.wOne64_spec
  have h0 := F64.zero64_spec
  have e : dblF T = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
    unfold dblF
    rw [hT, ite_eq_right]
    intro h
    have := (F64.lt_iff h0.1 h0.1).1 (of_decide_eq_true h)
    exact lt_irrefl _ this
  rw [e]
  exact ⟨o1, fun h' => one_ne_zero (o2.symm.trans h')⟩

/-- At the origin the root is `+0`. -/
theorem tF_zero {h : Fn2D} (hh : Hypot.HypotSpec64CR h.run) {X Y : Binary64} (hX : Fin64 X)
    (hY : Fin64 Y) (hx : val X = 0) (hy : val Y = 0) (s : Bool) : tF h X Y s = zero64 := by
  have hR : ∀ {z : ℝ}, z = 0 → Formats.BinaryInterchange.Model.roundAt F64.fmt z = 0 := by
    rintro z rfl; exact F64.roundAt_of_onGrid F64.onGrid_zero
  have h1023 : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := by positivity
  obtain ⟨c1, c2⟩ := cF_spec s
  obtain ⟨d1, d2⟩ := dF_spec s
  have hx1 : Fin64 (X * cF s) := F64.mul_fin hX c1 (by rw [hx, zero_mul, abs_zero]; exact h1023)
  have hx2 : val (X * cF s) = 0 := (F64.mul_val hx1).trans (hR (by rw [hx, zero_mul]))
  have hy1 : Fin64 (Y * cF s) := F64.mul_fin hY c1 (by rw [hy, zero_mul, abs_zero]; exact h1023)
  have hy2 : val (Y * cF s) = 0 := (F64.mul_val hy1).trans (hR (by rw [hy, zero_mul]))
  have hn : norm 0 0 = 0 := by unfold Hypot.norm; simp
  have ho : (0 : ℝ) < F64.ovf64 := by
    rw [F64.ovf64_def]
    exact sub_pos.2 (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨g1, g2⟩ := hh.1 _ _ hx1 hy1 (by rw [hx2, hy2, hn]; exact ho)
  rw [hx2, hy2, hn, hR rfl] at g2
  have hs1 : Fin64 (hF h X Y s + X * cF s) :=
    F64.add_fin g1 hx1 (by rw [show val (hF h X Y s) = 0 from g2, hx2, add_zero, abs_zero]; exact h1023)
  have hs2 : val (hF h X Y s + X * cF s) = 0 := (F64.add_val hs1).trans
    (hR (by rw [show val (hF h X Y s) = 0 from g2, hx2, add_zero]))
  have hq1 := F64.sqrt_fin hs1 hs2.ge
  have hq2 : val (ExecFloat.Binary.sqrt (hF h X Y s + X * cF s)) = 0 :=
    (F64.sqrt_val hs1 hs2.ge).trans (hR (by rw [hs2, Real.sqrt_zero]))
  have ht1 := F64.mul_fin hq1 d1 (by rw [hq2, zero_mul, abs_zero]; exact h1023)
  have ht2 := (F64.mul_val ht1).trans (hR (by rw [hq2, zero_mul]))
  obtain ⟨a1, a2⟩ := abs64F_spec ht1
  exact (abs64F_pz _).zero a1 (by rw [a2, ht2, abs_zero])

end Mathri.Complex
