/-
**`betaf` on small arguments within an ulp** (`Mathri.Special.Beta.F32.rowFn_spec`): the program of
`Mathri.Special.Beta.F32.Row` keeps the promise of the function `old` it calls elsewhere. On its own
    arguments
every step is relatively within `2^-32`, and the product within `2^-30`, of `B(a, b)`.
-/
module

public import Mathri.Special.Beta.F32.Row
public import Mathri.Special.Beta.F32.Cell
public import Mathri.Special.Beta.Spec
import Mathri.Special.Beta.F32.RowEval
import Mathri.Special.Beta.F32.Stir
import Mathri.Special.F32.RndClose
import Mathri.Real.GammaBounds
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Beta.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Tgamma Mathri.Erf
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The product -/

/-- `v` is within `ε` relatively of `V > 0`. -/
private def Rel (v V ε : ℝ) : Prop := 0 < V ∧ |v - V| ≤ ε * V

private theorem Rel.mul {a b A B α β : ℝ} (ha : Rel a A α) (hb : Rel b B β) : Rel (a * b) (A * B) (α + β
    + α * β) := by
  obtain ⟨A0, ha⟩ := ha
  obtain ⟨B0, hb⟩ := hb
  have α0 : 0 ≤ α * A := (abs_nonneg _).trans ha
  refine ⟨mul_pos A0 B0, ?_⟩
  have e : a * b - A * B = (a - A) * B + A * (b - B) + (a - A) * (b - B) := by ring
  have k1 : |(a - A) * B| ≤ α * A * B := by
    rw [abs_mul, abs_of_pos B0]; exact mul_le_mul_of_nonneg_right ha B0.le
  have k2 : |A * (b - B)| ≤ A * (β * B) := by
    rw [abs_mul, abs_of_pos A0]; exact mul_le_mul_of_nonneg_left hb A0.le
  have k3 : |(a - A) * (b - B)| ≤ α * A * (β * B) := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) α0
  rw [e]
  have := abs_add_three ((a - A) * B) (A * (b - B)) ((a - A) * (b - B))
  linarith only [this, k1, k2, k3]

private theorem Rel.mono {v V ε δ : ℝ} (h : Rel v V ε) (hd : ε ≤ δ) : Rel v V δ :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hd h.1.le)⟩

private theorem Rel.le_two {v V ε : ℝ} (h : Rel v V ε) (he : ε ≤ 1 / 4) : V / 2 ≤ v ∧ |v| ≤ 2 * V := by
  have h1 := abs_le.1 h.2
  have h2 := mul_le_mul_of_nonneg_right he h.1.le
  have V0 := h.1
  refine ⟨by linarith only [h1.1, h2, V0], ?_⟩
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2, V0]

/-- One rounding of a value that is not tiny. -/
private theorem Rel.rn {v V ε : ℝ} (h : Rel v V ε) (he : ε ≤ 1 / 4) (hV : 1 / 2 ^ 900 ≤ V) :
    Rel (Model.roundAt fmt v) V (ε + 1 / 2 ^ 51) := by
  refine ⟨h.1, ?_⟩
  have h1 := rn64 v
  have h2 := (h.le_two he).2
  have h3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 55 * V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hV (by positivity))
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h4 := abs_sub_le (Model.roundAt fmt v) v V
  have h5 := h.2
  have V0 := h.1
  generalize (1 : ℝ) / 2 ^ 1000 = β at *
  norm_num at h1 h3 ⊢
  linarith only [h1, h2, h3, h4, h5, V0]

private theorem big1000 {v : ℝ} (h : |v| ≤ 2 ^ 1000) : |v| ≤ 2 ^ (1023 : ℤ) := h.trans (big_le (by
    norm_num))

private theorem Rel.mul64 {a b : Binary64} {A B α β : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : Rel (val a)
    A α)
    (hb : Rel (val b) B β) (hα : α ≤ 1 / 16) (hβ : β ≤ 1 / 16) (lo : 1 / 2 ^ 900 ≤ A * B) (hi : A * B ≤ 2
        ^ 900) :
    Fin64 (a * b) ∧ Rel (val (a * b)) (A * B) (α + β + α * β + 1 / 2 ^ 51) := by
  have m := ha.mul hb
  have α0 : 0 ≤ α := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ha.2) ha.1
  have β0 : 0 ≤ β := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb.2) hb.1
  have se : α + β + α * β ≤ 1 / 4 := by
    have := mul_le_mul hα hβ β0 (by norm_num : (0 : ℝ) ≤ 1 / 16)
    linarith only [this, hα, hβ]
  have f := mul_fin fa fb (big1000 ((m.le_two se).2.trans (by
    have : (2 : ℝ) * 2 ^ 900 ≤ 2 ^ 1000 := by
      rw [show (2 : ℝ) ^ 1000 = 2 ^ 100 * 2 ^ 900 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [this, hi])))
  exact ⟨f, by rw [mul_val f]; exact m.rn se lo⟩

/-- A positive binary32 in binary64: its value is on the scale of binary32. -/
private theorem pos_range {x : Binary32} (hx : Pos32 x) : 1 / 2 ^ 149 ≤ F32.val x := by
  obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx.1
  have p := hx.2
  rw [hv] at p ⊢
  have pe := F32.two_zpow_pos e
  have hm : (0 : ℝ) < m := (mul_pos_iff_of_pos_right pe).1 p
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast hm : (0 : ℤ) < m)
  calc (1 : ℝ) / 2 ^ 149 = 1 * 2 ^ (-149 : ℤ) := by norm_num
    _ ≤ m * 2 ^ e := mul_le_mul hm1 (zpow_le_zpow_right₀ (by norm_num) he) (by positivity) hm.le

private theorem gamma24 {v : ℝ} (h1 : 1 ≤ v) (h2 : v ≤ 5) : Real.Gamma v ≤ 24 := by
  rcases le_total v 2 with h3 | h3
  · exact (Mathri.Real.gamma_le_one h1 h3).trans (by norm_num)
  · have := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 h3) (Set.mem_Ici.2 (h3.trans h2)) h2
    rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial] at this
    exact this.trans (by norm_num [Nat.factorial])

/-- The tables and their checks. -/
structure Rows (G : TMod) (gw rw : List ℕ) : Prop where
  model : GammaWTM G
  glen : gw.length = 256
  rlen : rw.length = 256
  gword : ∀ w ∈ gw, w < 2 ^ 64
  rword : ∀ w ∈ rw, w < 2 ^ 64
  g : ∀ k < 32, gOK G gw k = true
  r : ∀ k < 32, rOK G rw k = true

private theorem g_rel {G : TMod} {gw rw : List ℕ} (T : Rows G gw rw) (fma : Bool) {y : Binary64} (fy :
    Fin64 y)
    (h0 : 0 ≤ val y) (h1 : val y < 63 / 16) :
    Fin64 (cellF fma gw y) ∧ Rel (val (cellF fma gw y)) (Real.Gamma (1 + val y)) (1 / 2 ^ 33) ∧
      1 / 2 ≤ Real.Gamma (1 + val y) ∧ Real.Gamma (1 + val y) ≤ 24 := by
  have hr : ∀ k < 32, rowOK gw k = true := fun k hk => by
    have := T.g k hk
    simp only [gOK, Bool.and_eq_true] at this
    exact this.1.1
  obtain ⟨k, hk, hb, f, e⟩ := cellF_ap fma T.glen T.gword hr fy h0 h1
  have s := gOK_spec T.model hk (T.g k hk) hb
  rw [show 1 + ((k : ℝ) / 8 + (val y - k / 8)) = 1 + val y by ring] at s
  have lo := Mathri.Real.gamma_ge_half (y := 1 + val y) (by linarith only [h0])
  have hi := gamma24 (v := 1 + val y) (by linarith only [h0]) (by linarith only [h1])
  refine ⟨f, ⟨by linarith only [lo], ?_⟩, lo, hi⟩
  have := abs_sub_le (val (cellF fma gw y)) (pv (rowQ gw k) (val y - k / 8)) (Real.Gamma (1 + val y))
  norm_num at e s ⊢
  linarith only [this, e, s, lo]

private theorem r_rel {G : TMod} {gw rw : List ℕ} (T : Rows G gw rw) (fma : Bool) {y : Binary64} (fy :
    Fin64 y)
    (h0 : 0 ≤ val y) (h1 : val y < 63 / 16) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 8)
    (hs : |val y - s| ≤ 1 / 2 ^ 53 * s) :
    Fin64 (cellF fma rw y) ∧ Rel (val (cellF fma rw y)) (Real.Gamma (1 + s))⁻¹ (1 / 2 ^ 32) ∧
      1 / 48 ≤ (Real.Gamma (1 + s))⁻¹ ∧ (Real.Gamma (1 + s))⁻¹ ≤ 2 := by
  have hr : ∀ k < 32, rowOK rw k = true := fun k hk => by
    have := T.r k hk
    simp only [rOK, Bool.and_eq_true] at this
    exact this.1.1
  obtain ⟨k, hk, hb, f, e⟩ := cellF_ap fma T.rlen T.rword hr fy h0 h1
  have p := rOK_spec T.model hk (T.r k hk) hb
  rw [show 1 + ((k : ℝ) / 8 + (val y - k / 8)) = 1 + val y by ring] at p
  have lo := Mathri.Real.gamma_ge_half (y := 1 + val y) (by linarith only [h0])
  have hi := gamma24 (v := 1 + val y) (by linarith only [h0]) (by linarith only [h1])
  have slo := Mathri.Real.gamma_ge_half (y := 1 + s) (by linarith only [s0])
  set Γt := Real.Gamma (1 + val y) with et
  set Γs := Real.Gamma (1 + s) with es
  have Γt0 : 0 < Γt := by linarith only [lo]
  have Γs0 : 0 < Γs := by linarith only [slo]
  -- the rounding of the sum
  have hn : |lG (1 + val y) - lG (1 + s)| ≤ 1 / 2 ^ 38 := by
    refine lG_near (by linarith only [s0]) (by linarith only [s1]) ?_
    rw [show 1 + val y - (1 + s) = val y - s by ring]
    exact hs.trans (mul_le_mul_of_nonneg_left (by linarith only) (by positivity))
  have hx := Real.abs_exp_sub_one_le (x := -(lG (1 + val y) - lG (1 + s))) (by
    rw [abs_neg]; exact hn.trans (by norm_num))
  rw [abs_neg] at hx
  have ex : Real.exp (-(lG (1 + val y) - lG (1 + s))) = Γt⁻¹ * Γs := by
    unfold lG
    rw [← et, ← es, neg_sub, Real.exp_sub, Real.exp_log Γs0, Real.exp_log Γt0, div_eq_inv_mul]
  rw [ex] at hx
  set Rt := Γt⁻¹ with eRt
  set Rs := Γs⁻¹ with eRs
  have Rs0 : 0 < Rs := inv_pos.2 Γs0
  have Rt0 : 0 < Rt := inv_pos.2 Γt0
  have near : |Rt - Rs| ≤ 1 / 2 ^ 37 * Rs := by
    have : Rt - Rs = (Rt * Γs - 1) * Rs := by
      rw [sub_mul, one_mul, mul_assoc, eRs, mul_inv_cancel₀ Γs0.ne', mul_one]
    rw [this, abs_mul, abs_of_pos Rs0]
    refine mul_le_mul_of_nonneg_right (hx.trans ?_) Rs0.le
    norm_num at hn ⊢; linarith only [hn]
  have Rtlo : 1 / 24 ≤ Rt := by
    rw [eRt, one_div]; exact inv_anti₀ Γt0 hi
  have Rsle : Rs ≤ 2 := by
    rw [eRs]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) slo
    exact this.trans (by norm_num)
  have n' := abs_le.1 near
  have Rslo : 1 / 48 ≤ Rs := by
    have : 1 / 2 ^ 37 * Rs ≤ Rs := mul_le_of_le_one_left Rs0.le (by norm_num)
    linarith only [n'.2, this, Rtlo]
  refine ⟨f, ⟨Rs0, ?_⟩, Rslo, Rsle⟩
  have t1 := abs_sub_le (val (cellF fma rw y)) (pv (rowQ rw k) (val y - k / 8)) Rt
  have t2 := abs_sub_le (val (cellF fma rw y)) Rt Rs
  have Rtle : Rt ≤ (1 + 1 / 2 ^ 37) * Rs := by linarith only [n'.2]
  norm_num at e p near t1 Rtle ⊢
  linarith only [t1, t2, e, p, near, Rtle, Rslo, Rs0]

/-- **The product**, on positive arguments whose sum rounds below `63/16`. -/
private theorem prod_close {G : TMod} {gw rw : List ℕ} (T : Rows G gw rw) (fma : Bool) {a b : Binary32}
    (ha : Pos32 a) (hb : Pos32 b) (hs : extF a + extF b < d64 wTop) (fs : Fin64 (extF a + extF b)) :
    Pow.Close32 (prodF fma gw rw (extF a) (extF b) (extF a + extF b)) (betaR (F32.val a) (F32.val b)) 0
        := by
  obtain ⟨fx, ex⟩ := ext_spec ha.1
  obtain ⟨fy, ey⟩ := ext_spec hb.1
  have hA := pos_range ha
  have hB := pos_range hb
  set A := F32.val a
  set B := F32.val b
  set x := extF a
  set y := extF b
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have B0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  obtain ⟨fT, vT⟩ : Fin64 (d64 wTop) ∧ val (d64 wTop) = ((63 / 16 : ℚ) : ℝ) :=
    of_decodes (by decide +kernel)
  push_cast at vT
  have St : val (x + y) < 63 / 16 := by rw [lt_iff fs fT, vT] at hs; exact hs
  have vS : val (x + y) = Model.roundAt fmt (A + B) := by rw [add_val fs, ex, ey]
  have eS : |val (x + y) - (A + B)| ≤ 1 / 2 ^ 53 * (A + B) := by
    rw [vS]; exact rn_rel (by linarith only [hA, B0])
  have As : A ≤ val (x + y) := by
    rw [vS]
    have := Model.roundAt_mono fmt (show A ≤ A + B by linarith only [B0])
    rwa [show Model.roundAt fmt A = A from roundAt_of_onGrid (by rw [← ex]; exact onGrid_val fx)] at this
  have Bs : B ≤ val (x + y) := by
    rw [vS]
    have := Model.roundAt_mono fmt (show B ≤ A + B by linarith only [A0])
    rwa [show Model.roundAt fmt B = B from roundAt_of_onGrid (by rw [← ey]; exact onGrid_val fy)] at this
  have At : A < 63 / 16 := lt_of_le_of_lt As St
  have Bt : B < 63 / 16 := lt_of_le_of_lt Bs St
  have S0 : 0 < val (x + y) := lt_of_lt_of_le A0 As
  obtain ⟨f1, g1, l1, u1⟩ := g_rel T fma fx (by rw [ex]; exact A0.le) (by rw [ex]; exact At)
  obtain ⟨f2, g2, l2, u2⟩ := g_rel T fma fy (by rw [ey]; exact B0.le) (by rw [ey]; exact Bt)
  rw [ex] at g1 l1 u1
  rw [ey] at g2 l2 u2
  obtain ⟨f3, g3, l3, u3⟩ := r_rel T fma fs S0.le St (s := A + B) (by linarith only [A0, B0])
    (by linarith only [At, Bt]) eS
  set Ga := Real.Gamma (1 + A) with eGa
  set Gb := Real.Gamma (1 + B) with eGb
  set R := (Real.Gamma (1 + (A + B)))⁻¹ with eR
  have Ga0 : 0 < Ga := g1.1
  have Gb0 : 0 < Gb := g2.1
  have p900 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 300 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have q900 : (2 : ℝ) ^ 320 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have small : ∀ {v : ℝ}, 1 / 2 ^ 20 ≤ v → 1 / 2 ^ 900 ≤ v := fun h =>
    le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h
  have large : ∀ {v : ℝ}, v ≤ 2 ^ 20 → v ≤ 2 ^ 900 := fun h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have GG : 1 / 4 ≤ Ga * Gb := by
    exact le_trans (by norm_num) (mul_le_mul l1 l2 (by norm_num) Ga0.le)
  have GGu : Ga * Gb ≤ 576 := (mul_le_mul u1 u2 Gb0.le (by norm_num)).trans (by norm_num)
  obtain ⟨f4, g4⟩ := Rel.mul64 f1 f2 g1 g2 (by norm_num) (by norm_num) (small (le_trans (by norm_num) GG))
    (large (GGu.trans (by norm_num)))
  -- `s/(a·b)`
  have AB0 : 0 < A * B := mul_pos A0 B0
  have ABlo : 1 / 2 ^ 298 ≤ A * B := by
    refine le_trans (le_of_eq ?_) (mul_le_mul hA hB (by positivity) A0.le)
    rw [one_div_mul_one_div, ← pow_add]
  have ABlo' : 1 / 2 ^ 300 ≤ A * B :=
    le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
        ABlo
  have ABu : A * B ≤ 16 := (mul_le_mul At.le Bt.le B0.le (by norm_num)).trans (by norm_num)
  have m0 : Rel (A * B) (A * B) 0 := ⟨AB0, by rw [sub_self, abs_zero, zero_mul]⟩
  have m1 := m0.rn (by norm_num) (p900.trans ABlo')
  have fm : Fin64 (x * y) := mul_fin fx fy (big1000 (by
    rw [ex, ey, abs_of_pos AB0]
    exact ABu.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 4 ≤ 1000)))))
  have vm : Rel (val (x * y)) (A * B) (1 / 2 ^ 51) := by
    rw [mul_val fm, ex, ey]; exact m1.mono (by rw [zero_add])
  set q := (A + B) / (A * B) with eq
  have q0 : 0 < q := div_pos (by linarith only [A0, B0]) AB0
  have qA : 1 / B ≤ q := by
    rw [eq, div_le_div_iff₀ B0 AB0]
    have := mul_nonneg B0.le B0.le
    linarith only [this]
  have qlo : 1 / 4 ≤ q := le_trans (one_div_le_one_div_of_le B0 (by linarith only [Bt])) qA
  have qu : q ≤ 2 ^ 303 := by
    rw [eq, div_le_iff₀ AB0]
    have := mul_le_mul_of_nonneg_left ABlo (by positivity : (0 : ℝ) ≤ 2 ^ 303)
    rw [show (2 : ℝ) ^ 303 * (1 / 2 ^ 298) = 32 by
      rw [show (2 : ℝ) ^ 303 = 2 ^ 5 * 2 ^ 298 by rw [← pow_add], mul_assoc, mul_one_div_cancel (by
          positivity)]
      norm_num] at this
    linarith only [this, At, Bt]
  have vm' := abs_le.1 vm.2
  have mlo : (1 - 1 / 2 ^ 51) * (A * B) ≤ val (x * y) := by linarith only [vm'.1]
  have mpos : 0 < val (x * y) := lt_of_lt_of_le (mul_pos (by norm_num) AB0) mlo
  have qq : |val (x + y) / val (x * y) - q| ≤ 1 / 2 ^ 49 * q := by
    have e : val (x + y) / val (x * y) - q =
        ((val (x + y) - (A + B)) - q * (val (x * y) - A * B)) / val (x * y) := by
      rw [eq]; field_simp; ring
    have k1 : |q * (val (x * y) - A * B)| ≤ 1 / 2 ^ 51 * (A + B) := by
      rw [abs_mul, abs_of_pos q0]
      refine (mul_le_mul_of_nonneg_left vm.2 q0.le).trans (le_of_eq ?_)
      rw [eq]; field_simp
    have k2 : q * ((1 - 1 / 2 ^ 51) * (A * B)) = (1 - 1 / 2 ^ 51) * (A + B) := by rw [eq]; field_simp
    have k3 := mul_le_mul_of_nonneg_left mlo q0.le
    rw [e, abs_div, abs_of_pos mpos, div_le_iff₀ mpos]
    refine (abs_sub _ _).trans ?_
    have AB : 0 ≤ A + B := by linarith only [A0, B0]
    have k4 : 1 / 2 ^ 49 * ((1 - 1 / 2 ^ 51) * (A + B)) ≤ 1 / 2 ^ 49 * q * val (x * y) := by
      rw [← k2, mul_assoc]; exact mul_le_mul_of_nonneg_left k3 (by positivity)
    norm_num at eS k1 k4 ⊢
    linarith only [eS, k1, k4, AB]
  have qR : Rel (val (x + y) / val (x * y)) q (1 / 2 ^ 49) := ⟨q0, qq⟩
  have qr := qR.rn (by norm_num) (small (le_trans (by norm_num) qlo))
  have fq : Fin64 ((x + y) / (x * y)) := div_fin fs fm mpos.ne' (big1000 ((qR.le_two (by
      norm_num)).2.trans (by
    have : (2 : ℝ) * 2 ^ 303 ≤ 2 ^ 1000 := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [this, qu])))
  have vq : Rel (val ((x + y) / (x * y))) q (1 / 2 ^ 48) := by
    rw [div_val fm fq]; exact qr.mono (by norm_num)
  have Rlo : 1 / 192 ≤ R * q := by
    exact le_trans (by norm_num) (mul_le_mul l3 qlo (by norm_num) g3.1.le)
  have Ru : R * q ≤ 2 ^ 304 := by
    refine (mul_le_mul u3 qu q0.le (by norm_num)).trans (le_of_eq ?_)
    rw [← pow_succ']
  obtain ⟨f5, g5⟩ := Rel.mul64 f3 fq g3 vq (by norm_num) (by norm_num) (small (le_trans (by norm_num)
      Rlo))
    (Ru.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have g4' := g4.mono (δ := 3 / 2 ^ 33) (by norm_num)
  have g5' := g5.mono (δ := 3 / 2 ^ 33) (by norm_num)
  -- the product
  have eB : betaR A B = Ga * Gb * (R * q) := by
    have G1 : Ga = A * Real.Gamma A := by rw [eGa, add_comm, Real.Gamma_add_one A0.ne']
    have G2 : Gb = B * Real.Gamma B := by rw [eGb, add_comm, Real.Gamma_add_one B0.ne']
    have AB : A + B ≠ 0 := by linarith only [A0, B0]
    have G3 : Real.Gamma (1 + (A + B)) = (A + B) * Real.Gamma (A + B) := by
      rw [add_comm, Real.Gamma_add_one AB]
    have Gn : Real.Gamma (A + B) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith only [A0, B0])).ne'
    unfold betaR
    rw [eR, eq, G1, G2, G3]
    field_simp
  have Bu : Ga * Gb * (R * q) ≤ 2 ^ 320 := by
    refine (mul_le_mul GGu Ru (mul_nonneg g3.1.le q0.le) (by norm_num)).trans ?_
    rw [show (2 : ℝ) ^ 320 = 2 ^ 16 * 2 ^ 304 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have Bl : 1 / 2 ^ 20 ≤ Ga * Gb * (R * q) :=
    le_trans (by norm_num) (mul_le_mul GG Rlo (by norm_num) (mul_pos Ga0 Gb0).le)
  obtain ⟨f6, g6⟩ := Rel.mul64 f4 f5 g4' g5' (by norm_num) (by norm_num) (small Bl) (Bu.trans q900)
  unfold prodF
  refine rnd_close f6 ?_
  rw [eB, abs_of_pos g6.1]
  have g7 := (g6.mono (δ := 1 / 2 ^ 30) (by norm_num)).2
  have : (0 : ℝ) ≤ 1 / 2 ^ 200 := by positivity
  linarith only [g7, this]

/-- A word in `(0, 0x7f800000)` is a positive finite number. -/
private theorem pos_of_word {a : Binary32} (h : F32.wordOf a - 1 < 0x7f7fffff#32) : Pos32 a := by
  have w := F32.wordOf_toNat a
  have h2 := F32.bits32_lt a
  rw [BitVec.lt_def, BitVec.toNat_sub, w, show (1 : BitVec 32).toNat = 1 from rfl,
    show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl] at h
  have f := F32.fin_of_magword (x := a) (by omega)
  refine ⟨f, ?_⟩
  obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign a f
  refine lt_of_le_of_ne (hs1 (by omega)) fun h0 => ?_
  have := F32.word_zero f h0.symm
  omega

private theorem small_pos {a b : Binary32} {s : Binary64} (h : smallW (F32.wordOf a) (F32.wordOf b) s =
    true) :
    Pos32 a ∧ Pos32 b ∧ s < d64 wTop := by
  unfold smallW at h
  split_ifs at h with h1 h2
  exact ⟨pos_of_word h1, pos_of_word h2, of_decide_eq_true h⟩

/-- **`betaf` within an ulp**: `rowFn` keeps the promise of `old`. -/
theorem rowFn_spec {G : TMod} {gw rw : List ℕ} (T : Rows G gw rw) (fma : Bool) (name rest : String) (old
    : Fn2)
    (ho : BetaSpec32 old.run 0) : BetaSpec32 (rowFn fma gw rw name rest old).run 0 := by
  have cold : ∀ a b : Binary32, ¬ (Pos32 a ∧ Pos32 b) → (rowFn fma gw rw name rest old).run a b = old.run
      a b := by
    intro a b h
    rw [rowFn_run, ite_eq_right]
    intro c
    exact h ⟨(small_pos c).1, (small_pos c).2.1⟩
  have notNan : ∀ {x : Binary32}, Pos32 x → ¬ ExecFloat.Binary.isNaN x = true :=
    fun h c => F32.nan_not_fin c h.1
  have notNeg : ∀ {x : Binary32}, Pos32 x → ¬ Neg32 x := fun h c => by
    rcases c with rfl | ⟨-, c⟩
    · exact absurd h.1 (by decide)
    · exact absurd h.2 (not_lt.2 c.le)
  have notZero : ∀ {x : Binary32}, Pos32 x → ¬ Zero32 x := fun h c => by
    have := h.2; rw [c.2] at this; exact lt_irrefl _ this
  have notInf : ∀ {x : Binary32}, Pos32 x → x ≠ F32.inf32 := fun h c => by
    subst c; exact absurd h.1 (by decide)
  refine ⟨fun a b ha hb => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩
  · rw [rowFn_run]
    split_ifs with c
    · obtain ⟨-, -, hs⟩ := small_pos c
      obtain ⟨fx, ex⟩ := ext_spec ha.1
      obtain ⟨fy, ey⟩ := ext_spec hb.1
      have A := F32.abs_val_lt a ha.1
      have B := F32.abs_val_lt b hb.1
      have fs : Fin64 (extF a + extF b) := add_fin fx fy (by
        rw [ex, ey]
        refine (abs_add_le _ _).trans (le_trans ?_ (big_le (m := 129) (by norm_num)))
        have e : (2 : ℝ) ^ 129 = 2 ^ 128 + 2 ^ 128 := by rw [pow_succ]; ring
        rw [e]
        exact_mod_cast (add_lt_add A B).le)
      exact prod_close T fma ha hb hs fs
    · exact ho.1 a b ha hb
  · rw [cold a b (fun p => by
      rcases h with h | h | h | h
      exacts [notNan p.1 h, notNan p.2 h, notNeg p.1 h, notNeg p.2 h])]
    exact ho.2.1 a b h
  · rw [cold a b (fun p => by
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      exacts [notZero p.1 h, notZero p.2 h])]
    exact ho.2.2.1 a b h
  · rw [cold a b (fun p => by
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      exacts [notZero p.1 h, notZero p.2 h])]
    exact ho.2.2.2.1 a b h
  · rw [cold a b (fun p => by
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      exacts [notInf p.1 h, notInf p.2 h])]
    exact ho.2.2.2.2 a b h

end Mathri.Special.Beta.F32
