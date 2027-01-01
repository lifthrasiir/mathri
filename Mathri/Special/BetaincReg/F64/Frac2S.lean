/-
The row of fraction 2 (`frRow_ok`): the exponential with the rest of Stirling's formula, `√(ab/(a+b))·is/√(2π)` and the quotient, against the function.
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2O
public import Mathri.Special.BetaincReg.F64.LogExp
public import Mathri.Special.BetaincReg.F64.Log1m
public import Mathri.Special.BetaincReg.F64.LowIn
public import Mathri.Special.BetaincReg.Unif
import Mathri.Special.BetaincReg.F64.Frac2T
import Mathri.Special.BetaincReg.F64.SReal
import Mathri.Special.BetaincReg.F64.MeanBd
import Mathri.Special.BetaincReg.Loss
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- `1/√(2π)`. -/
def rt2pP : Pair := (d64 0x3fd9884533d43651, d64 0xbc7cbc0d30ebfd15)

/-- The exponential of `-E` with `dl`, the rest of Stirling's formula. -/
noncomputable def frEx (b : Bool) (E : Pair) (dl : Binary64) : Pair × BitVec 64 :=
  let D := xp2 b (pMul b (t2s (-E.1) (dl - E.2)) iln2P)
  ((D.1, D.2.1), D.2.2)

/-- The row from `√(ab/(a+b))`. -/
noncomputable def frRow (b : Bool) (E : Pair) (dl : Binary64) (sg : Pair) (is : Binary64) (q : Pair) : Pair × BitVec 64 :=
  let D := frEx b E dl
  (pMul b (pMul b D.1 (pMul b (pMulD b sg is) rt2pP)) q, D.2)

variable {E sg q : Pair} {dl is : Binary64} {Φ l : ℝ}

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem rt2pP_ok : Dw (2 ^ 36) rt2pP (1 / √(2 * Real.pi)) ∧ 39 / 100 ≤ 1 / √(2 * Real.pi) ∧ 1 / √(2 * Real.pi) ≤ 4 / 10 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3fd9884533d43651) (q := 7186705221432913 / 18014398509481984) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0xbc7cbc0d30ebfd15) (q := -(8088064189267221 / 324518553658426726783156020576256)) (by decide +kernel)
  have v1 : val (d64 0x3fd9884533d43651) = 7186705221432913 / 18014398509481984 := by have h : val (d64 0x3fd9884533d43651) = _ := v1; rw [h]; norm_num
  have v2 : val (d64 0xbc7cbc0d30ebfd15) = -(8088064189267221 / 324518553658426726783156020576256) := by have h : val (d64 0xbc7cbc0d30ebfd15) = _ := v2; rw [h]; norm_num
  have p0 := Real.pi_gt_d20
  have p1 := Real.pi_lt_d20
  have pp := Real.pi_pos
  have s0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have ss := Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.pi)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / √(2 * Real.pi) := ⟨_, rfl⟩
  have k0 : 0 < κ := by rw [hκ]; positivity
  have kk : κ * κ * (2 * Real.pi) = 1 := by rw [hκ]; nth_rw 3 [← ss]; field_simp
  rw [← hκ]
  clear hκ ss s0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 7186705221432913 / 18014398509481984 + -(8088064189267221 / 324518553658426726783156020576256) := ⟨_, rfl⟩
  have a1 : κ ≤ (1 + 1 / 2 ^ 65) * c := by
    by_contra! h
    have := mul_lt_mul'' h h (by rw [hc]; norm_num) (by rw [hc]; norm_num)
    have := mul_lt_mul_of_pos_right this (by positivity : 0 < 2 * Real.pi)
    rw [kk] at this
    rw [hc] at this; norm_num at this p0; linarith
  have a2 : (1 - 1 / 2 ^ 65) * c ≤ κ := by
    by_contra! h
    have := mul_lt_mul'' h h k0.le k0.le
    have := mul_lt_mul_of_pos_right this (by positivity : 0 < 2 * Real.pi)
    rw [kk] at this
    rw [hc] at this; norm_num at this p1; linarith
  refine ⟨⟨f1, f2, ?_, ?_⟩, ?_, ?_⟩
  · show |val (d64 _)| ≤ |val (d64 _)| / 2 ^ 50
    rw [v1, v2]; norm_num [abs_of_pos]
  · show |val (d64 _) + val (d64 _) - κ| ≤ _
    rw [v1, v2, ← hc, abs_of_pos k0, abs_le]
    rw [hc] at a1 a2 ⊢
    constructor <;> norm_num at a1 a2 ⊢ <;> linarith only [a1, a2]
  · rw [hc] at a2; norm_num at a2 ⊢; linarith only [a2]
  · rw [hc] at a1; norm_num at a1 ⊢; linarith only [a1]

/-- **The exponential**, `e^(l-Φ)`. -/
theorem frEx_ok (b : Bool) (hE : Da (1 / 2 ^ 55) E Φ) (h0 : 0 ≤ Φ) (h1 : Φ ≤ 1250) (fd : Fin64 dl) (hd : |val dl - l| ≤ 34 / 100 / 2 ^ 53) (hl : |l| ≤ 1 / 28) :
    ∃ K : ℤ, ((frEx b E dl).2.toNat : ℤ) = K + 2048 ∧ -1811 ≤ K ∧ K ≤ 2 ∧ ∃ X δ : ℝ, Dw 128 (frEx b E dl).1 (X / 2 ^ K) ∧ 1 / 8 ≤ X / 2 ^ K ∧ X / 2 ^ K ≤ 4 ∧
      X = Real.exp (l - Φ) * (1 + δ) ∧ |δ| ≤ |val E.1 + val E.2 - Φ| + 3801 / 10000 / 2 ^ 53 := by
  obtain ⟨hi, -⟩ := iln2P_ok
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have l0 : 0 < Real.log 2 := by linarith only [l1]
  have i1 : 1 / Real.log 2 ≤ 1443 / 1000 := by rw [div_le_iff₀ l0]; linarith only [l1]
  have i0 : 0 < 1 / Real.log 2 := by positivity
  have ai : |1 / Real.log 2| ≤ 1443 / 1000 := by rw [abs_of_pos i0]; exact i1
  have e0 := hE.err
  have aΦ : |Φ| ≤ 1250 := by rw [abs_of_nonneg h0]; exact h1
  have b1 := T e0 aΦ
  rw [sub_add_cancel] at b1
  have E1 : |val E.1| ≤ 1252 := by
    have := T b1 ((abs_neg _).trans_le hE.sh)
    rw [show val E.1 + val E.2 + -val E.2 = val E.1 by ring] at this
    norm_num at this ⊢; linarith only [this]
  have E2 : |val E.2| ≤ 1 / 2 ^ 39 := hE.sh.trans (by norm_num; linarith only [E1])
  have D1 : |val dl| ≤ 1 / 27 := by
    have := T hd hl; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  have s1 : |val dl - val E.2| ≤ 3705 / 100000 := ((abs_sub _ _).trans (add_le_add D1 E2)).trans (by norm_num)
  obtain ⟨f1, v1, -⟩ := op_sub fd hE.fl (s1.trans (by norm_num))
  have r1 := u_eta (val dl - val E.2)
  rw [← v1] at r1
  have r1' : |val (dl - E.2) - (val dl - val E.2)| ≤ 371 / 10000 / 2 ^ 53 := r1.trans (by
    have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    norm_num at this ⊢; linarith only [this])
  have s2 : |val (dl - E.2)| ≤ 1 / 26 := by
    have := T r1' s1; rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  have vn : val (-E.1) = -val E.1 := val_neg hE.fh
  obtain ⟨ht, -⟩ := Dw.two (neg_fin hE.fh) f1 (by rw [vn, abs_neg]; exact E1.trans (by norm_num)) (s2.trans (by norm_num))
  rw [vn] at ht
  -- the exponent
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = -val E.1 + val (dl - E.2) := ⟨_, rfl⟩
  rw [← hZ] at ht
  have aZ : |Z| ≤ 1253 := by
    rw [hZ]; exact (T ((abs_neg _).trans_le E1) s2).trans (by norm_num)
  have dZ : |Z - (l - Φ)| ≤ |val E.1 + val E.2 - Φ| + 3791 / 10000 / 2 ^ 53 := by
    have := T (T ((abs_neg (val E.1 + val E.2 - Φ)).le) hd) r1'
    rw [show -(val E.1 + val E.2 - Φ) + (val dl - l) + (val (dl - E.2) - (val dl - val E.2)) = Z - (l - Φ) by rw [hZ]; ring] at this
    refine this.trans ?_
    norm_num; linarith only [abs_nonneg (val E.1 + val E.2 - Φ)]
  have b2 : |val iln2P.1 + val iln2P.2| ≤ 1444 / 1000 := by
    have := T hi.err ai; rw [sub_add_cancel, abs_of_pos i0] at this
    refine this.trans ?_
    generalize 1 / Real.log 2 = v at i1; norm_num; linarith only [i1]
  have g := pMul_any (M := 2 ^ 11) b ht hi.self (by norm_num) (by norm_num) (aZ.trans (by norm_num)) (b2.trans (by norm_num))
  have a := P aZ b2
  have c := P aZ hi.err
  rw [show Z * (val iln2P.1 + val iln2P.2 - 1 / Real.log 2) = Z * (val iln2P.1 + val iln2P.2) - Z * (1 / Real.log 2) by ring] at c
  have g' : Da (1 / 2 ^ 88) (pMul b (t2s (-E.1) (dl - E.2)) iln2P) (Z * (1 / Real.log 2)) := by
    refine Da.mono (Da.to g c) ?_
    rw [abs_of_pos i0]
    generalize |Z * (val iln2P.1 + val iln2P.2)| = q at a ⊢
    generalize 1 / Real.log 2 = v at i0 i1 ⊢
    norm_num at a ⊢; linarith only [a, i1]
  have m := P aZ ai
  -- its own value
  obtain ⟨X', hX'⟩ : ∃ X', X' = val (pMul b (t2s (-E.1) (dl - E.2)) iln2P).1 + val (pMul b (t2s (-E.1) (dl - E.2)) iln2P).2 := ⟨_, rfl⟩
  have se := g'.self
  rw [← hX'] at se
  have e2 := g'.err
  rw [← hX'] at e2
  have ub : Z * (1 / Real.log 2) ≤ 1 / 10 := by
    have z1 : Z ≤ 1 / 20 := by
      have t := (abs_le.1 dZ).2
      have t2 := (abs_le.1 hl).2
      norm_num at t e0; linarith only [t, t2, h0, e0]
    have := mul_le_mul_of_nonneg_right z1 i0.le
    linarith only [this, i1]
  have m1 := (abs_le.1 m).1
  have e2' := abs_le.1 e2
  have x0 : -1809 ≤ X' := by generalize Z * (1 / Real.log 2) = v at *; norm_num at m1 e2' ⊢; linarith only [m1, e2'.1]
  have x1 : X' ≤ 2 / 10 := by generalize Z * (1 / Real.log 2) = v at *; norm_num at e2' ⊢; linarith only [ub, e2'.2]
  have se' : Da 0 (pMul b (t2s (-E.1) (dl - E.2)) iln2P) X' := Da.mono se (by simp)
  obtain ⟨K, k1, k2, k3, -, -, k4⟩ := xp2_spec b se' (by linarith only [x0]) (by linarith only [x1]) (by norm_num)
  have K0 : (0 : ℝ) < 2 ^ K := by positivity
  refine ⟨K, k1, ?_, ?_, (2 : ℝ) ^ X', (2 : ℝ) ^ X' / Real.exp (l - Φ) - 1, k4.mono (by norm_num), ?_, ?_, ?_, ?_⟩
  · have : (-1812 : ℝ) < K := by linarith only [k2, x0]
    have : (-1812 : ℤ) < K := by exact_mod_cast this
    omega
  · have : (K : ℝ) < 3 := by linarith only [k3, x1]
    have : K < 3 := by exact_mod_cast this
    omega
  · rw [le_div_iff₀ K0, ← Real.rpow_intCast, show (1 / 8 : ℝ) = 2 ^ (-3 : ℝ) by rw [Real.rpow_neg zero_le_two]; norm_num, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [k3])
  · rw [div_le_iff₀ K0, ← Real.rpow_intCast, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [k2])
  · rw [add_sub_cancel, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  · obtain ⟨t, ht'⟩ : ∃ t, t = X' * Real.log 2 - (l - Φ) := ⟨_, rfl⟩
    have ex : (2 : ℝ) ^ X' / Real.exp (l - Φ) = Real.exp t := by rw [Real.rpow_def_of_pos two_pos, ← Real.exp_sub, ht']; congr 1; ring
    rw [ex]
    have et : |t| ≤ |val E.1 + val E.2 - Φ| + 3792 / 10000 / 2 ^ 53 := by
      have a3 : |(X' - Z * (1 / Real.log 2)) * Real.log 2| ≤ 1 / 2 ^ 88 * 1 := P e2 (by rw [abs_of_pos l0]; linarith only [l2])
      have := T a3 dZ
      rw [show (X' - Z * (1 / Real.log 2)) * Real.log 2 + (Z - (l - Φ)) = t by rw [ht']; field_simp; ring] at this
      refine this.trans ?_
      norm_num; linarith only [abs_nonneg (val E.1 + val E.2 - Φ)]
    have t1 : |t| ≤ 1 / 2 ^ 53 := et.trans (by norm_num at e0 ⊢; linarith only [e0])
    have q := Real.abs_exp_sub_one_sub_id_le (x := t) (t1.trans (by norm_num))
    have r := T q (le_refl |t|)
    rw [sub_add_cancel] at r
    have s := mul_le_mul t1 t1 (abs_nonneg _) (by positivity)
    rw [abs_mul_abs_self, ← sq] at s
    refine r.trans ?_
    norm_num at s et ⊢; linarith only [s, et]

private theorem near1 {p q α β : ℝ} (h1 : |p - 1| ≤ α) (h2 : |q - 1| ≤ β) : |p * q - 1| ≤ α + β + α * β := by
  rw [show p * q - 1 = (p - 1) + (q - 1) + (p - 1) * (q - 1) by ring]
  exact T (T h1 h2) (P h1 h2)

variable {c : F2C} {r : F2K} {a b x w s σ : ℝ} {m : ℕ}

/-- The function by the exact tail of the fraction. -/
private theorem real (H : F2In a b x w) : ∃ τ : ℝ, |τ| ≤ 1 / 2 ^ 53 ∧ 0 < betainc a b x ∧
    Real.exp (lg a b - lPhi a b ((a + b) * x - a)) * √(1 / uc a b) * (1 / √(2 * Real.pi)) / f2T a b x 26 = betainc a b x * (1 + τ) ∧
      betainc a b x ≤ if a ≤ b then 55 / 100 else 1 / 2 + 1 / 2 ^ 20 := by
  have a0 : 0 < a := by linarith [H.a8]
  have b0 : 0 < b := by linarith [H.b8]
  have T0 := f2T_pos H (i := 26) le_rfl
  obtain ⟨q0, t⟩ := fr2_trunc H.a8 H.b8 H.x0 H.x1 H.hw H.w0 H.h
  have e := f2T_eq H
  have p0 : 0 < pn a b x 27 := by rw [e] at q0; exact (mul_pos_iff_of_pos_left T0).1 q0
  rw [show pn a b x 27 / qn a b x 27 = 1 / f2T a b x 26 by rw [e]; field_simp] at t
  have L0 := H.L0
  have Y : 0 < b * x + a * (1 - x) := add_pos (mul_pos b0 H.x0) (mul_pos a0 (by linarith [H.x1]))
  have hw : w = ((a + b) * x - a) / (b * x + a * (1 - x)) := by rw [eq_div_iff Y.ne', ← H.hw]; ring
  obtain ⟨u1, u2⟩ := ue_split a0 b0 H.x0 H.x1 (D := (a + b) * x - a) rfl hw
  have w1 : -1 < w := by
    rw [hw, lt_div_iff₀ Y]; have := mul_pos b0 H.x0; have := mul_pos a0 H.x0; linarith
  have d := dn_ux a0 b0 w1 H.w0
  rw [u1, u2] at d
  change dn a b x = Real.exp (-lPhi a b ((a + b) * x - a)) * Real.exp (lg a b) / √(2 * Real.pi * uc a b) at d
  have C := c_pos a0 b0
  have E : dn a b x * (1 / f2T a b x 26) =
      Real.exp (lg a b - lPhi a b ((a + b) * x - a)) * √(1 / uc a b) * (1 / √(2 * Real.pi)) / f2T a b x 26 := by
    rw [d, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
      show lg a b - lPhi a b ((a + b) * x - a) = -lPhi a b ((a + b) * x - a) + lg a b by ring, Real.exp_add]
    have := Real.sqrt_pos.2 C
    field_simp
  rw [E] at t
  generalize Real.exp (lg a b - lPhi a b ((a + b) * x - a)) = X at *
  have V0 : 0 < betainc a b x := by
    have : 0 < dn a b x * (1 / f2T a b x 26) := by
      rw [d]; have := Real.exp_pos (lg a b); have := Real.pi_pos; positivity
    rw [E] at this
    have := (abs_le.1 t).1
    generalize X * √(1 / uc a b) * (1 / √(2 * Real.pi)) / f2T a b x 26 = z at *
    by_contra! h
    linarith
  refine ⟨X * √(1 / uc a b) * (1 / √(2 * Real.pi)) / f2T a b x 26 / betainc a b x - 1, ?_, V0, by field_simp; ring, ?_⟩
  · rw [show X * √(1 / uc a b) * (1 / √(2 * Real.pi)) / f2T a b x 26 / betainc a b x - 1 =
      -(betainc a b x - X * √(1 / uc a b) * (1 / √(2 * Real.pi)) / f2T a b x 26) / betainc a b x by field_simp; ring, abs_div, abs_neg, abs_of_pos V0, div_le_iff₀ V0]
    exact t
  · refine (inc_mono a0 b0 H.x0 (x0 := a / (a + b)) ?_ ?_).trans (mean_le H.a8 H.b8)
    · rw [le_div_iff₀ (by linarith)]; unfold f2L at L0; linarith
    · rw [div_lt_one (by linarith)]; linarith

/-- **The row of fraction 2.** -/
theorem frRow_ok (β : Bool) (h : F2P c r a b x w s σ m) (hE : Da (16 / 100 / 2 ^ 53) E (lPhi a b ((a + b) * x - a))) (h0 : 0 ≤ lPhi a b ((a + b) * x - a))
    (h1 : lPhi a b ((a + b) * x - a) ≤ 1250) (fd : Fin64 dl) (hd : |val dl - lg a b| ≤ 34 / 100 / 2 ^ 53) (hl : |lg a b| ≤ 1 / 28)
    (hs : Dw 16 sg √(1 / uc a b)) (S1 : √(1 / uc a b) ≤ 2 ^ 520) (S2 : √(1 / uc a b) * σ ≤ 2) :
    ∃ K : ℤ, ((frRow β E dl sg c.is (f2Q β c r (f2DL β c).1 (f2DL β c).2)).2.toNat : ℤ) = K + 2048 ∧ -1811 ≤ K ∧ K ≤ 2 ∧
      betainc a b x ≤ (if a ≤ b then 55 / 100 else 1 / 2 + 1 / 2 ^ 20) ∧
      Da ((f2V a b + 1545 / 1000) / 2 ^ 53 * (betainc a b x / 2 ^ K)) (frRow β E dl sg c.is (f2Q β c r (f2DL β c).1 (f2DL β c).2)).1 (betainc a b x / 2 ^ K) ∧
          betainc a b x / 2 ^ K ≤ 2 ^ 10 ∧ 1 / 2 ^ 890 ≤ betainc a b x / 2 ^ K := by
  obtain ⟨hq, q0, q1⟩ := f2Q_ok β h
  obtain ⟨τ, t0, V0, hV, V1⟩ := real h.D.H
  obtain ⟨K, k1, k2, k3, X, δ, hD, X0, X1, hX, d0⟩ := frEx_ok β (hE.mono (by norm_num)) h0 h1 fd hd hl
  refine ⟨K, k1, k2, k3, V1, ?_⟩
  clear V1 k1 k2 k3
  obtain ⟨hκ, κ0, κ1⟩ := rt2pP_ok
  obtain ⟨-, σp⟩ := h.D.sp
  have C := c_pos (a := a) (b := b) (by linarith [h.D.H.a8]) (by linarith [h.D.H.b8])
  have G0 : 1 ≤ √(1 / uc a b) := by
    rw [Real.one_le_sqrt, le_div_iff₀ C]
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) h.D.H.a8
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) h.D.H.b8
    unfold uc; linarith only [h1, h2]
  have s0 := h.D.s0
  have s1 := h.D.s1
  have fV : 0 ≤ f2V a b ∧ f2V a b ≤ 6 := by unfold f2V; split_ifs <;> norm_num
  have ds := d0.trans (add_le_add_left hE.err _)
  have eq := hq.err
  unfold frRow
  dsimp only
  unfold f2U at hq q0 q1 eq
  have T0 := f2T_pos h.D.H (i := 26) le_rfl
  generalize f2Q β c r (f2DL β c).1 (f2DL β c).2 = q at *
  generalize (frEx β E dl).1 = D at *
  have e530 : (0 : ℝ) < 1 / 2 ^ 530 := by positivity
  have fis := h.D.fis
  have vis := h.D.vis
  generalize c.is = is at *
  clear h hE hd hl
  -- the product with `is` and `1/√(2π)`
  have Gσ0 : 1 / 2 ^ 530 ≤ √(1 / uc a b) * σ := s0.trans (le_mul_of_one_le_left σp.le G0)
  have m1 := Dw.mulD' β hs fis vis (by norm_num) (Rg.of (le_trans (by norm_num) G0) (S1.trans (by norm_num)))
    (Rg.of (le_trans (by norm_num) s0) (s1.trans (by norm_num))) (Rg.of (le_trans (by norm_num) Gσ0) (S2.trans (by norm_num)))
  have g2 : 1 / 2 ^ 532 ≤ √(1 / uc a b) * σ * (1 / √(2 * Real.pi)) :=
    le_trans (by norm_num) (mul_le_mul Gσ0 κ0 (by norm_num) (e530.le.trans Gσ0))
  have g3 : √(1 / uc a b) * σ * (1 / √(2 * Real.pi)) ≤ 1 := (mul_le_mul S2 κ1 (by linarith) (by norm_num)).trans (by norm_num)
  have m2 := (Dw.mul β m1 hκ (by norm_num) (by norm_num) (Rg.of (le_trans (by norm_num) Gσ0) (S2.trans (by norm_num)))
    (Rg.of (le_trans (by norm_num) κ0) (κ1.trans (by norm_num))) (Rg.of (le_trans (by norm_num) g2) (g3.trans (by norm_num)))).1
  -- with the exponential
  have XX : X / 2 ^ K * (√(1 / uc a b) * σ * (1 / √(2 * Real.pi))) ≤ 4 := (mul_le_mul X1 g3 (by linarith) (by norm_num)).trans (by norm_num)
  have XY : 1 / 2 ^ 535 ≤ X / 2 ^ K * (√(1 / uc a b) * σ * (1 / √(2 * Real.pi))) := le_trans (by norm_num) (mul_le_mul X0 g2 (by positivity) (by linarith))
  have m3 := (Dw.mul β hD m2 (by norm_num) (by norm_num) (Rg.of (le_trans (by norm_num) X0) (X1.trans (by norm_num)))
    (Rg.of (le_trans (by norm_num) g2) (g3.trans (by norm_num))) (Rg.of (le_trans (by norm_num) XY) (XX.trans (by norm_num)))).1
  -- the quotient's own value
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = val q.1 + val q.2 := ⟨_, rfl⟩
  have sq := hq.self
  rw [← hQ] at sq eq
  have I0 : 0 < 1 / (σ * f2T a b x 26) := by linarith
  obtain ⟨I, hI⟩ : ∃ I, I = 1 / (σ * f2T a b x 26) := ⟨_, rfl⟩
  rw [← hI] at eq q0 q1 I0
  have eq2 : |Q / I - 1| ≤ f2V a b / 2 ^ 53 := by
    rw [show Q / I - 1 = (Q - I) / I by field_simp, abs_div, abs_of_pos I0, div_le_iff₀ I0]; exact eq
  have eq3 : |Q - I| ≤ 1 / 2 * I := eq.trans (mul_le_mul_of_nonneg_right (by norm_num; linarith [fV.2]) I0.le)
  have eq3' := abs_le.1 eq3
  have Q0 : 1 / 2 ^ 11 ≤ Q := by norm_num; linarith
  have Q1 : Q ≤ 64 := by linarith
  have m4 := (Dw.mul β m3 sq (by norm_num) (by norm_num) (Rg.of (le_trans (by norm_num) XY) (XX.trans (by norm_num)))
    (Rg.of (le_trans (by norm_num) Q0) (Q1.trans (by norm_num)))
    (Rg.of (le_trans (show (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 535 * (1 / 2 ^ 11) by norm_num) (mul_le_mul XY Q0 (by positivity) (by linarith)))
      ((mul_le_mul XX Q1 (by linarith) (by norm_num)).trans (by norm_num)))).1
  -- the errors together
  have two : (0 : ℝ) < 2 ^ K := by positivity
  have R : X / 2 ^ K * (√(1 / uc a b) * σ * (1 / √(2 * Real.pi))) * Q = betainc a b x / 2 ^ K * ((1 + δ) * (Q / I) * (1 + τ)) := by
    rw [show betainc a b x / 2 ^ K * ((1 + δ) * (Q / I) * (1 + τ)) = betainc a b x * (1 + τ) * ((1 + δ) * (Q / I) / 2 ^ K) by ring, ← hV, hX, hI]
    field_simp
  have n1 := near1 (near1 (p := 1 + δ) (α := 16 / 100 / 2 ^ 53 + 3801 / 10000 / 2 ^ 53) (by rw [add_sub_cancel_left]; exact ds) eq2) (q := 1 + τ) (β := 1 / 2 ^ 53)
      (by rw [add_sub_cancel_left]; exact t0)
  have V2 : 0 < betainc a b x / 2 ^ K := div_pos V0 two
  have m5 := mul_le_mul XX Q1 (by linarith) (by norm_num)
  have m6 : 1 / 2 ^ 535 * (1 / 2 ^ 11) ≤ X / 2 ^ K * (√(1 / uc a b) * σ * (1 / √(2 * Real.pi))) * Q := mul_le_mul XY Q0 (by positivity) (le_trans (by positivity) XY)
  rw [R] at m4 m5 m6
  generalize betainc a b x / 2 ^ K = V at *
  generalize (1 + δ) * (Q / I) * (1 + τ) = ρ at *
  have fV2 := fV.2
  have fV0 := fV.1
  have n2 : |ρ - 1| ≤ (f2V a b + 15402 / 10000) / 2 ^ 53 := by
    refine n1.trans ?_
    norm_num; linarith
  have n3 : |V * ρ - V| ≤ (f2V a b + 15402 / 10000) / 2 ^ 53 * V := by
    rw [show V * ρ - V = (ρ - 1) * V by ring, abs_mul, abs_of_pos V2]; exact mul_le_mul_of_nonneg_right n2 V2.le
  refine ⟨(Da.to m4 n3).mono ?_, ?_, ?_⟩
  rotate_left
  · have : 1 / 2 ≤ ρ := by have := (abs_le.1 n2).1; norm_num at this ⊢; linarith
    have := mul_le_mul_of_nonneg_left this V2.le
    norm_num at m5 ⊢; linarith
  · have : ρ ≤ 2 := by have := (abs_le.1 n2).2; norm_num at this ⊢; linarith
    have := mul_le_mul_of_nonneg_left this V2.le
    linarith only [this, m6, (by norm_num : (2 : ℝ) * (1 / 2 ^ 890) ≤ 1 / 2 ^ 535 * (1 / 2 ^ 11))]
  have n4 : |V * ρ| ≤ 2 * V := by
    rw [abs_mul, abs_of_pos V2, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ V2.le
    have := T n2 (le_of_eq (abs_one)); rw [sub_add_cancel] at this
    refine this.trans ?_
    norm_num; linarith
  generalize |V * ρ| = z at *
  norm_num; linarith

end Mathri.Special.BetaincReg.F64
