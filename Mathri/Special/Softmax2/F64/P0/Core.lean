/-
The result of the binary64 `softmax2` from `X ≈ D/log 2`, `D = m - M ≤ 0` (`core_spec`). With `E = e^D`,
the kernel's `(Rh + Rl)·2^K` is `2^λ·E` within `2^-67` relative (`λ = 128` after the shift, else 0). So
the quotient is one rounding of a value within `2^-58` of `1/(1 + E)`, or of
`σ = 2^(λ-K)·E/(1 + E)` (`quo_spec`, `quo_near`), and `σ` times `2^(K-λ)` is within one ulp of
`E/(1 + E)` (`scale_round`).
-/
module

public import Mathri.Special.Softmax2.F64.P0.Fn
import Mathri.Special.Softmax2.F64.P0.Quo
import Mathri.Special.Softmax2.F64.P0.Scale
import Mathri.Special.Softmax2.F64.P0.Fin
import Mathri.Exp2.F64.Dd.NoFma.Spec
public import Mathri.Exp2.F64.Kernel
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Special.Softmax2.F64

open Mathri.F64 Mathri.Exp2 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^(z + ε)` against `2^z`. -/
private theorem rpow_near {z ε : ℝ} (h : |ε| ≤ 1 / 2 ^ 69) :
    |(2 : ℝ) ^ (z + ε) - 2 ^ z| ≤ (2 : ℝ) ^ z / 2 ^ 68 := by
  have p : (0 : ℝ) < 2 ^ z := Real.rpow_pos_of_pos (by norm_num) z
  have L0 := Mathri.Real.log2_pos
  have L1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have h1 : |ε * Real.log 2| ≤ 1 / 2 ^ 69 := by
    rw [abs_mul, abs_of_pos L0]
    calc |ε| * Real.log 2 ≤ 1 / 2 ^ 69 * 1 := mul_le_mul h L1 L0.le (by positivity)
      _ = 1 / 2 ^ 69 := mul_one _
  have h2 := Real.abs_exp_sub_one_le (h1.trans (by norm_num))
  rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ z * 2 ^ ε - 2 ^ z = 2 ^ z * (2 ^ ε - 1) by ring,
    abs_mul, abs_of_pos p, Mathri.Real.two_rpow_eq ε]
  have h3 : |Real.exp (ε * Real.log 2) - 1| ≤ 1 / 2 ^ 68 := by
    refine h2.trans ?_
    rw [show (1 : ℝ) / 2 ^ 68 = 2 * (1 / 2 ^ 69) by norm_num]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have := mul_le_mul_of_nonneg_left h3 p.le
  rwa [mul_one_div] at this

/-- The shift of `Xh`, exact. -/
private theorem shift_spec {Xh : Binary64} (fX : Fin64 Xh) (h1 : -1090 ≤ val Xh) (h2 : val Xh < -1000) :
    Fin64 (Xh + d64 w128) ∧ val (Xh + d64 w128) = val Xh + 128 := by
  obtain ⟨f, v⟩ := of_decodes (w := w128) (q := 128) (by decide +kernel)
  push_cast at v
  have v' : val (d64 w128) = 128 := v
  have hb : |val Xh + val (d64 w128)| ≤ 1000 := by
    rw [v', abs_le]; constructor <;> linarith only [h1, h2]
  have fs := add_fin fX f (big64 (hb.trans (by norm_num)))
  refine ⟨fs, ?_⟩
  rw [add_exact fs, v']
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fX) 9 (by
    rw [abs_of_neg (by linarith only [h2])]
    exact le_trans (by norm_num : (2 : ℝ) ^ (9 : ℤ) ≤ 1000) (by linarith only [h2]))
  rw [show (9 : ℤ) - 52 = -43 by norm_num] at hn
  have p43 : (2 : ℝ) ^ (-43 : ℤ) * 2 ^ 43 = 1 := by norm_num
  have e : val Xh + val (d64 w128) = ((n + 2 ^ 50 : ℤ) : ℝ) * 2 ^ (-43 : ℤ) := by
    rw [hn, v']; push_cast; norm_num; ring
  rw [e]
  refine onGrid_of_int _ _ ?_ (by norm_num)
  rw [e, abs_mul, abs_of_pos (two_zpow_pos _)] at hb
  have : |((n + 2 ^ 50 : ℤ) : ℝ)| < 2 ^ 53 := by
    have h3 := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2 ^ 43)
    rw [mul_assoc, p43, mul_one] at h3
    exact h3.trans_lt (by norm_num)
  exact_mod_cast this

/-- `E/(1 + E)`: the quotient of `a + b = 2^(λ-K)·E` by `1 + E`, times `2^K` and `2^-λ`. -/
private theorem scaled_spec {a b s sl sc c : Binary64} {K : ℤ} {lam : ℕ} {L v : ℝ} (fR : Fin64 a)
    (fr : Fin64 b) (f1 : Fin64 s) (f2 : Fin64 sl) (hR1 : 1 / 2 ≤ val a) (hR2 : val a ≤ 2)
    (hr : |val b| ≤ val a / 2 ^ 50) (s1 : 1 ≤ val s) (s2 : val s ≤ 21 / 10)
    (s3 : |val sl| ≤ 1 / 2 ^ 46) (hS : |val s + val sl - (1 + v)| ≤ 1 / 2 ^ 62) (pE : 0 < v)
    (E1 : v ≤ 1) (hL : L = 2 ^ lam) (hGK : |(val a + val b) * 2 ^ K - L * v| ≤ L * v / 2 ^ 67)
    (k1 : 49 / 100 * (2 : ℝ) ^ K ≤ (val a + val b) * 2 ^ K)
    (k2 : (val a + val b) * 2 ^ K ≤ 201 / 100 * (2 : ℝ) ^ K) (hK5 : (2 : ℝ) ^ K ≤ 5) (hKi : K ≤ 5)
    (hKlo : (2 : ℝ) ^ (-1010 : ℤ) ≤ 2 ^ K) (fs : Fin64 sc) (vs : val sc = 2 ^ K) (fc : Fin64 c)
    (vc : val c = 2 ^ (-(lam : ℤ))) :
    Fin64 (quo a b s sl * sc * c) ∧
      |val (quo a b s sl * sc * c) - v / (1 + v)| ≤ ulp (v / (1 + v)) := by
  have p := two_zpow_pos K
  have pLv : 0 < L * v := mul_pos (by rw [hL]; positivity) pE
  have E0 : 0 < 1 + v := by linarith only [pE]
  obtain ⟨g1, g2⟩ := abs_le.1 hGK
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 := by
    rw [show (1 : ℝ) / 8 = 2 ^ (-3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1010 : ℤ) / 8 := by
    rw [show (2 : ℝ) ^ (-1010 : ℤ) / 8 = 2 ^ (-1013 : ℤ) by
      rw [show (-1010 : ℤ) = 3 + -1013 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have n3 : (2 : ℝ) ^ (-1010 : ℤ) / 8 ≤ 1 / 8 * 2 ^ K := by
    generalize (2 : ℝ) ^ (-1010 : ℤ) = B at hKlo ⊢
    linarith only [hKlo]
  obtain ⟨f, z, hz, hzq⟩ := quo_spec fR fr f1 f2 hR1 hR2
    (hr.trans (by linarith only [hR2])) s1 s2 s3
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = L * v / 2 ^ K := ⟨_, rfl⟩
  have hgK : g * 2 ^ K = L * v := by rw [hg]; field_simp
  have hg1 : 48 / 100 ≤ g := by
    rw [hg, le_div_iff₀ p]; linarith only [k1, g2, pLv]
  have hg2 : g ≤ 21 / 10 := by
    rw [hg, div_le_iff₀ p]; linarith only [k2, g1, pLv]
  have hGg : |val a + val b - g| ≤ 1 / 2 ^ 61 := by
    have e : |val a + val b - g| * 2 ^ K ≤ g / 2 ^ 67 * 2 ^ K := by
      rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, hgK, div_mul_eq_mul_div, hgK]
      exact hGK
    have := le_of_mul_le_mul_right e p
    linarith only [this, hg2]
  have q := quo_near hGg (by linarith only [hg1]) hg2 hS pE.le
  have hσ : 1 / 5 ≤ g / (1 + v) := by
    rw [le_div_iff₀ E0]; linarith only [hg1, E1]
  have hσ2 : g / (1 + v) ≤ 21 / 10 := by
    rw [div_le_iff₀ E0]; linarith only [hg2, pE]
  have tri := abs_sub_le z ((val a + val b) / (val s + val sl)) (g / (1 + v))
  have hzσ : |z - g / (1 + v)| ≤ 1 / 2 ^ 58 := by linarith only [tri, hzq, q]
  obtain ⟨z1, z2⟩ := abs_le.1 hzσ
  have R1 : 1 / 8 ≤ val (quo a b s sl) := by
    rw [hz]
    have g3 : OnGrid (1 / 8) := by have := onGrid_pow 3 (by norm_num); norm_num at this; exact this
    exact rn_ge g3 (by linarith only [z1, hσ])
  have R2 : val (quo a b s sl) ≤ 4 := by
    rw [hz]
    have g3 : OnGrid 4 := by simpa using onGrid_int 4 (by norm_num)
    exact rn_le g3 (by linarith only [z2, hσ2])
  have Rp : 0 < val (quo a b s sl) := by linarith only [R1]
  have R3 : 1 / 8 * (2 : ℝ) ^ K ≤ val (quo a b s sl) * 2 ^ K :=
    mul_le_mul_of_nonneg_right R1 p.le
  have R4 : val (quo a b s sl) * 2 ^ K ≤ 4 * 2 ^ K := mul_le_mul_of_nonneg_right R2 p.le
  have Rq := mul_pos Rp p
  obtain ⟨f5, v5⟩ := mul_pow_exact f fs vs (by rw [abs_of_pos Rp]; exact n1.trans R1)
    (by rw [abs_of_pos Rq]; exact (n2.trans n3).trans R3)
    (by rw [abs_of_pos Rq]
        exact (by linarith only [R4, hK5] : _ ≤ (32 : ℝ)).trans (by norm_num))
  have hc1 : (2 : ℝ) ^ (-(lam : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hc0 := two_zpow_pos (-(lam : ℤ))
  have f6 : Fin64 (quo a b s sl * sc * c) := by
    refine mul_fin f5 fc (big64 ?_)
    rw [v5, vc, abs_of_pos (mul_pos Rq hc0)]
    have := mul_le_mul_of_nonneg_left hc1 Rq.le
    exact (by linarith only [this, R4, hK5] : _ ≤ (32 : ℝ)).trans (by norm_num)
  refine ⟨f6, ?_⟩
  have ek : (2 : ℝ) ^ (K - lam) = 2 ^ K * 2 ^ (-(lam : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
  have hL' : L * 2 ^ (-(lam : ℤ)) = 1 := by
    rw [hL, zpow_neg, zpow_natCast]; exact mul_inv_cancel₀ (by positivity)
  have hs : v / (1 + v) = g / (1 + v) * 2 ^ (K - lam) := by
    have : g * 2 ^ K * 2 ^ (-(lam : ℤ)) = v := by
      rw [hgK, mul_assoc, mul_comm v, ← mul_assoc, hL', one_mul]
    rw [ek, div_mul_eq_mul_div, ← mul_assoc, this]
  rw [hs, mul_val f6, v5, vc, mul_assoc, ← ek, hz]
  exact scale_round (by omega) hσ hzσ

/-- **The core**, from `X ≈ D/log 2`. -/
theorem core_spec {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {Xh Xl : Binary64} (fX : Fin64 Xh) (fx : Fin64 Xl) (h1 : -1090 ≤ val Xh)
    (h2 : val Xh ≤ 0) (hx : |val Xl| ≤ |val Xh| / 2 ^ 52) (hx' : |val Xl| ≤ 700 / 2 ^ 52) {D : ℝ}
    (hD : D ≤ 0) (hX : |val Xh + val Xl - D / Real.log 2| ≤ 1 / 2 ^ 69) (sw : Bool) :
    Fin64 (core E Q Xh Xl sw) ∧
      |val (core E Q Xh Xl sw) - (if sw then Real.exp D / (1 + Real.exp D) else 1 / (1 + Real.exp D))| ≤
        ulp (if sw then Real.exp D / (1 + Real.exp D) else 1 / (1 + Real.exp D)) := by
  obtain ⟨fw, vw⟩ := of_decodes (w := wm1000) (q := -1000) (by decide +kernel)
  push_cast at vw
  have vw' : val (d64 wm1000) = -1000 := vw
  obtain ⟨x1, x2⟩ := abs_le.1 hx'
  have x3 : (700 : ℝ) / 2 ^ 52 ≤ 1 / 100 := by norm_num
  -- the kernel's argument and `L = 2^λ`
  obtain ⟨X', lam, hlam, hX', fX', a1, a2, a3, a4, a5⟩ : ∃ (X' : Binary64) (lam : ℕ),
      lam = (if decide (Xh < d64 wm1000) then 128 else 0) ∧
      X' = (if decide (Xh < d64 wm1000) then Xh + d64 w128 else Xh) ∧ Fin64 X' ∧
      -1000 ≤ val X' ∧ val X' ≤ 0 ∧ |val Xl| ≤ |val X'| / 2 ^ 52 ∧ val X' = val Xh + lam ∧
      (decide (Xh < d64 wm1000) = true → val Xh < -1000) := by
    by_cases h : Xh < d64 wm1000
    · have h' := (lt_iff fX fw).1 h
      rw [vw'] at h'
      obtain ⟨f, v⟩ := shift_spec fX h1 h'
      refine ⟨_, _, rfl, rfl, ?_⟩
      simp only [h, decide_true, ite_true]
      refine ⟨f, by rw [v]; linarith only [h1], by rw [v]; linarith only [h'], ?_, by rw [v]; norm_num,
        fun _ => h'⟩
      rw [v, abs_of_neg (show val Xh + 128 < 0 by linarith only [h'])]
      linarith only [hx', h']
    · have h' := not_lt.1 (fun k => h ((lt_iff fX fw).2 k))
      rw [vw'] at h'
      refine ⟨_, _, rfl, rfl, ?_⟩
      simp only [h, decide_false, Bool.false_eq_true, ite_false]
      exact ⟨fX, h', h2, hx, by norm_num, fun k => k.elim⟩
  obtain ⟨K, hK, fR, fr, hR1, hR2, hr, he⟩ := ddExp2N_spec hE hQ fX' fx (by linarith only [a1])
    (by linarith only [a2]) a3
  have hcore : core E Q Xh Xl sw = fin (ddExp2N E Q X' Xl).1 (ddExp2N E Q X' Xl).2.1
      (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 wOne64)) +
        (((ddExp2N E Q X' Xl).2.2 >>> 12) <<< 52)).toNat) (decide (Xh < d64 wm1000)) sw := by
    rw [hX']; rfl
  rw [hcore, hK]
  generalize ddExp2N E Q X' Xl = r at *
  -- `W = 2^λ·e^D` nearly
  have hW := rpow_near (z := D / Real.log 2) hX
  rw [add_sub_cancel, ← Mathri.Real.exp_eq_two_rpow] at hW
  have pE := Real.exp_pos D
  have E1 : Real.exp D ≤ 1 := Real.exp_le_one_iff.2 hD
  have hEsh : decide (Xh < d64 wm1000) = true → Real.exp D ≤ 1 / 2 ^ 64 := fun h => by
    have h' := a5 h
    rw [Mathri.Real.exp_eq_two_rpow]
    have : D / Real.log 2 ≤ -64 := by
      have := (abs_le.1 hX).1
      have w : (1 : ℝ) / 2 ^ 69 ≤ 1 := by norm_num
      linarith only [this, h', x2, x3, w]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) this).trans (le_of_eq ?_)
    rw [show (-64 : ℝ) = ((-64 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  set v := Real.exp D
  have hWe : (2 : ℝ) ^ (val X' + val Xl) = 2 ^ lam * (2 : ℝ) ^ (val Xh + val Xl) := by
    rw [a4, show val Xh + (lam : ℝ) + val Xl = (lam : ℝ) + (val Xh + val Xl) by ring,
      Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hWlo : (2 : ℝ) ^ (-1001 : ℤ) ≤ (2 : ℝ) ^ (val X' + val Xl) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [a1, x1, x3])
  have hWhi : (2 : ℝ) ^ (val X' + val Xl) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith only [a2, x2, x3] : val X' + val Xl ≤ 1)
    rwa [Real.rpow_one] at this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 ^ lam := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  rw [← hL] at hWe
  generalize (2 : ℝ) ^ (val Xh + val Xl) = W0 at hW hWe
  have hW' : |(2 : ℝ) ^ (val X' + val Xl) - L * v| ≤ L * v / 2 ^ 68 := by
    rw [hWe, ← mul_sub, abs_mul, abs_of_pos L0, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hW L0.le
  generalize (2 : ℝ) ^ (val X' + val Xl) = W at he hWlo hWhi hW'
  have p := two_zpow_pos K
  have pLv := mul_pos L0 pE
  obtain ⟨w1, w2⟩ := abs_le.1 hW'
  obtain ⟨w3, w4⟩ := abs_le.1 he
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have W0' : 0 < W := by linarith only [w1, pLv]
  have hGK : |(val r.1 + val r.2.1) * 2 ^ K - L * v| ≤ L * v / 2 ^ 67 := by
    rw [abs_le]; constructor <;> linarith only [w1, w2, w3, w4, pLv]
  obtain ⟨g1, g2⟩ := abs_le.1 hGK
  -- the size of `2^K`
  have k1 : 49 / 100 * (2 : ℝ) ^ K ≤ (val r.1 + val r.2.1) * 2 ^ K :=
    mul_le_mul_of_nonneg_right (by linarith only [r1, hR1]) p.le
  have k2 : (val r.1 + val r.2.1) * 2 ^ K ≤ 201 / 100 * (2 : ℝ) ^ K :=
    mul_le_mul_of_nonneg_right (by linarith only [r2, hR2]) p.le
  have hK5 : (2 : ℝ) ^ K ≤ 5 := by linarith only [k1, w4, hWhi, W0']
  have hKi : K ≤ 5 := by
    by_contra hc
    have : (2 : ℝ) ^ (5 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, hK5]
  have hKlo : (2 : ℝ) ^ (-1010 : ℤ) ≤ 2 ^ K := by
    have e : (2 : ℝ) ^ (-1001 : ℤ) = 512 * 2 ^ (-1010 : ℤ) := by
      rw [show (-1001 : ℤ) = 9 + -1010 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have q := two_zpow_pos (-1010)
    rw [e] at hWlo
    generalize (2 : ℝ) ^ (-1010 : ℤ) = B at *
    linarith only [k2, w3, hWlo, W0', q]
  -- the scale
  obtain ⟨fo, vo⟩ := wOne64_spec
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 := by
    rw [show (1 : ℝ) / 8 = 2 ^ (-3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1010 : ℤ) / 8 := by
    rw [show (2 : ℝ) ^ (-1010 : ℤ) / 8 = 2 ^ (-1013 : ℤ) by
      rw [show (-1010 : ℤ) = 3 + -1013 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have n3 : (2 : ℝ) ^ (-1010 : ℤ) / 8 ≤ 1 / 8 * 2 ^ K := by
    generalize (2 : ℝ) ^ (-1010 : ℤ) = B at hKlo ⊢
    linarith only [hKlo]
  have n4 : (2 : ℝ) ^ (-1010 : ℤ) / 8 ≤ 2 ^ (-1010 : ℤ) := by
    linarith only [two_zpow_pos (-1010)]
  have hmax : (32 : ℝ) < 2 ^ (1024 : ℤ) := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℤ) by norm_num]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fs, vs⟩ := scale_word fo K (by rw [vo]; exact n1.trans (by norm_num))
    (by rw [vo, one_mul]; exact (n2.trans n4).trans hKlo)
    (by rw [vo, one_mul]; exact (hK5.trans (by norm_num)).trans_lt hmax)
  rw [vo, one_mul] at vs
  generalize (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 wOne64)) +
    BitVec.ofInt 64 (K * 2 ^ 52)).toNat : Binary64) = sc at fs vs ⊢
  have hsf : decide (Xh < d64 wm1000) = false → |(val r.1 + val r.2.1) * 2 ^ K - v| ≤ 1 / 2 ^ 64 := by
    intro h
    have : L = 1 := by rw [hL, hlam, h]; norm_num
    rw [this, one_mul] at hGK
    linarith only [hGK, E1]
  obtain ⟨s, sl, f1, f2, s1, s2, s3, hS, hfin⟩ := fin_spec fR fr fs vs hR1 hr hKlo pE.le E1 hsf hEsh
  rw [hfin sw]
  have E0 : 0 < 1 + v := by linarith only [pE]
  cases sw
  · -- `1/(1 + E)`
    obtain ⟨z0, zv⟩ := zero64_spec
    have zv' : val (d64 0) = 0 := zv
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨f, z, hz, hzq⟩ := quo_spec (nh := d64 wOne64) (nl := d64 0) fo z0 f1 f2
      (by rw [vo]; norm_num) (by rw [vo]; norm_num) (by rw [zv', abs_zero]; positivity) s1 s2 s3
    refine ⟨f, ?_⟩
    rw [vo, zv', add_zero] at hzq
    have q := quo_near (G := 1) (g := 1) (by norm_num) (by norm_num) (by norm_num) hS pE.le
    have hσ : 1 / 2 ≤ 1 / (1 + v) := by
      rw [div_le_div_iff₀ (by norm_num) E0]; linarith only [E1]
    have hu := ulp_ge (1 / (1 + v))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num,
      abs_of_pos (by linarith only [hσ] : 0 < 1 / (1 + v))] at hu
    have tri := abs_sub_le z (1 / (val s + val sl)) (1 / (1 + v))
    rw [hz]
    exact faithful (by linarith only [tri, hzq, q, hu, hσ])
  · -- `E/(1 + E)`, scaled
    simp only [ite_true]
    -- the last factor, `2^-λ`
    obtain ⟨c, hc, fc, vc⟩ : ∃ c : Binary64,
        c = (if decide (Xh < d64 wm1000) then d64 wP128 else d64 wOne64) ∧ Fin64 c ∧
          val c = 2 ^ (-(lam : ℤ)) := by
      refine ⟨_, rfl, ?_⟩
      rw [hlam]
      cases decide (Xh < d64 wm1000)
      · simp only [Bool.false_eq_true, ite_false]
        exact ⟨fo, by rw [vo]; norm_num⟩
      · simp only [ite_true]
        obtain ⟨fp, vp⟩ := of_decodes (w := wP128) (q := 1 / 2 ^ 128) (by decide +kernel)
        push_cast at vp
        exact ⟨fp, by rw [show val (d64 wP128) = _ from vp]; norm_num⟩
    rw [← hc]
    exact scaled_spec fR fr f1 f2 hR1 hR2 hr s1 s2 s3 hS pE E1 hL hGK k1 k2 hK5 hKi hKlo fs vs fc vc

end Mathri.Special.Softmax2.F64
