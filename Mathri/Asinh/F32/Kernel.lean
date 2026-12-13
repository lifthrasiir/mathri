/-
The error of the binary64 kernel `L(u) ≈ log(1 + u)` (`Mathri.Asinh.lpF`) of the binary32 `asinh`
family: within `8·2^-53` of `log(1 + u)`, relatively, for `2^-200 ≤ u ≤ 2^130` (`lpF_spec`), and
exactly `0` at `u = 0` (`lpF_zero`).

`vh = RN(1 + u)` is at least `1` and at most `1 + 2u`. For `u ≤ 2^52`, `vh - 1` and
`u - (vh - 1) = 1 + u - vh` are exact, so `q = RN(D)` with `D = (1 + u - vh)/vh`, and
`log(1 + u) = log vh + log(1 + D)` with `|D| ≤ 2^-53·(1 + 2^-50)` (`lpA`). Above `2^52`,
`log(1 + u) > 36` while `q` and `log(1 + u) - log vh` are within `3·2^-53` together (`lpB`).
The rest is `lp_real`.
-/
module

public import Mathri.Asinh.F32.Fn
public import Mathri.Asinh.F32.Err
public import Mathri.Log2.F64.Spec
public import Mathri.Log2.F64.P0.NoFma.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Sin Mathri.Exp2 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `u = 2^-53` as a numeral. -/
local notation "uN" => (1 / 9007199254740992 : ℝ)

/-- `L2 = RN(log 2)`, the word `0x3fe62e42fefa39ef`. -/
local notation "L2c" => (6243314768165359 / 9007199254740992 : ℝ)

/-! ## Real facts -/

/-- `|log a - log b| ≤ e` when `a - b` is within `e` relatively to both. -/
theorem abs_log_sub_le {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : |a - b| ≤ e * a)
    (h2 : |a - b| ≤ e * b) : |Real.log a - Real.log b| ≤ e := by
  have k1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have k2 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at k1
  rw [Real.log_div hb.ne' ha.ne'] at k2
  have e1 : a / b - 1 ≤ e := by
    rw [div_sub_one hb.ne', div_le_iff₀ hb]; exact (le_abs_self _).trans h2
  have e2 : b / a - 1 ≤ e := by
    rw [div_sub_one ha.ne', div_le_iff₀ ha, abs_sub_comm] at *
    exact (le_abs_self _).trans h1
  rw [abs_le]; constructor <;> linarith only [k1, k2, e1, e2]

/-- `log(1 + D)` to second order. -/
private theorem log1p_quad {D : ℝ} (h : |D| ≤ 1 / 2) :
    |Real.log (1 + D) - D| ≤ D ^ 2 / 2 + 2 * |D| ^ 3 := by
  have k := Real.abs_log_sub_add_sum_range_le (x := -D) (by rw [abs_neg]; linarith only [h]) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at k
  norm_num at k
  have hD := abs_nonneg D
  have h3 : |D| ^ 3 / (1 - |D|) ≤ 2 * |D| ^ 3 := by
    rw [div_le_iff₀ (by linarith only [h])]
    have := pow_nonneg hD 3
    nlinarith only [this, h]
  have e : Real.log (1 + D) - D = (-D + D ^ 2 / 2 + Real.log (1 + D)) - D ^ 2 / 2 := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ D ^ 2 / 2)]
  linarith only [k, h3]

/-- `log(1 + U) ≥ U/(1 + U)`. -/
theorem log1p_ge {U : ℝ} (hU : 0 ≤ U) : U ≤ (1 + U) * Real.log (1 + U) := by
  have := Real.one_sub_inv_le_log_of_pos (x := 1 + U) (by linarith only [hU])
  have e : 1 - (1 + U)⁻¹ = U / (1 + U) := by field_simp; ring
  rw [e, div_le_iff₀ (by linarith only [hU])] at this
  linarith only [this]

/-- `log V ≤ 2·log(1 + U)` for `V ≤ 1 + 2U`. -/
private theorem log_le_two_log1p {U V : ℝ} (hU : 0 ≤ U) (hV : 0 < V) (h : V ≤ 1 + 2 * U) :
    Real.log V ≤ 2 * Real.log (1 + U) := by
  have e := Real.log_pow (1 + U) 2
  push_cast at e
  rw [← e]
  exact Real.log_le_log hV (by nlinarith only [h, hU])

/-- `V - 1` is a binary64 value for a binary64 `1 ≤ V < 2^53`. -/
private theorem sub_one_onGrid {V : ℝ} (hV : OnGrid V) (h1 : 1 ≤ V) (h2 : V < 2 ^ 53) :
    OnGrid (V - 1) := by
  obtain ⟨E, hE1, hE2⟩ := exists_binade (show V ≠ 0 by linarith only [h1])
  rw [abs_of_pos (by linarith only [h1])] at hE1 hE2
  have hE0 : 0 ≤ E := by
    by_contra h
    have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show E + 1 ≤ 0 by omega)
    rw [zpow_zero] at this; linarith only [this, hE2, h1]
  have hE52 : E ≤ 52 := by
    by_contra h
    have : (2 : ℝ) ^ (53 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hE1, h2]
  obtain ⟨n, hn⟩ := exists_int_of_le hV E (by rw [abs_of_pos (by linarith only [h1])]; exact hE1)
  have hk : (2 : ℝ) ^ (E - 52) * 2 ^ (52 - E).toNat = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
      show E - 52 + (((52 - E).toNat : ℕ) : ℤ) = 0 by omega, zpow_zero]
  have hv : V - 1 = ((n - 2 ^ (52 - E).toNat : ℤ) : ℝ) * 2 ^ (E - 52) := by
    push_cast; rw [hn, sub_mul, mul_comm ((2 : ℝ) ^ (52 - E).toNat), hk]
  rw [hv]
  refine onGrid_of_int _ _ ?_ (by omega)
  have hp := two_zpow_pos (E - 52)
  have ha : |V - 1| = |((n - 2 ^ (52 - E).toNat : ℤ) : ℝ)| * 2 ^ (E - 52) := by
    rw [hv, abs_mul, abs_of_pos hp]
  have h53 : (2 : ℝ) ^ 53 * 2 ^ (E - 52) = 2 ^ (E + 1) := by
    rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; ring
  have hlt : |((n - 2 ^ (52 - E).toNat : ℤ) : ℝ)| * 2 ^ (E - 52) < 2 ^ 53 * 2 ^ (E - 52) := by
    rw [← ha, h53, abs_of_nonneg (by linarith only [h1])]; linarith only [hE2]
  have := lt_of_mul_lt_mul_right hlt hp.le
  rw [← Int.cast_abs] at this; exact_mod_cast this

/-- `1 + U - V` within `2^-53·(1 + 2^-50)` of both `1 + U` and `V`. -/
private theorem lp_rel {U V : ℝ} (hU : 0 ≤ U)
    (h2 : |V - (1 + U)| ≤ uN * (1 + U) + 1 / 2 ^ 200) :
    |1 + U - V| ≤ uN * (1 + 1 / 2 ^ 50) * (1 + U) ∧ |1 + U - V| ≤ uN * (1 + 1 / 2 ^ 50) * V := by
  rw [abs_sub_comm] at h2
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  constructor <;> linarith only [h2, a1, a2, hU]

/-- `log 2 > 0.6931` and `|L2 - log 2| ≤ 2^-55`. -/
private theorem ln2_near : 6931 / 10000 ≤ Real.log 2 ∧ |L2c - Real.log 2| ≤ 1 / 2 ^ 55 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have c1 : (6931 / 10000 : ℝ) ≤ ((Mathri.Real.ln2Lo : ℚ) : ℝ) := by
    unfold Mathri.Real.ln2Lo; norm_num
  have c2 : ((Mathri.Real.ln2Hi : ℚ) : ℝ) - 1 / 2 ^ 55 ≤ L2c := by
    unfold Mathri.Real.ln2Hi; norm_num
  have c3 : L2c ≤ ((Mathri.Real.ln2Lo : ℚ) : ℝ) + 1 / 2 ^ 55 := by
    unfold Mathri.Real.ln2Lo; norm_num
  refine ⟨by linarith only [c1, h1], ?_⟩
  rw [abs_le]; constructor <;> linarith only [h1, h2, c2, c3]

/-- `Y = log2 V` against `G = log V`. -/
theorem lp_Y {V : ℝ} (hV : 1 ≤ V) :
    0 ≤ Real.logb 2 V ∧ Real.logb 2 V * (6931 / 10000) ≤ Real.log V ∧
      |Real.logb 2 V * L2c - Real.log V| ≤ Real.logb 2 V / 2 ^ 55 := by
  obtain ⟨l1, l2⟩ := ln2_near
  have hY0 : 0 ≤ Real.logb 2 V := Real.logb_nonneg (by norm_num) hV
  have hYG : Real.logb 2 V * Real.log 2 = Real.log V := by
    rw [Mathri.Real.logb2_eq, div_mul_cancel₀ _ Mathri.Real.log2_pos.ne']
  refine ⟨hY0, ?_, ?_⟩
  · rw [← hYG]; exact mul_le_mul_of_nonneg_left l1 hY0
  · rw [← hYG, ← mul_sub, abs_mul, abs_of_nonneg hY0]
    have := mul_le_mul_of_nonneg_left l2 hY0
    linarith only [this]

/-! ## The two cases -/

/-- **`u ≤ 2^52`**, on reals: `D = (1 + U - V)/V`. -/
private theorem lpA {U V Q : ℝ} (hU : 1 / 2 ^ 200 ≤ U) (hV : 1 ≤ V) (h1 : |V - (1 + U)| ≤ U)
    (h2 : |V - (1 + U)| ≤ uN * (1 + U) + 1 / 2 ^ 200)
    (hQ : |Q - (1 + U - V) / V| ≤ uN * |(1 + U - V) / V| + η) :
    ∃ D, |Q - D| ≤ uN * |D| + η ∧
      |Real.log (1 + U) - Real.log V - D| ≤ |D| / 2 ^ 54 + Real.log (1 + U) / 2 ^ 56 ∧
      |D| ≤ (1 + 1 / 1000) * Real.log (1 + U) ∧ |D| ≤ 1 / 2 ^ 52 := by
  have hU0 : 0 ≤ U := le_trans (by norm_num) hU
  have hV0 : 0 < V := by linarith only [hV]
  set D := (1 + U - V) / V with hD
  clear_value D
  have hDa : |D| = |1 + U - V| / V := by rw [hD, abs_div, abs_of_pos hV0]
  obtain ⟨-, r2⟩ := lp_rel hU0 h2
  have hDe : |D| ≤ uN * (1 + 1 / 2 ^ 50) := by rw [hDa, div_le_iff₀ hV0]; exact r2
  have hDU : |D| ≤ U := by
    rw [hDa]; rw [abs_sub_comm] at h1
    exact (div_le_self (abs_nonneg _) hV).trans h1
  have hF0 := log1p_ge hU0
  have hFU : Real.log (1 + U) ≤ U := by
    have := Real.log_le_sub_one_of_pos (x := 1 + U) (by linarith only [hU0]); linarith only [this]
  have hF0' : 0 ≤ Real.log (1 + U) := Real.log_nonneg (by linarith only [hU0])
  have hDF : |D| ≤ (1 + 1 / 1000) * Real.log (1 + U) := by
    rcases le_or_gt U (1 / 2 ^ 10) with hs | hs
    · have := mul_le_mul_of_nonneg_right hs hF0'
      linarith only [hDU, hF0, this, hF0']
    · have k := log1p_ge (U := 1 / 2 ^ 10) (by norm_num)
      have m := Real.log_le_log (x := 1 + 1 / 2 ^ 10) (by norm_num)
        (show 1 + 1 / 2 ^ 10 ≤ 1 + U by linarith only [hs])
      linarith only [hDe, k, m]
  obtain ⟨d1, -⟩ := abs_le.1 hDe
  have hsplit : Real.log (1 + U) - Real.log V - D = Real.log (1 + D) - D := by
    rw [sub_left_inj, sub_eq_iff_eq_add', ← Real.log_mul hV0.ne' (by linarith only [d1])]
    congr 1; rw [hD]; field_simp; ring
  have hq := log1p_quad (D := D) (by linarith only [hDe])
  have hDn := abs_nonneg D
  have p1 : D ^ 2 ≤ |D| * (uN * (1 + 1 / 2 ^ 50)) := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left hDe hDn
  have p2 : |D| ^ 3 ≤ |D| * (uN * (1 + 1 / 2 ^ 50)) ^ 2 := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDn hDe 2) hDn
  refine ⟨D, hQ, ?_, hDF, hDe.trans (by norm_num)⟩
  rw [hsplit]
  linarith only [hq, p1, p2, hDF, hDn]

/-- **`u > 2^52`**, on reals: `D = Q`, as `log(1 + U) > 36`. -/
private theorem lpB {U V T W Q : ℝ} (hU : 2 ^ 52 < U) (hV : 1 ≤ V)
    (h2 : |V - (1 + U)| ≤ uN * (1 + U) + 1 / 2 ^ 200)
    (hT : |T - (V - 1)| ≤ uN * |V - 1| + 1 / 2 ^ 200)
    (hW : |W - (U - T)| ≤ uN * |U - T| + 1 / 2 ^ 200)
    (hQ : |Q - W / V| ≤ uN * |W / V| + 1 / 2 ^ 200) :
    |Real.log (1 + U) - Real.log V - Q| ≤ |Q| / 2 ^ 54 + Real.log (1 + U) / 2 ^ 56 ∧
      |Q| ≤ (1 + 1 / 1000) * Real.log (1 + U) ∧ |Q| ≤ 3 / 2 ^ 53 := by
  have hU0 : 0 ≤ U := by linarith only [hU]
  have hV0 : 0 < V := by linarith only [hV]
  obtain ⟨r1, r2⟩ := lp_rel hU0 h2
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  have hV51 : 2 ^ 51 ≤ V := by linarith only [a1, hU]
  rw [abs_of_nonneg (by linarith only [hV] : (0 : ℝ) ≤ V - 1)] at hT
  have hUT : |U - T| ≤ (2 * uN + 1 / 2 ^ 100) * V := by
    obtain ⟨t1, t2⟩ := abs_le.1 hT
    rw [abs_le]; constructor <;> linarith only [t1, t2, a1, a2, hV51, hU]
  have hWb : |W| ≤ (2 * uN + 1 / 2 ^ 99) * V := by
    have := abs_sub_abs_le_abs_sub W (U - T)
    linarith only [this, hW, hUT, hV51]
  have hWV : |W / V| ≤ 2 * uN + 1 / 2 ^ 99 := by
    rw [abs_div, abs_of_pos hV0, div_le_iff₀ hV0]; exact hWb
  have hQb : |Q| ≤ 3 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub Q (W / V); linarith only [this, hQ, hWV]
  have hd := abs_log_sub_le (by linarith only [hU0]) hV0 r1 r2
  have hF : 36 ≤ Real.log (1 + U) := by
    have m := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 52 ≤ 1 + U by linarith only [hU])
    rw [Real.log_pow] at m; push_cast at m
    have := ln2_near.1
    linarith only [m, this]
  refine ⟨?_, by linarith only [hQb, hF], hQb⟩
  have := abs_sub (Real.log (1 + U) - Real.log V) Q
  linarith only [this, hd, hQb, hF, abs_nonneg Q]

/-! ## The operations -/

theorem one_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  push_cast at this; exact this

set_option maxRecDepth 8000 in
theorem ln2_spec : Fin64 (f64w wLn2) ∧ val (f64w wLn2) = L2c := by
  have := of_decodes (w := wLn2) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  push_cast at this; exact this

private theorem rnE (z : ℝ) : |Model.roundAt fmt z - z| ≤ uN * |z| + η := by
  have := roundAt_err z; rwa [u_eq] at this

private theorem rn_le (z : ℝ) : |Model.roundAt fmt z| ≤ 2 * |z| + 1 := by
  have k := rnE z
  have l := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
  have m : η ≤ 1 := η_le.trans (by norm_num)
  linarith only [k, l, m, abs_nonneg z]

private theorem big1023 : (2 : ℝ) ^ 140 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 140 = 2 ^ (140 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem one_onGrid : OnGrid (1 : ℝ) := by exact_mod_cast onGrid_int 1 (by norm_num)

/-- **The correction `q`**, against `vh = RN(1 + u)`. -/
private theorem lpQ {u : Binary64} (hu : Fin64 u) (hu0 : 1 / 2 ^ 200 ≤ val u) (hu1 : val u ≤ 2 ^ 130) :
    Fin64 (f64w wOne + u) ∧ 1 ≤ val (f64w wOne + u) ∧ val (f64w wOne + u) ≤ 1 + 2 * val u ∧
      Fin64 ((u - (f64w wOne + u - f64w wOne)) / (f64w wOne + u)) ∧
      ∃ D, |val ((u - (f64w wOne + u - f64w wOne)) / (f64w wOne + u)) - D| ≤ uN * |D| + η ∧
        |Real.log (1 + val u) - Real.log (val (f64w wOne + u)) - D| ≤
          |D| / 2 ^ 54 + Real.log (1 + val u) / 2 ^ 56 ∧
        |D| ≤ (1 + 1 / 1000) * Real.log (1 + val u) ∧ |D| ≤ 1 / 2 ^ 51 := by
  obtain ⟨f1, v1⟩ := one_spec
  have big := big1023
  set U := val u with hUd
  have hU0 : 0 ≤ U := le_trans (by norm_num) hu0
  have fvh : Fin64 (f64w wOne + u) := add_fin f1 hu (by
    rw [v1, abs_of_nonneg (by linarith only [hU0])]; linarith only [hu1, big])
  set vh := f64w wOne + u with hvh
  have vvh : val vh = Model.roundAt fmt (1 + U) := by rw [add_val fvh, v1]
  set V := val vh with hVd
  have h1 : |V - (1 + U)| ≤ U := by
    have := round_nearest one_onGrid (1 + U)
    rwa [← vvh, show (1 : ℝ) - (1 + U) = -U by ring, abs_neg, abs_of_nonneg hU0] at this
  have h2' := weaken_η (roundAt_err (1 + U))
  rw [← vvh, abs_of_nonneg (by linarith only [hU0] : (0 : ℝ) ≤ 1 + U)] at h2'
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  have hV1 : 1 ≤ V := by linarith only [b1]
  have hV0 : 0 < V := by linarith only [hV1]
  have ft : Fin64 (vh - f64w wOne) := sub_fin fvh f1 (by
    rw [v1, abs_of_nonneg (by linarith only [hV1])]; linarith only [b2, hu1, big])
  have vt : val (vh - f64w wOne) = Model.roundAt fmt (V - 1) := by rw [sub_val ft, v1]
  set T := val (vh - f64w wOne) with hTd
  have hT := weaken_η (roundAt_err (V - 1))
  rw [← vt] at hT
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  rw [abs_of_nonneg (by linarith only [hV1] : (0 : ℝ) ≤ V - 1)] at t1 t2
  have hUT : |U - T| ≤ 2 ^ 133 := by
    rw [abs_le]; constructor <;> linarith only [t1, t2, b1, b2, hu1, hU0]
  have fw : Fin64 (u - (vh - f64w wOne)) := sub_fin hu ft (by linarith only [hUT, big])
  have vw : val (u - (vh - f64w wOne)) = Model.roundAt fmt (U - T) := sub_val fw
  set Wv := val (u - (vh - f64w wOne)) with hWd
  have hW := weaken_η (roundAt_err (U - T))
  rw [← vw] at hW
  have hWb : |Wv| ≤ 2 ^ 135 := by
    have := rn_le (U - T); rw [← vw] at this; linarith only [this, hUT]
  have fq : Fin64 ((u - (vh - f64w wOne)) / vh) := div_fin fw fvh hV0.ne' (by
    rw [abs_div, abs_of_pos hV0, div_le_iff₀ hV0]
    have := mul_le_mul_of_nonneg_left hV1 (by positivity : (0 : ℝ) ≤ 2 ^ (1023 : ℤ))
    linarith only [this, hWb, big])
  have vq : val ((u - (vh - f64w wOne)) / vh) = Model.roundAt fmt (Wv / V) := div_val fvh fq
  set Q := val ((u - (vh - f64w wOne)) / vh) with hQd
  refine ⟨fvh, hV1, by linarith only [b2], fq, ?_⟩
  rcases le_or_gt U (2 ^ 52) with hs | hs
  · obtain ⟨a1, a2⟩ := abs_le.1 h2'
    have hV53 : V < 2 ^ 53 := by linarith only [a2, hs]
    have eT : T = V - 1 := by
      rw [vt, roundAt_of_onGrid (sub_one_onGrid (onGrid_val fvh) hV1 hV53)]
    have eW : Wv = 1 + U - V := by
      rw [vw, eT, show U - (V - 1) = 1 + U - V by ring, vvh]
      exact roundAt_of_onGrid (add_err_onGrid one_onGrid (onGrid_val hu))
    have hQ := rnE (Wv / V)
    rw [← vq, eW] at hQ
    obtain ⟨D, e1, e2, e3, e4⟩ := lpA hu0 hV1 h1 h2' hQ
    exact ⟨D, e1, e2, e3, e4.trans (by norm_num)⟩
  · have hQ := weaken_η (roundAt_err (Wv / V))
    rw [← vq] at hQ
    obtain ⟨e1, e2, e3⟩ := lpB hs hV1 h2' hT hW hQ
    refine ⟨Q, ?_, e1, e2, e3.trans (by norm_num)⟩
    rw [sub_self, abs_zero]; positivity

/-- `log(1 + u) ≥ 2^-201` for `u ≥ 2^-200`. -/
theorem log1p_tiny {U : ℝ} (hU : 1 / 2 ^ 200 ≤ U) : 1 / 2 ^ 201 ≤ Real.log (1 + U) := by
  have k := log1p_ge (U := 1 / 2 ^ 200) (by norm_num)
  have m := Real.log_le_log (x := 1 + 1 / 2 ^ 200) (by norm_num)
    (show 1 + 1 / 2 ^ 200 ≤ 1 + U by linarith only [hU])
  linarith only [k, m]

private theorem η_le1000 : η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **`L(u)`** within `8·2^-53` of `log(1 + u)`, relatively, for `2^-200 ≤ u ≤ 2^130`. -/
theorem lpF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    {u : Binary64} (hu : Fin64 u) (hu0 : 1 / 2 ^ 200 ≤ val u) (hu1 : val u ≤ 2 ^ 130) :
    Fin64 (lpF W u) ∧ |val (lpF W u) - Real.log (1 + val u)| ≤ 8 / 2 ^ 53 * Real.log (1 + val u) := by
  obtain ⟨fvh, hV1, hV2, fq, D, eq, hdD, hDF, hD1⟩ := lpQ hu hu0 hu1
  obtain ⟨fL, vL⟩ := ln2_spec
  have big := big1023
  have hU0 : 0 ≤ val u := le_trans (by norm_num) hu0
  have hF0 := log1p_tiny hu0
  have hGF := log_le_two_log1p hU0 (by linarith only [hV1]) hV2
  obtain ⟨hY0, hYG, hYL⟩ := lp_Y hV1
  have hYb := abs_logb2_le64 fvh (by linarith only [hV1])
  obtain ⟨g1, g2, k1, k2, -⟩ := l64MainB_spec (by norm_num) (by norm_num) (l64nBody_ok hI hP)
    hI.tab fvh (by linarith only [hV1])
  unfold lpF
  dsimp only
  rw [show l64nKer W = l64KerB (l64nBody W) W from rfl]
  generalize (u - (f64w wOne + u - f64w wOne)) / (f64w wOne + u) = q at fq eq ⊢
  generalize f64w wOne + u = vh at fvh hV1 hV2 hdD hGF hYG hYL hYb g1 g2 k1 k2 hY0 ⊢
  generalize l64KerB (l64nBody W) W (l64Pre vh).1 (l64Pre vh).2.1 = r at g1 g2 k1 k2 ⊢
  generalize Real.logb 2 (val vh) = Y at hY0 hYG hYL hYb k1 k2
  rw [abs_of_nonneg hY0] at k1 k2 hYb
  obtain ⟨kk1, kk2⟩ := abs_le.1 k1
  obtain ⟨l1, l2⟩ := abs_le.1 k2
  have hL0 : (0 : ℝ) < L2c := by norm_num
  -- the products
  have hH : |val r.1| * L2c ≤ 4000 := by
    have : |val r.1| ≤ 3 * Y := by rw [abs_le]; constructor <;> linarith only [kk1, kk2, l1, l2, hY0]
    linarith only [this, hYb]
  have f1 : Fin64 (r.1 * f64w wLn2) := mul_fin g1 fL (by
    rw [vL, abs_mul, abs_of_pos hL0]; linarith only [hH, big])
  have v1 : val (r.1 * f64w wLn2) = Model.roundAt fmt (val r.1 * L2c) := by rw [mul_val f1, vL]
  have hLw : |val r.2| * L2c ≤ 20 := by
    have : |val r.2| ≤ Y / 64 := by rw [abs_le]; constructor <;> linarith only [l1, l2, hY0]
    linarith only [this, hYb]
  have f2 : Fin64 (r.2 * f64w wLn2) := mul_fin g2 fL (by
    rw [vL, abs_mul, abs_of_pos hL0]; linarith only [hLw, big])
  have v2 : val (r.2 * f64w wLn2) = Model.roundAt fmt (val r.2 * L2c) := by rw [mul_val f2, vL]
  have e1 := rnE (val r.1 * L2c)
  have e2 := rnE (val r.2 * L2c)
  have b1 := rn_le (val r.1 * L2c)
  have b2 := rn_le (val r.2 * L2c)
  rw [← v1] at e1 b1
  rw [← v2] at e2 b2
  rw [abs_mul, abs_of_pos hL0] at b1 b2
  -- the sums
  have hq : |val q| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val q) D
    have m : η ≤ 1 / 2 ^ 1000 := η_le1000
    linarith only [this, eq, hD1, m]
  have f3 : Fin64 (r.2 * f64w wLn2 + q) := add_fin f2 fq (by
    linarith only [abs_add_le (val (r.2 * f64w wLn2)) (val q), b2, hLw, hq, big])
  have v3 := add_val f3
  have e3 := rnE (val (r.2 * f64w wLn2) + val q)
  have b3 := rn_le (val (r.2 * f64w wLn2) + val q)
  rw [← v3] at e3 b3
  have f4 : Fin64 (r.1 * f64w wLn2 + (r.2 * f64w wLn2 + q)) := add_fin f1 f3 (by
    linarith only [abs_add_le (val (r.1 * f64w wLn2)) (val (r.2 * f64w wLn2 + q)), b1, b2, b3,
      hH, hLw, hq, big, abs_add_le (val (r.2 * f64w wLn2)) (val q)])
  have e4 := rnE (val (r.1 * f64w wLn2) + val (r.2 * f64w wLn2 + q))
  rw [← add_val f4] at e4
  refine ⟨f4, lp_real hYG hYL (le_of_le_of_eq k1 (by ring)) (le_of_le_of_eq k2 (by ring)) e1 e2 eq
    e3 e4 (d := Real.log (1 + val u) - Real.log (val vh)) (by ring) hdD
    (by linarith only [hGF, hF0]) hDF (by linarith only [η_le1000, hF0])⟩

/-- **`L(0) = 0`**, exactly. -/
theorem lpF_zero {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    {u : Binary64} (hu : Fin64 u) (hu0 : val u = 0) : Fin64 (lpF W u) ∧ val (lpF W u) = 0 := by
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨fL, vL⟩ := ln2_spec
  have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  have fvh : Fin64 (f64w wOne + u) := add_fin f1 hu (by rw [v1, hu0]; norm_num)
  have vvh : val (f64w wOne + u) = 1 := by
    rw [add_val fvh, v1, hu0, add_zero, roundAt_of_onGrid one_onGrid]
  have ft : Fin64 (f64w wOne + u - f64w wOne) := sub_fin fvh f1 (by rw [vvh, v1]; norm_num)
  have vt : val (f64w wOne + u - f64w wOne) = 0 := by rw [sub_val ft, vvh, v1, sub_self, g0]
  have fw : Fin64 (u - (f64w wOne + u - f64w wOne)) := sub_fin hu ft (by rw [hu0, vt]; norm_num)
  have vw : val (u - (f64w wOne + u - f64w wOne)) = 0 := by rw [sub_val fw, hu0, vt, sub_self, g0]
  have fq : Fin64 ((u - (f64w wOne + u - f64w wOne)) / (f64w wOne + u)) :=
    div_fin fw fvh (by rw [vvh]; norm_num) (by rw [vw, vvh]; norm_num)
  have vq : val ((u - (f64w wOne + u - f64w wOne)) / (f64w wOne + u)) = 0 := by
    rw [div_val fvh fq, vw, vvh, zero_div, g0]
  obtain ⟨g1, g2, k1, k2, -⟩ := l64MainB_spec (by norm_num) (by norm_num) (l64nBody_ok hI hP)
    hI.tab fvh (by rw [vvh]; norm_num)
  rw [vvh, Real.logb_one, abs_zero, mul_zero] at k1 k2
  unfold lpF
  dsimp only
  rw [show l64nKer W = l64KerB (l64nBody W) W from rfl]
  generalize (u - (f64w wOne + u - f64w wOne)) / (f64w wOne + u) = q at fq vq ⊢
  generalize l64KerB (l64nBody W) W (l64Pre (f64w wOne + u)).1 (l64Pre (f64w wOne + u)).2.1 = r
    at g1 g2 k1 k2 ⊢
  have hl : val r.2 = 0 := abs_nonpos_iff.1 k2
  have hh : val r.1 = 0 := by
    have := abs_nonpos_iff.1 k1; rw [hl] at this; linarith only [this]
  have p1 : Fin64 (r.1 * f64w wLn2) := mul_fin g1 fL (by rw [hh, zero_mul]; norm_num)
  have p2 : Fin64 (r.2 * f64w wLn2) := mul_fin g2 fL (by rw [hl, zero_mul]; norm_num)
  have w1 : val (r.1 * f64w wLn2) = 0 := by rw [mul_val p1, hh, zero_mul, g0]
  have w2 : val (r.2 * f64w wLn2) = 0 := by rw [mul_val p2, hl, zero_mul, g0]
  have p3 : Fin64 (r.2 * f64w wLn2 + q) := add_fin p2 fq (by rw [w2, vq]; norm_num)
  have w3 : val (r.2 * f64w wLn2 + q) = 0 := by rw [add_val p3, w2, vq, add_zero, g0]
  have p4 : Fin64 (r.1 * f64w wLn2 + (r.2 * f64w wLn2 + q)) := add_fin p1 p3 (by
    rw [w1, w3]; norm_num)
  exact ⟨p4, by rw [add_val p4, w1, w3, add_zero, g0]⟩

end Mathri.Asinh
