/-
The reduction of the binary64 `acosh` (`Mathri.Asinh.F64.AcoshRed`) against `x + √(x² - 1)`, for
`1 + 2^-52 ≤ x ≤ 2^25`, from the real lemmas of `Mathri.Asinh.F64.AcoshRedErr`:

* `sub1_exact`: `x - 1` is a binary64 for `1 ≤ x < 2^53`;
* `sumTwo_spec`: `sh + sl = p + q` exactly, `sh = RN(p + q)`;
* `acoshR_spec`: `r = RN(√sh)` within `q/2^50` of `q = √(x² - 1) ≥ 2^-26`, at most `x`, and
  `r + rl` within `q/2^99` of `q`;
* `acoshT_spec`: `th + tl` within `t/2^98` of `t = x + q`, `th ≥ 1`, `|tl| ≤ th/2^48`, and
  even `|tl| ≤ 13/4·2^-53·th` (`acoshT_tl`).
-/
module

public import Mathri.Asinh.F64.AcoshRed
import Mathri.Asinh.F64.AcoshRedErr
import Mathri.Asinh.F64.RedSpec
import Mathri.F64.FastSum
import Mathri.F64.FmaN

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `x - 1` is a binary64 for `1 ≤ x < 2^53`. -/
theorem sub1_exact {x : Binary64} (fx : Fin64 x) (h1 : 1 ≤ val x) (h2 : val x < 2 ^ 53) :
    OnGrid (val x - 1) := by
  have hx0 : 0 < val x := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨E, hE1, hE2⟩ := exists_binade hx0.ne'
  rw [abs_of_pos hx0] at hE1 hE2
  have hE0 : 0 ≤ E := by
    have : (2 : ℝ) ^ (0 : ℤ) < 2 ^ (E + 1) := by rw [zpow_zero]; linarith only [h1, hE2]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this; omega
  have hE52 : E ≤ 52 := by
    have : (2 : ℝ) ^ E < 2 ^ (53 : ℤ) := by
      rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num]; linarith only [hE1, h2]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this; omega
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) E (by rw [abs_of_pos hx0]; exact hE1)
  have hm : val x - 1 = ((n - 2 ^ (52 - E).toNat : ℤ) : ℝ) * 2 ^ (E - 52) := by
    rw [hn]; push_cast
    rw [sub_mul, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
      show (((52 - E).toNat : ℕ) : ℤ) + (E - 52) = 0 by omega, zpow_zero]
  refine ⟨_, E - 52, hm, ?_, by omega⟩
  have hp := zpow_pos (by norm_num : (0 : ℝ) < 2) (E - 52)
  have hlt : |((n - 2 ^ (52 - E).toNat : ℤ) : ℝ)| * 2 ^ (E - 52) < 2 ^ 53 * 2 ^ (E - 52) := by
    rw [← abs_of_pos hp, ← abs_mul, ← hm, abs_of_pos hp, abs_of_nonneg (by linarith only [h1]),
      ← zpow_natCast, ← zpow_add₀ two_ne_zero, show ((53 : ℕ) : ℤ) + (E - 52) = E + 1 by omega]
    linarith only [hE2]
  have h2 := lt_of_mul_lt_mul_right hlt hp.le
  rw [← Int.cast_abs] at h2; exact_mod_cast h2

/-- **`p + q`** as `sh + sl`, for `0 ≤ p, q ≤ 2^59`. -/
private theorem sumTwo_spec {p q : Binary64} (fp : Fin64 p) (fq : Fin64 q) (hp0 : 0 ≤ val p)
    (hq0 : 0 ≤ val q) (hp1 : val p ≤ 2 ^ 59) (hq1 : val q ≤ 2 ^ 59) :
    Fin64 (sumTwo p q).1 ∧ Fin64 (sumTwo p q).2 ∧
      val (sumTwo p q).1 = Model.roundAt fmt (val p + val q) ∧
      val (sumTwo p q).1 + val (sumTwo p q).2 = val p + val q := by
  have key : ∀ {bg sm : Binary64}, Fin64 bg → Fin64 sm → val bg + val sm = val p + val q →
      0 ≤ val sm → val sm ≤ val bg → val bg ≤ 2 ^ 59 →
      Fin64 (bg + sm) ∧ Fin64 (sm - ((bg + sm) - bg)) ∧
        val (bg + sm) = Model.roundAt fmt (val p + val q) ∧
        val (bg + sm) + val (sm - ((bg + sm) - bg)) = val p + val q := by
    intro bg sm fb fs hsum h0 hle hb
    have fsh : Fin64 (bg + sm) := add_fin fb fs (big_fin (by
      rw [hsum, abs_of_nonneg (by linarith only [hp0, hq0])]; linarith only [hp1, hq1]))
    obtain ⟨g, vg⟩ := f2s fb fs fsh (add_val fsh) h0 (Or.inl hle) (hb.trans (by norm_num))
      ((hle.trans hb).trans (by norm_num))
    refine ⟨fsh, g, by rw [add_val fsh, hsum], ?_⟩
    rw [vg]; linarith only [hsum]
  unfold sumTwo
  by_cases hc : p < q
  · simp only [hc, ↓reduceIte]
    have h1 := (lt_iff fp fq).1 hc
    exact key fq fp (by ring) hp0 h1.le hq1
  · simp only [hc, ↓reduceIte]
    have h1 : val q ≤ val p := by
      by_contra h; push Not at h; exact hc ((lt_iff fp fq).2 h)
    exact key fp fq rfl hq0 h1 hp1

/-- `q = √(x² - 1) ≥ 2^-26` from `x ≥ 1 + 2^-52`. -/
private theorem acosh_q_ge {X : ℝ} (hx : 1 + 1 / 2 ^ 52 ≤ X) : 1 / 2 ^ 26 ≤ √(X ^ 2 - 1) := by
  refine (Real.le_sqrt' (by norm_num)).2 ?_
  have : X ^ 2 - 1 = (X - 1) ^ 2 + 2 * (X - 1) := by ring
  rw [this]; norm_num
  nlinarith only [hx, sq_nonneg (X - 1)]

set_option maxRecDepth 8000 in
/-- **`√(x² - 1)`** as `r + rl`. -/
private theorem acoshR_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (hx1 : val x ≤ 2 ^ 25) :
    Fin64 (acoshR nf x).1 ∧ Fin64 (acoshR nf x).2 ∧ 0 ≤ val (acoshR nf x).1 ∧ val (acoshR nf x).1 ≤ val x ∧
      |val (acoshR nf x).1 - √(val x ^ 2 - 1)| ≤ √(val x ^ 2 - 1) / 2 ^ 50 ∧
      |val (acoshR nf x).1 + val (acoshR nf x).2 - √(val x ^ 2 - 1)| ≤ √(val x ^ 2 - 1) / 2 ^ 99 ∧
      |val (acoshR nf x).2| ≤ 6 * √(val x ^ 2 - 1) / 2 ^ 52 ∧
      |val (acoshR nf x).1 - √(val x ^ 2 - 1)| ≤ 2005 / 1000 * √(val x ^ 2 - 1) / 2 ^ 53 := by
  set X := val x with hXd
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  have hη1 : η ≤ 1 := by norm_num
  have hη0 : (0 : ℝ) ≤ η := by positivity
  obtain ⟨f1, v1⟩ := w1_spec
  -- `u = x - 1`, exact
  have fU : Fin64 (x - d64 wOne64) := sub_fin fx f1 (big_fin (by
    rw [v1, abs_of_nonneg (by linarith only [hx0])]; linarith only [hx1]))
  have vU : val (x - d64 wOne64) = X - 1 := by
    rw [sub_exact fU (by
      rw [v1]; exact sub1_exact fx (by linarith only [hx0]) (by linarith only [hx1])), v1]
  set U := val (x - d64 wOne64) with hUd
  have hU0 : 1 / 2 ^ 52 ≤ U := by linarith only [vU, hx0]
  have hU1 : U ≤ 2 ^ 25 := by linarith only [vU, hx1]
  have hUp : 0 < U := lt_of_lt_of_le (by norm_num) hU0
  have hU2 : U ^ 2 ≤ 2 ^ 50 := by
    have := pow_le_pow_left₀ hUp.le hU1 2; rw [← pow_mul] at this; exact this
  -- `a2h`, `a2l`
  have fP : Fin64 ((x - d64 wOne64) * (x - d64 wOne64)) := mul_fin fU fU (big_fin (by
    rw [← sq, abs_of_nonneg (sq_nonneg U)]; linarith only [hU2]))
  have vP := mul_val fP
  have eP := roundAt_err (U * U)
  rw [← vP, hu, ← sq] at eP
  set P := val ((x - d64 wOne64) * (x - d64 wOne64)) with hPd
  have hP0 : 0 ≤ P := by rw [vP]; exact rn_nonneg (mul_self_nonneg U)
  have bP : |P| ≤ 2 ^ 52 := by
    have := rn_abs eP hη1; rw [abs_of_nonneg (sq_nonneg U)] at this; linarith only [this, hU2]
  have hU484 : (2 : ℝ) ^ (-484 : ℤ) ≤ |U| := by
    rw [abs_of_pos hUp]; exact le_trans (by norm_num) hU0
  have hU500 : |U| ≤ 2 ^ (500 : ℤ) := by rw [abs_of_pos hUp]; exact hU1.trans (by norm_num)
  obtain ⟨-, fQ, vQ⟩ := fmsN_spec nf fU fU hU484 hU500 hU484 hU500 (by
    rw [← sq, abs_of_nonneg (sq_nonneg U)]; exact hU2.trans (by norm_num))
  set Q := val (fmsN nf (x - d64 wOne64) (x - d64 wOne64)
      ((x - d64 wOne64) * (x - d64 wOne64)))
  have hPQ : P + Q = U ^ 2 := by rw [vQ]; ring
  -- `v = 2u`, exact
  have fV : Fin64 ((x - d64 wOne64) + (x - d64 wOne64)) := add_fin fU fU (big_fin (by
    rw [abs_of_nonneg (by linarith only [hUp])]; linarith only [hU1]))
  have vV : val ((x - d64 wOne64) + (x - d64 wOne64)) = 2 * U := by
    rw [add_exact fV (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fU))]; ring
  -- `sh`, `sl`
  obtain ⟨fsh, fsl, vsh, hsum⟩ := sumTwo_spec fP fV hP0 (by rw [vV]; linarith only [hUp])
    (by linarith only [bP, le_abs_self P]) (by rw [vV]; linarith only [hU1])
  rw [vV] at vsh hsum
  set S1 := val (sumTwo ((x - d64 wOne64) * (x - d64 wOne64)) ((x - d64 wOne64) + (x - d64 wOne64))).1
  set S2 := val (sumTwo ((x - d64 wOne64) * (x - d64 wOne64)) ((x - d64 wOne64) + (x - d64 wOne64))).2
  have eS1 := roundAt_err (P + 2 * U)
  rw [← vsh, hu] at eS1
  have hSlo : 1 / 2 ^ 52 ≤ U ^ 2 + 2 * U := by nlinarith only [hU0, sq_nonneg U]
  have hs0 := acosh_s hUp.le hU1 eP eS1 hη hSlo
  have hS1 : 0 ≤ S1 := by rw [vsh]; exact rn_nonneg (by linarith only [hP0, hUp])
  -- `r`
  have fr : Fin64 (ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).1) := sqrt_fin fsh hS1
  have vr := sqrt_val fsh hS1
  have eR := roundAt_err (√S1)
  rw [← vr, hu] at eR
  set R := val (ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).1)
  set q := √(X ^ 2 - 1) with hqd
  have hq : 1 / 2 ^ 26 ≤ q := acosh_q_ge hx0
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hqS : q ^ 2 = U ^ 2 + 2 * U := by
    rw [hqd, Real.sq_sqrt (by nlinarith only [hx0]), vU]; ring
  obtain ⟨hRq, h13⟩ := acosh_r hq hqS (Real.sqrt_nonneg S1) (Real.sq_sqrt hS1) hs0 eR hη
  obtain ⟨r1, r2⟩ := abs_le.1 hRq
  have hR0 : 1 / 2 ^ 27 ≤ R := by linarith only [r1, hq]
  have hRX : R ≤ X := by
    rw [vr]
    have hSX : S1 ≤ X ^ 2 := by
      have := (abs_le.1 hs0).2
      have e : X ^ 2 = U ^ 2 + 2 * U + 1 := by rw [vU]; ring
      rw [e]; linarith only [this, hU2, hU1]
    have := Model.roundAt_mono fmt (show √S1 ≤ X by
      rw [← Real.sqrt_sq (show 0 ≤ X by linarith only [hx0])]; exact Real.sqrt_le_sqrt hSX)
    rwa [roundAt_of_onGrid (onGrid_val fx)] at this
  -- `e`, `n`, `E2`
  have hR26 : |R| ≤ 2 ^ 26 := by
    rw [abs_of_nonneg (by linarith only [hR0])]; linarith only [hRX, hx1]
  have hR484 : (2 : ℝ) ^ (-484 : ℤ) ≤ |R| := by
    rw [abs_of_nonneg (by linarith only [hR0])]; exact le_trans (by norm_num) hR0
  obtain ⟨fe, ve⟩ := resN_spec nf fr fr fsh hR484 (hR26.trans (by norm_num)) hR484
    (hR26.trans (by norm_num)) (by rw [abs_mul]; nlinarith only [hR26, abs_nonneg R])
    (by linarith only [(abs_le.1 hs0).1, hSlo, hU2, hUp])
    (by rw [abs_sub_comm, ← sq]; linarith only [h13, (abs_le.1 hs0).1, hSlo, hU2, hUp])
  have ee := roundAt_err (S1 - R ^ 2)
  rw [show S1 - R ^ 2 = S1 - R * R by ring, ← ve, hu, show S1 - R * R = S1 - R ^ 2 by ring] at ee
  have hSQ : |S2 + Q| ≤ 1 := by
    rw [show S2 + Q = -(S1 - (U ^ 2 + 2 * U)) by linarith only [hsum, hPQ], abs_neg]
    linarith only [hs0, hU2, hU1]
  have fn : Fin64 ((sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).2 + fmsN nf (x - d64 wOne64)
      (x - d64 wOne64) ((x - d64 wOne64) * (x - d64 wOne64))) :=
    add_fin fsl fQ (big_fin (by linarith only [hSQ]))
  have en := roundAt_err (S2 + Q)
  rw [← add_val fn, hu] at en
  set ev := val (resN nf (ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).1)
      (ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).1)
      (sumTwo ((x - d64 wOne64) * (x - d64 wOne64)) ((x - d64 wOne64) + (x - d64 wOne64))).1)
  set nv := val ((sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).2 + fmsN nf (x - d64 wOne64)
      (x - d64 wOne64) ((x - d64 wOne64) * (x - d64 wOne64)))
  have be : |ev| ≤ 2 ^ 3 := by
    have := rn_abs ee hη1; linarith only [this, h13, hU2, hU1]
  have bn := rn_abs en hη1
  have fE2 := add_fin fe fn (big_fin (by
    have := abs_add_le ev nv
    linarith only [this, be, bn, hSQ]))
  have eE2 := roundAt_err (ev + nv)
  rw [← add_val fE2, hu] at eE2
  -- `r + r` and `rl`
  have fd := add_fin fr fr (big_fin (by
    rw [abs_of_nonneg (by linarith only [hR0])]; linarith only [hRX, hx1]))
  have vd : val (ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).1 + ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) *
      (x - d64 wOne64)) ((x - d64 wOne64) + (x - d64 wOne64))).1) = R + R := by
    rw [add_exact fd (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fr))]
  have bE2 := rn_abs eE2 hη1
  have frl : Fin64 (acoshR nf x).2 := by
    refine div_fin fE2 fd (by rw [vd]; linarith only [hR0]) (big_fin ?_)
    rw [vd, abs_div, abs_of_pos (by linarith only [hR0] : (0 : ℝ) < R + R),
      div_le_iff₀ (by linarith only [hR0])]
    have := abs_add_le ev nv
    linarith only [this, be, bn, hSQ, bE2, hR0]
  have vrl : val (acoshR nf x).2 = Model.roundAt fmt (val (resN nf (ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).1)
      (ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).1)
      (sumTwo ((x - d64 wOne64) * (x - d64 wOne64)) ((x - d64 wOne64) + (x - d64 wOne64))).1 +
      ((sumTwo ((x - d64 wOne64) * (x - d64 wOne64)) ((x - d64 wOne64) + (x - d64 wOne64))).2 +
      fmsN nf (x - d64 wOne64) (x - d64 wOne64)
      ((x - d64 wOne64) * (x - d64 wOne64)))) / (R + R)) := by
    rw [← vd]; exact div_val fd frl
  have erl := roundAt_err (val (resN nf (ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).1)
      (ExecFloat.Binary.sqrt (sumTwo ((x - d64 wOne64) * (x - d64 wOne64))
      ((x - d64 wOne64) + (x - d64 wOne64))).1)
      (sumTwo ((x - d64 wOne64) * (x - d64 wOne64)) ((x - d64 wOne64) + (x - d64 wOne64))).1 +
      ((sumTwo ((x - d64 wOne64) * (x - d64 wOne64)) ((x - d64 wOne64) + (x - d64 wOne64))).2 +
      fmsN nf (x - d64 wOne64) (x - d64 wOne64)
      ((x - d64 wOne64) * (x - d64 wOne64)))) / (R + R))
  rw [← vrl, hu] at erl
  obtain ⟨k1, k2⟩ := acosh_rl hq hqS (by linarith only [hsum, hPQ]) hs0 hRq h13 ee en eE2 erl hη
  have kn := red_newton hq0 hRq
  have hs2 : |S1 - q ^ 2| ≤ 2002 / 1000 * q ^ 2 / 2 ^ 53 := by
    rw [hqS]
    rw [abs_of_nonneg (sq_nonneg U)] at eP
    rw [abs_of_nonneg (by linarith only [hP0, hUp] : (0 : ℝ) ≤ P + 2 * U)] at eS1
    obtain ⟨p1, p2⟩ := abs_le.1 eP
    obtain ⟨s1, s2⟩ := abs_le.1 eS1
    rw [abs_le]; constructor <;> linarith only [p1, p2, s1, s2, hη, sq_nonneg U, hSlo, hUp]
  refine ⟨fr, frl, (show 0 ≤ R by linarith only [hR0]), hRX, hRq, ?_, k2, red_tight hq rfl (Real.sqrt_nonneg S1)
    (Real.sq_sqrt hS1) hs2 eR hη⟩
  show |R + val (acoshR nf x).2 - q| ≤ q / 2 ^ 99
  have := abs_add_le (R + (q ^ 2 - R ^ 2) / (2 * R) - q) (val (acoshR nf x).2 - (q ^ 2 - R ^ 2) / (2 * R))
  rw [show R + (q ^ 2 - R ^ 2) / (2 * R) - q + (val (acoshR nf x).2 - (q ^ 2 - R ^ 2) / (2 * R)) =
    R + val (acoshR nf x).2 - q by ring] at this
  linarith only [this, kn, k1]

set_option maxRecDepth 8000 in
/-- **`x + √(x² - 1)`** as `th + tl`. -/
theorem acoshT_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (hx1 : val x ≤ 2 ^ 25) :
    Fin64 (acoshT nf x).1 ∧ Fin64 (acoshT nf x).2 ∧ 1 ≤ val (acoshT nf x).1 ∧
      |val (acoshT nf x).2| ≤ val (acoshT nf x).1 / 2 ^ 48 ∧
      |val (acoshT nf x).1 + val (acoshT nf x).2 - (val x + √(val x ^ 2 - 1))| ≤
        (val x + √(val x ^ 2 - 1)) / 2 ^ 98 := by
  obtain ⟨fr, frl, hR0, hRX, hRq, hnew, hrl, -⟩ := acoshR_spec nf fx hx0 hx1
  set X := val x with hXd
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set q := √(X ^ 2 - 1) with hqd
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  set R := val (acoshR nf x).1
  have fth : Fin64 (x + (acoshR nf x).1) := add_fin fx fr (big_fin (by
    rw [abs_of_nonneg (by linarith only [hR0, hx0])]; linarith only [hRX, hx1]))
  have vth := add_val fth
  obtain ⟨ft0, vt0⟩ := f2s fx fr fth vth hR0 (Or.inl hRX) (by linarith only [hx1])
    (by linarith only [hRX, hx1])
  have eth := roundAt_err (X + R)
  rw [← vth, hu] at eth
  have bt0 : |val ((acoshR nf x).1 - (x + (acoshR nf x).1 - x))| ≤ 1 := by
    rw [vt0, show X + R - val (x + (acoshR nf x).1) = -(val (x + (acoshR nf x).1) - (X + R)) by ring,
      abs_neg]
    rw [abs_of_nonneg (by linarith only [hR0, hx0] : (0 : ℝ) ≤ X + R)] at eth
    linarith only [eth, hRX, hx1, hη]
  have ftl : Fin64 (acoshT nf x).2 := add_fin ft0 frl (big_fin (by
    have := abs_add_le (val ((acoshR nf x).1 - (x + (acoshR nf x).1 - x))) (val (acoshR nf x).2)
    obtain ⟨r1, r2⟩ := abs_le.1 hRq
    linarith only [this, bt0, hrl, r2, r1, hRX, hx1]))
  have etl := roundAt_err (val ((acoshR nf x).1 - (x + (acoshR nf x).1 - x)) + val (acoshR nf x).2)
  rw [← add_val ftl, hu] at etl
  obtain ⟨t1, t2⟩ := acosh_t64 (by linarith only [hx0]) hq0 hRq hnew hrl (by rw [vt0]; ring) eth etl hη
  have hth1 : 1 ≤ val (acoshT nf x).1 := by
    show 1 ≤ val (x + (acoshR nf x).1)
    rw [vth]; exact rn_one_le (by linarith only [hR0, hx0])
  exact ⟨fth, ftl, hth1, t2, t1⟩

/-- **The tail** of `acoshT` is at most `13/4` half units of its head. -/
theorem acoshT_tl (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx0 : 1 + 1 / 2 ^ 52 ≤ val x) (hx1 : val x ≤ 2 ^ 25) :
    |val (acoshT nf x).2| ≤ 13 / 4 / 2 ^ 53 * val (acoshT nf x).1 := by
  obtain ⟨fr, frl, hR0, hRX, -, hnew, -, hRt⟩ := acoshR_spec nf fx hx0 hx1
  obtain ⟨fth, ftl, -⟩ := acoshT_spec nf fx hx0 hx1
  have hu : u = 1 / 2 ^ 53 := by norm_num
  replace fth : Fin64 (x + (acoshR nf x).1) := fth
  have vth := add_val fth
  obtain ⟨ft0, vt0⟩ := f2s fx fr fth vth hR0 (Or.inl hRX) (by linarith only [hx1])
    (by linarith only [hRX, hx1])
  have eth := roundAt_err (val x + val (acoshR nf x).1)
  rw [← vth, hu, add_comm (val x)] at eth
  have etl := roundAt_err (val ((acoshR nf x).1 - (x + (acoshR nf x).1 - x)) + val (acoshR nf x).2)
  rw [← add_val ftl, hu] at etl
  exact red_tl (by linarith only [hx0]) (acosh_q_ge hx0) hRt hnew (by rw [vt0, add_comm (val x)]; rfl) eth etl (by norm_num)

end Mathri.Asinh
