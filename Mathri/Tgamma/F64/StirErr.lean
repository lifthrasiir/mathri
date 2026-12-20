/-
Stirling's series in binary64 (`Mathri.Tgamma.tgStir`): for `17/2 ≤ y ≤ 184`, `th + tl` within
`34·2^-60` of `log2 Γ(y)`, `10 ≤ th ≤ 1212`, `|tl| ≤ 6426·2^-53 < 2^-40` (`tgStir_spec`).
The terms: the logarithm (`stL_spec`, times `y - 1/2 ≤ 183.5`: `13.7·2^-60`), the corrections (`stT_spec`,
`16·2^-60`), the series' remainder (`stir_log2`, `2·2^-60`), the constants and the roundings of the
low words (below `2·2^-60`); the high words add by Fast2Sum, exactly.
-/
module

public import Mathri.Tgamma.F64.StirFn
public import Mathri.Log2.F64.Spec
public import Mathri.Tgamma.F64.StirReal
import Mathri.Tgamma.F64.StirLog
import Mathri.Tgamma.F64.StirT
import Mathri.Tgamma.F64.DD
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathri.Real.Log2Pi

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

/-- `a = y - 1/2`, exact on `[8, 256)`. -/
private theorem half_sub {y : Binary64} (fy : Fin64 y) {k : ℕ} (hk : k ≤ 7) (hk3 : 3 ≤ k)
    (h1 : (2 : ℝ) ^ k ≤ val y) (h2 : val y < 2 ^ (k + 1)) :
    Fin64 (y - f64w wHalfS) ∧ val (y - f64w wHalfS) = val y - 1 / 2 := by
  obtain ⟨fh, vh⟩ := of_decodes (w := wHalfS) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fy) (k : ℤ) (by
    rw [abs_of_pos (lt_of_lt_of_le hk0 h1), zpow_natCast]; exact h1)
  have e : val y - 1 / 2 = ((n - 2 ^ (51 - k) : ℤ) : ℝ) * 2 ^ ((k : ℤ) - 52) := by
    rw [hn]; push_cast
    have : (2 : ℝ) ^ (51 - k) * 2 ^ ((k : ℤ) - 52) = 1 / 2 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      rw [show ((51 - k : ℕ) : ℤ) + ((k : ℤ) - 52) = -1 by omega]; norm_num
    linear_combination this
  have hpk : (2 : ℝ) ^ (k + 1) = 2 ^ 53 * 2 ^ ((k : ℤ) - 52) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hg : OnGrid (val y - 1 / 2) := by
    rw [e]
    refine onGrid_of_int _ _ ?_ (by omega)
    have hb : |val y - 1 / 2| < 2 ^ 53 * 2 ^ ((k : ℤ) - 52) := by
      have h2k : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      rw [← hpk, abs_lt]; constructor <;> linarith only [h1, h2, h1k, h2k]
    rw [e, abs_mul, abs_of_pos (two_zpow_pos _)] at hb
    have := lt_of_mul_lt_mul_right hb (two_zpow_pos _).le
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have hf : Fin64 (y - f64w wHalfS) := sub_fin fy fh (by
    rw [vh, abs_le]; constructor <;> nlinarith only [h1, h2, hk0, show (2 : ℝ) ^ (k + 1) ≤ 2 ^ 8 from
      pow_le_pow_right₀ (by norm_num) (by omega), show (2 : ℝ) ^ 8 ≤ 2 ^ (1023 : ℤ) by norm_num])
  exact ⟨hf, by rw [sub_exact hf (by rw [vh]; exact hg), vh]⟩

/-- The constants: `N1h + N1l` within `2^-100` of `-1/log 2`, `C0h + C0l` within `2·2^-60` of
`log(2π)/(2 log 2)`. -/
theorem stir_consts :
    (Fin64 (f64w wN1h) ∧ val (f64w wN1h) = -3248660424278399 / 2251799813685248) ∧
    (Fin64 (f64w wN1l) ∧
      val (f64w wN1l) = -1651415998432073 / 81129638414606681695789005144064) ∧
    (Fin64 (f64w wC0h) ∧ val (f64w wC0h) = 1492659622583231 / 1125899906842624) ∧
    (Fin64 (f64w wC0l) ∧
      val (f64w wC0l) = -5803538645118955 / 81129638414606681695789005144064) ∧
    |val (f64w wN1h) + val (f64w wN1l) + 1 / Real.log 2| ≤ 1 / 2 ^ 100 ∧
    |val (f64w wC0h) + val (f64w wC0l) - Real.log (2 * Real.pi) / (2 * Real.log 2)| ≤ 2 / 2 ^ 60 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wN1h) (q := -3248660424278399 / 2251799813685248)
    (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wN1l)
    (q := -1651415998432073 / 81129638414606681695789005144064) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := wC0h) (q := 1492659622583231 / 1125899906842624)
    (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := wC0l)
    (q := -5803538645118955 / 81129638414606681695789005144064) (by decide +kernel)
  push_cast at v1 v2 v3 v4
  refine ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩, ?_, ?_⟩
  · obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
    unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2; push_cast at l1 l2
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e : val (f64w wN1h) + val (f64w wN1l) + 1 / Real.log 2 =
        (Real.log 2 * (val (f64w wN1h) + val (f64w wN1l)) + 1) / Real.log 2 := by field_simp
    rw [e, abs_div, abs_of_pos (a := Real.log 2) hl0, div_le_iff₀ hl0, v1, v2, abs_le]
    constructor <;> nlinarith only [l1, l2]
  · obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
    unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2; push_cast at l1 l2
    obtain ⟨p1, p2⟩ := Mathri.Real.log_two_pi_mem
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e : val (f64w wC0h) + val (f64w wC0l) - Real.log (2 * Real.pi) / (2 * Real.log 2) =
        (2 * Real.log 2 * (val (f64w wC0h) + val (f64w wC0l)) - Real.log (2 * Real.pi)) /
          (2 * Real.log 2) := by field_simp
    rw [e, abs_div, abs_of_pos (a := 2 * Real.log 2) (by linarith only [hl0]),
      div_le_iff₀ (by linarith only [hl0]), v3, v4, abs_le]
    constructor <;> nlinarith only [l1, l2, p1, p2]

/-- A rounded sum: error and size from bounds on the terms. -/
theorem add_e {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 60) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ (A + B) / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (a + b)| ≤ (A + B) + (A + B) / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨f, e, -⟩ := rn_add ha hb hA hB (by linarith only [hAB])
  rw [u_val] at e
  have hp : |val a + val b| ≤ A + B := (abs_add_le _ _).trans (add_le_add hA hB)
  have hη := η_le
  have e' : |val (a + b) - (val a + val b)| ≤ (A + B) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [e, this, hη]
  exact ⟨f, e', by have := abs_le_of_sub e'; linarith only [this, hp]⟩

/-- A rounded product: error and size from bounds on the factors. -/
theorem mul_e {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A * B ≤ 2 ^ 60) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ A * B / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (a * b)| ≤ A * B + A * B / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨f, e, -⟩ := rn_mul ha hb hA hB (by linarith only [hAB])
  rw [u_val] at e
  have hp : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)
  have hη := η_le
  have e' : |val (a * b) - val a * val b| ≤ A * B / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [e, this, hη]
  exact ⟨f, e', by have := abs_le_of_sub e'; linarith only [this, hp]⟩

/-- **Stirling's series in binary64**: `th + tl` within `34·2^-60` of `log2 Γ(y)`. -/
theorem tgStir_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {y : Binary64} (fy : Fin64 y)
    (h1 : 17 / 2 ≤ val y) (h2 : val y ≤ 184) :
    Fin64 (tgStir nf L y).1 ∧ Fin64 (tgStir nf L y).2 ∧
      |val (tgStir nf L y).1 + val (tgStir nf L y).2 - _root_.Real.logb 2 (_root_.Real.Gamma (val y))| ≤
        34 / 2 ^ 60 ∧
      10 ≤ val (tgStir nf L y).1 ∧ val (tgStir nf L y).1 ≤ 1212 ∧
      |val (tgStir nf L y).2| ≤ 6426 / 2 ^ 53 := by
  have hη := η_le
  have hY0 : 0 < val y := by linarith only [h1]
  obtain ⟨k, k3, k7, hy1, hy2, -⟩ := stEP_spec fy (by linarith only [h1]) (by linarith only [h2])
  obtain ⟨fLh, fLl, eL, Lh1, Lh2, hLl⟩ := stL_spec nf hL fy (by linarith only [h1])
    (by linarith only [h2])
  obtain ⟨fa, va⟩ := half_sub fy k7 k3 hy1 hy2
  obtain ⟨fT, eT, T0, T1⟩ := stT_spec fy h1 (by linarith only [h2])
  obtain ⟨⟨fN1, vN1⟩, ⟨fN2, vN2⟩, ⟨fC1, vC1⟩, ⟨fC2, vC2⟩, hN, hC⟩ := stir_consts
  have hΓ := stir_log2 h1
  -- log2 y ∈ [3, 8]
  have hlog1 : 3 ≤ _root_.Real.logb 2 (val y) := by
    rw [_root_.Real.le_logb_iff_rpow_le (by norm_num) hY0]; norm_num; linarith only [h1]
  have hlog2 : _root_.Real.logb 2 (val y) ≤ 8 := by
    rw [_root_.Real.logb_le_iff_le_rpow (by norm_num) hY0]; norm_num; linarith only [h2]
  unfold tgStir stA2 stB
  dsimp only
  set Lh := (stL nf L y).1 with hLhd
  set Ll := (stL nf L y).2 with hLld
  set a := y - f64w wHalfS with had
  have eL' := abs_le.1 eL
  have hLl' := abs_le.1 hLl
  have hLh3 : 3 - 1 / 2 ^ 48 ≤ val Lh := by linarith only [eL'.1, hlog1, hLl'.2]
  have hLh8 : val Lh ≤ 8 + 1 / 2 ^ 48 := by linarith only [eL'.2, hlog2, hLl'.1]
  have ha1 : 8 ≤ val a := by rw [va]; linarith only [h1]
  have ha2 : val a ≤ 184 := by rw [va]; linarith only [h2]
  have ha0 : |val a| ≤ 184 := by rw [abs_of_pos (by linarith only [ha1])]; exact ha2
  have hy184 : |val y| ≤ 184 := by rw [abs_of_pos hY0]; exact h2
  -- Ah, TA = a·Lh - Ah
  obtain ⟨fAh, fTA, vTA⟩ := tg_tp nf fa fLh
    (by rw [abs_of_pos (by linarith only [ha1])]; linarith only [ha1])
    (by rw [abs_of_pos (by linarith only [ha1])]; linarith only [ha2])
    (by rw [abs_of_pos (by linarith only [hLh3])]; linarith only [hLh3])
    (by rw [abs_of_pos (by linarith only [hLh3])]; linarith only [hLh8])
  set Ah := a * Lh with hAhd
  have hAL1 : (3 - 1 / 2 ^ 48) * val a ≤ val a * val Lh := by
    have := mul_le_mul_of_nonneg_left hLh3 (by linarith only [ha1] : (0 : ℝ) ≤ val a)
    linarith only [this]
  have hAL2 : val a * val Lh ≤ 8 * val a + 1 / 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_left hLh8 (by linarith only [ha1] : (0 : ℝ) ≤ val a)
    linarith only [this, ha2]
  have hTA : |val (pdTP nf a Lh Ah)| ≤ 1473 / 2 ^ 53 := by
    have he := rerr (val a * val Lh)
    rw [← mul_val fAh, abs_sub_comm, ← vTA,
      abs_of_pos (a := val a * val Lh) (by linarith only [hAL1, ha1])] at he
    linarith only [he, hAL2, ha2]
  -- Al = TA + a·Ll
  obtain ⟨faLl, eaLl, baLl⟩ := mul_e fa fLl ha0 hLl (by norm_num)
  replace baLl : |val (a * Ll)| ≤ 2209 / 2 ^ 53 := baLl.trans (by norm_num)
  obtain ⟨fAl, eAl, bAl⟩ := add_e fTA faLl hTA baLl (by norm_num)
  replace bAl := bAl.trans (show _ ≤ (3683 : ℝ) / 2 ^ 53 by norm_num)
  set Al := pdTP nf a Lh Ah + a * Ll with hAld
  -- Bh, TB = y·N1h - Bh, Bl = TB + y·N1l
  obtain ⟨fBh, fTB, vTB⟩ := tg_tp nf fy fN1
    (by rw [abs_of_pos hY0]; linarith only [h1]) (by rw [abs_of_pos hY0]; linarith only [h2])
    (by rw [vN1]; norm_num) (by rw [vN1]; norm_num)
  set Bh := y * f64w wN1h with hBhd
  have hyN1 : -(14427 / 10000) * val y ≤ val y * val (f64w wN1h) ∧
      val y * val (f64w wN1h) ≤ -(14426 / 10000) * val y := by
    rw [vN1]; constructor <;> nlinarith only [hY0]
  have hTB : |val (pdTP nf y (f64w wN1h) Bh)| ≤ 266 / 2 ^ 53 := by
    have he := rerr (val y * val (f64w wN1h))
    rw [← mul_val fBh, abs_sub_comm, ← vTB,
      abs_of_neg (a := val y * val (f64w wN1h)) (by linarith only [hyN1.2, hY0])] at he
    linarith only [he, hyN1.1, h2]
  have hN2 : |val (f64w wN1l)| ≤ 1 / 2 ^ 55 := by rw [vN2]; norm_num
  obtain ⟨fyN, eyN, byN⟩ := mul_e fy fN2 hy184 hN2 (by norm_num)
  replace byN : |val (y * f64w wN1l)| ≤ 47 / 2 ^ 53 := byN.trans (by norm_num)
  obtain ⟨fBl, eBl, bBl⟩ := add_e fTB fyN hTB byN (by norm_num)
  replace bBl := bBl.trans (show _ ≤ (314 : ℝ) / 2 ^ 53 by norm_num)
  set Bl := pdTP nf y (f64w wN1h) Bh + y * f64w wN1l with hBld
  -- D, Dl
  have hC0 : |val (f64w wC0h)| = val (f64w wC0h) := abs_of_pos (by rw [vC1]; norm_num)
  have hC0v : 1 ≤ val (f64w wC0h) ∧ val (f64w wC0h) ≤ 3 / 2 := by rw [vC1]; norm_num
  obtain ⟨fD, vD, fDl, vDl⟩ := tg_f2s fC1 fT (by rw [hC0]; linarith only [hC0v.2])
    (by rw [hC0, abs_of_nonneg T0]; linarith only [T1, hC0v.1]) (by rw [hC0]; linarith only [hC0v.1])
  set D := f64w wC0h + stT y with hDd
  have hDe := rerr (val (f64w wC0h) + val (stT y))
  rw [← vD, abs_of_pos (a := val (f64w wC0h) + val (stT y)) (by linarith only [hC0v.1, T0])] at hDe
  have hDe' := abs_le.1 hDe
  have hD1 : 1 / 2 ≤ val D ∧ val D ≤ 2 := by
    constructor <;> linarith only [hDe'.1, hDe'.2, hC0v.1, hC0v.2, T0, T1]
  have hDl : |val ((f64w wC0h - D) + stT y)| ≤ 2 / 2 ^ 53 := by
    rw [vDl, abs_sub_comm]
    linarith only [hDe, hC0v.2, T1]
  have hC0l : |val (f64w wC0l)| ≤ 1 / 2 ^ 53 := by rw [vC2]; norm_num
  obtain ⟨fDC, eDC, bDC⟩ := add_e fDl fC2 hDl hC0l (by norm_num)
  replace bDC := bDC.trans (show _ ≤ (4 : ℝ) / 2 ^ 53 by norm_num)
  -- S1, e1
  have hAh1 : (3 - 1 / 2 ^ 48) * val a - 1 / 2 ^ 42 ≤ val Ah := by
    have := abs_le.1 hTA; rw [vTA] at this; linarith only [this.2, hAL1]
  have hAh2 : val Ah ≤ 8 * val a + 1 / 2 ^ 39 := by
    have := abs_le.1 hTA; rw [vTA] at this; linarith only [this.1, hAL2]
  have hBh : -(14427 / 10000) * val y - 1 / 2 ^ 44 ≤ val Bh ∧
      val Bh ≤ -(14426 / 10000) * val y + 1 / 2 ^ 44 := by
    have := abs_le.1 hTB; rw [vTB] at this
    constructor <;> linarith only [this.1, this.2, hyN1.1, hyN1.2]
  have hAB1 : 11 ≤ val Ah + val Bh := by linarith only [hAh1, hBh.1, va, h1]
  have hAB2 : val Ah + val Bh ≤ 1208 := by linarith only [hAh2, hBh.2, va, h2]
  have hAh0 : 0 < val Ah := by linarith only [hAh1, ha1]
  have hAhB : |val Bh| ≤ |val Ah| := by
    rw [abs_of_pos hAh0, abs_le]; constructor <;> linarith only [hBh.1, hBh.2, hAh1, va, h1, hY0]
  obtain ⟨fS1, vS1, fe1, ve1⟩ := tg_f2s fAh fBh (by rw [abs_of_pos hAh0]; linarith only [hAh2, ha2])
    hAhB (by rw [abs_of_pos hAh0]; linarith only [hAh1, ha1])
  set S1 := Ah + Bh with hS1d
  have hS1e := rerr (val Ah + val Bh)
  rw [← vS1, abs_of_pos (a := val Ah + val Bh) (by linarith only [hAB1])] at hS1e
  have hS1e' := abs_le.1 hS1e
  have hS1 : 10 ≤ val S1 ∧ val S1 ≤ 1209 := by
    constructor <;> linarith only [hS1e'.1, hS1e'.2, hAB1, hAB2]
  have he1 : |val ((Ah - S1) + Bh)| ≤ 1209 / 2 ^ 53 := by
    rw [ve1, abs_sub_comm]; linarith only [hS1e, hAB2]
  -- th, e2
  obtain ⟨fth, vth, fe2, ve2⟩ := tg_f2s fS1 fD
    (by rw [abs_of_pos (a := val S1) (by linarith only [hS1.1])]; linarith only [hS1.2])
    (by rw [abs_of_pos (a := val S1) (by linarith only [hS1.1]),
          abs_of_pos (a := val D) (by linarith only [hD1.1])]
        linarith only [hS1.1, hD1.2])
    (by rw [abs_of_pos (a := val S1) (by linarith only [hS1.1])]; linarith only [hS1.1])
  set th := S1 + D with hthd
  have hthe := rerr (val S1 + val D)
  rw [← vth, abs_of_pos (a := val S1 + val D) (by linarith only [hS1.1, hD1.1])] at hthe
  have hthe' := abs_le.1 hthe
  have hth : 10 ≤ val th ∧ val th ≤ 1212 := by
    constructor <;> linarith only [hthe'.1, hthe'.2, hS1.1, hS1.2, hD1.1, hD1.2]
  have he2 : |val ((S1 - th) + D)| ≤ 1212 / 2 ^ 53 := by
    rw [ve2, abs_sub_comm]; linarith only [hthe, hS1.2, hD1.2]
  -- the low words
  obtain ⟨fE, eE, bE⟩ := add_e fe1 fe2 he1 he2 (by norm_num)
  replace bE := bE.trans (show _ ≤ (2422 : ℝ) / 2 ^ 53 by norm_num)
  obtain ⟨fAB, eAB, bAB⟩ := add_e fAl fBl bAl bBl (by norm_num)
  replace bAB := bAB.trans (show _ ≤ (3998 : ℝ) / 2 ^ 53 by norm_num)
  obtain ⟨fQ, eQ, bQ⟩ := add_e fAB fDC bAB bDC (by norm_num)
  replace bQ := bQ.trans (show _ ≤ (4003 : ℝ) / 2 ^ 53 by norm_num)
  obtain ⟨ftl, etl, btl⟩ := add_e fE fQ bE bQ (by norm_num)
  refine ⟨fth, ftl, ?_, by linarith only [hth.1], by linarith only [hth.2],
    btl.trans (by norm_num)⟩
  -- the error
  have hP1 : |val a * val Lh + val a * val Ll - val a * _root_.Real.logb 2 (val y)| ≤
      184 * (38 / 2 ^ 69) := by
    rw [← mul_add, ← mul_sub, abs_mul]
    exact mul_le_mul ha0 eL (abs_nonneg _) (by norm_num)
  have hP2 : |val y * val (f64w wN1h) + val y * val (f64w wN1l) + val y / Real.log 2| ≤
      184 * (1 / 2 ^ 100) := by
    rw [show val y * val (f64w wN1h) + val y * val (f64w wN1l) + val y / Real.log 2 =
      val y * (val (f64w wN1h) + val (f64w wN1l) + 1 / Real.log 2) by ring, abs_mul]
    exact mul_le_mul hy184 hN (abs_nonneg _) (by norm_num)
  rw [← va] at hΓ
  have r1 := abs_le.1 eaLl
  have r2 := abs_le.1 eAl
  have r3 := abs_le.1 eyN
  have r4 := abs_le.1 eBl
  have r5 := abs_le.1 eDC
  have r6 := abs_le.1 eE
  have r7 := abs_le.1 eAB
  have r8 := abs_le.1 eQ
  have r9 := abs_le.1 etl
  have p1 := abs_le.1 hP1
  have p2 := abs_le.1 hP2
  have p3 := abs_le.1 hC
  have p4 := abs_le.1 eT
  have p5 := abs_le.1 hΓ
  rw [abs_le]
  constructor
  · linarith only [r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, r9.1, p1.1, p2.1, p3.1, p4.1,
      p5.2, ve1, ve2, vDl, vTA, vTB]
  · linarith only [r1.2, r2.2, r3.2, r4.2, r5.2, r6.2, r7.2, r8.2, r9.2, p1.2, p2.2, p3.2, p4.2,
      p5.1, ve1, ve2, vDl, vTA, vTB]

end Mathri.Tgamma
