/-
The paths of the binary64 `powm1` of every rounding mode (`Mathri.Special.Powm1.F64.Any`), each faithful to `2^X - 1`,
`X = y·log2 a`, in the directed modes: `midM_close`, `nearM_close`, `tinyM_close`. What they take is the product `th + tl`
of `y` and the logarithm (`prod_spec`) and, in the middle, the kernel of `pow` (`Mathri.Pow.F64.AnyMode.KerOK`).
-/
module

public import Mathri.Special.Powm1.F64.AnyFn
public import Mathri.Pow.F64.AnyMode.Exp
import Mathri.Expm1.F64.AnyMode.BaseArm
import Mathri.Expm1.F64.AnyMode.BaseSpec
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.ProdM
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.AnyMode
open Mathri.Log (wLnH wLnL)
open Mathri.Expm1 (wMOne)

set_option exponentiation.threshold 2000

/-! ## Roundings -/

private theorem rel (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1073 := by
  refine (roundAtM_err m z).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [u_eq]; ring
  · unfold η; norm_num

theorem big1023 : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 1000 = 2 ^ (1000 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem mulE (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ |val a * val b| / 2 ^ 52 + 1 / 2 ^ 1073 := by
  obtain ⟨f, v⟩ := mulM_spec m fa fb (h.trans big1023)
  exact ⟨f, by rw [v]; exact rel m _⟩

theorem addE (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ |val a + val b| / 2 ^ 52 + 1 / 2 ^ 1073 := by
  obtain ⟨f, v⟩ := addM_spec m fa fb (h.trans big1023)
  exact ⟨f, by rw [v]; exact rel m _⟩

theorem fmaE' (m : Mode) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        |val a * val b + val c| / 2 ^ 52 + 1 / 2 ^ 1073 := by
  obtain ⟨f, v⟩ := fmaM_val m fa fb fc (h.trans big1023)
  exact ⟨f, by rw [v]; exact rel m _⟩

theorem fmaX (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (a0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|)
    (b0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (h : 4 * |val a * val b| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.fma a b (-ExecFloat.Binary.mul a b m) m) ∧
      val (ExecFloat.Binary.fma a b (-ExecFloat.Binary.mul a b m) m) = val a * val b - val (ExecFloat.Binary.mul a b m) := by
  have n0 := abs_nonneg (val a * val b)
  obtain ⟨fp, ep⟩ := mulE m fa fb (by linarith only [h, n0])
  have vp := (mulM_spec m fa fb (le_trans (by linarith only [h, n0]) big1023)).2
  have g : OnGrid (val a * val b + val (-ExecFloat.Binary.mul a b m)) := by
    rw [val_neg fp, vp, ← sub_eq_add_neg]
    have := onGrid_neg (mul_err_onGridM m (onGrid_val fa) (onGrid_val fb) (Ea := -484) (Eb := -484)
      a0 b0 (by norm_num))
    rwa [neg_sub] at this
  have one : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have s : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 1 ≤ 1073)))
  obtain ⟨f, v⟩ := fmaM_val m fa fb (neg_fin fp) (le_trans (by
    rw [val_neg fp, ← sub_eq_add_neg, abs_sub_comm]; linarith only [ep, h, n0, one, s]) big1023)
  exact ⟨f, by rw [v, roundAtM_of_onGrid m g, val_neg fp]; ring⟩

private theorem lnH : Fin64 (d64 wLnH) ∧ val (d64 wLnH) = 6243314768165359 / 9007199254740992 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLnH) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem lnL : Fin64 (d64 wLnL) ∧
    val (d64 wLnL) = 7525737178955839 / 324518553658426726783156020576256 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLnL) (q := 7525737178955839 / 324518553658426726783156020576256)
    (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem ln_sum : |val (d64 wLnH) + val (d64 wLnL) - Real.log 2| ≤ 1 / 2 ^ 104 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  rw [lnH.2, lnL.2, abs_le]
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2
  constructor <;> linarith only [h1, h2]

/-- **A double-double times `log 2`**: `p + q` for `(h + l)·log 2`, `|l| ≤ |h|/120`. -/
theorem ln_mul (m : Mode) {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l) (h0 : 1 / 2 ^ 400 ≤ |val h|)
    (h1 : |val h| ≤ 2 ^ 400) (hl : |val l| ≤ |val h| / 120) :
    let p := ExecFloat.Binary.mul h (d64 wLnH) m
    let q := ExecFloat.Binary.add (ExecFloat.Binary.fma h (d64 wLnH) (-p) m)
      (ExecFloat.Binary.fma h (d64 wLnL) (ExecFloat.Binary.mul l (d64 wLnH) m) m) m
    Fin64 p ∧ Fin64 q ∧ |val p - val h * Real.log 2| ≤ |val h| / 2 ^ 51 ∧ |val q| ≤ |val h| * (59 / 10000) ∧
      |val p + val q - (val h + val l) * Real.log 2| ≤ |val h| / 2 ^ 57 := by
  intro p q
  obtain ⟨fH, vH⟩ := lnH
  obtain ⟨fL, vL⟩ := lnL
  have S := abs_le.1 ln_sum
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  set H := val h
  set A := |H| with hA
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) h0
  have tiny : (1 : ℝ) / 2 ^ 1073 ≤ A / 2 ^ 600 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by positivity))
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t600 : A / 2 ^ 600 ≤ A / 2 ^ 200 :=
    div_le_div_of_nonneg_left A0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : 4 * A ≤ 2 ^ 1000 := by
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have bH : |H * val (d64 wLnH)| = A * (6243314768165359 / 9007199254740992) := by
    rw [abs_mul, vH, abs_of_pos (by norm_num : (0 : ℝ) < 6243314768165359 / 9007199254740992)]
  obtain ⟨fp, -⟩ := mulE m fh fH (by rw [bH]; linarith only [big, A0])
  have pe : -484 ≤ (-400 : ℤ) := by norm_num
  obtain ⟨-, fe, ve⟩ := peM_spec m true fh fH
    (.inr (le_trans (by
      rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) pe) h0))
    (h1.trans (by
      rw [show (2 : ℝ) ^ 400 = 2 ^ (400 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    (.inr (by
      rw [vH, abs_of_pos (by norm_num)]
      refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-484 : ℤ) ≤ -1)) ?_
      norm_num))
    (by rw [vH, abs_of_pos (by norm_num)]; exact le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num)))
  have ep := (mulE m fh fH (by rw [bH]; linarith only [big, A0])).2
  rw [bH] at ep
  have ee : peM m true h (d64 wLnH) p = ExecFloat.Binary.fma h (d64 wLnH) (-p) m := rfl
  change Fin64 (peM m true h (d64 wLnH) p) at fe
  change val (peM m true h (d64 wLnH) p) = _ at ve
  rw [ee] at fe ve
  set e := ExecFloat.Binary.fma h (d64 wLnH) (-p) m
  change |val p - H * val (d64 wLnH)| ≤ _ at ep
  have bl : |val l * val (d64 wLnH)| ≤ A * (58 / 10000) := by
    rw [abs_mul, vH, abs_of_pos (by norm_num : (0 : ℝ) < 6243314768165359 / 9007199254740992)]
    linarith only [hl, A0]
  obtain ⟨f1, e1⟩ := mulE m fl fH (by linarith only [bl, big, A0])
  set g := ExecFloat.Binary.mul l (d64 wLnH) m
  have b1 := abs_le_of_sub e1
  have bHL : |H * val (d64 wLnL)| ≤ A / 2 ^ 55 := by
    rw [abs_mul, vL, abs_of_pos (by norm_num : (0 : ℝ) < 7525737178955839 / 324518553658426726783156020576256)]
    linarith only [A0]
  have b2 : |H * val (d64 wLnL) + val g| ≤ A * (581 / 100000) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bHL, b1, bl, tiny, t600, A0]
  obtain ⟨f2, e2⟩ := fmaE' m fh fL f1 (by linarith only [b2, big, A0])
  set k := ExecFloat.Binary.fma h (d64 wLnL) g m
  have b3 := abs_le_of_sub e2
  have be : |val e| ≤ A / 2 ^ 52 := by
    rw [ve, abs_sub_comm]
    linarith only [ep, tiny, t600, A0]
  have b4 : |val e + val k| ≤ A * (582 / 100000) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [be, b3, b2, tiny, t600, A0]
  obtain ⟨f3, e3⟩ := addE m fe f2 (by linarith only [b4, big, A0])
  change |val q - (val e + val k)| ≤ _ at e3
  have b5 := abs_le_of_sub e3
  have HL : |H * (val (d64 wLnH) + val (d64 wLnL) - Real.log 2)| ≤ A / 2 ^ 104 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left ln_sum A0.le
    linarith only [this]
  have lL : |val l * (Real.log 2 - val (d64 wLnH))| ≤ A / 2 ^ 60 := by
    rw [abs_mul]
    have c : |Real.log 2 - val (d64 wLnH)| ≤ 1 / 2 ^ 55 := by
      rw [abs_le]; constructor <;> linarith only [S.1, S.2, vL]
    have := mul_le_mul hl c (abs_nonneg _) (by positivity)
    linarith only [this, A0]
  refine ⟨fp, f3, ?_, ?_, ?_⟩
  · have c : |H * (val (d64 wLnH) - Real.log 2)| ≤ A / 2 ^ 55 := by
      rw [abs_mul]
      have : |val (d64 wLnH) - Real.log 2| ≤ 1 / 2 ^ 55 := by
        rw [abs_le]; constructor <;> linarith only [S.1, S.2, vL]
      have := mul_le_mul_of_nonneg_left this A0.le
      linarith only [this]
    have := abs_add_le (val p - H * val (d64 wLnH)) (H * (val (d64 wLnH) - Real.log 2))
    rw [show val p - H * val (d64 wLnH) + H * (val (d64 wLnH) - Real.log 2) = val p - H * Real.log 2 by ring] at this
    linarith only [this, c, ep, tiny, t600, A0]
  · linarith only [b5, b4, tiny, t600, A0]
  · have id : val p + val q - (H + val l) * Real.log 2 =
        (val q - (val e + val k)) + (val k - (H * val (d64 wLnL) + val g)) + (val g - val l * val (d64 wLnH)) +
          H * (val (d64 wLnH) + val (d64 wLnL) - Real.log 2) - val l * (Real.log 2 - val (d64 wLnH)) := by
      rw [ve]; ring
    rw [id]
    have a1 := abs_sub ((val q - (val e + val k)) + (val k - (H * val (d64 wLnL) + val g)) +
      (val g - val l * val (d64 wLnH)) + H * (val (d64 wLnH) + val (d64 wLnL) - Real.log 2))
      (val l * (Real.log 2 - val (d64 wLnH)))
    have a2 := abs_add_le ((val q - (val e + val k)) + (val k - (H * val (d64 wLnL) + val g)) +
      (val g - val l * val (d64 wLnH))) (H * (val (d64 wLnH) + val (d64 wLnL) - Real.log 2))
    have a3 := abs_add_le ((val q - (val e + val k)) + (val k - (H * val (d64 wLnL) + val g)))
      (val g - val l * val (d64 wLnH))
    have a4 := abs_add_le (val q - (val e + val k)) (val k - (H * val (d64 wLnL) + val g))
    linarith only [a1, a2, a3, a4, e1, e2, e3, bl, b2, b4, HL, lL, tiny, t600, A0]

/-! ## The product with the logarithm -/

/-- What the paths take of the logarithm `sh + lo` of `a`, `L = log2 a`. -/
theorem log_rel {L r : ℝ} {sh lo m2 : Binary64} (H : LogOK true L r sh lo m2) :
    |val lo| ≤ |val sh| / 128 ∧ |val sh + val lo - L| ≤ |val sh| * (54 / 100 / 2 ^ 56) := by
  have a := H.lo_le
  have b := H.sq_le
  have c := H.err
  simp only [ite_true] at c
  have s := abs_nonneg (val sh)
  refine ⟨by linarith only [a], ?_⟩
  linarith only [a, b, c, s]

/-- **The product** `th + tl` for `y·L`. -/
theorem prod_spec (m : Mode) {L r' : ℝ} {y r s0 ll m2 : Binary64}
    (H : LogOK true L r' (lSh m r s0) (lLo m true r s0 ll) m2) (fy : Fin64 y)
    (y0 : 1 / 2 ^ 400 ≤ |val y|) (y1 : |val y| ≤ 2 ^ 400) :
    Fin64 (kTh m y r s0) ∧ Fin64 (kTl m true y r s0 ll) ∧ 
      |val (kTh m y r s0) - val y * L| ≤ |val (kTh m y r s0)| / 120 ∧
      |val (kTl m true y r s0 ll)| ≤ |val (kTh m y r s0)| / 127 ∧
      |val (kTh m y r s0) + val (kTl m true y r s0 ll) - val y * L| ≤
        |val (kTh m y r s0)| * (68 / 100 / 2 ^ 56) := by
  obtain ⟨q1, q2⟩ := log_rel H
  have s1 := H.s1
  have s2 := H.s2
  have fs := H.fsh
  have fl := H.flo
  set sh := lSh m r s0
  set lo := lLo m true r s0 ll
  set S := |val y * val sh| with hS
  have eS : S = |val y| * |val sh| := abs_mul _ _
  have Slo : 1 / 2 ^ 462 ≤ S := by
    rw [eS]
    refine le_trans (le_of_eq ?_) (mul_le_mul y0 s1 (by positivity) (abs_nonneg _))
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have S0 : 0 < S := lt_of_lt_of_le (by positivity) Slo
  have Shi : S ≤ 2 ^ 411 := by
    rw [eS]
    refine (mul_le_mul y1 (s2.trans (by norm_num : (1101 : ℝ) ≤ 2 ^ 11)) (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
  have big : 4 * S ≤ 2 ^ 1000 := by
    refine (mul_le_mul_of_nonneg_left Shi (by norm_num)).trans ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1073 ≤ S / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right Slo (by positivity))
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fth, eth⟩ := mulE m fy fs (by rw [← hS]; linarith only [big, S0])
  change Fin64 (kTh m y r s0) at fth
  change |val (kTh m y r s0) - _| ≤ _ at eth
  rw [← hS] at eth
  have z : ∀ {k n : ℤ}, k ≤ n → (2 : ℝ) ^ k ≤ 2 ^ n := fun h => zpow_le_zpow_right₀ (by norm_num) h
  obtain ⟨-, fe, ve⟩ := peM_spec m true fy fs
    (.inr (le_trans (by rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by norm_num]; exact z (by norm_num)) y0))
    (y1.trans (by rw [show (2 : ℝ) ^ 400 = 2 ^ (400 : ℤ) by norm_num]; exact z (by norm_num)))
    (.inr (le_trans (by rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]; exact z (by norm_num)) s1))
    (s2.trans (le_trans (by norm_num : (1101 : ℝ) ≤ 2 ^ (11 : ℤ)) (z (by norm_num))))
  change Fin64 (peM m true y sh (kTh m y r s0)) at fe
  change val (peM m true y sh (kTh m y r s0)) = _ - val (kTh m y r s0) at ve
  have et : kTl m true y r s0 ll = ExecFloat.Binary.fma y lo (peM m true y sh (kTh m y r s0)) m := rfl
  set e := peM m true y sh (kTh m y r s0)
  set th := kTh m y r s0
  have be : |val e| ≤ S / 2 ^ 51 := by
    rw [ve, abs_sub_comm]
    linarith only [eth, tiny, S0]
  have bl : |val y * val lo| ≤ S / 128 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left q1 (abs_nonneg (val y))
    rw [eS]; linarith only [this]
  have b1 : |val y * val lo + val e| ≤ S * (100 / 12799) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bl, be, S0]
  obtain ⟨ft, e1⟩ := fmaE' m fy fl fe (by linarith only [b1, big, S0])
  rw [← et] at ft e1
  set tl := kTl m true y r s0 ll
  have b2 := abs_le_of_sub e1
  have T := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val th) (val y * val sh))
  rw [← hS] at T
  have bL : |val y * (val sh + val lo - L)| ≤ S * (54 / 100 / 2 ^ 56) := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left q2 (abs_nonneg (val y))
    rw [eS]; linarith only [this]
  have Sth : S ≤ |val th| * (1 + 1 / 2 ^ 50) := by linarith only [T.1, eth, tiny, S0]
  have err : |val th + val tl - val y * L| ≤ S * (67 / 100 / 2 ^ 56) := by
    have id : val th + val tl - val y * L = (val tl - (val y * val lo + val e)) + val y * (val sh + val lo - L) := by
      rw [ve]; ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    linarith only [e1, b1, bL, tiny, S0]
  have tle : |val tl| ≤ S * (100 / 12798) := by linarith only [b2, b1, tiny, S0]
  refine ⟨fth, ft, ?_, ?_, ?_⟩
  · have := abs_sub (val th + val tl - val y * L) (val tl)
    rw [show val th + val tl - val y * L - val tl = val th - val y * L by ring] at this
    linarith only [this, err, tle, Sth, S0]
  · linarith only [tle, Sth, S0]
  · linarith only [err, Sth, S0]

/-! ## The middle -/

/-- `2^X` is not close to 1. -/
theorem two_rpow_sub_one (X : ℝ) :
    (2 : ℝ) ^ X * (min |X| 1 / 2) ≤ |(2 : ℝ) ^ X - 1| := by
  have V0 := Mathri.Real.two_rpow_pos X
  have b : ∀ z : ℝ, 0 ≤ z → (2 : ℝ) ^ (-z) ≤ 1 - min z 1 / 2 := by
    intro z hz
    rcases le_total z 1 with h | h
    · rw [min_eq_left h]
      have := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / 2)) (p := z) (by norm_num) hz h
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      rw [show (1 : ℝ) + -(1 / 2) = 2⁻¹ by norm_num] at this
      linarith only [this]
    · rw [min_eq_right h]
      have : (2 : ℝ) ^ (-z) ≤ 2 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h])
      rw [Real.rpow_neg_one] at this
      linarith only [this]
  have m0 : 0 ≤ min |X| 1 / 2 := div_nonneg (le_min (abs_nonneg _) (by norm_num)) (by norm_num)
  rcases le_total 0 X with h | h
  · rw [abs_of_nonneg h] at m0 ⊢
    have k := b X h
    have e : (2 : ℝ) ^ X * 2 ^ (-X) = 1 := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have := mul_le_mul_of_nonneg_left k V0.le
    rw [e] at this
    refine le_trans ?_ (le_abs_self _)
    linarith only [this]
  · rw [abs_of_nonpos h] at m0 ⊢
    have k := b (-X) (by linarith only [h])
    rw [neg_neg] at k
    have v1 : (2 : ℝ) ^ X ≤ 1 := by linarith only [k, m0]
    have := mul_le_mul_of_nonneg_right v1 m0
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith only [this, k]

set_option maxHeartbeats 400000 in
/-- **The middle**: `(h + l) - 1` is faithful. -/
theorem midM_close {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {X : ℝ} {h l tl : Binary64}
    (K : KerOK true X h l tl) (hX : 61 / 1000 ≤ |X|) (ht : |val tl| ≤ |X| / 125) :
    Fin64 (midM m h l) ∧ |val (midM m h l) - ((2 : ℝ) ^ X - 1)| ≤ ulp ((2 : ℝ) ^ X - 1) := by
  obtain ⟨v1, v2, h1, h2⟩ := sizes K
  have V0 := Mathri.Real.two_rpow_pos X
  have R := two_rpow_sub_one X
  have er := K.err
  have tl1 := K.tl_le
  have ll := K.l_le
  simp only [ite_true] at er
  set V := (2 : ℝ) ^ X with hV
  set W := |V - 1| with hW
  have t0 := abs_nonneg (val tl)
  -- the error of the kernel against `W`
  have VW : V ≤ W * 33 := by
    have : 61 / 2000 ≤ min |X| 1 / 2 := by
      rw [le_div_iff₀ (by norm_num)]; exact le_min (by linarith only [hX]) (by norm_num)
    have := mul_le_mul_of_nonneg_left this V0.le
    linarith only [this, R, V0]
  have W0 : 1 / 100 ≤ W := by
    rcases le_total V (1 / 2) with c | c
    · have := neg_abs_le (V - 1); rw [← hW] at this; linarith only [this, c]
    · linarith only [VW, c]
  have er' : |val h + val l - V| ≤ W * (976 / 1000 / 2 ^ 54) := by
    refine er.trans ?_
    rcases le_total |X| 1 with c | c
    · rw [min_eq_left c] at R
      have a := mul_le_mul_of_nonneg_right ht V0.le
      linarith only [a, R, VW, V0]
    · rw [min_eq_right c] at R
      have a := mul_le_mul_of_nonneg_right tl1 V0.le
      linarith only [a, R, V0]
  have big : ∀ {z : ℝ}, z ≤ V * 8 + 8 → z ≤ 2 ^ 1000 := fun {z} hz => by
    refine hz.trans ?_
    have e : (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 := by norm_num
    rw [e] at v2
    have e2 : (2 : ℝ) ^ 1000 = 2 ^ 900 * 2 ^ 100 := by rw [← pow_add]
    have e3 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
    have e4 : (16 : ℝ) ≤ 2 ^ 100 := by norm_num
    have := mul_le_mul_of_nonneg_left e4 (by positivity : (0 : ℝ) ≤ 2 ^ 900)
    rw [e2]
    generalize (2 : ℝ) ^ 900 = P at *
    linarith only [v2, e3, this]
  have hpos : 0 < val h := by
    by_contra c
    rw [abs_of_nonpos (not_lt.1 c)] at h1
    have a := (abs_le.1 er').1
    have b := (abs_le.1 ll).2
    have : W ≤ V + 1 := (abs_sub _ _).trans (by rw [abs_of_pos V0, abs_one])
    have k := (abs_le.1 er).1
    have k2 := mul_le_mul_of_nonneg_right tl1 V0.le
    linarith only [h1, b, k, k2, V0]
  rw [abs_of_pos hpos] at h1 h2
  obtain ⟨fo, vo⟩ : Fin64 (d64 wMOne) ∧ val (d64 wMOne) = -1 := by
    obtain ⟨f, v⟩ := of_decodes (w := wMOne) (q := -1) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  -- the operands in order
  obtain ⟨a, b, fa, fb, sab, hab, a2, a3, e⟩ : ∃ a b : Binary64, Fin64 a ∧ Fin64 b ∧ val a + val b = val h - 1 ∧
      |val b| ≤ |val a| ∧ 1 / 2 ≤ |val a| ∧ |val a| ≤ V * 2 + 1 ∧ midM m h l =
        fixDD m (ExecFloat.Binary.add a b m) (ExecFloat.Binary.add (ExecFloat.Binary.sub b
          (ExecFloat.Binary.sub (ExecFloat.Binary.add a b m) a m) m) l m) := by
    have hw := (val_word_sign h K.fh)
    have pw : ExecFloat.Binary.toNatBits h < 2 ^ 63 := by
      by_contra c; exact absurd (hw.2.1 (not_lt.1 c)) (not_le.2 hpos)
    have w := word_cmp K.fh (c := 0x3ff0000000000000) (by norm_num)
    have g := word_ge K.fh (c := 0x3ff0000000000000) (by norm_num)
    have one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
    rw [one, abs_of_pos hpos, Nat.mod_eq_of_lt pw] at w g
    have tn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h)).toNat = ExecFloat.Binary.toNatBits h := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 h)
    by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h)).toNat < (0x3ff0000000000000#64).toNat
    · refine ⟨d64 wMOne, h, fo, K.fh, by rw [vo]; ring, ?_, ?_, ?_, ?_⟩
      · rw [vo, abs_neg, abs_one, abs_of_pos hpos]; rw [tn] at c; exact (w.1 c).le
      · rw [vo, abs_neg, abs_one]; norm_num
      · rw [vo, abs_neg, abs_one]; linarith only [V0]
      · unfold midM; simp only [c, ite_true]
    · have g1 : 1 ≤ val h := g (by rw [tn] at c; exact c)
      refine ⟨h, d64 wMOne, K.fh, fo, by rw [vo]; ring, ?_, ?_, ?_, ?_⟩
      · rw [vo, abs_neg, abs_one, abs_of_pos hpos]; exact g1
      · rw [abs_of_pos hpos]; linarith only [g1]
      · rw [abs_of_pos hpos]; linarith only [h2, V0]
      · unfold midM; simp only [c, ite_false]
  rw [e]
  set D := val a + val b with hD
  have hDa : |D| ≤ V * 4 + 2 := (abs_add_le _ _).trans (by linarith only [hab, a3])
  have DW : |D - (V - 1)| ≤ V / 2 ^ 48 := by
    have : D - (V - 1) = (val h + val l - V) - val l := by rw [sab]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    have k2 := mul_le_mul_of_nonneg_right tl1 V0.le
    linarith only [er, k2, ll, V0]
  have D2 := abs_le.1 (abs_abs_sub_abs_le_abs_sub D (V - 1))
  rw [← hW] at D2
  have tiny : (1 : ℝ) / 2 ^ 1073 ≤ W / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right W0 (by positivity))
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num : (100 : ℝ) * 2 ^ 200 ≤ 2 ^ 207)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fs, es⟩ := addE m fa fb (big (by rw [← hD]; linarith only [hDa, V0]))
  have vs := (addM_spec m fa fb ((big (by rw [← hD]; linarith only [hDa, V0])).trans big1023)).2
  rw [← hD] at es
  set s := ExecFloat.Binary.add a b m
  have g : OnGrid (val s - val a) := by
    have := onGrid_neg (f2s_first_onGrid m (onGrid_val fa) (onGrid_val fb) hab
      (le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ -1)) (by
        rw [zpow_neg_one]; linarith only [a2])))
    rwa [← vs, neg_sub] at this
  have bs := abs_le_of_sub es
  obtain ⟨fd, vd⟩ := subM_exact m fs fa (by
    refine (big ?_).trans big1023
    refine (abs_sub _ _).trans ?_
    linarith only [bs, hDa, a3, tiny, D2.2, DW, V0, VW, abs_nonneg D]) g
  set d := ExecFloat.Binary.sub s a m
  have ebd : val b - val d = D - val s := by rw [vd, hD]; ring
  have bbd : |val b - val d| ≤ |D| / 2 ^ 52 + 1 / 2 ^ 1073 := by rw [ebd, abs_sub_comm]; exact es
  have big2 : |val b - val d| ≤ 2 ^ 1000 := big (by
    linarith only [bbd, hDa, tiny, D2.2, DW, V0, VW, abs_nonneg D])
  obtain ⟨fe, ve⟩ := subM_spec m fb fd (big2.trans big1023)
  have ee := rel m (val b - val d)
  rw [← ve] at ee
  set e' := ExecFloat.Binary.sub b d m
  have be := abs_le_of_sub ee
  have DWb : |D| ≤ W * 2 := by linarith only [D2.2, DW, VW, W0]
  have bl : |val e' + val l| ≤ W / 2 ^ 43 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [be, bbd, DWb, ll, VW, tiny, W0]
  obtain ⟨fL, eL⟩ := addE m fe K.fl (big (by linarith only [bl, D2.2, D2.1, hDa, DW, V0, W0]))
  set l' := ExecFloat.Binary.add e' l m
  have bL := abs_le_of_sub eL
  have sW := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val s) D)
  have slo : W * (99 / 100) ≤ |val s| := by linarith only [sW.1, es, D2.1, DW, VW, DWb, tiny, W0]
  have k1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 20 := by
    rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine fixDD_faithful hm fs fL ?_ ?_ ?_ ?_ ?_
  · exact k1000.trans (by linarith only [slo, W0])
  · refine le_trans (big ?_) (by norm_num)
    linarith only [bs, hDa, tiny, DWb, DW, D2.1, D2.2, V0, abs_nonneg D]
  · linarith only [bL, bl, slo, tiny, W0]
  · rw [← hW]; exact k1000.trans (by linarith only [W0])
  · rw [← hW]
    have id : val s + val l' - (V - 1) =
        (val l' - (val e' + val l)) + (val e' - (val b - val d)) + (val h + val l - V) := by
      rw [ebd, sab]; ring
    rw [id]
    have a1 := abs_add_le ((val l' - (val e' + val l)) + (val e' - (val b - val d))) (val h + val l - V)
    have a2 := abs_add_le (val l' - (val e' + val l)) (val e' - (val b - val d))
    linarith only [a1, a2, eL, ee, bl, bbd, DWb, er', tiny, W0]

/-! ## Near 1 -/

/-- **Near 1**: the polynomial path. -/
theorem nearM_close {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {X : ℝ} {th tl : Binary64}
    (fh : Fin64 th) (fl : Fin64 tl) (h0 : 1 / 2 ^ 57 ≤ |val th|) (h1 : |val th| ≤ 1 / 16)
    (hl : |val tl| ≤ |val th| / 127) (hX : |val th - X| ≤ |val th| / 120)
    (he : |val th + val tl - X| ≤ |val th| * (68 / 100 / 2 ^ 56)) :
    Fin64 (nearM m th tl) ∧ |val (nearM m th tl) - ((2 : ℝ) ^ X - 1)| ≤ ulp ((2 : ℝ) ^ X - 1) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have A0 : 0 < |val th| := lt_of_lt_of_le (by positivity) h0
  obtain ⟨fp, fq, e1, e2, e3⟩ := ln_mul m fh fl
    (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0)
    (h1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))) (by linarith only [hl, A0])
  have key : nearM m th tl = fixDD m (Mathri.Expm1.ddArm m (lnDD m th tl).1 (lnDD m th tl).2).1
    (Mathri.Expm1.ddArm m (lnDD m th tl).1 (lnDD m th tl).2).2.1 := rfl
  rw [key]
  unfold lnDD
  dsimp only
  set p := ExecFloat.Binary.mul th (d64 wLnH) m
  set q := ExecFloat.Binary.add (ExecFloat.Binary.fma th (d64 wLnH) (-p) m)
    (ExecFloat.Binary.fma th (d64 wLnL) (ExecFloat.Binary.mul tl (d64 wLnH) m) m) m
  set A := |val th| with hA
  have aL : |val th * Real.log 2| = A * Real.log 2 := by
    rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
  have L1 := mul_le_mul_of_nonneg_left l1.le A0.le
  have L2 := mul_le_mul_of_nonneg_left l2.le A0.le
  have P := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val p) (val th * Real.log 2))
  rw [aL] at P
  have plo : A * (693 / 1000) ≤ |val p| := by linarith only [P.1, e1, L1, A0]
  have phi : |val p| ≤ A * (694 / 1000) := by linarith only [P.2, e1, L2, A0]
  have tiny : (1 : ℝ) / 2 ^ 1073 ≤ A / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by positivity))
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : ∀ {z : ℝ}, z ≤ 1 → z ≤ 2 ^ 1000 := fun h => h.trans (one_le_pow₀ (by norm_num))
  have pq : |val p + val q| ≤ A * (700 / 1000) := (abs_add_le _ _).trans (by linarith only [phi, e2, A0])
  obtain ⟨fy, ey⟩ := addE m fp fq (big (by linarith only [pq, h1]))
  have vy := (addM_spec m fp fq ((big (by linarith only [pq, h1])).trans big1023)).2
  set yh := ExecFloat.Binary.add p q m
  have g : OnGrid (val p - val yh) := by
    rw [vy]
    refine f2s_first_onGrid m (onGrid_val fp) (onGrid_val fq) (by linarith only [plo, e2, A0]) ?_
    refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ -60)) ?_
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 57 * (1 / 8) by norm_num]
    linarith only [plo, h0]
  have by1 := abs_le_of_sub ey
  have e5 : |val p - val yh + val q| ≤ A * (701 / 1000 / 2 ^ 52) := by
    rw [show val p - val yh + val q = val p + val q - val yh by ring, abs_sub_comm]
    linarith only [ey, pq, tiny, A0]
  obtain ⟨fd, vd⟩ := subM_exact m fp fy ((big (by
    refine (abs_sub _ _).trans ?_; linarith only [phi, by1, pq, h1, tiny])).trans big1023) g
  obtain ⟨fL, eL⟩ := addE m fd fq (big (by rw [vd]; linarith only [e5, h1]))
  rw [vd] at eL
  set yl := ExecFloat.Binary.add (ExecFloat.Binary.sub p yh m) q m
  have Yd := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val yh) (val p + val q))
  have pq' : A * (687 / 1000) ≤ |val p + val q| := by
    have := abs_sub_abs_le_abs_sub (val p) (-val q)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith only [this, plo, e2, A0]
  have ylo : A * (686 / 1000) ≤ |val yh| := by linarith only [Yd.1, ey, pq, pq', tiny, A0]
  have yhi : |val yh| ≤ A * (701 / 1000) := by linarith only [by1, pq, tiny, A0]
  have bl := abs_le_of_sub eL
  have yll : |val yl| ≤ A * (702 / 1000 / 2 ^ 52) := by linarith only [bl, e5, tiny, A0]
  set t := val yh + val yl with ht
  obtain ⟨δ, hδ, H⟩ := Mathri.Expm1.ddArm_spec m (t := t) fy fL (by
      refine le_trans ?_ ylo
      have := mul_le_mul_of_nonneg_right h0 (by norm_num : (0 : ℝ) ≤ 686 / 1000)
      exact le_trans (by norm_num) this) (by linarith only [yhi, h1]) (by linarith only [yll, ylo, A0]) (by
      rw [show t - val yh = val yl by rw [ht]; ring]; linarith only [yll, ylo, A0]) (by
      rw [show t - val yh - val yl = 0 by rw [ht]; ring, abs_zero]; positivity)
  have B := H.err
  have low : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 70 := by
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- the exponent
  set τ := X * Real.log 2 with hτ
  have eV : (2 : ℝ) ^ X = Real.exp τ := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have d1 : |t - τ| ≤ A * (98 / 100 / 2 ^ 56) := by
    have id : t - τ = (val yl - (val p - val yh + val q)) + (val p + val q - (val th + val tl) * Real.log 2) +
        (val th + val tl - X) * Real.log 2 := by rw [ht, hτ]; ring
    rw [id]
    have a1 := abs_add_le ((val yl - (val p - val yh + val q)) + (val p + val q - (val th + val tl) * Real.log 2))
      ((val th + val tl - X) * Real.log 2)
    have a2 := abs_add_le (val yl - (val p - val yh + val q)) (val p + val q - (val th + val tl) * Real.log 2)
    have a3 : |(val th + val tl - X) * Real.log 2| ≤ A * (68 / 100 / 2 ^ 56) * (6931472 / 10000000) := by
      rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
      exact mul_le_mul he (by linarith only [l2]) (by linarith only [l1]) (by positivity)
    linarith only [a1, a2, a3, eL, e5, e3, tiny, A0]
  have aτ : |τ| = |X| * Real.log 2 := by rw [hτ, abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
  have X1 := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val th) X)
  have τlo : A * (687 / 1000) ≤ |τ| := by
    rw [aτ]
    have a : A * (119 / 120) ≤ |X| := by linarith only [X1.2, hX]
    have := mul_le_mul a l1.le (by norm_num) (abs_nonneg _)
    linarith only [this, A0]
  have τhi : |τ| ≤ 1 / 22 := by
    rw [aτ]
    have a : |X| ≤ 1 / 16 * (121 / 120) := by linarith only [X1.1, hX, h1]
    have := mul_le_mul a l2.le (by linarith only [l1]) (by norm_num)
    linarith only [this]
  have E := Real.abs_exp_sub_one_sub_id_le (x := τ) (τhi.trans (by norm_num))
  rw [← sq_abs] at E
  have sq : |τ| ^ 2 ≤ |τ| * (1 / 22) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left τhi (abs_nonneg _)
  have Vlo : A * (655 / 1000) ≤ |Real.exp τ - 1| := by
    have := abs_sub_abs_le_abs_sub τ (Real.exp τ - 1)
    rw [abs_sub_comm τ] at this
    linarith only [this, E, sq, τlo, A0]
  have D : |Real.exp t - Real.exp τ| ≤ A * (106 / 100 / 2 ^ 56) := by
    have id : Real.exp t - Real.exp τ = Real.exp τ * (Real.exp (t - τ) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
    have b1 : |Real.exp τ| ≤ 1 + 1 / 20 := by
      have := abs_add_le (Real.exp τ - 1) 1
      rw [sub_add_cancel, abs_one] at this
      have k := abs_le_of_sub E
      linarith only [this, k, sq, τhi]
    have s1 : |t - τ| ≤ 1 / 2 ^ 56 := by linarith only [d1, h1]
    have E2 := Real.abs_exp_sub_one_sub_id_le (x := t - τ) (s1.trans (by norm_num))
    rw [← sq_abs] at E2
    have sq2 : |t - τ| ^ 2 ≤ |t - τ| * (1 / 2 ^ 56) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left s1 (abs_nonneg _)
    have b2 := abs_le_of_sub E2
    rw [id, abs_mul]
    have := mul_le_mul b1 (show |Real.exp (t - τ) - 1| ≤ A * (981 / 1000 / 2 ^ 56) by
      linarith only [b2, sq2, d1, A0]) (abs_nonneg _) (by norm_num)
    linarith only [this, A0]
  rw [eV]
  refine fixDD_faithful hm H.fs H.fl (low.trans H.s_ge)
    (H.s_le.trans (one_le_zpow₀ (by norm_num) (by norm_num))) H.l_le ?_ ?_
  · refine le_trans low (le_trans ?_ Vlo)
    have := mul_le_mul_of_nonneg_right h0 (by norm_num : (0 : ℝ) ≤ 655 / 1000)
    exact le_trans (by norm_num) this
  · have := abs_sub_le (val (Mathri.Expm1.ddArm m yh yl).1 + val (Mathri.Expm1.ddArm m yh yl).2.1) (Real.exp t - 1)
      (Real.exp τ - 1)
    rw [show Real.exp t - 1 - (Real.exp τ - 1) = Real.exp t - Real.exp τ by ring] at this
    linarith only [this, B, hδ, D, Vlo, yhi, A0]

/-! ## Tiny exponents -/

/-- A faithful value scaled back by `2^-600`, where the result is normal. -/
theorem unscale (m : Mode) {z : Binary64} {v : ℝ} (fz : Fin64 z) (ez : |val z - v * 2 ^ (600 : ℤ)| ≤ ulp (v * 2 ^ (600 : ℤ)))
    (v0 : (2 : ℝ) ^ (-1022 : ℤ) * (1 + 1 / 2 ^ 42) ≤ |v|) (v1 : |v| ≤ 1) :
    Fin64 (ExecFloat.Binary.mul z (d64 wDn) m) ∧ |val (ExecFloat.Binary.mul z (d64 wDn) m) - v| ≤ ulp v := by
  obtain ⟨fD, vD⟩ : Fin64 (d64 wDn) ∧ val (d64 wDn) = 2 ^ (-600 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wDn) (q := 2 ^ (-600 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have P0 : (0 : ℝ) < 2 ^ (600 : ℤ) := two_zpow_pos _
  have back : ∀ w : ℝ, w * 2 ^ (600 : ℤ) * 2 ^ (-600 : ℤ) = w := fun w => by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), show (600 : ℤ) + -600 = 0 by norm_num, zpow_zero, mul_one]
  have v1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := le_trans (le_mul_of_one_le_right (two_zpow_pos _).le (by norm_num)) v0
  set V := v * 2 ^ (600 : ℤ) with hVd
  have aV : |V| = |v| * 2 ^ (600 : ℤ) := by rw [hVd, abs_mul, abs_of_pos P0]
  have Vlow : (2 : ℝ) ^ (-422 : ℤ) ≤ |V| := by
    rw [aV, show (-422 : ℤ) = -1022 + 600 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right v1022 P0.le
  have hV0 : V ≠ 0 := by
    intro h; rw [h, abs_zero] at Vlow; exact absurd Vlow (not_le.2 (two_zpow_pos _))
  have uV : ulp V ≤ |V| * (1 / 2 ^ 50) := by
    obtain ⟨E, b1, b2⟩ := exists_binade hV0
    have hE : -1021 ≤ E + 1 := by
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_le_of_lt Vlow b2)
      omega
    refine (ulp_le_of_lt hV0 hE b2).trans ?_
    rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_right b1 (two_zpow_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  have Z := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val z) V)
  have zlo : |V| * (1 - 1 / 2 ^ 50) ≤ |val z| := by linarith only [Z.1, ez, uV]
  have zhi : |val z| ≤ |V| * 2 := by linarith only [Z.2, ez, uV, abs_nonneg V]
  have sc : ∀ w : ℝ, |w * 2 ^ (-600 : ℤ)| = |w| * 2 ^ (-600 : ℤ) := fun w => by
    rw [abs_mul, abs_of_pos (two_zpow_pos _)]
  have Vb : |V| * 2 ^ (-600 : ℤ) = |v| := by rw [← sc, hVd, back]
  have zs : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z * 2 ^ (-600 : ℤ)| := by
    rw [sc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right zlo (two_zpow_pos (-600)).le)
    rw [show |V| * (1 - 1 / 2 ^ 50) * 2 ^ (-600 : ℤ) = |V| * 2 ^ (-600 : ℤ) * (1 - 1 / 2 ^ 50) by ring, Vb]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right v0 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 50))
    rw [mul_assoc]
    exact le_mul_of_one_le_right (two_zpow_pos _).le (by norm_num)
  have V1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| := le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) Vlow
  have za : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val z| := by
    refine le_trans ?_ (le_trans (mul_le_mul Vlow (show (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 50 by norm_num) (by norm_num)
      (abs_nonneg _)) zlo)
    rw [show (2 : ℝ) ^ (-422 : ℤ) * (1 / 2) = 2 ^ (-423 : ℤ) by
      rw [show (-423 : ℤ) = -422 + -1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hr := roundAtM_mul_two_zpow m (-600) (v := val z) za zs
  rw [roundAtM_of_onGrid m (onGrid_val fz)] at hr
  have zb : |val z * 2 ^ (-600 : ℤ)| ≤ 2 ^ (1023 : ℤ) := by
    rw [sc]
    refine (mul_le_mul_of_nonneg_right zhi (two_zpow_pos (-600)).le).trans ?_
    rw [show |V| * 2 * 2 ^ (-600 : ℤ) = |V| * 2 ^ (-600 : ℤ) * 2 by ring, Vb]
    refine le_trans (by linarith only [v1] : |v| * 2 ≤ 2 ^ (1 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fo, vo⟩ := mulM_spec m fz fD (by rw [vD]; exact zb)
  rw [vD, hr] at vo
  refine ⟨fo, ?_⟩
  have su := ulp_mul_two_zpow (v := V) (-600) V1022 (by rw [sc, Vb]; exact v1022)
  rw [hVd, back, ← hVd] at su
  rw [vo, su]
  conv_lhs => rw [show v = V * 2 ^ (-600 : ℤ) by rw [hVd, back], ← sub_mul, sc]
  exact mul_le_mul_of_nonneg_right ez (two_zpow_pos _).le

/-- **A tiny exponent**: the product with the natural logarithm. -/
theorem tinyM_close {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {L r : ℝ} {y sh lo m2 : Binary64}
    (H : LogOK true L r sh lo m2) (fy : Fin64 y) (h0 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val y * val sh|)
    (h1 : |val y * val sh| ≤ 1 / 2 ^ 56) :
    Fin64 (tinyM m y sh lo) ∧ |val (tinyM m y sh lo) - ((2 : ℝ) ^ (val y * L) - 1)| ≤ ulp ((2 : ℝ) ^ (val y * L) - 1) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨q1, q2⟩ := log_rel H
  have s1 := H.s1
  have s2 := H.s2
  have S0 : 0 < |val sh| := lt_of_lt_of_le (by positivity) s1
  obtain ⟨fg, fd, e1, e2, e3⟩ := ln_mul m H.fsh H.flo
    (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) s1)
    (s2.trans (le_trans (by norm_num : (1101 : ℝ) ≤ 2 ^ 11) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (by linarith only [q1, S0])
  obtain ⟨fU, vU⟩ : Fin64 (d64 wUp) ∧ val (d64 wUp) = 2 ^ (600 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wUp) (q := 2 ^ (600 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have P0 : (0 : ℝ) < 2 ^ (600 : ℤ) := two_zpow_pos _
  have P1 : (2 : ℝ) ^ (600 : ℤ) = 2 ^ 600 := by norm_num
  have y62 : |val y| ≤ 2 ^ 6 := by
    have := mul_le_mul_of_nonneg_left s1 (abs_nonneg (val y))
    rw [← abs_mul] at this
    have k := this.trans h1
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at k
    have : (2 : ℝ) ^ 62 = 2 ^ 6 * 2 ^ 56 := by norm_num
    rw [this] at k
    exact le_of_mul_le_mul_right k (by positivity)
  unfold tinyM
  dsimp only
  set g := ExecFloat.Binary.mul sh (d64 wLnH) m
  set d := ExecFloat.Binary.add (ExecFloat.Binary.fma sh (d64 wLnH) (-g) m)
    (ExecFloat.Binary.fma sh (d64 wLnL) (ExecFloat.Binary.mul lo (d64 wLnH) m) m) m
  obtain ⟨fY, vY⟩ := mulM_exact m fy fU (by
      rw [vU, abs_mul, abs_of_pos P0, P1]
      refine (mul_le_mul_of_nonneg_right y62 (by positivity)).trans ?_
      rw [← pow_add]
      exact (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans big1023) (by
      obtain ⟨M, e, hv, hM, he⟩ := onGrid_val fy
      refine ⟨M, e + 600, ?_, hM, by omega⟩
      rw [vU, hv, zpow_add₀ (by norm_num), mul_assoc])
  rw [vU] at vY
  set Y := ExecFloat.Binary.mul y (d64 wUp) m
  set T := |val Y * val sh| with hT
  have eT : T = |val y * val sh| * 2 ^ (600 : ℤ) := by
    rw [hT, vY, show val y * 2 ^ (600 : ℤ) * val sh = val y * val sh * 2 ^ (600 : ℤ) by ring, abs_mul, abs_of_pos P0]
  have eT' : T = |val Y| * |val sh| := abs_mul _ _
  have Tlo : 1 / 2 ^ 421 ≤ T := by
    rw [eT, show (1 : ℝ) / 2 ^ 421 = 2 ^ (-1021 : ℤ) * 2 ^ (600 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_right h0 P0.le
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) Tlo
  have Thi : T ≤ 2 ^ 600 := by
    rw [eT, P1]
    exact mul_le_of_le_one_left (by positivity) (h1.trans (by norm_num))
  have big : 4 * T ≤ 2 ^ 1000 := by
    refine (mul_le_mul_of_nonneg_left Thi (by norm_num)).trans ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tiny : (1 : ℝ) / 2 ^ 1073 ≤ T / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right Tlo (by positivity))
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have up : ∀ {z c : ℝ}, |z| ≤ |val sh| * c → |val Y * z| ≤ T * c := fun h => by
    rw [abs_mul, eT', mul_assoc]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have G := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val g) (val sh * Real.log 2))
  have aL : |val sh * Real.log 2| = |val sh| * Real.log 2 := by
    rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
  rw [aL] at G
  have L1 := mul_le_mul_of_nonneg_left l1.le S0.le
  have L2 := mul_le_mul_of_nonneg_left l2.le S0.le
  have gl : |val sh| * (693 / 1000) ≤ |val g| := by linarith only [G.1, e1, L1, S0]
  have gh : |val g| ≤ |val sh| * (694 / 1000) := by linarith only [G.2, e1, L2, S0]
  have Yg := up gh
  have Ygl : T * (693 / 1000) ≤ |val Y * val g| := by
    rw [abs_mul, eT', mul_assoc]; exact mul_le_mul_of_nonneg_left gl (abs_nonneg _)
  have Yd := up e2
  obtain ⟨fp, ep⟩ := mulE m fY fg (by linarith only [Yg, big, T0])
  have Y0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val Y| := by
    have : T ≤ |val Y| * 2 ^ 11 := by
      rw [eT']; exact mul_le_mul_of_nonneg_left (s2.trans (by norm_num)) (abs_nonneg _)
    have k := Tlo.trans this
    have : (1 : ℝ) / 2 ^ 421 = 1 / 2 ^ 432 * 2 ^ 11 := by
      rw [show (432 : ℕ) = 421 + 11 from rfl, pow_add]; field_simp
    rw [this] at k
    refine le_trans ?_ (le_of_mul_le_mul_right k (by positivity))
    rw [show (1 : ℝ) / 2 ^ 432 = 2 ^ (-432 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val g| := by
    refine le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-484 : ℤ) ≤ -64)) ?_) gl
    have := mul_le_mul_of_nonneg_right s1 (by norm_num : (0 : ℝ) ≤ 693 / 1000)
    exact le_trans (by norm_num) this
  obtain ⟨fe, ve⟩ := fmaX m fY fg Y0 g0 (by linarith only [Yg, big, T0])
  set p := ExecFloat.Binary.mul Y g m
  set e := ExecFloat.Binary.fma Y g (-p) m
  have be : |val e| ≤ T * (695 / 1000 / 2 ^ 52) := by
    rw [ve, abs_sub_comm]
    linarith only [ep, Yg, tiny, T0]
  have b1 : |val Y * val d + val e| ≤ T * (591 / 100000) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [Yd, be, T0]
  obtain ⟨fq, eq⟩ := fmaE' m fY fd fe (by linarith only [b1, big, T0])
  set q := ExecFloat.Binary.fma Y d e m
  have b2 := abs_le_of_sub eq
  -- the value
  set X := val y * L with hX
  set τ := X * Real.log 2 with hτ
  have eV : (2 : ℝ) ^ X = Real.exp τ := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have Lh : |L| ≤ |val sh| * (1009 / 1000) := by
    have a := abs_add_le (val sh + val lo) (-(val sh + val lo - L))
    rw [abs_neg, show val sh + val lo + -(val sh + val lo - L) = L by ring] at a
    have b := abs_add_le (val sh) (val lo)
    linarith only [a, b, q1, q2, S0]
  have t56 : |τ| ≤ 70 / 100 / 2 ^ 56 := by
    rw [hτ, hX, abs_mul, abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
    have a := mul_le_mul_of_nonneg_left Lh (abs_nonneg (val y))
    have b : |val y| * (|val sh| * (1009 / 1000)) ≤ 1 / 2 ^ 56 * (1009 / 1000) := by
      rw [← mul_assoc, ← abs_mul]; exact mul_le_mul_of_nonneg_right h1 (by norm_num)
    have := mul_le_mul (a.trans b) l2.le (by linarith only [l1]) (by positivity)
    linarith only [this]
  have E := Real.abs_exp_sub_one_sub_id_le (x := τ) (t56.trans (by norm_num))
  rw [← sq_abs] at E
  have sq1 : |τ| ^ 2 ≤ |τ| * (70 / 100 / 2 ^ 56) := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_left t56 (abs_nonneg _)
  have up' : ∀ {z c : ℝ}, |z| ≤ |val sh| * c → |val y * z * 2 ^ (600 : ℤ)| ≤ T * c := fun {z c} h => by
    rw [show val y * z * 2 ^ (600 : ℤ) = val Y * z by rw [vY]; ring]; exact up h
  have aτ : |τ| * 2 ^ (600 : ℤ) ≤ T * (700 / 1000) := by
    have : |L * Real.log 2| ≤ |val sh| * (700 / 1000) := by
      rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
      have := mul_le_mul Lh l2.le (by linarith only [l1]) (by positivity)
      linarith only [this, S0]
    have k := up' this
    rwa [show val y * (L * Real.log 2) * 2 ^ (600 : ℤ) = τ * 2 ^ (600 : ℤ) by rw [hτ, hX]; ring, abs_mul,
      abs_of_pos P0] at k
  set V := (Real.exp τ - 1) * 2 ^ (600 : ℤ) with hVd
  have e1V : |V - τ * 2 ^ (600 : ℤ)| ≤ T * (49 / 100 / 2 ^ 56) := by
    rw [hVd, ← sub_mul, abs_mul, abs_of_pos P0]
    have := mul_le_mul_of_nonneg_right (E.trans sq1) P0.le
    linarith only [this, aτ]
  have dg : |val g + val d - L * Real.log 2| ≤ |val sh| * (88 / 100 / 2 ^ 56) := by
    have id : val g + val d - L * Real.log 2 =
        (val g + val d - (val sh + val lo) * Real.log 2) + (val sh + val lo - L) * Real.log 2 := by ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    have a : |(val sh + val lo - L) * Real.log 2| ≤ |val sh| * (54 / 100 / 2 ^ 56) * (6931472 / 10000000) := by
      rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
      exact mul_le_mul q2 (by linarith only [l2]) (by linarith only [l1]) (by positivity)
    linarith only [a, e3, S0]
  have dY := up dg
  rw [mul_sub] at dY
  have hL' : val Y * (L * Real.log 2) = τ * 2 ^ (600 : ℤ) := by rw [vY, hτ, hX]; ring
  rw [hL'] at dY
  have err : |val p + val q - V| ≤ T * (147 / 100 / 2 ^ 56) := by
    have id : val p + val q - V = (val q - (val Y * val d + val e)) +
        (val Y * (val g + val d) - τ * 2 ^ (600 : ℤ)) - (V - τ * 2 ^ (600 : ℤ)) := by rw [ve]; ring
    rw [id]
    have a1 := abs_sub ((val q - (val Y * val d + val e)) + (val Y * (val g + val d) - τ * 2 ^ (600 : ℤ)))
      (V - τ * 2 ^ (600 : ℤ))
    have a2 := abs_add_le (val q - (val Y * val d + val e)) (val Y * (val g + val d) - τ * 2 ^ (600 : ℤ))
    have e4 := eq.trans (show _ ≤ T * (95 / 1000 / 2 ^ 56) by linarith only [b1, tiny, T0])
    refine a1.trans ((add_le_add (a2.trans (add_le_add e4 dY)) e1V).trans ?_)
    linarith only [T0]
  have aq : |val q| ≤ T * (592 / 100000) := by linarith only [b2, b1, tiny, T0]
  have Pd := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val p) (val Y * val g))
  have plo : T * (692 / 1000) ≤ |val p| := by linarith only [Pd.1, ep, Ygl, Yg, tiny, T0]
  have phi : |val p| ≤ T * (695 / 1000) := by linarith only [Pd.2, ep, Yg, tiny, T0]
  have Vlo : T * (686 / 1000) ≤ |V| := by
    have a := abs_sub_abs_le_abs_sub (val p) (val p - V)
    rw [sub_sub_cancel] at a
    have b := abs_add_le (val p + val q - V) (-val q)
    rw [abs_neg, show val p + val q - V + -val q = val p - V by ring] at b
    linarith only [a, b, aq, err, plo, T0]
  have low : (2 : ℝ) ^ (-1000 : ℤ) ≤ T * (1 / 2) := by
    have := mul_le_mul_of_nonneg_right Tlo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine le_trans ?_ this
    rw [show (1 : ℝ) / 2 ^ 421 * (1 / 2) = 2 ^ (-422 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have high : T ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 by norm_num]
    linarith only [big, T0]
  obtain ⟨fz, ez⟩ := fixDD_faithful hm fp fq (low.trans (by linarith only [plo, T0]))
    (le_trans (by linarith only [phi, T0]) high) (by linarith only [aq, plo, T0]) (v := V)
    (low.trans (by linarith only [Vlo, T0])) (by linarith only [err, Vlo, T0])
  rw [eV]
  have aV : |V| = |Real.exp τ - 1| * 2 ^ (600 : ℤ) := by rw [hVd, abs_mul, abs_of_pos P0]
  refine unscale m fz ez ?_ ?_
  · refine le_of_mul_le_mul_right ?_ P0
    rw [← aV]
    refine le_trans ?_ Vlo
    rw [eT]
    have := mul_le_mul_of_nonneg_right h0 (mul_nonneg P0.le (by norm_num : (0 : ℝ) ≤ 686 / 1000))
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (by norm_num :
      (1 + 1 / 2 ^ 42) / 2 ≤ (686 : ℝ) / 1000) (mul_pos (two_zpow_pos (-1021)) P0).le)) (le_trans (le_of_eq (mul_assoc _ _ _)) (le_of_le_of_eq this ?_))
    · rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    · ring
  · have := abs_le_of_sub E
    exact this.trans (by linarith only [sq1, t56, abs_nonneg τ])

end Mathri.Special.Powm1.F64.Any
