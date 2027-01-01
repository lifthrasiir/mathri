/-
The logarithm of `Mathri.Pow.F64.AnyMode.LiteKer` in any rounding mode: `t = y·l` is within `12.5·2^-53` of
`y·log2 x`, relatively (`tV_spec`).
-/
module

public import Mathri.Pow.F64.AnyMode.LiteKer
public import Mathri.Pow.F64.AnyMode.Spec
import Mathri.Pow.F64.AnyMode.Shift
import Mathri.Pow.F64.AnyMode.Log
import Mathri.Pow.F64.CR.DdData
import Mathri.Pow.F64.CR.DdRed
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.Lite

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd)
open Mathri.Exp2 (tabW)
open Mathri.Pow.F64.Fs (wC1h)
open Mathri.Pow.F64.Dd (wK ddTabOK ddTab4OK ddIn_row ddTab4_spec kOf tabAt rOf rOf_val)
open Mathri.Pow.F64.Lite (p12 p12_ok sOf InS inS_r)

set_option exponentiation.threshold 2000

private theorem hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) := of_decodes h

/-- `k`, exact in every mode. -/
private theorem k_spec (m : Mode) (w : BitVec 64) (hw : w.toNat ≤ 2048) :
    Fin64 (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (0x4338000000000000#64 + w).toNat) (d64 wK) m) ∧
      val (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (0x4338000000000000#64 + w).toNat) (d64 wK) m) =
        (((w.toNat : ℤ) - 1024 : ℤ) : ℝ) := by
  have hkw : (0x4338000000000000#64 + w).toNat =
      (if false = true then 2 ^ 63 else 0) + 1075 * 2 ^ 52 + (2 ^ 51 + w.toNat) := by
    rw [BitVec.toNat_add, show (0x4338000000000000#64).toNat = 4843621399236968448 from rfl, ite_eq_right (by simp)]
    omega
  obtain ⟨fc, vc⟩ := val_ofNatBits_normal false 1075 (2 ^ 51 + w.toNat) (by norm_num) (by norm_num) (by omega)
  rw [← hkw] at fc vc
  obtain ⟨fa, va⟩ := cst (w := wK) (q := 6755399441056768) (by decide +kernel)
  have ek : val (ExecFloat.Binary.ofNatBits (0x4338000000000000#64 + w).toNat : Binary64) - val (d64 wK) =
      (((w.toNat : ℤ) - 1024 : ℤ) : ℝ) := by
    rw [vc, va, show ((1075 : ℕ) : ℤ) - 1075 = 0 by norm_num]
    simp only [Bool.false_eq_true, ite_false, zpow_zero]
    push_cast; ring
  have hk : |((((w.toNat : ℤ) - 1024 : ℤ)) : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |(w.toNat : ℤ) - 1024| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  obtain ⟨f, v⟩ := subM_exact m fc fa (by rw [ek]; exact hk.trans (by norm_num))
    (by rw [ek]; exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega))
  exact ⟨f, v.trans ek⟩

/-- `s` of the mode against that of round-to-nearest. -/
private theorem sM_spec (m : Mode) {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true)
    {x : Binary64} (fx : Fin64 x) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) (hX : Real.logb 2 (val x) ≠ 0) :
    Fin64 (sM m T x) ∧ |val (sM m T x) - val (sOf T x)| ≤ 31 / 10 / 2 ^ 53 * |Real.logb 2 (val x)| := by
  have I := inS_r false hT h4 fx h hX
  obtain ⟨q, j, q1, hj, hq, -, -, R, z, -, -, -, -, -, -, -, -, -, -, -, t3, fk, vk⟩ := ddIn_row hT fx h
  obtain ⟨f3, e3, -⟩ := ddTab4_spec h4 hj
  obtain ⟨fa, va⟩ := k_spec m ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) (by rw [hq]; exact q1)
  rw [hq] at va
  have b3 : |val (tabW T (4 * j + 3))| ≤ 53 / 100 := by
    have s := abs_add_le (val (tabW T (4 * j + 1))) (val (tabW T (4 * j + 2)))
    have a := abs_le_of_sub e3
    have c : |val (tabW T (4 * j + 1))| + |val (tabW T (4 * j + 2))| ≤ 521 / 1000 := by
      rcases R.row with c | c
      · rw [c.2.1, c.2.2, abs_zero]; norm_num
      · linarith only [c.2.2.1, c.2.2.2.1]
    linarith only [s, a, c]
  have es : sM m T x = ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits
      (0x4338000000000000#64 + ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52)).toNat) (d64 wK) m)
      (tabW T (4 * j + 3)) m := by rw [← t3]; rfl
  have en : sOf T x = ExecFloat.Binary.add (kOf x) (tabW T (4 * j + 3)) .nearest := by rw [← t3]; rfl
  have fs := I.fs
  have hs := I.err
  have hr := I.hr
  have hrL := I.hrL
  rw [en] at hs ⊢
  rw [es]
  generalize ExecFloat.Binary.sub _ (d64 wK) m = A at *
  generalize tabW T (4 * j + 3) = B at *
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (q : ℤ) - 1024 := ⟨_, rfl⟩
  rw [← hk] at va vk
  have kb : |(k : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have sb : |(k : ℝ) + val B| ≤ 1025 := (abs_add_le _ _).trans (by linarith only [kb, b3])
  have big : (1025 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  by_cases h0 : k = 0
  · have g : OnGrid (val B) := onGrid_val f3
    have eA : val A + val B = val B := by rw [va, h0, Int.cast_zero, zero_add]
    have eK : val (kOf x) + val B = val B := by rw [vk, h0, Int.cast_zero, zero_add]
    have bb : |val B| ≤ 2 ^ (1023 : ℤ) := b3.trans (by norm_num)
    obtain ⟨f1, v1⟩ := addM_exact m fa f3 (by rw [eA]; exact bb) (by rw [eA]; exact g)
    obtain ⟨-, v2⟩ := addM_exact .nearest fk f3 (by rw [eK]; exact bb) (by rw [eK]; exact g)
    refine ⟨f1, ?_⟩
    rw [v1, v2, eA, eK, sub_self, abs_zero]; positivity
  · obtain ⟨f1, e1⟩ := addM_err m fa f3 (by rw [va]; exact sb.trans big)
    have n2 := add_fin fk f3 (by rw [vk]; exact sb.trans big)
    have e2 := roundAt_err (val (kOf x) + val B)
    rw [← add_val n2] at e2
    change |val (ExecFloat.Binary.add (kOf x) B .nearest) - _| ≤ _ at e2
    rw [va, hu] at e1
    rw [vk, hu] at e2
    refine ⟨f1, ?_⟩
    have k1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have lo : 47 / 100 ≤ |(k : ℝ) + val B| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-val B)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, k1, b3]
    have l := Mathri.Real.abs_logb2_one_add_le (hr.trans (by norm_num))
    have t := abs_sub_le (val (ExecFloat.Binary.add A B m)) ((k : ℝ) + val B)
      (val (ExecFloat.Binary.add (kOf x) B .nearest))
    rw [abs_sub_comm ((k : ℝ) + val B)] at t
    -- `|k + B|` against `|L|`
    have c := abs_add_le (val (ExecFloat.Binary.add (kOf x) B .nearest) +
      Real.logb 2 (1 + val (rOf false T x)) - Real.logb 2 (val x)) (Real.logb 2 (val x) - Real.logb 2 (1 + val (rOf false T x)))
    have c2 := abs_sub (Real.logb 2 (val x)) (Real.logb 2 (1 + val (rOf false T x)))
    have c3 := abs_add_le (val (ExecFloat.Binary.add (kOf x) B .nearest))
      ((k : ℝ) + val B - val (ExecFloat.Binary.add (kOf x) B .nearest))
    rw [show val (ExecFloat.Binary.add (kOf x) B .nearest) + Real.logb 2 (1 + val (rOf false T x)) -
      Real.logb 2 (val x) + (Real.logb 2 (val x) - Real.logb 2 (1 + val (rOf false T x))) =
        val (ExecFloat.Binary.add (kOf x) B .nearest) by ring] at c
    rw [add_sub_cancel, abs_sub_comm ((k : ℝ) + val B)] at c3
    have e9 := eta_tiny
    have L0 := abs_nonneg (Real.logb 2 (val x))
    have up : |(k : ℝ) + val B| ≤ 101 / 100 * |Real.logb 2 (val x)| := by
      linarith only [c, c2, c3, hs, l, hr, e2, e9, lo, L0]
    linarith only [t, e1, e2, e9, up, lo]

private theorem qV_near (m : Mode) {r r2 : Binary64} (fr : Fin64 r) (f2 : Fin64 r2) (hr : |val r| ≤ 1 / 256)
    (h2 : |val r2| ≤ 1 / 256) :
    Fin64 (qV m r r2) ∧ |val (qV m r r2) - (val r2 * (val r2 * val (d64 0xbfcec722e9e810e8) +
      (val r * val (d64 0x3fd27776a586fa04) + val (d64 0xbfd71547652796d9))) +
        (val r * val (d64 0x3fdec709dc3837ba) + val (d64 0xbfe71547652b82fe)))| ≤ 1 / 2 ^ 51 ∧
      |val (qV m r r2)| ≤ 3 / 4 := by
  obtain ⟨g6, v6⟩ := cst (w := 0xbfcec722e9e810e8) (q := -1082900258554397 / 4503599627370496) (by decide +kernel)
  obtain ⟨g5, v5⟩ := cst (w := 0x3fd27776a586fa04) (q := 1299475261931137 / 4503599627370496) (by decide +kernel)
  obtain ⟨g4, v4⟩ := cst (w := 0xbfd71547652796d9) (q := -6497320848299737 / 18014398509481984) (by decide +kernel)
  obtain ⟨g3, v3⟩ := cst (w := 0x3fdec709dc3837ba) (q := 4331547232312285 / 9007199254740992) (by decide +kernel)
  obtain ⟨g2, v2⟩ := cst (w := 0xbfe71547652b82fe) (q := -3248660424278399 / 4503599627370496) (by decide +kernel)
  have b6 : |val (d64 0xbfcec722e9e810e8)| ≤ 1 / 4 := by rw [v6, abs_of_neg (by norm_num)]; norm_num
  have b5 : |val (d64 0x3fd27776a586fa04)| ≤ 1 / 3 := by rw [v5, abs_of_pos (by norm_num)]; norm_num
  have b4 : |val (d64 0xbfd71547652796d9)| ≤ 37 / 100 := by rw [v4, abs_of_neg (by norm_num)]; norm_num
  have b3 : |val (d64 0x3fdec709dc3837ba)| ≤ 1 / 2 := by rw [v3, abs_of_pos (by norm_num)]; norm_num
  have b2 : |val (d64 0xbfe71547652b82fe)| ≤ 73 / 100 := by rw [v2, abs_of_neg (by norm_num)]; norm_num
  have e9 := eta_tiny
  unfold qV
  obtain ⟨fa, ea, -⟩ := rm_fma m fr g5 g4 hr b5 b4 (by norm_num)
  have ta : |val r * val (d64 0x3fd27776a586fa04)| ≤ 1 / 256 * (1 / 3) := by
    rw [abs_mul]; exact mul_le_mul hr b5 (abs_nonneg _) (by norm_num)
  have sa := abs_add_le (val r * val (d64 0x3fd27776a586fa04)) (val (d64 0xbfd71547652796d9))
  rw [hu] at ea
  change Fin64 (fma64M m r (d64 0x3fd27776a586fa04) (d64 0xbfd71547652796d9)) at fa
  change |val (fma64M m r (d64 0x3fd27776a586fa04) (d64 0xbfd71547652796d9)) - _| ≤ _ at ea
  generalize fma64M m r (d64 0x3fd27776a586fa04) (d64 0xbfd71547652796d9) = a at *
  have ba : |val a| ≤ 38 / 100 := by have := abs_le_of_sub ea; linarith only [this, sa, ta, b4, e9]
  obtain ⟨fb, eb, -⟩ := rm_fma m f2 g6 fa h2 b6 ba (by norm_num)
  have tb : |val r2 * val (d64 0xbfcec722e9e810e8)| ≤ 1 / 256 * (1 / 4) := by
    rw [abs_mul]; exact mul_le_mul h2 b6 (abs_nonneg _) (by norm_num)
  have sb := abs_add_le (val r2 * val (d64 0xbfcec722e9e810e8)) (val a)
  rw [hu] at eb
  change Fin64 (fma64M m r2 (d64 0xbfcec722e9e810e8) a) at fb
  change |val (fma64M m r2 (d64 0xbfcec722e9e810e8) a) - _| ≤ _ at eb
  generalize fma64M m r2 (d64 0xbfcec722e9e810e8) a = b at *
  have bb : |val b| ≤ 39 / 100 := by have := abs_le_of_sub eb; linarith only [this, sb, tb, ba, e9]
  obtain ⟨fc, ec, -⟩ := rm_fma m fr g3 g2 hr b3 b2 (by norm_num)
  have tc : |val r * val (d64 0x3fdec709dc3837ba)| ≤ 1 / 256 * (1 / 2) := by
    rw [abs_mul]; exact mul_le_mul hr b3 (abs_nonneg _) (by norm_num)
  have sc := abs_add_le (val r * val (d64 0x3fdec709dc3837ba)) (val (d64 0xbfe71547652b82fe))
  rw [hu] at ec
  change Fin64 (fma64M m r (d64 0x3fdec709dc3837ba) (d64 0xbfe71547652b82fe)) at fc
  change |val (fma64M m r (d64 0x3fdec709dc3837ba) (d64 0xbfe71547652b82fe)) - _| ≤ _ at ec
  generalize fma64M m r (d64 0x3fdec709dc3837ba) (d64 0xbfe71547652b82fe) = c at *
  have bc : |val c| ≤ 74 / 100 := by have := abs_le_of_sub ec; linarith only [this, sc, tc, b2, e9]
  obtain ⟨fd, ed, -⟩ := rm_fma m f2 fb fc h2 bb bc (by norm_num)
  have td : |val r2 * val b| ≤ 1 / 256 * (39 / 100) := by
    rw [abs_mul]; exact mul_le_mul h2 bb (abs_nonneg _) (by norm_num)
  have sd := abs_add_le (val r2 * val b) (val c)
  rw [hu] at ed
  change Fin64 (fma64M m r2 b c) at fd
  change |val (fma64M m r2 b c) - _| ≤ _ at ed
  refine ⟨fd, ?_, by have := abs_le_of_sub ed; linarith only [this, sd, td, bc, e9]⟩
  have p : |val r2 * (val b - (val r2 * val (d64 0xbfcec722e9e810e8) + (val r * val (d64 0x3fd27776a586fa04) +
      val (d64 0xbfd71547652796d9))))| ≤ 1 / 256 * (1 / 2 ^ 51) := by
    rw [abs_mul]
    refine mul_le_mul h2 ?_ (abs_nonneg _) (by norm_num)
    have t := abs_sub_le (val b) (val r2 * val (d64 0xbfcec722e9e810e8) + val a)
      (val r2 * val (d64 0xbfcec722e9e810e8) + (val r * val (d64 0x3fd27776a586fa04) + val (d64 0xbfd71547652796d9)))
    rw [add_sub_add_left_eq_sub] at t
    linarith only [t, ea, eb, sa, sb, ta, tb, b4, ba, e9]
  have id : val (fma64M m r2 b c) - (val r2 * (val r2 * val (d64 0xbfcec722e9e810e8) +
      (val r * val (d64 0x3fd27776a586fa04) + val (d64 0xbfd71547652796d9))) +
        (val r * val (d64 0x3fdec709dc3837ba) + val (d64 0xbfe71547652b82fe))) =
      (val (fma64M m r2 b c) - (val r2 * val b + val c)) + (val r2 * (val b - (val r2 * val (d64 0xbfcec722e9e810e8) +
        (val r * val (d64 0x3fd27776a586fa04) + val (d64 0xbfd71547652796d9)))) +
      (val c - (val r * val (d64 0x3fdec709dc3837ba) + val (d64 0xbfe71547652b82fe)))) := by ring
  rw [id]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  linarith only [ed, p, ec, sd, td, bc, sc, tc, b2, e9]

/-- **The logarithm in any mode.** -/
theorem lV_spec (m : Mode) {L : ℝ} {r s : Binary64} (fr : Fin64 r) (fs : Fin64 s) (hr : |val r| ≤ 3 / 1024)
    (hrL : |val r| ≤ 11 / 10 * |L|) (hL0 : 1 / 2 ^ 62 ≤ |L|) (hL : |L| ≤ 1102)
    (err : |val s + Real.logb 2 (1 + val r) - L| ≤ 57 / 10 / 2 ^ 53 * |L|) :
    Fin64 (lV m r s) ∧ |val (lV m r s) - L| ≤ 103 / 10 / 2 ^ 53 * |L| := by
  obtain ⟨fC, vC⟩ := cst (w := wC1h) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  push_cast at vC
  have l0 := abs_nonneg L
  have w0 := abs_nonneg (val r)
  have e9 := eta_tiny
  have e0 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 * |L| := by
    have := mul_le_mul_of_nonneg_left hL0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 80)
    exact le_trans (by norm_num) this
  have hr' : |val r| ≤ 1 / 256 := hr.trans (by norm_num)
  have sq0 : 0 ≤ val r * val r := mul_self_nonneg _
  have sq1 : val r * val r ≤ 3 / 1024 * (11 / 10 * |L|) := by
    rw [← abs_mul_abs_self]; exact mul_le_mul hr hrL w0 (by norm_num)
  have sq2 : val r * val r ≤ 1 / 65536 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hr' hr' w0 (by norm_num)).trans (by norm_num)
  have sqa : |val r * val r| = val r * val r := abs_of_nonneg sq0
  obtain ⟨f2, e2, -⟩ := rm_mul m fr fr hr' hr' (by norm_num)
  obtain ⟨f2n, e2n, -⟩ := rm_mul .nearest fr fr hr' hr' (by norm_num)
  rw [hu, sqa] at e2 e2n
  obtain ⟨bQn, aQ⟩ := (p12_ok.q r fr hr).2
  change |val (qV .nearest r (ExecFloat.Binary.mul r r .nearest))| ≤ _ at bQn
  change |val r * _ + val r ^ 2 * val (qV .nearest r (ExecFloat.Binary.mul r r .nearest)) - _| ≤ _ at aQ
  have b2 : |val (ExecFloat.Binary.mul r r m)| ≤ 1 / 256 := by
    have := abs_le_of_sub e2; rw [sqa] at this; linarith only [this, sq2, e9]
  have b2n : |val (ExecFloat.Binary.mul r r .nearest)| ≤ 1 / 256 := by
    have := abs_le_of_sub e2n; rw [sqa] at this; linarith only [this, sq2, e9]
  obtain ⟨fQ, eQ, bQ⟩ := qV_near m fr f2 hr' b2
  obtain ⟨-, eQn, -⟩ := qV_near .nearest fr f2n hr' b2n
  have kb := abs_add_le (val s + Real.logb 2 (1 + val r) - L) (L - Real.logb 2 (1 + val r))
  rw [show val s + Real.logb 2 (1 + val r) - L + (L - Real.logb 2 (1 + val r)) = val s by ring] at kb
  have kb2 := abs_sub L (Real.logb 2 (1 + val r))
  have lb := Mathri.Real.abs_logb2_one_add_le hr'
  have bs : |val s| ≤ 1200 := by linarith only [kb, kb2, lb, hr', hL, err]
  have hC : |val (d64 wC1h)| ≤ 1443 / 1000 := by rw [vC, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨fa, ea, -⟩ := rm_fma m fr fC fs hr' hC bs (by norm_num)
  rw [hu] at ea
  unfold lV
  change Fin64 (mul64M m r r) at f2
  change |val (mul64M m r r) - _| ≤ _ at e2
  change |val (mul64M m r r)| ≤ _ at b2
  change Fin64 (fma64M m r (d64 wC1h) s) at fa
  change |val (fma64M m r (d64 wC1h) s) - _| ≤ _ at ea
  change Fin64 (qV m r (mul64M m r r)) at fQ
  change |val (qV m r (mul64M m r r)) - _| ≤ _ at eQ
  change |val (qV m r (mul64M m r r))| ≤ _ at bQ
  -- the two `Q`
  have dq : |val (qV m r (mul64M m r r)) - val (qV .nearest r (ExecFloat.Binary.mul r r .nearest))| ≤ 1 / 2 ^ 49 := by
    obtain ⟨-, v6⟩ := cst (w := 0xbfcec722e9e810e8) (q := -1082900258554397 / 4503599627370496) (by decide +kernel)
    obtain ⟨-, v5⟩ := cst (w := 0x3fd27776a586fa04) (q := 1299475261931137 / 4503599627370496) (by decide +kernel)
    obtain ⟨-, v4⟩ := cst (w := 0xbfd71547652796d9) (q := -6497320848299737 / 18014398509481984) (by decide +kernel)
    push_cast at v6 v5 v4
    rw [v6, v5, v4] at eQ eQn
    generalize val (mul64M m r r) = A at *
    generalize val (ExecFloat.Binary.mul r r .nearest) = B at *
    generalize val (qV m r (mul64M m r r)) = q at *
    generalize val (qV .nearest r (ExecFloat.Binary.mul r r .nearest)) = qn at *
    generalize val r * val (d64 0x3fdec709dc3837ba) + val (d64 0xbfe71547652b82fe) = c at *
    have AB : |A - B| ≤ 1 / 2 ^ 60 := by
      have := abs_sub_le A (val r * val r) B
      rw [abs_sub_comm (val r * val r)] at this
      linarith only [this, e2, e2n, sq2, e9]
    have cf : |(A + B) * (-1082900258554397 / 4503599627370496) + (val r * (1299475261931137 / 4503599627370496) +
        -6497320848299737 / 18014398509481984)| ≤ 1 := by
      obtain ⟨a1, a2⟩ := abs_le.1 b2
      obtain ⟨a3, a4⟩ := abs_le.1 b2n
      obtain ⟨a5, a6⟩ := abs_le.1 hr'
      rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, a5, a6]
    have p : |(A - B) * ((A + B) * (-1082900258554397 / 4503599627370496) +
        (val r * (1299475261931137 / 4503599627370496) + -6497320848299737 / 18014398509481984))| ≤ 1 / 2 ^ 60 * 1 := by
      rw [abs_mul]; exact mul_le_mul AB cf (abs_nonneg _) (by positivity)
    have t := abs_sub_le q (B * (B * (-1082900258554397 / 4503599627370496) +
        (val r * (1299475261931137 / 4503599627370496) + -6497320848299737 / 18014398509481984)) + c) qn
    have t2 := abs_sub_le q (A * (A * (-1082900258554397 / 4503599627370496) +
        (val r * (1299475261931137 / 4503599627370496) + -6497320848299737 / 18014398509481984)) + c)
      (B * (B * (-1082900258554397 / 4503599627370496) +
        (val r * (1299475261931137 / 4503599627370496) + -6497320848299737 / 18014398509481984)) + c)
    rw [show A * (A * (-1082900258554397 / 4503599627370496) + (val r * (1299475261931137 / 4503599627370496) +
        -6497320848299737 / 18014398509481984)) + c - (B * (B * (-1082900258554397 / 4503599627370496) +
        (val r * (1299475261931137 / 4503599627370496) + -6497320848299737 / 18014398509481984)) + c) =
        (A - B) * ((A + B) * (-1082900258554397 / 4503599627370496) + (val r * (1299475261931137 / 4503599627370496) +
          -6497320848299737 / 18014398509481984)) by ring] at t2
    rw [abs_sub_comm] at eQn
    linarith only [t, t2, p, eQ, eQn]
  generalize fma64M m r (d64 wC1h) s = a at *
  generalize qV m r (mul64M m r r) = q at *
  generalize val (qV .nearest r (ExecFloat.Binary.mul r r .nearest)) = qn at *
  generalize mul64M m r r = r2 at *
  rw [← vC] at aQ
  -- the sizes
  have rqn : |val r ^ 2 * qn| ≤ 3 / 1024 * (11 / 10 * |L|) * (3 / 4) := by
    rw [sq, abs_mul, sqa]; exact mul_le_mul sq1 bQn (abs_nonneg _) (by positivity)
  have aQ' : |val r * val (d64 wC1h) + val r ^ 2 * qn - Real.logb 2 (1 + val r)| ≤ 32 / 100 / 2 ^ 53 * |L| :=
    aQ.trans ((mul_le_mul_of_nonneg_left hrL (by norm_num)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) l0))
  have sa : |val r * val (d64 wC1h) + val s| ≤ 1003 / 1000 * |L| := by
    have id : val r * val (d64 wC1h) + val s = L + ((val s + Real.logb 2 (1 + val r) - L) +
        ((val r * val (d64 wC1h) + val r ^ 2 * qn - Real.logb 2 (1 + val r)) + -(val r ^ 2 * qn))) := by ring
    rw [id]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl
      (abs_add_le _ _)))).trans ?_)
    rw [abs_neg]
    linarith only [err, aQ', rqn, l0]
  have ba : |val a| ≤ 1004 / 1000 * |L| := by
    have := abs_le_of_sub ea; linarith only [this, sa, e9, e0, l0]
  obtain ⟨fl, el, -⟩ := rm_fma m f2 fQ fa b2 bQ (C := 1200) (by linarith only [ba, hL]) (by norm_num)
  rw [hu] at el
  refine ⟨fl, ?_⟩
  change |val (ExecFloat.Binary.fma r2 q a m) - _| ≤ _
  have b2' : |val r2| ≤ 4 / 1024 * |L| := by
    have := abs_le_of_sub e2; rw [sqa] at this; linarith only [this, sq1, e9, e0, l0]
  have pq : |val r2 * val q| ≤ 4 / 1024 * |L| * (3 / 4) := by
    rw [abs_mul]; exact mul_le_mul b2' bQ (abs_nonneg _) (by positivity)
  have sl := abs_add_le (val r2 * val q) (val a)
  have q1 : |(val r2 - val r * val r) * val q| ≤ 1 / 2 ^ 58 * |L| * 1 := by
    rw [abs_mul]
    exact mul_le_mul (by linarith only [e2, sq1, e9, e0, l0]) (by linarith only [bQ]) (abs_nonneg _) (by positivity)
  have q2 : |val r * val r * (val q - qn)| ≤ 3 / 1024 * (11 / 10 * |L|) * (1 / 2 ^ 49) := by
    rw [abs_mul, sqa]; exact mul_le_mul sq1 dq (abs_nonneg _) (by positivity)
  have id : val (ExecFloat.Binary.fma r2 q a m) - L = (val (ExecFloat.Binary.fma r2 q a m) - (val r2 * val q + val a)) +
      ((val r2 - val r * val r) * val q + (val r * val r * (val q - qn) +
        ((val a - (val r * val (d64 wC1h) + val s)) +
          ((val r * val (d64 wC1h) + val r ^ 2 * qn - Real.logb 2 (1 + val r)) +
            (val s + Real.logb 2 (1 + val r) - L))))) := by ring
  rw [id]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans
    (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)))))))).trans ?_)
  linarith only [el, q1, q2, ea, aQ', err, sl, pq, ba, sa, e9, e0, l0]

/-- **`t` in any mode**, under the guard. -/
theorem tV_spec (m : Mode) {x y : Binary64} (h : powDom x y = true) :
    Fin64 (tV m T0 x y) ∧ |val (tV m T0 x y)| ≤ 2 ^ 76 ∧
      |val (tV m T0 x y) - val y * Real.logb 2 (val x)| ≤ 125 / 10 / 2 ^ 53 * |val y * Real.logb 2 (val x)| := by
  have hg : Mathri.Pow.F64.Fs.powG'.evalP Mathri.Pow.F64.Fs.P0 (.cons y (.cons x .nil)) = true := h
  have hT : ddTabOK T0 = true := Mathri.Pow.F64.CR.DdData.ok
  have h4 : ddTab4OK T0 = true := Mathri.Pow.F64.CR.DdData.ok4
  obtain ⟨fx, hlo, hX⟩ := Mathri.Pow.F64.Fs.powG'_norm hg
  obtain ⟨-, -, -, fy, -, y1, y2⟩ := pow_red (f := true) m h
  have I := inS_r false hT h4 fx hlo hX
  obtain ⟨fr, vr, -⟩ := red_m m true hT fx hlo
  have er : val (rM m true T0 x) = val (rOf false T0 x) := vr.trans (rOf_val false hT fx hlo).2.symm
  obtain ⟨fs, es⟩ := sM_spec m hT h4 fx hlo hX
  have l0 := abs_nonneg (Real.logb 2 (val x))
  obtain ⟨fl, el⟩ := lV_spec m fr fs (er ▸ I.hr) (er ▸ I.hrL) I.hL0 I.hL (by
    rw [er]
    have t := abs_add_le (val (sM m T0 x) - val (sOf T0 x))
      (val (sOf T0 x) + Real.logb 2 (1 + val (rOf false T0 x)) - Real.logb 2 (val x))
    rw [show val (sM m T0 x) - val (sOf T0 x) + (val (sOf T0 x) + Real.logb 2 (1 + val (rOf false T0 x)) -
      Real.logb 2 (val x)) = val (sM m T0 x) + Real.logb 2 (1 + val (rOf false T0 x)) - Real.logb 2 (val x) by ring] at t
    linarith only [t, es, I.err, l0])
  have L0 := I.hL0
  have L1 := I.hL
  unfold tV
  generalize lV m (rM m true T0 x) (sM m T0 x) = l at *
  generalize Real.logb 2 (val x) = L at *
  have y0 := abs_nonneg (val y)
  have gl : |val l| ≤ 1001 / 1000 * |L| := by
    have := abs_le_of_sub el; linarith only [this, l0]
  have yl : |val y * val l| ≤ 1001 / 1000 * |val y * L| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left gl y0).trans (le_of_eq (by ring))
  have yL : |val y * L| ≤ 2 ^ 64 * 1102 := by
    rw [abs_mul]; exact mul_le_mul y2 L1 l0 (by positivity)
  have yL0 : 1 / 2 ^ 70 * (1 / 2 ^ 62) ≤ |val y * L| := by
    rw [abs_mul]; exact mul_le_mul y1 L0 (by positivity) y0
  obtain ⟨ft, et⟩ := mulM_err m fy fl (by
    have : (1001 : ℝ) / 1000 * (2 ^ 64 * 1102) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [yl, yL, this])
  rw [hu] at et
  have e9 := eta_tiny
  have e0 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 * |val y * L| := by
    have := mul_le_mul_of_nonneg_left yL0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 80)
    exact le_trans (by norm_num) this
  have e2 : |val y * val l - val y * L| ≤ 103 / 10 / 2 ^ 53 * |val y * L| := by
    rw [← mul_sub, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left el y0).trans (le_of_eq (by ring))
  have t := abs_sub_le (val (ExecFloat.Binary.mul y l m)) (val y * val l) (val y * L)
  have fin : |val (ExecFloat.Binary.mul y l m) - val y * L| ≤ 125 / 10 / 2 ^ 53 * |val y * L| := by
    linarith only [t, et, e2, yl, e9, e0, abs_nonneg (val y * L)]
  refine ⟨ft, ?_, fin⟩
  have a := abs_le_of_sub fin
  have c : (2 : ℝ) ^ 64 * 1102 * 2 ≤ 2 ^ 76 := by norm_num
  change |val (ExecFloat.Binary.mul y l m)| ≤ _
  linarith only [a, yL, c, abs_nonneg (val y * L)]

end Mathri.Pow.F64.AnyMode.Lite
