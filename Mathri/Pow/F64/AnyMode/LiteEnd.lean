/-
The exponential of `Mathri.Pow.F64.AnyMode.LiteKer` in any rounding mode, and the whole kernel: within `2^-47` of `2^t`,
relatively (`expV_spec`), and within `2^12` ulp of `x^y` where the program answers itself (`near_spec`, `far_spec`).
-/
module

public import Mathri.Pow.F64.AnyMode.LiteKer
public import Mathri.Pow.F64.AnyMode.Spec
import Mathri.Pow.F64.AnyMode.LiteLog
import Mathri.Pow.F64.AnyMode.Shift
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.DdData
import Mathri.Pow.F64.Far
import Mathri.Pow.F32.FastCore
import Mathri.Exp2.F64.P0.Data
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Exp2
import Mathri.Real.Log2
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.Lite

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44)
open Mathri.Pow.F64.Fs (fsT fsTt fsT_spec)

set_option exponentiation.threshold 2000

private theorem hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) := of_decodes h

/-! ## The polynomial -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cert : ∀ r ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |r * ((6243314768165359 / 9007199254740992 - Real.log 2) +
      r * ((8655072057804175 / 36028797018963968 - Real.log 2 ^ 2 / 2) +
      r * ((124984141550211 / 2251799813685248 - Real.log 2 ^ 3 / 6) +
      r * ((5544473941134967 / 576460752303423488 - Real.log 2 ^ 4 / 24) + r * (-(Real.log 2 ^ 5 / 120))))))| ≤
      13 / 10 ^ 16 := by
  interval (precision := 160) (degree := 60) (depth := 20)

/-- Taylor's remainder of `2^r`. -/
private theorem exp_rem {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |(r * Real.log 2 + (r * Real.log 2) ^ 2 / 2 + (r * Real.log 2) ^ 3 / 6 + (r * Real.log 2) ^ 4 / 24 +
      (r * Real.log 2) ^ 5 / 120) - ((2 : ℝ) ^ r - 1)| ≤ 1 / 2 ^ 58 := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 := Mathri.Real.log2_lt
  have h0 := abs_nonneg r
  have ht : |r * Real.log 2| ≤ |r| * (7 / 10) := by
    rw [abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_left (by linarith only [hL1]) h0
  have hT := Real.exp_bound (ht.trans (by linarith only [hr])) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
  rw [← Mathri.Real.two_rpow_eq] at hT
  have h7 : |r * Real.log 2| ^ 6 ≤ (7 / 2560) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg _) (ht.trans (by linarith only [hr])) 6
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) (hT.trans ((mul_le_mul_of_nonneg_right h7 (by positivity)).trans ?_))
  · congr 1; push_cast; ring
  · norm_num

private theorem poly_spec {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |r * (r * r * (r * (5544473941134967 / 576460752303423488) + 124984141550211 / 2251799813685248) +
      (r * (8655072057804175 / 36028797018963968) + 6243314768165359 / 9007199254740992)) - ((2 : ℝ) ^ r - 1)| ≤
      14 / 10 ^ 16 := by
  have h := abs_add_le _ _ |>.trans (add_le_add (cert r ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩) (exp_rem hr))
  refine le_trans (le_of_eq ?_) (h.trans (by norm_num))
  congr 1; ring

/-- `q·P(q)` in any mode. -/
private theorem qp_spec (m : Mode) {q : Binary64} (fq : Fin64 q) (hq : |val q| ≤ 1 / 256) :
    Fin64 (mul64M m q (pV m q)) ∧ |val (mul64M m q (pV m q)) - ((2 : ℝ) ^ val q - 1)| ≤ 1 / 2 ^ 48 := by
  obtain ⟨g4, v4⟩ := cst (w := wP4) (q := 5544473941134967 / 576460752303423488) (by decide +kernel)
  obtain ⟨g3, v3⟩ := cst (w := wP3) (q := 124984141550211 / 2251799813685248) (by decide +kernel)
  obtain ⟨g2, v2⟩ := cst (w := wP2) (q := 8655072057804175 / 36028797018963968) (by decide +kernel)
  obtain ⟨g1, v1⟩ := cst (w := wP1) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  push_cast at v4 v3 v2 v1
  have b4 : |val (d64 wP4)| ≤ 1 / 100 := by rw [v4, abs_of_pos (by norm_num)]; norm_num
  have b3 : |val (d64 wP3)| ≤ 6 / 100 := by rw [v3, abs_of_pos (by norm_num)]; norm_num
  have b2 : |val (d64 wP2)| ≤ 1 / 4 := by rw [v2, abs_of_pos (by norm_num)]; norm_num
  have b1 : |val (d64 wP1)| ≤ 7 / 10 := by rw [v1, abs_of_pos (by norm_num)]; norm_num
  have e9 := eta_tiny
  have key := poly_spec hq
  rw [← v4, ← v3, ← v2, ← v1] at key
  unfold pV
  obtain ⟨fs, es, -⟩ := rm_mul m fq fq hq hq (by norm_num)
  have ts : |val q * val q| ≤ 1 / 256 * (1 / 256) := by
    rw [abs_mul]; exact mul_le_mul hq hq (abs_nonneg _) (by norm_num)
  obtain ⟨fa, ea, -⟩ := rm_fma m fq g4 g3 hq b4 b3 (by norm_num)
  have ta : |val q * val (d64 wP4)| ≤ 1 / 256 * (1 / 100) := by
    rw [abs_mul]; exact mul_le_mul hq b4 (abs_nonneg _) (by norm_num)
  have sa := abs_add_le (val q * val (d64 wP4)) (val (d64 wP3))
  obtain ⟨fb, eb, -⟩ := rm_fma m fq g2 g1 hq b2 b1 (by norm_num)
  have tb : |val q * val (d64 wP2)| ≤ 1 / 256 * (1 / 4) := by
    rw [abs_mul]; exact mul_le_mul hq b2 (abs_nonneg _) (by norm_num)
  have sb := abs_add_le (val q * val (d64 wP2)) (val (d64 wP1))
  rw [hu] at es ea eb
  change Fin64 (mul64M m q q) at fs
  change |val (mul64M m q q) - _| ≤ _ at es
  change Fin64 (fma64M m q (d64 wP4) (d64 wP3)) at fa
  change |val (fma64M m q (d64 wP4) (d64 wP3)) - _| ≤ _ at ea
  change Fin64 (fma64M m q (d64 wP2) (d64 wP1)) at fb
  change |val (fma64M m q (d64 wP2) (d64 wP1)) - _| ≤ _ at eb
  generalize fma64M m q (d64 wP4) (d64 wP3) = a at *
  generalize fma64M m q (d64 wP2) (d64 wP1) = b at *
  generalize mul64M m q q = s at *
  have bs : |val s| ≤ 1 / 65000 := by have := abs_le_of_sub es; linarith only [this, ts, e9]
  have ba : |val a| ≤ 61 / 1000 := by have := abs_le_of_sub ea; linarith only [this, sa, ta, b3, e9]
  have bb : |val b| ≤ 702 / 1000 := by have := abs_le_of_sub eb; linarith only [this, sb, tb, b1, e9]
  obtain ⟨fp, ep, -⟩ := rm_fma m fs fa fb bs ba bb (by norm_num)
  have tp : |val s * val a| ≤ 1 / 65000 * (61 / 1000) := by
    rw [abs_mul]; exact mul_le_mul bs ba (abs_nonneg _) (by norm_num)
  have sp := abs_add_le (val s * val a) (val b)
  rw [hu] at ep
  change Fin64 (fma64M m s a b) at fp
  change |val (fma64M m s a b) - _| ≤ _ at ep
  generalize fma64M m s a b = p at *
  have bp : |val p| ≤ 703 / 1000 := by have := abs_le_of_sub ep; linarith only [this, sp, tp, bb, e9]
  obtain ⟨fr, er, -⟩ := rm_mul m fq fp hq bp (by norm_num)
  have tr : |val q * val p| ≤ 1 / 256 * (703 / 1000) := by
    rw [abs_mul]; exact mul_le_mul hq bp (abs_nonneg _) (by norm_num)
  rw [hu] at er
  refine ⟨fr, ?_⟩
  change |val (ExecFloat.Binary.mul q p m) - _| ≤ _
  -- `p` against the exact polynomial
  have d1 : |(val s - val q * val q) * val a| ≤ 1 / 2 ^ 60 * 1 := by
    rw [abs_mul]
    exact mul_le_mul (by linarith only [es, ts, e9]) (by linarith only [ba]) (abs_nonneg _) (by positivity)
  have d2 : |val q * val q * (val a - (val q * val (d64 wP4) + val (d64 wP3)))| ≤ 1 / 256 * (1 / 256) * (1 / 2 ^ 52) := by
    rw [abs_mul]
    exact mul_le_mul ts (by linarith only [ea, sa, ta, b3, e9]) (abs_nonneg _) (by positivity)
  have dp : |val p - (val q * val q * (val q * val (d64 wP4) + val (d64 wP3)) + (val q * val (d64 wP2) + val (d64 wP1)))| ≤
      1 / 2 ^ 51 := by
    have id : val p - (val q * val q * (val q * val (d64 wP4) + val (d64 wP3)) + (val q * val (d64 wP2) + val (d64 wP1))) =
        (val p - (val s * val a + val b)) + ((val s - val q * val q) * val a +
          (val q * val q * (val a - (val q * val (d64 wP4) + val (d64 wP3))) +
            (val b - (val q * val (d64 wP2) + val (d64 wP1))))) := by ring
    rw [id]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl
      (abs_add_le _ _)))).trans ?_)
    linarith only [ep, d1, d2, eb, sp, tp, bb, sb, tb, b1, e9]
  have dq : |val q * (val p - (val q * val q * (val q * val (d64 wP4) + val (d64 wP3)) +
      (val q * val (d64 wP2) + val (d64 wP1))))| ≤ 1 / 256 * (1 / 2 ^ 51) := by
    rw [abs_mul]; exact mul_le_mul hq dp (abs_nonneg _) (by norm_num)
  have id : val (ExecFloat.Binary.mul q p m) - ((2 : ℝ) ^ val q - 1) = (val (ExecFloat.Binary.mul q p m) - val q * val p) +
      (val q * (val p - (val q * val q * (val q * val (d64 wP4) + val (d64 wP3)) + (val q * val (d64 wP2) + val (d64 wP1)))) +
        (val q * (val q * val q * (val q * val (d64 wP4) + val (d64 wP3)) + (val q * val (d64 wP2) + val (d64 wP1))) -
          ((2 : ℝ) ^ val q - 1))) := by ring
  rw [id]
  refine (abs_add_le _ _).trans ((add_le_add er ((abs_add_le _ _).trans (add_le_add dq key))).trans ?_)
  have : (2 : ℝ) * (1 / 2 ^ 53) * (1 / 256 * (703 / 1000)) + 2 * (1 / 2 ^ 900) + (1 / 256 * (1 / 2 ^ 51) + 14 / 10 ^ 16) ≤
      1 / 2 ^ 48 := by norm_num
  linarith only [tr, e9, this]

/-! ## The exponential -/

open Mathri.Pow.F32.Fast (pow_near) in
/-- **`2^t` in any mode.** -/
theorem expV_spec (m : Mode) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1000) :
    Fin64 (expV m E256 t) ∧ |val (expV m E256 t) - (2 : ℝ) ^ val t| ≤ 1 / 2 ^ 47 * (2 : ℝ) ^ val t := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨k, hk, hkX, fr, br, er, hb⟩ := shiftM m ft t1 t2
  obtain ⟨fT, -, pT, uT, tT, eT⟩ := fsT_spec (E := Mathri.Exp2.F64.P0.Data.T256) Mathri.Exp2.F64.P0.Data.tab256OK
    Mathri.Pow.F64.CR.DdData.expOK (hk.trans (by norm_num)) hb
  unfold expV
  simp only
  change Fin64 (fsT E256 (add64M m t (d64 wSH44))) at fT
  change 0 < val (fsT E256 (add64M m t (d64 wSH44))) at pT
  change |val (fsTt E256 (add64M m t (d64 wSH44)))| ≤ _ at tT
  change |val (fsT E256 (add64M m t (d64 wSH44))) * (1 + val (fsTt E256 (add64M m t (d64 wSH44)))) - _| ≤
    val (fsT E256 (add64M m t (d64 wSH44))) / 2 ^ 89 at eT
  obtain ⟨fq, b⟩ := qp_spec m fr br
  generalize sub64M m t (sub64M m (add64M m t (d64 wSH44)) (d64 wSH44)) = r at *
  generalize fsT E256 (add64M m t (d64 wSH44)) = T at *
  generalize fsTt E256 (add64M m t (d64 wSH44)) = Tt at *
  generalize mul64M m r (pV m r) = q at *
  -- the powers
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (2 : ℝ) ^ val t := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (2 : ℝ) ^ ((k : ℝ) / 256) := ⟨_, rfl⟩
  have Y0 : 0 < Y := hY ▸ Mathri.Real.two_rpow_pos _
  have P0 : 0 < P := hP ▸ Mathri.Real.two_rpow_pos _
  have ePY : P * (2 : ℝ) ^ (val t - k / 256) = Y := by
    rw [hP, hY, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have eYP : P = Y * (2 : ℝ) ^ (k / 256 - val t) := by
    rw [hP, hY, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have er2 : (2 : ℝ) ^ val r = (2 : ℝ) ^ (val t - k / 256) * (2 : ℝ) ^ (val r - (val t - k / 256)) := by
    rw [← Mathri.Real.two_rpow_add]; congr 1; ring
  have n1 := abs_le.1 (pow_near (d := k / 256 - val t) (by rw [abs_sub_comm]; exact hkX))
  rw [abs_sub_comm ((k : ℝ) / 256)] at n1
  have n2 := pow_near (er.trans (by norm_num))
  have n3 := abs_le.1 (pow_near br)
  have PY : P ≤ Y * (100273 / 100000) := by
    rw [eYP]; exact mul_le_mul_of_nonneg_left (by linarith only [n1.2, hkX]) Y0.le
  -- `T` against `P`
  rw [← hP] at eT
  have TP : |val T - P| ≤ val T * (1 / 2 ^ 52) := by
    have a := abs_sub_le (val T) (val T * (1 + val Tt)) P
    have c : |val T - val T * (1 + val Tt)| ≤ val T * (1 / 2 ^ 53) := by
      rw [show val T - val T * (1 + val Tt) = -(val T * val Tt) by ring, abs_neg, abs_mul, abs_of_pos pT]
      exact mul_le_mul_of_nonneg_left tT pT.le
    linarith only [a, c, eT, pT]
  have TP2 : val T ≤ P * (1 + 1 / 2 ^ 51) ∧ P / 2 ≤ val T := by
    obtain ⟨a1, a2⟩ := abs_le.1 TP
    constructor <;> linarith only [a1, a2, pT, P0]
  have Pb : P ≤ 2 ^ (1001 : ℤ) ∧ 2 ^ (-1001 : ℤ) ≤ P := by
    obtain ⟨k1, k2⟩ := abs_le.1 hk
    have k1 : (-256256 : ℝ) ≤ k := by exact_mod_cast k1
    have k2 : (k : ℝ) ≤ 256256 := by exact_mod_cast k2
    rw [hP, ← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_int]
    exact ⟨Mathri.Real.two_rpow_le (by push_cast; linarith only [k2]),
      Mathri.Real.two_rpow_le (by push_cast; linarith only [k1])⟩
  have q1 : 99 / 100 ≤ 1 + val q ∧ 1 + val q ≤ 101 / 100 := by
    obtain ⟨b1, b2⟩ := abs_le.1 b
    constructor <;> linarith only [b1, b2, n3.1, n3.2, br]
  have z : val T * val q + val T = val T * (1 + val q) := by ring
  have z0 : |val T * (1 + val q)| = val T * (1 + val q) := abs_of_pos (mul_pos pT (by linarith only [q1.1]))
  have zl : val T * (99 / 100) ≤ val T * (1 + val q) := mul_le_mul_of_nonneg_left q1.1 pT.le
  have zh : val T * (1 + val q) ≤ val T * (101 / 100) := mul_le_mul_of_nonneg_left q1.2 pT.le
  have F := fmaM_val m fT fq fT (by
    rw [z, z0]
    have : (2 : ℝ) ^ (1001 : ℤ) * 3 ≤ 2 ^ (1023 : ℤ) := by norm_num
    have a : val T * (1 + val q) ≤ P * 3 := by linarith only [zh, TP2.1, P0]
    exact a.trans ((mul_le_mul_of_nonneg_right Pb.1 (by norm_num)).trans this))
  rw [z] at F
  have R := roundAtM_relErr m (z := val T * (1 + val q)) (by
    rw [z0]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1001 : ℤ) * (1 / 4) := by norm_num
    have a : P * (1 / 4) ≤ val T * (1 + val q) := by linarith only [zl, TP2.2, P0]
    exact this.trans ((mul_le_mul_of_nonneg_right Pb.2 (by norm_num)).trans a))
  rw [← F.2, hu, z0] at R
  refine ⟨F.1, ?_⟩
  change |val (fma64M m T q T) - _| ≤ _ at R
  rw [← hY]
  have e1 : |P * (val q - ((2 : ℝ) ^ val r - 1))| ≤ P * (1 / 2 ^ 48) := by
    rw [abs_mul, abs_of_pos P0]; exact mul_le_mul_of_nonneg_left b P0.le
  have e2 : |Y * ((2 : ℝ) ^ (val r - (val t - k / 256)) - 1)| ≤ Y * (1 / 2 ^ 56) := by
    rw [abs_mul, abs_of_pos Y0]
    exact mul_le_mul_of_nonneg_left (n2.trans (by linarith only [er])) Y0.le
  have e3 : |(val T - P) * (1 + val q)| ≤ val T * (1 / 2 ^ 52) * (101 / 100) := by
    rw [abs_mul, abs_of_pos (by linarith only [q1.1] : 0 < 1 + val q)]
    exact mul_le_mul TP q1.2 (by linarith only [q1.1]) (by positivity)
  have id : val (fma64M m T q T) - Y = (val (fma64M m T q T) - val T * (1 + val q)) + ((val T - P) * (1 + val q) +
      (P * (val q - ((2 : ℝ) ^ val r - 1)) + Y * ((2 : ℝ) ^ (val r - (val t - k / 256)) - 1))) := by
    have : P * (2 : ℝ) ^ val r = Y * (2 : ℝ) ^ (val r - (val t - k / 256)) := by rw [er2, ← ePY]; ring
    linear_combination this
  rw [id]
  refine (abs_add_le _ _).trans ((add_le_add R ((abs_add_le _ _).trans (add_le_add e3
    ((abs_add_le _ _).trans (add_le_add e1 e2))))).trans ?_)
  linarith only [zh, TP2.1, PY, Y0, P0]

/-! ## The kernel -/

private theorem at_cmp {t : Binary64} (ft : Fin64 t) :
    ((atW t).toNat < wA.toNat → |val t| < 448) ∧ (¬ (atW t).toNat < wF.toNat → 1080 ≤ |val t|) := by
  have hw : (atW t).toNat = ExecFloat.Binary.toNatBits t % 2 ^ 63 := word64_abs_toNat _
  rw [hw]
  constructor
  · intro h
    have := (word_cmp ft (c := wA.toNat) (by decide)).1 h
    rwa [show wordAbs wA.toNat = 448 by
      rw [show wA.toNat = 0x407c000000000000 from rfl]; unfold wordAbs; norm_num] at this
  · intro h
    have w := word_cmp ft (c := wF.toNat) (by decide)
    rw [show wordAbs wF.toNat = 1080 by
      rw [show wF.toNat = 0x4090e00000000000 from rfl]; unfold wordAbs; norm_num] at w
    rcases (not_lt.1 h).eq_or_lt with c | c
    · exact (w.2.1 c.symm).ge
    · exact (w.2.2 c).le

open Mathri.Pow.F32.Fast (pow_near) in
/-- Where `|t| < 448`. -/
theorem near_spec (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t) (h : |val t - X| ≤ 125 / 10 / 2 ^ 53 * |X|)
    (c : (atW t).toNat < wA.toNat) : Close64 (expV m E256 t) ((2 : ℝ) ^ X) 12 := by
  have tb := (at_cmp ft).1 c
  have V0 := Mathri.Real.two_rpow_pos X
  have Xb : |X| ≤ 4481 / 10 := by
    have a := abs_sub_abs_le_abs_sub X (val t)
    rw [abs_sub_comm] at a
    linarith only [a, h, tb, abs_nonneg X]
  have dt : |val t - X| ≤ 125 / 10 / 2 ^ 53 * (4481 / 10) := h.trans (mul_le_mul_of_nonneg_left Xb (by positivity))
  have n := pow_near (dt.trans (by norm_num))
  obtain ⟨fE, eE⟩ := expV_spec m ft (by linarith only [tb])
  refine .inl ⟨fE, ?_⟩
  have eV : (2 : ℝ) ^ val t = (2 : ℝ) ^ X * (2 : ℝ) ^ (val t - X) := by
    rw [← Mathri.Real.two_rpow_add]; congr 1; ring
  have g := ulp_ge ((2 : ℝ) ^ X)
  rw [abs_of_pos V0] at g
  have WV : |(2 : ℝ) ^ val t - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X * (696 / 1000 * (125 / 10 / 2 ^ 53 * (4481 / 10))) := by
    rw [eV, show ∀ V D : ℝ, V * D - V = V * (D - 1) from fun _ _ => by ring, abs_mul, abs_of_pos V0]
    exact mul_le_mul_of_nonneg_left (n.trans (mul_le_mul_of_nonneg_left dt (by norm_num))) V0.le
  have t1 := abs_sub_le (val (expV m E256 t)) ((2 : ℝ) ^ val t) ((2 : ℝ) ^ X)
  have t2 := (abs_le.1 WV).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity))
  generalize (2 : ℝ) ^ val t = W at *
  generalize (2 : ℝ) ^ X = V at *
  norm_num at t2 WV eE ⊢
  linarith only [t1, t2, WV, eE, V0]

/-- Where `|t| ≥ 1080`. -/
theorem far_spec {t : Binary64} {X : ℝ} (ft : Fin64 t) (h : |val t - X| ≤ 125 / 10 / 2 ^ 53 * |X|)
    (c : ¬ (atW t).toNat < wF.toNat) {p : ℤ} (hp : 0 ≤ p) :
    Close64 (ExecFloat.Binary.ofNatBits (if t < d64 0 then 0#64 else 0x7ff0000000000000#64).toNat) ((2 : ℝ) ^ X) p := by
  have tb := (at_cmp ft).2 c
  obtain ⟨f0, v0⟩ := cst (w := 0) (q := 0) (by decide +kernel)
  have lt0 : t < d64 0 ↔ val t < 0 := by rw [lt_iff ft f0, v0, Rat.cast_zero]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  by_cases g : val t < 0
  · rw [ite_eq_left (lt0.2 g)]
    rw [abs_of_neg g] at tb
    refine low_close hp ?_
    rcases le_total 0 X with k | k
    · rw [abs_of_nonneg k] at h1; linarith only [h1, tb, k]
    · rw [abs_of_nonpos k] at h1; linarith only [h1, tb, k]
  · rw [ite_eq_right (mt lt0.1 g)]
    rw [abs_of_nonneg (not_lt.1 g)] at tb
    refine high_close p ?_
    rcases le_total 0 X with k | k
    · rw [abs_of_nonneg k] at h2; linarith only [h2, tb, k]
    · rw [abs_of_nonpos k] at h2; linarith only [h2, tb, k]

end Mathri.Pow.F64.AnyMode.Lite
