/-
**The logarithm as a pair** (`lnpT_near`): `log(q·2^-off)` within `2^-68`, and near 1 within `2^-62` of its square.
-/
module

public import Mathri.Special.GammaIncInv.LogPair
public import Mathri.Special.GammaIncInv.F64.IrA
public import Mathri.Special.GammaInc.F64.Ties
import all Mathri.Special.GammaInc.ExpRed
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathri.Special.F64.LogCell
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open Mathri.Special.GammaInc.F64 (Tabs one t2sP slF)

set_option exponentiation.threshold 2000

/-- `xs`, `kd` and the row for `q`. -/
def lXs (q : Binary64) : Binary64 := redX q q
def lKd (q : Binary64) (off : BitVec 64) : Binary64 := cvt64F (redK q - off)

/-- The end of the program: `dh - (s + o)`. -/
def lnE (dh s o : Binary64) : Binary64 × Binary64 :=
  let l := t2s dh (-s)
  let l2 := l.2 - o
  let hh := l.1 + l2
  (hh, (l.1 - hh) + l2)

theorem lnpT_eq (f : Bool) {T : Tabs} (h : T.LogOk) (q : Binary64) (off : BitVec 64) :
    let s := lPair f (lXs q - one) (d64 0) (lKd q off) (redI q).toNat
    lnpT f T q off = ((lnE (lXs q - one) s.1 s.2).1, (lnE (lXs q - one) s.1 s.2).2, ()) := by
  have hi : ((redT q) >>> 46 &&& 63#64).toNat < 64 := by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  obtain ⟨h0, h1, h2⟩ := h _ hi
  have e2 : BitVec.ofNat 32 ((redT q) >>> 46 &&& 63#64).toNat = ((redT q) >>> 46 &&& 63#64).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [e2] at h0 h1 h2
  intro s
  unfold lnpT GammaInc.F64.bnd
  unfold redT at h0 h1 h2
  simp only [GammaInc.F64.sshift52, h0, h1, h2]
  cases f <;> rfl

/-- **The reduction.** -/
theorem lRed {q : Binary64} {off : ℕ} (fq : Fin64 q) (q1 : 1 / 2 ^ 1000 ≤ val q) (ho : off ≤ 600) (h1 : 1 / 2 ^ 1090 ≤ val q / 2 ^ off) :
    ∃ k : ℤ, LRed (lXs q) (lXs q - one) (d64 0) (lKd q (BitVec.ofNat 64 off)) (redI q).toNat k ∧ val q = val (lXs q) * 2 ^ k * 2 ^ off := by
  obtain ⟨w1, w2, w3⟩ := GammaInc.word_pos fq (le_trans (by norm_num) q1)
  obtain ⟨i64, f, hf, W⟩ := GammaInc.word_split w1 w2
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits q)
  rw [← w3] at b1 b2
  set k := (redK q).toInt with hk
  have q0 : 0 < val q := (two_zpow_pos _).trans_le b1
  have fin := fq
  have w4 : ExecFloat.Binary.toNatBits q < 0x7ff0000000000000 := by
    have := (fin_iff_word64 q).1 fq; omega
  have s1 : (2 : ℝ) ^ (-1 : ℤ) ≤ val q * 2 ^ (-k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b1 (two_zpow_pos _).le)
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ one_le_two (by omega)
  have s2 : val q * 2 ^ (-k) < 2 ^ (1 : ℤ) := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right b2 (two_zpow_pos _)) ?_
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ one_le_two (by omega)
  have up : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have qn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val q := le_trans (zpow_le_zpow_right₀ one_le_two (by omega)) b1
  obtain ⟨g1, g2⟩ := scale_word fq (-k) qn (lo.trans s1) (s2.trans_le up)
  have yw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) + BitVec.ofInt 64 (-k * 2 ^ 52)).toNat : Binary64) =
      tlC + (redI q).toNat * 2 ^ 46 + f := by
    rw [toNatBits_ofNatBits_lt _ (by have := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) + BitVec.ofInt 64 (-k * 2 ^ 52)).isLt; omega),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    unfold tlC; omega
  rw [← GammaInc.shift_word] at g1 g2 yw
  change Fin64 (lXs q) at g1; change val (lXs q) = _ at g2; change ExecFloat.Binary.toNatBits (lXs q) = _ at yw
  have y0 : 0 < val (lXs q) := by rw [g2]; exact mul_pos q0 (two_zpow_pos _)
  have y1 : (dq (tlC + (redI q).toNat * 2 ^ 46) : ℝ) ≤ val (lXs q) := by
    have := word_ge g1 (c := tlC + (redI q).toNat * 2 ^ 46) (by unfold tlC; omega) (by rw [yw, Nat.mod_eq_of_lt (by unfold tlC; omega)]; omega)
    rwa [LogRow.wordAbs_dq (GammaInc.tl_fin (by omega)) (by unfold tlC; omega) (by unfold tlC; omega), abs_of_pos y0] at this
  have y2 : val (lXs q) ≤ dq (tlC + ((redI q).toNat + 1) * 2 ^ 46) := by
    have := (word_cmp g1 (c := tlC + ((redI q).toNat + 1) * 2 ^ 46) (by unfold tlC; omega)).1 (by rw [yw, Nat.mod_eq_of_lt (by unfold tlC; omega)]; omega)
    rw [LogRow.wordAbs_dq (GammaInc.tl_fin (by omega)) (by unfold tlC; omega) (by unfold tlC; omega), abs_of_pos y0] at this
    exact this.le
  have c1 : (dq (tlC + (redI q).toNat * 2 ^ 46) : ℝ) - 1 / 2 ^ 40 ≤ val (lXs q) := (sub_le_self _ (by positivity)).trans y1
  have c2 : val (lXs q) ≤ (dq (tlC + ((redI q).toNat + 1) * 2 ^ 46) : ℝ) + 1 / 2 ^ 40 := y2.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cell⟩ := tl_row i64
  obtain ⟨-, r1, r2, -⟩ := cell _ c1 c2
  have hx : val q = val (lXs q) * 2 ^ (k - off) * 2 ^ off := by
    rw [g2, mul_assoc, mul_assoc, ← zpow_natCast (2 : ℝ) off, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), show -k + (k - (off : ℤ) + off) = 0 by ring, zpow_zero, mul_one]
  have hK : |k - (off : ℤ)| ≤ 1100 := by
    rw [abs_le]; constructor
    · by_contra c
      have m : (2 : ℝ) ^ (k - off) ≤ 2 ^ (-1101 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      have m2 := mul_le_mul r2 m (two_zpow_pos _).le (by norm_num)
      have m3 : (143 / 100 : ℝ) * 2 ^ (-1101 : ℤ) < 1 / 2 ^ 1090 := by norm_num
      rw [hx, mul_div_cancel_right₀ _ (by positivity)] at h1
      linarith only [h1, m2, m3]
    · omega
  have kI : (redK q - BitVec.ofNat 64 off).toInt = k - off := by
    have a := abs_le.1 hK
    have o2 : (BitVec.ofNat 64 off).toInt = off := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
    rw [BitVec.toInt_sub, o2, ← hk, Int.bmod_eq_of_le (by omega) (by omega)]
  obtain ⟨j1, j2⟩ := cvt64_spec (redK q - BitVec.ofNat 64 off)
  rw [kI, roundAt_of_onGrid (onGrid_int _ (lt_of_le_of_lt hK (by norm_num)))] at j2
  have o1 : Fin64 one ∧ val one = 1 := by
    have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); push_cast at this; exact this
  have z1 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); push_cast at this; exact this
  have st := sterbenz (onGrid_val g1) (onGrid_val o1.1) (by rw [o1.2]; linarith only [r2]) (by rw [o1.2]; linarith only [r1])
  have fd := sub_fin g1 o1.1 (le_trans (by rw [o1.2, abs_le]; constructor <;> linarith only [r1, r2] : _ ≤ (1 : ℝ)) (one_le_zpow₀ (by norm_num) (by norm_num)))
  exact ⟨k - off, ⟨g1, fd, by rw [sub_val fd, st, o1.2], z1.1, z1.2, j1, j2, hK, i64, c1, c2⟩, hx⟩

/-- The end: from a pair `s + o` near `T`. -/
theorem lnE_near {dh s o : Binary64} {T e m : ℝ} (fd : Fin64 dh) (fs : Fin64 s) (fo : Fin64 o) (hd : |val dh| ≤ 2 ^ 20) (hT : |T| ≤ 2 ^ 20) (m1 : m ≤ 1) (e1 : e ≤ 1)
    (h : |val s + val o - T| ≤ e) (hs : |T - val s| ≤ m) :
    let r := lnE dh s o
    Fin64 r.1 ∧ Fin64 r.2 ∧ |val r.1 + val r.2 - (val dh - T)| ≤ e + 1 / 2 ^ 50 * (m + e) + 1 / 2 ^ 103 * |val dh - T| + 1 / 2 ^ 990 ∧
      |val r.2| ≤ 1 / 2 ^ 52 * |val dh - T| + 1 / 2 ^ 48 * (m + e) + 1 / 2 ^ 990 ∧ |val r.1 - (val dh - T)| ≤ 101 / 100 / 2 ^ 53 * |val dh - T| + 2 * (m + e) + 1 / 2 ^ 990 := by
  have e0 := (abs_nonneg _).trans h
  have m0 := (abs_nonneg _).trans hs
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1000 * 2 ^ 5 ≤ 1 / 2 ^ 990 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have p : (2 : ℝ) ^ 25 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p' : (2 : ℝ) ^ 25 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have vn : val (-s) = -val s := val_neg fs
  have bs : |val s| ≤ 2 ^ 20 + 1 := by have := abs_sub_abs_le_abs_sub (val s) T; rw [abs_sub_comm] at this; linarith only [this, hs, hT, m1]
  obtain ⟨f1, f2, v1, v2⟩ := t2s_spec fd (neg_fin fs) (by linarith only [hd, p]) (by rw [vn, abs_neg]; linarith only [bs, p])
  rw [vn, ← sub_eq_add_neg] at v1 v2
  have r1 := rerr (val dh - val s)
  rw [← v1] at r1
  intro r
  change let hh := (t2s dh (-s)).1 + ((t2s dh (-s)).2 - o); _ at r
  have er : r = ((t2s dh (-s)).1 + ((t2s dh (-s)).2 - o), ((t2s dh (-s)).1 - ((t2s dh (-s)).1 + ((t2s dh (-s)).2 - o))) + ((t2s dh (-s)).2 - o)) := rfl
  rw [er]
  dsimp only
  generalize (t2s dh (-s)).1 = l1 at *
  generalize (t2s dh (-s)).2 = l0 at *
  set Y := val dh - T with hY
  have y0 := abs_nonneg Y
  have hY2 : |Y| ≤ 2 ^ 21 := by have := abs_sub (val dh) T; linarith only [this, hd, hT]
  have a1 : |val dh - val s| ≤ |Y| + m := by
    have := abs_add_le (val dh - T) (T - val s); rw [sub_add_sub_cancel] at this; linarith only [this, hs]
  have bo : |val o| ≤ m + e := by
    have := abs_add_le (val s + val o - T) (T - val s); rw [show val s + val o - T + (T - val s) = val o by ring] at this; linarith only [this, hs, h]
  have b0 : |val l0| ≤ 1 / 2 ^ 53 * (|Y| + m) + 1 / 2 ^ 1000 := by
    rw [show val l0 = -(val l1 - (val dh - val s)) by linarith only [v2], abs_neg]; linarith only [r1, a1]
  obtain ⟨f3, -, r3⟩ := op_sub f2 fo ((abs_sub _ _).trans (by linarith only [b0, bo, hY2, m1, e1, t2, p']))
  have a3 : |val l0 - val o| ≤ 1 / 2 ^ 53 * (|Y| + m) + 1 / 2 ^ 1000 + (m + e) := (abs_sub _ _).trans (add_le_add b0 bo)
  generalize l0 - o = l2 at *
  have b2 : |val l2| ≤ (1 + 1 / 2 ^ 53) * (1 / 2 ^ 53 * (|Y| + m) + (m + e)) + 3 * (1 / 2 ^ 1000) := by
    have := abs_sub_abs_le_abs_sub (val l2) (val l0 - val o); linarith only [this, r3, a3, t0]
  have S : |val l1 + val l2 - Y| ≤ e + 1 / 2 ^ 53 * (1 / 2 ^ 53 * (|Y| + m) + (m + e)) + 3 * (1 / 2 ^ 1000) := by
    have k := abs_sub (val l2 - (val l0 - val o)) (val s + val o - T)
    rw [show val l2 - (val l0 - val o) - (val s + val o - T) = val l1 + val l2 - Y by rw [hY]; linarith only [v2]] at k
    linarith only [k, r3, a3, h, t0]
  have a4 : |val l1 + val l2| ≤ (1 + 1 / 2 ^ 80) * |Y| + 2 * (m + e) + 3 * (1 / 2 ^ 1000) := by
    have := abs_sub_abs_le_abs_sub (val l1 + val l2) Y; linarith only [this, S, y0, m0, e0]
  obtain ⟨f4, -, r4⟩ := op_add f1 f3 (by linarith only [a4, hY2, m1, e1, t2, p'])
  generalize l1 + l2 = hh at *
  have a5 : |val l1 - val hh| ≤ |val l2| + (1 / 2 ^ 53 * |val l1 + val l2| + 1 / 2 ^ 1000) := by
    have k := abs_add_le (val l2) (val hh - (val l1 + val l2))
    rw [show val l2 + (val hh - (val l1 + val l2)) = -(val l1 - val hh) by ring, abs_neg] at k; linarith only [k, r4]
  obtain ⟨f5, -, r5⟩ := op_sub f1 f4 (by linarith only [a5, b2, a4, hY2, m1, e1, t2, p'])
  generalize l1 - hh = l3 at *
  have a6 : |val l3 + val l2| ≤ 1 / 2 ^ 53 * |val l1 + val l2| + 1 / 2 ^ 1000 + (1 / 2 ^ 53 * |val l1 - val hh| + 1 / 2 ^ 1000) := by
    have k := abs_sub (val l3 - (val l1 - val hh)) (val hh - (val l1 + val l2))
    rw [show val l3 - (val l1 - val hh) - (val hh - (val l1 + val l2)) = val l3 + val l2 by ring] at k; linarith only [k, r4, r5]
  obtain ⟨f6, -, r6⟩ := op_add f5 f3 (by linarith only [a6, a5, b2, a4, hY2, m1, e1, t2, p'])
  generalize l3 + l2 = lo at *
  refine ⟨f4, f6, ?_, ?_, ?_⟩
  · have k := abs_add_le (val lo - (val l3 + val l2) + (val l3 - (val l1 - val hh))) (val l1 + val l2 - Y)
    have k2 := abs_add_le (val lo - (val l3 + val l2)) (val l3 - (val l1 - val hh))
    rw [show val lo - (val l3 + val l2) + (val l3 - (val l1 - val hh)) + (val l1 + val l2 - Y) = val hh + val lo - Y by ring] at k
    linarith only [k, k2, r6, r5, a6, a5, b2, a4, S, t1, m0, e0, y0]
  · have k := abs_sub_abs_le_abs_sub (val lo) (val l3 + val l2)
    linarith only [k, r6, a6, a5, b2, a4, t1, m0, e0, y0]
  · have k := abs_add_le (val hh - (val l1 + val l2)) (val l1 + val l2 - Y)
    rw [sub_add_sub_cancel] at k
    linarith only [k, r4, a4, S, t1, m0, e0, y0]

/-- **The logarithm.** -/
theorem lnpT_near (f : Bool) {T : Tabs} (h : T.LogOk) {q : Binary64} {off : ℕ} (fq : Fin64 q) (q1 : 1 / 2 ^ 1000 ≤ val q) (ho : off ≤ 600) (h1 : 1 / 2 ^ 1090 ≤ val q / 2 ^ off) {y : ℝ}
    (hy : y = Real.log (val q / 2 ^ off)) :
    let r := lnpT f T q (BitVec.ofNat 64 off)
    Fin64 r.1 ∧ Fin64 r.2.1 ∧ |val r.1 + val r.2.1 - y| ≤ 1 / 2 ^ 68 ∧ |val r.2.1| ≤ 1 / 2 ^ 40 ∧ |y| ≤ 800 ∧ |val r.1 - y| ≤ 1 / 2 ^ 28 ∧
      (|y| ≤ 1 / 5 → |val r.1 + val r.2.1 - y| ≤ 102 / 100 / 2 ^ 62 * y ^ 2 + 1 / 2 ^ 102 * |y| + 1 / 2 ^ 990 ∧ |val r.2.1| ≤ 1 / 2 ^ 47 * |y| + 1 / 2 ^ 990) := by
  obtain ⟨k, L, hq⟩ := lRed fq q1 ho h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cell⟩ := tl_row L.i64
  obtain ⟨-, x1, x2, -⟩ := cell _ L.c1 L.c2
  have X0 : 0 < val (lXs q) := by linarith only [x1]
  have l1 : -(45 / 100) ≤ Real.log (val (lXs q)) := by
    have := Real.one_sub_inv_le_log_of_pos X0
    have k := inv_anti₀ (by norm_num) x1
    norm_num at k; linarith only [this, k]
  have l2 : Real.log (val (lXs q)) ≤ 43 / 100 := by have := Real.log_le_sub_one_of_pos X0; linarith only [this, x2]
  have hy' : y = Real.log (val (lXs q)) + k * Real.log 2 := by
    rw [hy, hq, mul_div_cancel_right₀ _ (by positivity), Real.log_mul X0.ne' (two_zpow_pos _).ne', Real.log_zpow]
  have T0 : expT (val (lXs q)) = val (lXs q) - 1 - Real.log (val (lXs q)) := rfl
  have eY : val (lXs q - one) - (expT (val (lXs q)) - k * Real.log 2) = y := by rw [L.vd, T0, hy']; ring
  have g1 := Real.log_two_gt_d9
  have g2 := Real.log_two_lt_d9
  have hk : |(k : ℝ)| ≤ 1100 := by rw [← Int.cast_abs]; exact_mod_cast L.hk
  have kl : |k * Real.log 2| ≤ 770 := by
    rw [abs_mul, abs_of_pos (by linarith only [g1] : 0 < Real.log 2)]
    exact (mul_le_mul hk (by linarith only [g2] : Real.log 2 ≤ 7 / 10) (by linarith only [g1]) (by norm_num)).trans (by norm_num)
  have kl' := abs_le.1 kl
  have hd : |val (lXs q - one)| ≤ 2 ^ 20 := by rw [L.vd, abs_le]; constructor <;> norm_num <;> linarith only [x1, x2]
  have y8 : |y| ≤ 800 := by rw [hy', abs_le]; constructor <;> linarith only [l1, l2, kl'.1, kl'.2]
  have hT : |expT (val (lXs q)) - k * Real.log 2| ≤ 2 ^ 20 := by
    rw [T0, abs_le]; constructor <;> norm_num <;> linarith only [l1, l2, kl'.1, kl'.2, x1, x2]
  obtain ⟨f1, f2, e1, e2⟩ := lPair_near f L
  rw [lnpT_eq f h]
  dsimp only
  obtain ⟨r1, r2, r3, r4, r5⟩ := lnE_near L.fd f1 f2 hd hT (by norm_num) (by norm_num) e1 e2
  rw [eY] at r3 r4 r5
  have n : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 80 := by norm_num
  have y0 := abs_nonneg y
  refine ⟨r1, r2, by linarith only [r3, y8, n], by linarith only [r4, y8, n], y8, by linarith only [r5, y8, n], fun h5 => ?_⟩
  have k0 : k = 0 := by
    by_contra c
    have h5' := abs_le.1 h5
    rcases lt_or_gt_of_ne c with h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have := mul_le_mul_of_nonneg_right this (by linarith only [g1] : 0 ≤ Real.log 2)
      linarith only [this, hy', l2, g1, h5'.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have := mul_le_mul_of_nonneg_right this (by linarith only [g1] : 0 ≤ Real.log 2)
      linarith only [this, hy', l1, g1, h5'.2]
  subst k0
  obtain ⟨c1, c2⟩ := lPair_zero f L
  have hy2 : y = Real.log (val (lXs q)) := by rw [hy']; simp
  have eX : val (lXs q) = Real.exp y := by rw [hy2, Real.exp_log X0]
  have B : expT (val (lXs q)) ≤ y ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := y) (h5.trans (by norm_num)))).2
    rw [T0, ← hy2, eX]; exact this
  have B0 : 0 ≤ expT (val (lXs q)) := expT_nonneg X0
  have B1 : expT (val (lXs q)) ≤ 1 / 5 * |y| := by
    refine B.trans ?_; rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right h5 y0
  have z0 : ((0 : ℤ) : ℝ) * Real.log 2 = 0 := by simp
  rw [z0, sub_zero] at eY hT
  obtain ⟨-, -, r3, r4, -⟩ := lnE_near L.fd f1 f2 hd hT (by linarith only [B1, h5]) (by linarith only [B1, h5]) c1 c2
  rw [eY] at r3 r4
  exact ⟨by linarith only [r3, B, B0, y0], by linarith only [r4, B1, B0, y0]⟩

end Mathri.Special.GammaIncInv.F64
