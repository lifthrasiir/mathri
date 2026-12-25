/-
**The logarithm as a pair** (`lnNear_spec`, `lnFar_spec`): `(h, l)` within `2^-61` relative of
`log(1 + t)`,
and with it the whole product (`dcore_spec`).

Near 0 the pair is `t` and a series; elsewhere `log2` of the double-double kernel
(`Mathri.Log2.ddLog2N_spec`: `2^-100` relative and `2^-94`), at least `2^-31`, times `log 2`.
-/
module

public import Mathri.Special.F64.XLogDdSpec
public import Mathri.Log2.F64.Dd.NoFma.Spec
import Mathri.Special.F64.XLogSpec
import Mathri.F64.Ovf
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.Special.F64.UlpRel
import Mathri.F64.FastSum
import Mathri.Log.F64.Spec

@[expose] public section

namespace Mathri.F64.XLog

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log (wLnH wLnL lnw64_spec)
open Mathri.Log2 (L64Words L64Inst DdWords ddLog2N ddLog2N_spec ddQOK l2TabOKG w1024 w1076)

set_option exponentiation.threshold 2000

private theorem tiny1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem big1000 {v : ℝ} (h : |v| ≤ 2 ^ 20) : |v| ≤ 2 ^ 1000 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-! ## Near 0 -/

/-- `log(1 + t)` by its first three terms. -/
private theorem log1p_three {t : ℝ} (h : |t| ≤ 1 / 2 ^ 30) :
    |Real.log (1 + t) - (t + t ^ 2 * (t / 3 - 1 / 2))| ≤ |t| / 2 ^ 80 := by
  have h1 : |(-t)| < 1 := by rw [abs_neg]; exact h.trans_lt (by norm_num)
  have k := Real.abs_log_sub_add_sum_range_le h1 3
  rw [abs_neg, sub_neg_eq_add] at k
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at k
  norm_num at k
  have e : |Real.log (1 + t) - (t + t ^ 2 * (t / 3 - 1 / 2))| ≤ |t| ^ 4 / (1 - |t|) := by
    refine le_trans (le_of_eq ?_) k
    congr 1; ring
  refine e.trans ?_
  have p := abs_nonneg t
  have t30 : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 := by norm_num
  rw [div_le_iff₀ (by linarith only [h, t30])]
  have s1 : |t| * |t| ≤ 1 / 2 ^ 30 * (1 / 2 ^ 30) := mul_le_mul h h p (by positivity)
  have s0 : |t| * |t| * |t| ≤ 1 / 2 ^ 30 * (1 / 2 ^ 30) * (1 / 2 ^ 30) :=
      mul_le_mul s1 h p (by positivity)
  have s2 := mul_le_mul_of_nonneg_left s0 p
  have s3 := mul_le_mul_of_nonneg_left h p
  have e3 : |t| ^ 4 = |t| * (|t| * |t| * |t|) := by ring
  rw [e3]
  linarith only [s2, s3, p]

theorem lnNear_spec {t : Binary64} (ft : Fin64 t) (h1 : 1 / 2 ^ 58 ≤ |val t|)
    (h2 : |val t| ≤ 1 / 2 ^ 30) : Pair61 (lnNear t).1 (lnNear t).2 (Real.log (1 + val t)) := by
  obtain ⟨fq, vq⟩ := of_decodes (w := wThird) (q := 6004799503160661 / 2 ^ 54) (by decide +kernel)
  obtain ⟨fh, vh⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  push_cast at vq vh
  have T0 := abs_nonneg (val t)
  have tn := tiny1000
  have sq : |val t * val t| = |val t| * |val t| := abs_mul _ _
  have sq1 : |val t| * |val t| ≤ 1 / 2 ^ 30 * |val t| := mul_le_mul_of_nonneg_right h2 T0
  obtain ⟨fA, -, eA⟩ := op_mul ft ft (big1000 (by rw [sq]; linarith only [sq1, h2]))
  have b1 : |val t * val (ExecFloat.Binary.ofNatBits wThird : Binary64)| ≤ 1 / 2 ^ 31 := by
    rw [vq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6004799503160661 / 2 ^ 54)]
    linarith only [h2, T0]
  obtain ⟨fB, -, eB⟩ := op_mul ft fq (big1000 (b1.trans (by norm_num)))
  obtain ⟨b2, b3⟩ := abs_le.1 b1
  obtain ⟨b4, b5⟩ := abs_le.1 eB
  have c1 : |val (t * ExecFloat.Binary.ofNatBits wThird) - val (ExecFloat.Binary.ofNatBits wHalf :
      Binary64) + 1 / 2| ≤
      1 / 2 ^ 30 := by
    rw [vh, abs_le]; constructor <;> linarith only [b1, b2, b3, b4, b5, tn]
  obtain ⟨c2, c3⟩ := abs_le.1 c1
  have c4 : |val (t * ExecFloat.Binary.ofNatBits wThird) - val (ExecFloat.Binary.ofNatBits wHalf :
      Binary64)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [c2, c3]
  obtain ⟨fC, -, eC⟩ := op_sub fB fh (big1000 (c4.trans (by norm_num)))
  obtain ⟨c5, c6⟩ := abs_le.1 eC
  unfold lnNear d64
  dsimp only
  generalize t * ExecFloat.Binary.ofNatBits wThird - ExecFloat.Binary.ofNatBits wHalf = C at *
  generalize t * t = A at *
  have hC : |val C + 1 / 2| ≤ 1 / 2 ^ 29 := by
    rw [abs_le]; constructor <;> linarith only [c2, c3, c4, c5, c6, tn]
  have hC1 : |val C| ≤ 1 := by
    obtain ⟨d1, d2⟩ := abs_le.1 hC
    rw [abs_le]; constructor <;> linarith only [d1, d2]
  have hT2 : (1 : ℝ) / 2 ^ 116 ≤ |val t| * |val t| := by
    have := mul_le_mul h1 h1 (by positivity) T0
    exact le_trans (by norm_num) this
  have tn2 : (1 : ℝ) / 2 ^ 1000 ≤ |val t| * |val t| / 2 ^ 53 := by linarith only [tn, hT2]
  have hA : |val A - val t * val t| ≤ |val t| * |val t| / 2 ^ 52 := by
    rw [sq] at eA; linarith only [eA, tn2]
  have hA1 : |val A| ≤ 2 * (|val t| * |val t|) := by
    have := abs_sub_abs_le_abs_sub (val A) (val t * val t)
    rw [sq] at this
    linarith only [this, hA, mul_nonneg T0 T0]
  have hAC : |val A * val C| ≤ 2 * (|val t| * |val t|) := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hC1 (abs_nonneg (val A))
    linarith only [this, hA1]
  obtain ⟨fL, -, eL⟩ := op_mul fA fC (big1000 (by linarith only [hAC, sq1, h2, T0]))
  have hD : |val C - (val t / 3 - 1 / 2)| ≤ 1 / 2 ^ 51 := by
    obtain ⟨u1, u2⟩ := abs_le.1 h2
    rw [vq] at b1 b4 b5
    rw [vh] at c4 c5 c6
    rw [abs_le]; constructor <;> linarith only [b1, b4, b5, c4, c5, c6, tn, u1, u2]
  -- `l` against `t²(t/3 - 1/2)`
  have hd : |val A * val C - val t ^ 2 * (val t / 3 - 1 / 2)| ≤ |val t| * |val t| / 2 ^ 50 := by
    have e : val A * val C - val t ^ 2 * (val t / 3 - 1 / 2) =
        (val A - val t * val t) * val C + val t * val t * (val C - (val t / 3 - 1 / 2)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, sq]
    have i1 := mul_le_mul_of_nonneg_left hC1 (abs_nonneg (val A - val t * val t))
    have i2 := mul_le_mul_of_nonneg_left hD (mul_nonneg T0 T0)
    linarith only [i1, i2, hA, mul_nonneg T0 T0]
  have hg := log1p_three h2
  have tt := mul_nonneg T0 T0
  have hl : |val (A * C) - val t ^ 2 * (val t / 3 - 1 / 2)| ≤ |val t| * |val t| / 2 ^ 49 := by
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    obtain ⟨d3, d4⟩ := abs_le.1 eL
    rw [abs_le]; constructor <;> linarith only [d1, d2, d3, d4, hAC, tn2, tt]
  have hl2 : |val (A * C)| ≤ 3 * (|val t| * |val t|) := by
    have := abs_sub_abs_le_abs_sub (val (A * C)) (val A * val C)
    linarith only [this, hAC, eL, tn2, tt]
  obtain ⟨e1, e2⟩ := abs_le.1 hl
  obtain ⟨e3, e4⟩ := abs_le.1 hg
  have er : |val t + val (A * C) - Real.log (1 + val t)| ≤ |val t| / 2 ^ 70 := by
    rw [abs_le]; constructor <;> linarith only [e1, e2, e3, e4, sq1, T0]
  have hG : |val t| / 2 ≤ |Real.log (1 + val t)| := by
    have k1 := abs_add_le (val t + val (A * C) - Real.log (1 + val t))
      (Real.log (1 + val t) - val (A * C))
    rw [show val t + val (A * C) - Real.log (1 + val t) + (Real.log (1 + val t) - val (A * C)) =
      val t by ring] at k1
    have k2 := abs_sub (Real.log (1 + val t)) (val (A * C))
    linarith only [k1, k2, er, hl2, sq1, T0]
  exact ⟨ft, fL, h1, h2.trans (by norm_num), by linarith only [hl2, sq1, T0],
    by linarith only [er, hG, T0]⟩

/-! ## Off 0 -/

theorem lnFar_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d W.R W.Lh W.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {ah al a : Binary64} (fah : Fin64 ah) (fal : Fin64 al)
    (hn : (2 : ℝ)⁻¹ ^ 1022 ≤ val ah) (hal : |val al| ≤ val ah / 2 ^ 53)
    (ha : a = d64 w1024 ∨ a = d64 w1076) {G : ℝ}
    (hG : |Real.log 2 * (Real.logb 2 (val ah + val al) + 1024 - val a) - G| ≤ 1 / 2 ^ 99)
    (g1 : 1 / 2 ^ 31 ≤ |G|) (g2 : |G| ≤ 750) :
    Pair61 (lnFar W Q ah al a).1 (lnFar W Q ah al a).2 G := by
  obtain ⟨fH, fL, hLH, hHL⟩ := ddLog2N_spec hI htab hQ fah fal hn hal ha
  unfold lnFar
  dsimp only
  generalize Real.logb 2 (val ah + val al) + 1024 - val a = y at *
  generalize (ddLog2N W Q ah al a).1 = H at *
  generalize (ddLog2N W Q ah al a).2 = L at *
  obtain ⟨fA, fB, hAB, hB, hA1, hA2⟩ := lnw64_spec
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have tn := tiny1000
  generalize Real.log 2 = c at *
  have c0 : 0 < c := by linarith only [l1]
  have y0 := abs_nonneg y
  have H0 := abs_nonneg (val H)
  have ey : |c * y| = c * |y| := by rw [abs_mul, abs_of_pos c0]
  have y1 : |y| ≤ 1100 ∧ 1 / 2 ^ 32 ≤ |y| := by
    have k1 := abs_sub_abs_le_abs_sub (c * y) G
    have k2 := abs_sub_abs_le_abs_sub G (c * y)
    rw [abs_sub_comm] at k2
    rw [ey] at k1 k2
    have m1 := mul_le_mul_of_nonneg_right (by linarith only [l1] : (69 : ℝ) / 100 ≤ c) y0
    have m2 := mul_le_mul_of_nonneg_right (by linarith only [l2] : c ≤ 1) y0
    constructor
    · linarith only [k1, hG, m1, g2]
    · linarith only [k2, hG, m2, g1]
  obtain ⟨y1, y2⟩ := y1
  -- `H` against `y`
  have hH : |val H - y| ≤ |val H| / 2 ^ 51 + |y| / 2 ^ 60 := by
    obtain ⟨k1, k2⟩ := abs_le.1 hHL
    obtain ⟨k3, k4⟩ := abs_le.1 hLH
    rw [abs_le]; constructor <;> linarith only [k1, k2, k3, k4, H0, y0, y2]
  have H1 : |val H| ≤ 2 * |y| ∧ |y| / 2 ≤ |val H| ∧ |val H| ≤ 1200 := by
    have k1 := abs_sub_abs_le_abs_sub (val H) y
    have k2 := abs_sub_abs_le_abs_sub y (val H)
    rw [abs_sub_comm] at k2
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [k1, k2, hH, H0, y0, y1]
  obtain ⟨H1, H2, H3⟩ := H1
  have tH : (1 : ℝ) / 2 ^ 1000 ≤ |val H| / 2 ^ 150 := by linarith only [tn, H2, y2]
  have HL := mul_le_mul_of_nonneg_left hB H0
  have eHB : |val H * val (d64 wLnL)| = |val H| * |val (d64 wLnL)| := abs_mul _ _
  have eHA : |val H * val (d64 wLnH)| = |val H| * val (d64 wLnH) := by
    rw [abs_mul, abs_of_pos (by linarith only [hA1] : 0 < val (d64 wLnH))]
  have HA1 := mul_le_mul_of_nonneg_left hA1 H0
  have HA2 := mul_le_mul_of_nonneg_left hA2 H0
  have eLA : |val L * val (d64 wLnH)| ≤ |val H| / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos (by linarith only [hA1] : 0 < val (d64 wLnH))]
    have := mul_le_mul hLH hA2 (by linarith only [hA1]) (by positivity)
    linarith only [this, H0]
  have lo : ∀ {v : ℝ}, 1 / 2 ^ 40 ≤ v → (2 : ℝ) ^ (-484 : ℤ) ≤ v := fun h => by
    refine le_trans ?_ h
    rw [show (1 : ℝ) / 2 ^ 40 = 2 ^ (-40 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hi : ∀ {v : ℝ} {k : ℤ}, v ≤ 2 ^ 20 → 20 ≤ k → v ≤ (2 : ℝ) ^ k := fun h hk => by
    refine h.trans ?_
    rw [show (2 : ℝ) ^ 20 = 2 ^ (20 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) hk
  have aA : |val (d64 wLnH)| = val (d64 wLnH) := abs_of_pos (by linarith only [hA1])
  obtain ⟨fP, fE, vE⟩ := dkP_spec fH fA (lo (by linarith only [H2, y2])) (hi (by linarith only [H3])
      (by norm_num))
    (lo (by rw [aA]; linarith only [hA1])) (hi (by rw [aA]; linarith only [hA2]) (by norm_num))
    (hi (by rw [eHA]; linarith only [HA2, H3]) (by norm_num))
  have eP := rerr (val H * val (d64 wLnH))
  rw [← mul_val fP, eHA] at eP
  obtain ⟨f1, -, e1⟩ := op_mul fH fB (big1000 (by rw [eHB]; linarith only [HL, H3, H0]))
  obtain ⟨f2, -, e2⟩ := op_mul fL fA (big1000 (by linarith only [eLA, H3]))
  rw [eHB] at e1
  generalize H * d64 wLnH = P at *
  generalize H * d64 wLnL = M1 at *
  generalize L * d64 wLnH = M2 at *
  have e1' : |val M1 - val H * val (d64 wLnL)| ≤ |val H| / 2 ^ 107 := by
    linarith only [e1, HL, tH, H0]
  have e2' : |val M2 - val L * val (d64 wLnH)| ≤ |val H| / 2 ^ 104 := by
    linarith only [e2, eLA, tH, H0]
  have hM : |val M1 + val M2| ≤ |val H| / 2 ^ 51 := by
    refine (abs_add_le _ _).trans ?_
    have k1 := abs_sub_abs_le_abs_sub (val M1) (val H * val (d64 wLnL))
    have k2 := abs_sub_abs_le_abs_sub (val M2) (val L * val (d64 wLnH))
    rw [eHB] at k1
    linarith only [k1, k2, e1', e2', eLA, HL, H0]
  obtain ⟨f3, -, e3⟩ := op_add f1 f2 (big1000 (by linarith only [hM, H3]))
  generalize M1 + M2 = M at *
  obtain ⟨m1, m2⟩ := abs_le.1 hM
  obtain ⟨m3, m4⟩ := abs_le.1 e3
  obtain ⟨m5, m6⟩ := abs_le.1 eP
  have hS : |val (dkP H (d64 wLnH) P) + val M| ≤ |val H| / 2 ^ 50 := by
    rw [vE, abs_le]; constructor <;> linarith only [m1, m2, m3, m4, m5, m6, hM, HA2, tH, H0]
  obtain ⟨f4, -, e4⟩ := op_add fE f3 (big1000 (by linarith only [hS, H3]))
  generalize hK : dkP H (d64 wLnH) P = K at *
  generalize K + M = l at *
  obtain ⟨m7, m8⟩ := abs_le.1 e4
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have hl : |val l| ≤ |val H| / 2 ^ 49 := by
    rw [abs_le]; constructor <;> linarith only [m7, m8, s1, s2, hS, tH, H0]
  have hP : |val H| / 2 ≤ |val P| ∧ |val P| ≤ 2 ^ 11 := by
    have k1 := abs_sub_abs_le_abs_sub (val P) (val H * val (d64 wLnH))
    have k2 := abs_sub_abs_le_abs_sub (val H * val (d64 wLnH)) (val P)
    rw [abs_sub_comm] at k2
    rw [eHA] at k1 k2
    constructor <;> linarith only [k1, k2, eP, HA1, HA2, tH, H0, H3]
  refine ⟨fP, f4, by linarith only [hP.1, H2, y2], hP.2, by linarith only [hl, hP.1, H0], ?_⟩
  -- the products against `(H + L)·log 2`
  have p1 : |val L * val (d64 wLnL)| ≤ |val H| / 2 ^ 107 := by
    rw [abs_mul]
    have := mul_le_mul hLH hB (abs_nonneg _) (by positivity)
    linarith only [this]
  have p2 : |(val H + val L) * (val (d64 wLnH) + val (d64 wLnL) - c)| ≤ |val H| / 2 ^ 107 := by
    rw [abs_mul]
    have k := abs_add_le (val H) (val L)
    have := mul_le_mul (k.trans (by linarith only [hLH, H0] : _ ≤ 2 * |val H|)) hAB (abs_nonneg _)
      (by positivity)
    linarith only [this]
  have p3 : |c * (val H + val L - y)| ≤ |y| / 2 ^ 100 + 1 / 2 ^ 94 := by
    rw [abs_mul, abs_of_pos c0]
    have := mul_le_mul_of_nonneg_right (by linarith only [l2] : c ≤ 1)
        (abs_nonneg (val H + val L - y))
    linarith only [this, hHL]
  obtain ⟨q1, q2⟩ := abs_le.1 p1
  obtain ⟨q3, q4⟩ := abs_le.1 p2
  obtain ⟨q5, q6⟩ := abs_le.1 p3
  obtain ⟨r1, r2⟩ := abs_le.1 e1'
  obtain ⟨r3, r4⟩ := abs_le.1 e2'
  obtain ⟨r5, r6⟩ := abs_le.1 hG
  have yG : |y| ≤ 2 * |G| := by
    have k1 := abs_sub_abs_le_abs_sub (c * y) G
    rw [ey] at k1
    have m1 := mul_le_mul_of_nonneg_right (by linarith only [l1] : (69 : ℝ) / 100 ≤ c) y0
    linarith only [k1, hG, m1, g1]
  have id : val P + val l - G = (val l - (val K + val M)) + (val M - (val M1 + val M2)) +
      (val M1 - val H * val (d64 wLnL)) + (val M2 - val L * val (d64 wLnH)) -
      val L * val (d64 wLnL) + (val H + val L) * (val (d64 wLnH) + val (d64 wLnL) - c) +
      c * (val H + val L - y) + (c * y - G) := by rw [vE]; ring
  rw [id, abs_le]
  constructor <;> linarith only [m7, m8, hS, m3, m4, hM, r1, r2, r3, r4, q1, q2, q3, q4, q5, q6, r5,
      r6,
    yG, H1, g1, tH, H0]

/-! ## The product -/

private theorem max_eq : max64 = (Model.posMaxFinite fmt).toReal := by
  rw [max64_def, posMax_eq, show ((2 : ℝ) ^ (971 : ℤ)) = 2 ^ 971 from zpow_natCast 2 971]; norm_num

/-- The product of two magnitudes, around a factor within `2^-55` relative. -/
private theorem prod_pos0 {a b : Binary64} {G : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : 0 ≤ val b) (hG : 0 ≤ G) (h : |val b - G| ≤ 1 / 2 ^ 55 * G) :
    (Fin64 (a * b) ∧ |val (a * b) - val a * G| ≤ 2 ^ (0 : ℤ) * ulp (val a * G)) ∨
      (a * b = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
        max64 < val a * G + 2 ^ (0 : ℤ) * ulp (val a * G)) := by
  have s0 : 0 ≤ val a * G := mul_nonneg ha.le hG
  have e1 : |val a * val b - val a * G| ≤ 1 / 2 ^ 55 * (val a * G) := by
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    have := mul_le_mul_of_nonneg_left h ha.le
    linarith only [this]
  have hu := ulp_ge (val a * G)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_nonneg s0] at hu
  rw [zpow_zero, one_mul]
  have fin : Fin64 (a * b) → |val (a * b) - val a * G| ≤ ulp (val a * G) := fun f => by
    rw [mul_val f]; exact faithful (e1.trans (by linarith only [hu, s0]))
  rcases eq_or_lt_of_le hb with h0 | h0
  · have f : Fin64 (a * b) := mul_fin fa fb (by
      rw [← h0, mul_zero, abs_zero]; exact (two_zpow_pos _).le)
    exact .inl ⟨f, fin f⟩
  · rcases mul_ovf fa fb (mul_pos ha h0) with ⟨f, -⟩ | ⟨f, hm⟩
    · exact .inl ⟨f, fin f⟩
    · refine .inr ⟨f, ?_⟩
      rw [max_eq]
      linarith only [hm, (abs_le.1 e1).2, hu, s0]

/-- `t` itself for `log(1 + t)`. -/
private theorem log1p_one {t : ℝ} (h : |t| < 1 / 2 ^ 58) :
    |t - Real.log (1 + t)| ≤ 1 / 2 ^ 55 * |Real.log (1 + t)| := by
  have p := abs_nonneg t
  have k := log1p_three (h.le.trans (by norm_num))
  have t2 : |t ^ 2 * (t / 3 - 1 / 2)| ≤ |t| / 2 ^ 58 := by
    have k1 : |t / 3 - 1 / 2| ≤ 1 := by
      obtain ⟨a1, a2⟩ := abs_lt.1 h
      rw [abs_le]; constructor <;> linarith only [a1, a2]
    have k2 := mul_le_mul_of_nonneg_left h.le p
    rw [abs_mul, pow_two, abs_mul]
    have := mul_le_mul_of_nonneg_left k1 (mul_nonneg p p)
    linarith only [k2, this]
  obtain ⟨a1, a2⟩ := abs_le.1 k
  obtain ⟨b1, b2⟩ := abs_le.1 t2
  have e : |t - Real.log (1 + t)| ≤ |t| / 2 ^ 57 := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, p]
  have := abs_sub_abs_le_abs_sub t (Real.log (1 + t))
  linarith only [this, e, p]

/-- **`x·log(1 + T)` within one ulp**, `T = t` near 0 and `far` its logarithm elsewhere. -/
theorem dcore_spec {x t : Binary64} {far : Binary64 × Binary64} {T : ℝ} (fx : Fin64 x)
    (hx : val x ≠ 0) (ft : Fin64 t) (h1 : |val t| < 1 / 2 ^ 30 → val t = T)
    (h2 : 1 / 2 ^ 30 ≤ |val t| → Pair61 far.1 far.2 (Real.log (1 + T))) :
    Close64 (dcore x t far) (val x * Real.log (1 + T)) 0 := by
  have a1 := of_decodes (w := wP58) (q := 1 / 2 ^ 58) (by decide +kernel)
  have a2 := of_decodes (w := wM58) (q := -(1 / 2 ^ 58)) (by decide +kernel)
  have a3 := of_decodes (w := wP30) (q := 1 / 2 ^ 30) (by decide +kernel)
  have a4 := of_decodes (w := wM30) (q := -(1 / 2 ^ 30)) (by decide +kernel)
  push_cast at a1 a2 a3 a4
  have n1 := near_iff a1 a2 ft
  have n2 := near_iff a3 a4 ft
  unfold dcore
  by_cases k1 : near wP58 wM58 t = true
  · rw [ite_eq_left k1]
    have k := n1.1 k1
    rw [← h1 (k.trans (by norm_num))]
    exact sprod_of (by norm_num) (by norm_num) prod_pos0 fx ft hx (log1p_one k)
  · rw [ite_eq_right k1]
    dsimp only
    have k := not_lt.1 fun j => k1 (n1.2 j)
    by_cases k2 : near wP30 wM30 t = true
    · have j := n2.1 k2
      rw [ite_eq_left k2]
      rw [← h1 j]
      exact scaled_spec (lnNear_spec ft k j.le) fx hx
    · rw [ite_eq_right k2]
      exact scaled_spec (h2 (not_lt.1 fun j => k2 (n2.2 j))) fx hx

end Mathri.F64.XLog
