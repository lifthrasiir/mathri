/-
**The pieces of `ddExp2`'s error** (`Mathri.Exp2.ddExp2_err`), second part: the tail `t`, the head
`(oh, ol)`, the factor `2^rl`, the table product and `(Rh, Rl)`.
-/
module

public import Mathri.Exp2.F64.Dd.Fn
public import Mathri.Exp2.F64.Table
import Mathri.Exp2.F64.Dd.Coef
import Mathri.Exp2.F64.Err
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Bits
import Mathri.Real.Exp2

public section

namespace Mathri.Exp2.DdExp


open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Rounded operations on small values -/

theorem rn_of {x : Binary64} {z B : ℝ} (hv : val x = Model.roundAt fmt z) (h : |z| ≤ B) :
    |val x - z| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 ∧ |val x| ≤ B + B / 2 ^ 53 + 1 / 2 ^ 200 := by
  rw [hv]; exact ⟨rn_bound z h, abs_rn z h⟩

theorem add_b {a b : Binary64} {B : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a + val b| ≤ B) (hB : B ≤ 8) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (a + b)| ≤ B + B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have f : Fin64 (a + b) := add_fin fa fb (fin8 (h.trans hB))
  exact ⟨f, rn_of (add_val f) h⟩

theorem sub_b {a b : Binary64} {B : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a - val b| ≤ B) (hB : B ≤ 8) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (a - b)| ≤ B + B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have f : Fin64 (a - b) := sub_fin fa fb (fin8 (h.trans hB))
  exact ⟨f, rn_of (sub_val f) h⟩

theorem mul_b {a b : Binary64} {B : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a * val b| ≤ B) (hB : B ≤ 8) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (a * b)| ≤ B + B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have f : Fin64 (a * b) := mul_fin fa fb (fin8 (h.trans hB))
  exact ⟨f, rn_of (mul_val f) h⟩

theorem fma_b {a b c : Binary64} {B : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h : |val a * val b + val c| ≤ B) (hB : B ≤ 8) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        B / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (ExecFloat.Binary.fma a b c)| ≤ B + B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have f : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (fin8 (h.trans hB))
  exact ⟨f, rn_of (fma_val f) h⟩

theorem abs_le_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_le_add {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
  (abs_add_le _ _).trans (add_le_add hx hy)

/-! ## The tail of the series -/

/-- `t = e3 + rh·(e4 + rh·(e5 + rh·e6))` in FMAs, against its exact value. -/
theorem tail_err {rh e3 e4 e5 e6 : Binary64} (fr : Fin64 rh) (f3 : Fin64 e3)
    (f4 : Fin64 e4) (f5 : Fin64 e5) (f6 : Fin64 e6) (hr : |val rh| ≤ 1 / 8000)
    (b3 : 555 / 10000 ≤ val e3 ∧ val e3 ≤ 5551 / 100000)
    (b4 : |val e4| ≤ 963 / 100000) (b5 : |val e5| ≤ 134 / 100000)
    (b6 : |val e6| ≤ 16 / 100000) :
    let t := ExecFloat.Binary.fma (ExecFloat.Binary.fma (ExecFloat.Binary.fma e6 rh e5) rh e4)
      rh e3
    Fin64 t ∧ |val t| ≤ 1 / 4 ∧
      |val t - (val e3 + val rh * (val e4 + val rh * (val e5 + val rh * val e6)))| ≤
        1 / 2 ^ 58 + 1 / 2 ^ 65 := by
  intro t
  have z1 : |val e6 * val rh + val e5| ≤ 14 / 10000 := by
    refine (abs_le_add (abs_le_mul b6 hr) b5).trans ?_
    norm_num
  obtain ⟨fv, ev, av⟩ := fma_b f6 fr f5 z1 (by norm_num)
  set v := ExecFloat.Binary.fma e6 rh e5 with hv
  have av' : |val v| ≤ 15 / 10000 := av.trans (by norm_num)
  have z2 : |val v * val rh + val e4| ≤ 97 / 10000 := by
    refine (abs_le_add (abs_le_mul av' hr) b4).trans ?_
    norm_num
  obtain ⟨fw, ew, aw⟩ := fma_b fv fr f4 z2 (by norm_num)
  set w := ExecFloat.Binary.fma v rh e4 with hw
  have aw' : |val w| ≤ 98 / 10000 := aw.trans (by norm_num)
  have pr : |val w * val rh| ≤ 2 / 1000000 :=
    (abs_le_mul aw' hr).trans (by norm_num)
  obtain ⟨p1, p2⟩ := abs_le.1 pr
  obtain ⟨c1, c2⟩ := b3
  set z := val w * val rh + val e3 with hz
  have zlo : 554 / 10000 ≤ z := by linarith only [p1, c1, hz]
  have zhi : z ≤ 556 / 10000 := by linarith only [p2, c2, hz]
  have za : |z| = z := abs_of_nonneg (by linarith only [zlo])
  obtain ⟨ft, -, -⟩ := fma_b (B := 1) fw fr f3 (by rw [← hz, za]; linarith only [zhi])
    (by norm_num)
  have ht : val t = Model.roundAt fmt z := fma_val ft
  have h5 : (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 := by norm_num
  have h4 : (2 : ℝ) ^ (-5 + 1 : ℤ) = 1 / 16 := by norm_num
  have h58 : (2 : ℝ) ^ (-5 - 53 : ℤ) = 1 / 2 ^ 58 := by norm_num
  have et := (round_near z (-5) (by norm_num) (by rw [h5, za]; linarith only [zlo])
    (by rw [h4, za]; linarith only [zhi])).1
  rw [← ht, h58] at et
  refine ⟨ft, ?_, ?_⟩
  · have := abs_le_of_sub et
    rw [za] at this; linarith only [this, zhi]
  · have e : val t - (val e3 + val rh * (val e4 + val rh * (val e5 + val rh * val e6))) =
        (val t - z) + val rh * ((val w - (val v * val rh + val e4)) +
          val rh * (val v - (val e6 * val rh + val e5))) := by rw [hz]; ring
    rw [e]
    have ew' : |val w - (val v * val rh + val e4)| ≤ 1 / 2 ^ 59 := ew.trans (by norm_num)
    have ev' : |val v - (val e6 * val rh + val e5)| ≤ 1 / 2 ^ 62 := ev.trans (by norm_num)
    refine (abs_le_add et (abs_le_mul hr (abs_le_add ew' (abs_le_mul hr ev')))).trans ?_
    norm_num

/-! ## `1 + rh·(h, l)` and times `2^rl` -/

/-- The head: `ph`, `pl2`, `oh`, `ol` of `ddExp2`. -/
theorem head_err {rh s t : Binary64} (fr : Fin64 rh) (fs : Fin64 s) (ft : Fin64 t)
    (hr : |val rh| ≤ 1 / 8000) (ht : |val t| ≤ 1 / 2 ^ 50)
    (hrs : |val rh * val s| ≤ 1 / 11100) :
    let ph := rh * s
    let pl := ExecFloat.Binary.fma rh s (-ph)
    let pl2 := ExecFloat.Binary.fma rh t pl
    let oh := d64 wOne64 + ph
    let oe := (d64 wOne64 - oh) + ph
    let ol := oe + pl2
    Fin64 oh ∧ Fin64 ol ∧ |val oh - 1| ≤ 1 / 11000 ∧ |val ol| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 59 ∧
      |val oh + val ol - (1 + val rh * (val s + val t))| ≤ 1 / 2 ^ 104 + 1 / 2 ^ 105 +
        1 / 2 ^ 110 := by
  intro ph pl pl2 oh oe ol
  obtain ⟨fph, eph, aph⟩ := mul_b fr fs hrs (by norm_num)
  have aph' : |val ph| ≤ 1 / 11050 := aph.trans (by norm_num)
  have fnph : Fin64 (-ph) := neg_fin fph
  have e0 : |val rh * val s + val (-ph)| ≤ 1 / 2 ^ 66 := by
    rw [val_neg fph, ← sub_eq_add_neg, abs_sub_comm]; exact eph.trans (by norm_num)
  obtain ⟨fpl, epl, apl⟩ := fma_b fr fs fnph e0 (by norm_num)
  rw [val_neg fph, ← sub_eq_add_neg] at epl
  have apl' : |val pl| ≤ 1 / 2 ^ 65 := apl.trans (by norm_num)
  have s0 : |val rh * val t + val pl| ≤ 1 / 2 ^ 62 := by
    refine (abs_le_add (abs_le_mul hr ht) apl').trans ?_
    norm_num
  obtain ⟨fpl2, epl2, apl2⟩ := fma_b fr ft fpl s0 (by norm_num)
  have apl2' : |val pl2| ≤ 1 / 2 ^ 61 := apl2.trans (by norm_num)
  obtain ⟨f1, v1⟩ := d64One
  have s1 : |val (d64 wOne64) + val ph| ≤ 2 := by
    rw [v1]
    refine (abs_le_add (le_of_eq abs_one) aph').trans ?_
    norm_num
  obtain ⟨foh, eoh, -⟩ := add_b f1 fph s1 (by norm_num)
  rw [v1] at eoh
  have eoh' : |val oh - (1 + val ph)| ≤ 1 / 2 ^ 51 := eoh.trans (by norm_num)
  have boh : |val oh - 1| ≤ 1 / 11000 := by
    have e : val oh - 1 = (val oh - (1 + val ph)) + val ph := by ring
    rw [e]; refine (abs_le_add eoh' aph').trans ?_; norm_num
  obtain ⟨b1, b2⟩ := abs_le.1 boh
  have s2 : |val (d64 wOne64) - val oh| ≤ 1 / 11000 := by rw [v1, abs_sub_comm]; exact boh
  obtain ⟨fd, -, -⟩ := sub_b f1 foh s2 (by norm_num)
  have vd : val (d64 wOne64 - oh) = 1 - val oh := by
    rw [sub_val fd, v1]
    exact sterbenz (by simpa using onGrid_int 1 (by norm_num)) (onGrid_val foh)
      (by linarith only [b1]) (by linarith only [b2])
  have s3 : |val (d64 wOne64 - oh) + val ph| ≤ 1 / 2 ^ 52 := by
    have e : (1 - val oh) + val ph = -(val oh - (1 + val ph)) := by ring
    rw [vd, e, abs_neg]
    have s1' : |1 + val ph| ≤ 10001 / 10000 := by
      refine (abs_le_add (le_of_eq abs_one) aph').trans ?_
      norm_num
    have := (rn_of (add_val foh) (z := val (d64 wOne64) + val ph) (B := 10001 / 10000)
      (by rw [v1]; exact s1')).1
    rw [v1] at this
    exact this.trans (by norm_num)
  obtain ⟨foe, eoe, aoe⟩ := add_b fd fph s3 (by norm_num)
  have eoe' : |val oe - (val (d64 wOne64 - oh) + val ph)| ≤ 1 / 2 ^ 105 + 1 / 2 ^ 200 :=
    eoe.trans (by norm_num)
  have aoe' : |val oe| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := aoe.trans (by norm_num)
  have s4 : |val oe + val pl2| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 60 :=
    (abs_le_add aoe' apl2').trans (by norm_num)
  obtain ⟨fol, eol, aol⟩ := add_b foe fpl2 s4 (by norm_num)
  have eol' : |val ol - (val oe + val pl2)| ≤ 1 / 2 ^ 105 + 1 / 2 ^ 112 :=
    eol.trans (by norm_num)
  refine ⟨foh, fol, boh, aol.trans (by norm_num), ?_⟩
  have e : val oh + val ol - (1 + val rh * (val s + val t)) =
      (val ol - (val oe + val pl2)) + (val oe - (val (d64 wOne64 - oh) + val ph)) +
      (val pl2 - (val rh * val t + val pl)) + (val pl - (val rh * val s - val ph)) := by
    rw [vd]; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  have epl2' : |val pl2 - (val rh * val t + val pl)| ≤ 1 / 2 ^ 114 := epl2.trans (by norm_num)
  have epl' : |val pl - (val rh * val s - val ph)| ≤ 1 / 2 ^ 118 := epl.trans (by norm_num)
  refine (add_le_add (add_le_add (add_le_add eol' eoe') epl2') epl').trans ?_
  norm_num

/-- `ol2 = fma(oh, cl + cl²/2, ol)`, `cl = RN(rl·e1)`: `oh + ol2` against `(oh + ol)·2^rl`. -/
theorem scale_err {rl c oh ol : Binary64} {l1 : ℝ} (frl : Fin64 rl) (fc : Fin64 c)
    (foh : Fin64 oh) (fol : Fin64 ol) (hrl : |val rl| ≤ 1 / 2 ^ 64)
    (hc : |val c - Real.log 2| ≤ 1 / 2 ^ 52) (boh : |val oh - 1| ≤ 1 / 11000)
    (bol : |val ol| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 59) (hl : |val oh + val ol - l1| ≤ 1 / 2 ^ 80) :
    let cl0 := rl * c
    let q := ExecFloat.Binary.fma (cl0 * d64 0x3fe0000000000000) cl0 cl0
    let ol2 := ExecFloat.Binary.fma oh q ol
    Fin64 ol2 ∧ |val ol2| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 58 ∧
      |val oh + val ol2 - l1 * (2 : ℝ) ^ val rl| ≤
        |val oh + val ol - l1| + 1 / 2 ^ 103 := by
  intro cl0 q ol2
  have L0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L1 : Real.log 2 ≤ 6931472 / 10000000 := by
    have := Real.log_two_lt_d9; linarith only [this]
  set L := Real.log 2 with hL
  have aL : |L| ≤ 7 / 10 := by rw [abs_of_pos L0]; linarith only [L1]
  have bc : |val c| ≤ 7 / 10 := by
    have := abs_le_of_sub hc
    rw [abs_of_pos L0] at this; linarith only [this, L1]
  have s0 : |val rl * val c| ≤ 1 / 2 ^ 64 := (abs_le_mul hrl bc).trans (by norm_num)
  obtain ⟨f0, e0, a0⟩ := mul_b frl fc s0 (by norm_num)
  have a0' : |val cl0| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 100 := a0.trans (by norm_num)
  obtain ⟨fh, vh⟩ : Fin64 (d64 0x3fe0000000000000) ∧
      val (d64 0x3fe0000000000000) = 1 / 2 := by
    have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have s1 : |val cl0 * val (d64 0x3fe0000000000000)| ≤ 1 / 2 ^ 64 := by
    rw [vh]
    refine (abs_le_mul a0' (le_of_eq (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)))).trans ?_
    norm_num
  obtain ⟨f1, e1, a1⟩ := mul_b f0 fh s1 (by norm_num)
  rw [vh] at e1
  set half := cl0 * d64 0x3fe0000000000000 with hhalf
  have a1' : |val half| ≤ 1 / 2 ^ 63 := a1.trans (by norm_num)
  have s2 : |val half * val cl0 + val cl0| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 99 := by
    refine (abs_le_add (abs_le_mul a1' a0') a0').trans ?_
    norm_num
  obtain ⟨fq, eq, aq⟩ := fma_b f1 f0 f0 s2 (by norm_num)
  have aq' : |val q| ≤ 1 / 2 ^ 63 := aq.trans (by norm_num)
  have aoh : |val oh| ≤ 10001 / 10000 := by
    have e : val oh = (val oh - 1) + 1 := by ring
    rw [e]; refine (abs_le_add boh (le_of_eq abs_one)).trans ?_; norm_num
  have s3 : |val oh * val q + val ol| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 59 + 1 / 2 ^ 62 := by
    refine (abs_le_add (abs_le_mul aoh aq') bol).trans ?_
    norm_num
  obtain ⟨f2, e2, a2⟩ := fma_b foh fq fol s3 (by norm_num)
  refine ⟨f2, a2.trans (by norm_num), ?_⟩
  -- `q` against `2^rl - 1`
  set x := val rl * L with hx
  have ax : |x| ≤ 1 / 2 ^ 64 := (abs_le_mul hrl aL).trans (by norm_num)
  have eA : |val cl0 - x| ≤ 1 / 2 ^ 115 := by
    have e : val cl0 - x = (val cl0 - val rl * val c) + val rl * (val c - L) := by rw [hx]; ring
    rw [e]
    refine (abs_le_add e0 (abs_le_mul hrl hc)).trans ?_
    norm_num
  have eB : |val half * val cl0 - x ^ 2 / 2| ≤ 1 / 2 ^ 170 := by
    have e : val half * val cl0 - x ^ 2 / 2 =
        (val half - val cl0 * (1 / 2)) * val cl0 + (val cl0 - x) * ((val cl0 + x) * (1 / 2)) := by
      ring
    rw [e]
    have e1' : |val half - val cl0 * (1 / 2)| ≤ 1 / 2 ^ 116 := e1.trans (by norm_num)
    have m : |(val cl0 + x) * (1 / 2)| ≤ 1 / 2 ^ 63 := by
      refine (abs_le_mul (abs_le_add a0' ax) (le_of_eq (abs_of_pos
        (by norm_num : (0 : ℝ) < 1 / 2)))).trans ?_
      norm_num
    refine (abs_le_add (abs_le_mul e1' a0') (abs_le_mul eA m)).trans ?_
    norm_num
  have eE : |Real.exp x - 1 - x - x ^ 2 / 2| ≤ 1 / 2 ^ 170 := by
    have hb := Real.exp_bound (x := x) (ax.trans (by norm_num)) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    simp only [zero_add, pow_zero, pow_one] at hb
    norm_num at hb
    have e : Real.exp x - 1 - x - x ^ 2 / 2 = Real.exp x - (1 + x + x ^ 2 / 2) := by ring
    have h3 : |x| ^ 3 ≤ (1 / 2 ^ 64) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ax 3
    have h4 : |x| ^ 3 * (2 / 9) ≤ (1 / 2 ^ 64) ^ 3 * (2 / 9) :=
      mul_le_mul_of_nonneg_right h3 (by norm_num)
    have h5 : (1 / 2 ^ 64 : ℝ) ^ 3 * (2 / 9) ≤ 1 / 2 ^ 170 := by norm_num
    rw [e]; linarith only [hb, h4, h5]
  have eq' : |val q - (val half * val cl0 + val cl0)| ≤ 1 / 2 ^ 116 := eq.trans (by norm_num)
  have eQ : |val q - (Real.exp x - 1)| ≤ 1 / 2 ^ 114 := by
    have e : val q - (Real.exp x - 1) = (val q - (val half * val cl0 + val cl0)) +
        (val half * val cl0 - x ^ 2 / 2) + (val cl0 - x) - (Real.exp x - 1 - x - x ^ 2 / 2) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_le_add (abs_le_add eq' eB) eA) eE).trans ?_
    norm_num
  have aE : |Real.exp x - 1| ≤ 1 / 2 ^ 62 := by
    have e : Real.exp x - 1 = val q - (val q - (Real.exp x - 1)) := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add aq' eQ).trans ?_); norm_num
  have d : |val oh - l1| ≤ 1 / 2 ^ 51 := by
    have e : val oh - l1 = (val oh + val ol - l1) - val ol := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add hl bol).trans ?_); norm_num
  have al : |l1| ≤ 2 := by
    have e : l1 = val oh - (val oh - l1) := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add aoh d).trans ?_); norm_num
  have eN : val oh + val ol2 - l1 * (2 : ℝ) ^ val rl =
      (val oh + val ol - l1) + (val ol2 - (val oh * val q + val ol)) +
      (val oh - l1) * val q + l1 * (val q - (Real.exp x - 1)) := by
    rw [Mathri.Real.two_rpow_eq, ← hL, ← hx]; ring
  rw [eN]
  have e2' : |val ol2 - (val oh * val q + val ol)| ≤ 1 / 2 ^ 104 := e2.trans (by norm_num)
  have m1 : |(val oh - l1) * val q| ≤ 1 / 2 ^ 114 :=
    (abs_le_mul d aq').trans (by norm_num)
  have m2 : |l1 * (val q - (Real.exp x - 1))| ≤ 1 / 2 ^ 113 :=
    (abs_le_mul al eQ).trans (by norm_num)
  refine (abs_add4 _ _ _ _).trans ?_
  have n : (1 / 2 ^ 104 : ℝ) + 1 / 2 ^ 114 + 1 / 2 ^ 113 ≤ 1 / 2 ^ 103 := by norm_num
  linarith only [e2', m1, m2, n]

/-! ## The table product -/

theorem table_err {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {i0 i1 : ℕ} (hi0 : i0 < 64) (hi1 : i1 < 64) :
    let th := tabW E.T0h i0 * tabW E.T1h i1
    let tl := e64TlF (tabW E.T0h i0) (tabW E.T0l i0) (tabW E.T1h i1) (tabW E.T1l i1)
    Fin64 th ∧ Fin64 tl ∧ 1 ≤ val th ∧ val th ≤ 19998 / 10000 ∧
      |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100 ∧
      |val th + val tl - (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096)| ≤
        (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (31 / 10) / 2 ^ 100 := by
  intro th tl
  obtain ⟨fth, ftl, h1, -, -, -⟩ := e64Tab_prod hE hi0 hi1
  obtain ⟨-, -, hT0⟩ := e64Tab_spec (by norm_num) hE.tab0
  obtain ⟨-, -, hT1⟩ := e64Tab_spec (by norm_num) hE.tab1
  obtain ⟨fa, fal, ha1, ha2, hal, hA⟩ := hT0 i0 hi0
  obtain ⟨fb, fbl, hb1, hb2, hbl, hB⟩ := hT1 i1 hi1
  push_cast at ha2 hb2 hA hB
  have e64T1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((i0 : ℝ) / 64) := by
    have := Mathri.Real.two_rpow_le (show (0 : ℝ) ≤ (i0 : ℝ) / 64 by positivity)
    rwa [Real.rpow_zero] at this
  have e64T2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((i1 : ℝ) / 4096) := by
    have := Mathri.Real.two_rpow_le (show (0 : ℝ) ≤ (i1 : ℝ) / 4096 by positivity)
    rwa [Real.rpow_zero] at this
  set U0 := (2 : ℝ) ^ ((i0 : ℝ) / 64) with hU0
  set U1 := (2 : ℝ) ^ ((i1 : ℝ) / 4096) with hU1
  set t0h := tabW E.T0h i0 with ht0h
  set t0l := tabW E.T0l i0 with ht0l
  set t1h := tabW E.T1h i1 with ht1h
  set t1l := tabW E.T1l i1 with ht1l
  set a := val t0h with had
  set al := val t0l with hald
  set b := val t1h with hbd
  set bl := val t1l with hbld
  have hab : a * b ≤ 19785 / 10000 * (101072 / 100000) :=
    mul_le_mul ha2 hb2 (by linarith only [hb1]) (by norm_num)
  have hab1 : 1 ≤ a * b := by
    have := mul_le_mul ha1 hb1 zero_le_one (by linarith only [ha1])
    linarith only [this]
  have haa : |a| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < a by linarith only [ha1])]; linarith only [ha2]
  have hba : |b| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < b by linarith only [hb1])]; linarith only [hb2]
  have hala : |al| ≤ 1 := hal.trans (by linarith only [ha2])
  have hbla : |bl| ≤ 1 := hbl.trans (by linarith only [hb2])
  have hab2 : |a * b| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < a * b by linarith only [hab1])]; linarith only [hab]
  have eth : |val th - a * b| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [mul_val fth]; exact rnd_1 hab2
  have hth2 : val th ≤ 19998 / 10000 := by
    have := (abs_le.1 eth).2
    linarith only [this, hab]
  have htha : |val th| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val th by linarith only [h1])]; linarith only [hth2]
  have fnth : Fin64 (-th) := neg_fin fth
  have hnth : |val (-th)| ≤ 2 := by rw [val_neg fth, abs_neg]; exact htha
  obtain ⟨g1, e1, a1⟩ := rn_fma fa fb fnth haa hba hnth (by norm_num)
  rw [val_neg fth] at e1
  obtain ⟨g2, e2, a2⟩ := rn_mul fa fbl haa hbla (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_mul fal fb hala hba (by norm_num)
  obtain ⟨g4, e4, a4⟩ := rn_add g2 g3 a2 a3 (by norm_num)
  obtain ⟨g5, e5, -⟩ := rn_add g1 g4 a1 a4 (by norm_num)
  obtain ⟨htl, hH⟩ := e64Tl_real ha1 ha2 hb1 hb2 hal hbl eth (weaken_η e1) (weaken_η e2)
    (weaken_η e3) (weaken_η e4) (weaken_η e5)
  refine ⟨fth, g5, h1, hth2, htl, ?_⟩
  -- the doubles-doubles against the powers
  set A := a + al with hAd
  set B := b + bl with hBd
  have A0 : 99 / 100 ≤ A := by linarith only [(abs_le.1 hal).1, ha1, ha2, hAd]
  have B0 : 99 / 100 ≤ B := by linarith only [(abs_le.1 hbl).1, hb1, hb2, hBd]
  have U00 : (0 : ℝ) ≤ U0 := by linarith only [e64T1]
  have U10 : (0 : ℝ) ≤ U1 := by linarith only [e64T2]
  obtain ⟨p1, p2⟩ := abs_le.1 hA
  obtain ⟨q1, q2⟩ := abs_le.1 hB
  have AU : A ≤ U0 * (1 + 2 / 2 ^ 100) := by linarith only [p2, p1, U00]
  have BU : B ≤ U1 * (1 + 2 / 2 ^ 100) := by linarith only [q2, q1, U10]
  have dA : |A - U0| ≤ U0 * (101 / 100) / 2 ^ 100 := by
    refine hA.trans ?_
    linarith only [AU, U00]
  have dB : |B - U1| ≤ U1 * (101 / 100) / 2 ^ 100 := by
    refine hB.trans ?_
    linarith only [BU, U10]
  have aA : |A| ≤ U0 * (1 + 2 / 2 ^ 100) := by
    rw [abs_of_nonneg (by linarith only [A0])]; exact AU
  have aU1 : |U1| ≤ U1 := le_of_eq (abs_of_nonneg U10)
  have eAB : |A * B - U0 * U1| ≤ U0 * U1 * (21 / 10) / 2 ^ 100 := by
    have e : A * B - U0 * U1 = A * (B - U1) + (A - U0) * U1 := by ring
    rw [e]
    refine (abs_le_add (abs_le_mul aA dB) (abs_le_mul dA aU1)).trans ?_
    have n : (1 + 2 / 2 ^ 100 : ℝ) * (101 / 100) + 101 / 100 ≤ 21 / 10 := by norm_num
    have := mul_le_mul_of_nonneg_left n (mul_nonneg U00 U10)
    linarith only [this]
  have e : val th + val tl - U0 * U1 = (val th + val tl - A * B) + (A * B - U0 * U1) := by ring
  rw [e]
  have U : (1 : ℝ) ≤ U0 * U1 := by
    have := mul_le_mul e64T1 e64T2 zero_le_one U00
    linarith only [this]
  refine (abs_add_le _ _).trans ?_
  have htl' : |val th + val tl - A * B| ≤ 1 / 2 ^ 100 := hH
  linarith only [htl', eAB, U]

attribute [local irreducible] ExecFloat.Binary.add ExecFloat.Binary.sub ExecFloat.Binary.mul
  ExecFloat.Binary.fma ExecFloat.Binary.ofNatBits ddStep tabF

/-! ## The product -/

/-- `(th + tl)·(oh + ol2)` as `(Rh, Rl)`. -/
theorem prod_err {th tl oh ol2 : Binary64} (fth : Fin64 th) (ftl : Fin64 tl)
    (foh : Fin64 oh) (fol2 : Fin64 ol2) (th1 : 1 ≤ val th) (th2 : val th ≤ 19998 / 10000)
    (htl : |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100)
    (boh : |val oh - 1| ≤ 1 / 11000) (aol2 : |val ol2| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 58) :
    let Rh := th * oh
    let Rl := ExecFloat.Binary.fma th oh (-Rh) + (th * ol2 + tl * oh)
    Fin64 Rh ∧ Fin64 Rl ∧ 1 / 2 ≤ val Rh ∧ val Rh ≤ 2 ∧ |val Rl| ≤ val Rh / 2 ^ 50 ∧
      |val Rh + val Rl - (val th + val tl) * (val oh + val ol2)| ≤ 1 / 2 ^ 100 := by
  intro Rh0 Rl0
  have athv : |val th| ≤ 19998 / 10000 := by
    rw [abs_of_pos (by linarith only [th1])]; exact th2
  have aoh : |val oh| ≤ 10001 / 10000 := by
    have e : val oh = (val oh - 1) + 1 := by ring
    rw [e]; refine (abs_le_add boh (le_of_eq abs_one)).trans ?_; norm_num
  obtain ⟨boh1, boh2⟩ := abs_le.1 boh
  have p0 : |val th * val oh| ≤ 2 := by
    have : |val th * val oh| ≤ 19998 / 10000 * (1 + 1 / 11000) := by
      refine abs_le_mul athv ?_
      exact abs_le.2 ⟨by linarith only [boh1], by linarith only [boh2]⟩
    exact this.trans (by norm_num)
  obtain ⟨fRh, eRh, -⟩ := mul_b fth foh p0 (by norm_num)
  obtain ⟨Rh, hRhd⟩ : ∃ z, z = th * oh := ⟨_, rfl⟩
  rw [← hRhd] at fRh
  rw [← hRhd] at eRh
  have vRh : val Rh = Model.roundAt fmt (val th * val oh) := by
    rw [hRhd] at fRh ⊢; exact mul_val fRh
  have fnRh : Fin64 (-Rh) := neg_fin fRh
  have q0 : |val th * val oh + val (-Rh)| ≤ 1 / 2 ^ 51 := by
    rw [val_neg fRh, ← sub_eq_add_neg, abs_sub_comm]; exact eRh.trans (by norm_num)
  obtain ⟨ffe, efe, afe⟩ := fma_b fth foh fnRh q0 (by norm_num)
  rw [val_neg fRh, ← sub_eq_add_neg] at efe
  obtain ⟨fe, hfed⟩ : ∃ z, z = ExecFloat.Binary.fma th oh (-Rh) := ⟨_, rfl⟩
  rw [← hfed] at ffe
  rw [← hfed] at efe
  rw [← hfed] at afe
  have q1 : |val th * val ol2| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 56 :=
    (abs_le_mul athv aol2).trans (by norm_num)
  obtain ⟨fm1, em1, am1⟩ := mul_b fth fol2 q1 (by norm_num)
  have atl : |val tl| ≤ 6 / 2 ^ 53 := by
    refine htl.trans ?_
    linarith only [th2]
  have q2 : |val tl * val oh| ≤ 1 / 2 ^ 50 :=
    (abs_le_mul atl aoh).trans (by norm_num)
  obtain ⟨fm2, em2, am2⟩ := mul_b ftl foh q2 (by norm_num)
  obtain ⟨m1', hm1d⟩ : ∃ z, z = th * ol2 := ⟨_, rfl⟩
  rw [← hm1d] at fm1
  rw [← hm1d] at em1
  rw [← hm1d] at am1
  obtain ⟨m2', hm2d⟩ : ∃ z, z = tl * oh := ⟨_, rfl⟩
  rw [← hm2d] at fm2
  rw [← hm2d] at em2
  rw [← hm2d] at am2
  have q3 : |val m1' + val m2'| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 50 + 1 / 2 ^ 56 + 1 / 2 ^ 90 :=
    (abs_le_add am1 am2).trans (by norm_num)
  obtain ⟨fmm, emm, amm⟩ := add_b fm1 fm2 q3 (by norm_num)
  obtain ⟨mm, hmmd⟩ : ∃ z, z = m1' + m2' := ⟨_, rfl⟩
  rw [← hmmd] at fmm
  rw [← hmmd] at emm
  rw [← hmmd] at amm
  have q4 : |val fe + val mm| ≤ 1 / 2 ^ 49 + 1 / 2 ^ 54 :=
    (abs_le_add afe amm).trans (by norm_num)
  obtain ⟨fRl, eRl, -⟩ := add_b ffe fmm q4 (by norm_num)
  obtain ⟨Rl, hRld⟩ : ∃ z, z = fe + mm := ⟨_, rfl⟩
  rw [← hRld] at fRl
  rw [← hRld] at eRl
  have v1 : val m1' = Model.roundAt fmt (val th * val ol2) := by
    rw [hm1d] at fm1 ⊢; exact mul_val fm1
  have v2 : val m2' = Model.roundAt fmt (val tl * val oh) := by
    rw [hm2d] at fm2 ⊢; exact mul_val fm2
  have v3 : val mm = Model.roundAt fmt (val m1' + val m2') := by
    rw [hmmd] at fmm ⊢; exact add_val fmm
  have v4 : val Rl = Model.roundAt fmt (val fe + val mm) := by
    rw [hRld] at fRl ⊢; exact add_val fRl
  -- `Rh` and `Rl`
  have pos1 : 9999 / 10000 * val th ≤ val th * val oh := by
    have := mul_le_mul_of_nonneg_left (show 9999 / 10000 ≤ val oh by linarith only [boh1])
      (show (0 : ℝ) ≤ val th by linarith only [th1])
    linarith only [this]
  have Rh1 : 9998 / 10000 * val th ≤ val Rh := by
    have := (abs_le.1 eRh).1
    linarith only [this, pos1, th1]
  have Rhlo : 1 / 2 ≤ val Rh := by linarith only [Rh1, th1]
  have Rhhi : val Rh ≤ 2 := by
    have p1 : |val th * val oh| ≤ 199999 / 100000 := by
      refine (abs_le_mul athv (show |val oh| ≤ 11001 / 11000 from
        abs_le.2 ⟨by linarith only [boh1], by linarith only [boh2]⟩)).trans ?_
      norm_num
    have := abs_rn _ p1
    rw [vRh]
    exact (abs_le.1 this).2.trans (by norm_num)
  have aRl : |val Rl| ≤ val Rh / 2 ^ 50 := by
    have p1 : |val th * val oh| ≤ val th * (10001 / 10000) := by
      refine (abs_le_mul (le_of_eq (abs_of_pos (by linarith only [th1]))) aoh).trans le_rfl
    have a1 : |val fe| ≤ (val th * (10002 / 10000)) / 2 ^ 53 + 1 / 2 ^ 150 := by
      have hz : |val th * val oh - val Rh| ≤ (val th * (10001 / 10000)) / 2 ^ 53 + 1 / 2 ^ 200 := by
        rw [abs_sub_comm, vRh]
        have := rn_bound (val th * val oh) p1
        exact this
      have hv : val fe = Model.roundAt fmt (val th * val oh - val Rh) := by
        rw [hfed] at ffe ⊢
        rw [fma_val ffe, val_neg fRh, ← sub_eq_add_neg]
      have := (rn_of hv hz).2
      linarith only [this, th2, th1]
    have p2 : |val th * val ol2| ≤ val th * (1 / 2 ^ 52 + 1 / 2 ^ 58) :=
      abs_le_mul (le_of_eq (abs_of_pos (by linarith only [th1]))) aol2
    have a2 : |val m1'| ≤ val th * (1 / 2 ^ 52 + 1 / 2 ^ 57) + 1 / 2 ^ 150 := by
      have := (rn_of v1 p2).2
      linarith only [this, th1]
    have p3 : |val tl * val oh| ≤ ((1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100) * (10001 / 10000) :=
      abs_le_mul htl aoh
    have a3 : |val m2'| ≤ ((1 + 2 * val th) / 2 ^ 53) * (10002 / 10000) + 1 / 2 ^ 99 := by
      have := (rn_of v2 p3).2
      linarith only [this, th1, th2]
    have a4 : |val mm| ≤ (val th * (1 / 2 ^ 52 + 1 / 2 ^ 56) +
        ((1 + 2 * val th) / 2 ^ 53) * (10003 / 10000)) + 1 / 2 ^ 98 := by
      have := (rn_of v3 (abs_le_add a2 a3)).2
      linarith only [this, th1, th2]
    have a5 := (rn_of v4 (abs_le_add a1 a4)).2
    linarith only [a5, th1, th2, Rh1]
  -- the sum against `(th + tl)·(oh + ol2)`
  have eR : |val Rh + val Rl - (val th + val tl) * (val oh + val ol2)| ≤ 1 / 2 ^ 100 := by
    have e : val Rh + val Rl - (val th + val tl) * (val oh + val ol2) =
        (val Rl - (val fe + val mm)) + (val fe - (val th * val oh - val Rh)) +
        (val mm - (val m1' + val m2')) + (val m1' - val th * val ol2) +
        (val m2' - val tl * val oh) - val tl * val ol2 := by ring
    rw [e]
    have c1 : |val Rl - (val fe + val mm)| ≤ 1 / 2 ^ 101 * (52 / 100) := eRl.trans (by norm_num)
    have c2 : |val fe - (val th * val oh - val Rh)| ≤ 1 / 2 ^ 101 * (13 / 100) :=
      efe.trans (by norm_num)
    have c3 : |val mm - (val m1' + val m2')| ≤ 1 / 2 ^ 101 * (39 / 100) :=
      emm.trans (by norm_num)
    have c4 : |val m1' - val th * val ol2| ≤ 1 / 2 ^ 101 * (15 / 100) := em1.trans (by norm_num)
    have c5 : |val m2' - val tl * val oh| ≤ 1 / 2 ^ 101 * (26 / 100) := em2.trans (by norm_num)
    have c6 : |val tl * val ol2| ≤ 1 / 2 ^ 101 * (39 / 100) :=
      (abs_le_mul atl aol2).trans (by norm_num)
    have tri : ∀ a b c d f g : ℝ, |a + b + c + d + f - g| ≤
        |a| + |b| + |c| + |d| + |f| + |g| := by
      intro a b c d f g
      have h1 := abs_sub (a + b + c + d + f) g
      have h2 := abs_add4 (a + b) c d f
      have h3 := abs_add_le a b
      linarith only [h1, h2, h3]
    refine (tri _ _ _ _ _ _).trans ?_
    have n : (1 / 2 ^ 101 * (52 / 100) + 1 / 2 ^ 101 * (13 / 100) + 1 / 2 ^ 101 * (39 / 100) +
        1 / 2 ^ 101 * (15 / 100) + 1 / 2 ^ 101 * (26 / 100) + 1 / 2 ^ 101 * (39 / 100) : ℝ) ≤
        1 / 2 ^ 100 := by norm_num
    linarith only [c1, c2, c3, c4, c5, c6, n]
  have e1 : Rh0 = Rh := hRhd.symm ▸ rfl
  have e2 : Rl0 = Rl := by
    change ExecFloat.Binary.fma th oh (-(th * oh)) + (th * ol2 + tl * oh) = Rl
    rw [hRld, hfed, hmmd, hm1d, hm2d, hRhd]
  rw [e1, e2]
  exact ⟨fRh, fRl, Rhlo, Rhhi, aRl, eR⟩

end Mathri.Exp2.DdExp
