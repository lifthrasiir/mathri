/-
`atan2f` and `atan2pif` in any rounding mode `m`, from a binary64 approximation with an error
bound. For finite `x ≠ 0`, `y ≠ 0`, `a <= b` the magnitudes in binary64 and `q0 = a/b`:

    k = q0 - q0^3/3 if q0 < 2^-12, atK(q0) otherwise
    t = k, pi/2 - k, pi - k or pi/2 + k by the quadrant
    e = 0 if q0 < 2^-12, 2^-46 otherwise

(`tM`), so `|t - θ| <= 2^-48 t + e/2` for the angle `θ` (`tM_spec`). `pi` scales both by
`1/pi`. The correctly rounded ending rounds `s (t ∓ d)`, `d = 2^-45 t + e`, `s` the sign of `y`, and
is NaN unless both give one float (`zivM_spec`).
-/
module

public import Mathri.Atan2.F32.AnyMode.Fn
public import Mathri.Atan2.F32.Kernel
public import Mathri.Atan.F32.P0.Kernel
public import Mathri.Atan.F32.Data
public import Mathri.F64.Mode
public import Mathri.F64.ModeRound
public import Mathri.F32.CellNeg
import Mathri.Atan.F32.AnyMode.Kernel
import Mathri.Atan2.F32.Spec
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDiv
import Mathri.Real.Atan
import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.Atan2.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Atan (AtWords AtCoreOK atKM atKFmaM atKIR atKIR_evalM atKFmaIR atKFmaIR_evalM
  atKM_ok atKFmaM_ok ofWM ofWM_spec wPI2 wPI wPI2_spec wPI_spec)
open Mathri.Atan.F32.Data (W inst)

set_option exponentiation.threshold 2000

/-! ## The words -/

/-- `1/3`, `2^-12`, `2^-60`, `2^-46`, `1/pi`, `-1`, `1/4`, `3/4`. -/
def wThird : ℕ := 0x3fd5555555555555
def wT12 : ℕ := 0x3f30000000000000
def wT60 : ℕ := 0x3c30000000000000
def wE : ℕ := 0x3d10000000000000
def wInvPi : ℕ := 0x3fd45f306dc9c883
def wM1' : ℕ := 0xbff0000000000000
def wQ1 : ℕ := 0x3fd0000000000000
def wQ3 : ℕ := 0x3fe8000000000000

/-! ## The core -/

/-- The core of `atan`. -/
def kM (nf : Bool) (m : Mode) (q : Binary64) : Binary64 :=
  match nf with
  | false => atKFmaM m W q
  | true => atKM m W q

def kIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  match nf with
  | false => atKFmaIR W
  | true => atKIR W

theorem kIR_evalM (nf : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (q : Binary64)
    (ρ : Env Γ) : (kIR nf).evalM m pool (.cons q ρ) = kM nf m q := by
  cases nf
  · exact atKFmaIR_evalM m pool W q ρ
  · exact atKIR_evalM m pool W q ρ

theorem kM_ok (nf : Bool) (m : Mode) : AtCoreOK (kM nf m) := by
  cases nf
  · exact atKFmaM_ok m inst
  · exact atKM_ok m inst

/-- The angle by quadrant. -/
def quadM (m : Mode) (xpos inv : Bool) (k : Binary64) : Binary64 :=
  if xpos then (if inv then sub64M m (f64w wPI2) k else k)
  else (if inv then add64M m (f64w wPI2) k else sub64M m (f64w wPI) k)

/-- `q0 - q0^3/3`. -/
def tinyM (m : Mode) (q : Binary64) : Binary64 :=
  sub64M m q (mul64M m (mul64M m (mul64M m q q) q) (f64w wThird))

def tM (nf : Bool) (m : Mode) (xpos inv : Bool) (q0 : Binary64) : Binary64 :=
  quadM m xpos inv (if decide (q0 < f64w wT12) then tinyM m q0 else kM nf m q0)

def eM (q0 : Binary64) : Binary64 :=
  if decide (q0 < f64w wT12) then f64w 0 else f64w wE

/-! ## Constants -/

private theorem dec {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    Fin64 (f64w w) ∧ val (f64w w) = q := of_decodes h

private theorem third_spec : Fin64 (f64w wThird) ∧ |val (f64w wThird) - 1 / 3| ≤ 1 / 2 ^ 55 := by
  obtain ⟨f, v⟩ := dec (w := wThird) (q := 6004799503160661 / 18014398509481984)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v, abs_le]; constructor <;> push_cast <;> norm_num

private theorem t12_spec : Fin64 (f64w wT12) ∧ val (f64w wT12) = 1 / 2 ^ 12 := by
  obtain ⟨f, v⟩ := dec (w := wT12) (q := 1 / 4096) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem e46_spec : Fin64 (f64w wE) ∧ val (f64w wE) = 1 / 2 ^ 46 := by
  obtain ⟨f, v⟩ := dec (w := wE) (q := 1 / 2 ^ 46) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem zero64 : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f, v⟩ := dec (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem eta_small : (η : ℝ) ≤ 1 / 2 ^ 900 := by
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-! ## The tiny branch -/

private theorem tiny_spec (m : Mode) {q : Binary64} {Q : ℝ} (fq : Fin64 q)
    (hQ : (2 : ℝ) ^ (-280 : ℤ) ≤ Q) (hq : |val q - Q| ≤ Q / 2 ^ 52) (ht : val q < 1 / 2 ^ 12) :
    Fin64 (tinyM m q) ∧ |val (tinyM m q) - Real.arctan Q| ≤ val (tinyM m q) / 2 ^ 48 ∧
      Q / 2 ≤ val (tinyM m q) ∧ val (tinyM m q) ≤ 4 := by
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have a := abs_le.1 hq
  have q0 : 0 < val q := by linarith only [a.1, Q0]
  have Q12 : Q ≤ 1001 / 1000 / 2 ^ 12 := by linarith only [a.1, ht, Q0]
  obtain ⟨c3f, c3e⟩ := third_spec
  have hq1 : |val q| ≤ 1 := by rw [abs_of_pos q0]; linarith only [ht]
  have c3b : |val (f64w wThird)| ≤ 1 := by
    have := abs_le.1 c3e
    rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  -- the powers
  have mul : ∀ {x y : Binary64}, Fin64 x → Fin64 y → |val x| ≤ 1 → |val y| ≤ 1 →
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x * val y| →
      Fin64 (mul64M m x y) ∧ |val (mul64M m x y) - val x * val y| ≤ 2 * u * |val x * val y| ∧
        |val (mul64M m x y)| ≤ 1 := by
    intro x y fx fy bx by_ lo
    have p : |val x * val y| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul bx by_ (abs_nonneg _) zero_le_one).trans (by norm_num)
    obtain ⟨f, v⟩ := mulM_spec m fx fy (p.trans (by norm_num))
    refine ⟨f, ?_, ?_⟩
    · change |val (ExecFloat.Binary.mul x y m) - _| ≤ _
      rw [v]; exact roundAtM_relErr m lo
    · change |val (ExecFloat.Binary.mul x y m)| ≤ 1
      rw [v]
      have g1 : OnGrid (1 : ℝ) := ⟨1, 0, by simp, by norm_num, by norm_num⟩
      have g2 : OnGrid (-1 : ℝ) := ⟨-1, 0, by simp, by norm_num, by norm_num⟩
      obtain ⟨p1, p2⟩ := abs_le.1 p
      obtain ⟨b1, b2⟩ := roundAtM_between m g2 g1 p1 p2
      exact abs_le.2 ⟨b1, b2⟩
  have ql : (2 : ℝ) ^ (-281 : ℤ) ≤ val q := by
    have : (2 : ℝ) ^ (-281 : ℤ) = 2 ^ (-280 : ℤ) / 2 := by norm_num
    rw [this]
    generalize (2 : ℝ) ^ (-280 : ℤ) = p at hQ ⊢
    linarith only [a.1, hQ, Q0]
  have lo2 : (2 : ℝ) ^ (-562 : ℤ) ≤ val q * val q := by
    have := mul_le_mul ql ql (by positivity) q0.le
    exact le_trans (by norm_num) this
  obtain ⟨f1, e1, b1⟩ := mul fq fq hq1 hq1 (by
    rw [abs_of_pos (mul_pos q0 q0)]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) lo2)
  rw [abs_of_pos (mul_pos q0 q0), hu] at e1
  have e1' := abs_le.1 e1
  have p1 : val q * val q * (999 / 1000) ≤ val (mul64M m q q) := by
    linarith only [e1'.1, mul_pos q0 q0]
  have s1 : 0 < val (mul64M m q q) := lt_of_lt_of_le (by positivity) p1
  have lo3 : (2 : ℝ) ^ (-844 : ℤ) ≤ val (mul64M m q q) * val q := by
    have a1 : (2 : ℝ) ^ (-563 : ℤ) ≤ val (mul64M m q q) := by
      refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right lo2 (by norm_num)) p1)
      norm_num
    exact le_trans (by norm_num) (mul_le_mul a1 ql (by positivity) s1.le)
  obtain ⟨f2, e2, b2⟩ := mul f1 fq b1 hq1 (by
    rw [abs_of_pos (mul_pos s1 q0)]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) lo3)
  rw [abs_of_pos (mul_pos s1 q0), hu] at e2
  have e2' := abs_le.1 e2
  have p2 : val (mul64M m q q) * val q * (999 / 1000) ≤ val (mul64M m (mul64M m q q) q) := by
    linarith only [e2'.1, mul_pos s1 q0]
  have s2 : 0 < val (mul64M m (mul64M m q q) q) :=
    lt_of_lt_of_le (mul_pos (mul_pos s1 q0) (by norm_num)) p2
  have c30 : 3 / 10 ≤ val (f64w wThird) := by
    have := (abs_le.1 c3e).1
    linarith only [this]
  have lo4 : (2 : ℝ) ^ (-900 : ℤ) ≤
      val (mul64M m (mul64M m q q) q) * val (f64w wThird) := by
    have a1 : (2 : ℝ) ^ (-845 : ℤ) ≤ val (mul64M m (mul64M m q q) q) := by
      refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right lo3 (by norm_num)) p2)
      norm_num
    exact le_trans (by norm_num) (mul_le_mul a1 c30 (by norm_num) s2.le)
  have c3p : 0 < val (f64w wThird) := lt_of_lt_of_le (by norm_num) c30
  obtain ⟨f3, e3, b3⟩ := mul f2 c3f b2 c3b (by
    rw [abs_of_pos (mul_pos s2 c3p)]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) lo4)
  rw [abs_of_pos (mul_pos s2 c3p), hu] at e3
  -- `C` against `q^3/3`
  generalize val (mul64M m q q) = s at *
  generalize val (mul64M m (mul64M m q q) q) = c at *
  obtain ⟨Cw, hC⟩ : ∃ C, C = mul64M m (mul64M m (mul64M m q q) q) (f64w wThird) := ⟨_, rfl⟩
  rw [← hC] at e3 b3 f3
  unfold tinyM
  rw [← hC]
  obtain ⟨C, hv⟩ : ∃ C, C = val Cw := ⟨_, rfl⟩
  rw [← hv] at e3
  generalize val (f64w wThird) = t3 at *
  have es : |s - val q ^ 2| ≤ 2 / 2 ^ 53 * val q ^ 2 := by
    have : val q * val q = val q ^ 2 := by ring
    rw [this] at e1; refine e1.trans (le_of_eq (by ring))
  have q2 : 0 < val q ^ 2 := by positivity
  have q3 : 0 < val q ^ 3 := by positivity
  have ec : |c - val q ^ 3| ≤ 5 / 2 ^ 53 * val q ^ 3 := by
    have t := abs_sub_le c (s * val q) (val q ^ 3)
    have d : |s * val q - val q ^ 3| ≤ 2 / 2 ^ 53 * val q ^ 3 := by
      rw [show s * val q - val q ^ 3 = (s - val q ^ 2) * val q by ring, abs_mul, abs_of_pos q0]
      exact (mul_le_mul_of_nonneg_right es q0.le).trans (le_of_eq (by ring))
    have b : s * val q ≤ 1001 / 1000 * val q ^ 3 := by
      have := abs_le_of_sub d
      rw [abs_of_pos q3, abs_of_pos (mul_pos s1 q0)] at this
      linarith only [this, q3]
    linarith only [t, d, e2, b, q3]
  have eC : |C - val q ^ 3 / 3| ≤ 4 / 2 ^ 53 * val q ^ 3 := by
    have t := abs_sub_le C (c * t3) (val q ^ 3 / 3)
    have d : |c * t3 - val q ^ 3 / 3| ≤ 2 / 2 ^ 53 * val q ^ 3 := by
      have t' := abs_add_le (c * (t3 - 1 / 3)) ((c - val q ^ 3) / 3)
      rw [show c * (t3 - 1 / 3) + (c - val q ^ 3) / 3 = c * t3 - val q ^ 3 / 3 by ring,
        abs_mul, abs_of_pos s2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t'
      have cu : c ≤ 1001 / 1000 * val q ^ 3 := by
        have := abs_le_of_sub ec
        rw [abs_of_pos q3, abs_of_pos s2] at this
        linarith only [this, q3]
      have m1 := mul_le_mul cu c3e (abs_nonneg _) (by positivity)
      linarith only [t', m1, ec, q3]
    have b : c * t3 ≤ 34 / 100 * val q ^ 3 := by
      have := abs_le_of_sub d
      rw [abs_of_pos (mul_pos s2 c3p), abs_of_pos (by positivity : (0 : ℝ) < val q ^ 3 / 3)] at this
      linarith only [this, q3]
    linarith only [t, d, e3, b, q3]
  -- the subtraction
  have q12 : val q ^ 2 ≤ 1 / 2 ^ 24 := by
    have := pow_le_pow_left₀ q0.le ht.le 2
    exact this.trans (le_of_eq (by norm_num))
  have q3q : val q ^ 3 ≤ val q / 2 ^ 24 := by
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_left q12 q0.le).trans (le_of_eq (by ring))
  have eC' := abs_le.1 eC
  have C0 : 0 ≤ C := by linarith only [eC'.1, q3]
  have Cu : C ≤ val q / 2 ^ 25 := by linarith only [eC'.2, q3, q3q, q0]
  have db : |val q - C| ≤ val q := by
    rw [abs_le]; constructor <;> linarith only [C0, Cu, q0]
  obtain ⟨f, e⟩ := subM_err m fq f3 (by
    rw [← hv]
    exact db.trans (le_trans (show val q ≤ 1 by linarith only [ht])
      (one_le_zpow₀ (by norm_num) (by norm_num))))
  change Fin64 (sub64M m q Cw) at f
  change |val (sub64M m q Cw) - (val q - val Cw)| ≤ _ at e
  rw [← hv, hu] at e
  have series := Mathri.Real.atan_series_err (h := Q) (by
    rw [abs_of_pos Q0]; linarith only [Q12]) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at series
  norm_num at series
  rw [abs_of_pos Q0] at series
  have Q2 : Q ^ 2 ≤ 101 / 100 / 2 ^ 24 := by
    have := pow_le_pow_left₀ Q0.le Q12 2
    exact this.trans (by norm_num)
  have Q4 : (Q ^ 2) ^ 2 ≤ 103 / 100 / 2 ^ 48 :=
    (pow_le_pow_left₀ (sq_nonneg _) Q2 2).trans (by norm_num)
  have tail : Q * (Q ^ 2) ^ 3 / (1 - Q ^ 2) ≤ Q / 2 ^ 60 := by
    rw [div_le_iff₀ (by linarith only [Q2])]
    have h6 : (Q ^ 2) ^ 3 ≤ (101 / 100 / 2 ^ 24) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) Q2 3
    have a1 := mul_le_mul_of_nonneg_left h6 Q0.le
    have a2 : Q / 2 ^ 60 * (999 / 1000) ≤ Q / 2 ^ 60 * (1 - Q ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [Q2]) (by positivity)
    norm_num at a1 a2 ⊢
    linarith only [a1, a2, Q0]
  have q5 : Q ^ 5 / 5 ≤ 21 / 100 / 2 ^ 48 * Q ∧ 0 ≤ Q ^ 5 / 5 := by
    refine ⟨?_, by positivity⟩
    rw [show Q ^ 5 = (Q ^ 2) ^ 2 * Q by ring]
    have := mul_le_mul_of_nonneg_right Q4 Q0.le
    norm_num at this ⊢
    linarith only [this, Q0]
  -- `q^3` against `Q^3`
  have cube : |val q ^ 3 - Q ^ 3| ≤ Q / 2 ^ 60 := by
    rw [show val q ^ 3 - Q ^ 3 = (val q - Q) * (val q ^ 2 + val q * Q + Q ^ 2) by ring, abs_mul]
    have qu : val q ≤ 1001 / 1000 / 2 ^ 12 := by linarith only [ht]
    have b : |val q ^ 2 + val q * Q + Q ^ 2| ≤ 4 / 2 ^ 24 := by
      rw [abs_of_nonneg (by positivity)]
      have m1 := mul_le_mul qu qu q0.le (by positivity)
      have m2 := mul_le_mul qu Q12 Q0.le (by positivity)
      rw [sq (val q)]
      norm_num at m1 m2 Q2 ⊢
      linarith only [m1, m2, Q2]
    refine (mul_le_mul hq b (abs_nonneg _) (by positivity)).trans ?_
    norm_num
    linarith only [Q0]
  have main : |val (sub64M m q Cw) - Real.arctan Q| ≤ Q / 2 ^ 49 := by
    have t1 := abs_add_le (val (sub64M m q Cw) - (val q - C)) (val q - Q)
    have t2 := abs_add_le (val (sub64M m q Cw) - (val q - C) + (val q - Q)) (val q ^ 3 / 3 - C)
    have t3 := abs_add_le (val (sub64M m q Cw) - (val q - C) + (val q - Q) + (val q ^ 3 / 3 - C))
      ((Q ^ 3 - val q ^ 3) / 3)
    have t4 := abs_sub (val (sub64M m q Cw) - (val q - C) + (val q - Q) + (val q ^ 3 / 3 - C) +
      (Q ^ 3 - val q ^ 3) / 3) (Q ^ 5 / 5)
    have t5 := abs_sub (val (sub64M m q Cw) - (val q - C) + (val q - Q) + (val q ^ 3 / 3 - C) +
      (Q ^ 3 - val q ^ 3) / 3 - Q ^ 5 / 5) (Real.arctan Q - (Q - Q ^ 3 / 3 + Q ^ 5 / 5))
    rw [show val (sub64M m q Cw) - (val q - C) + (val q - Q) + (val q ^ 3 / 3 - C) +
      (Q ^ 3 - val q ^ 3) / 3 - Q ^ 5 / 5 - (Real.arctan Q - (Q - Q ^ 3 / 3 + Q ^ 5 / 5)) =
      val (sub64M m q Cw) - Real.arctan Q by ring] at t5
    rw [abs_of_nonneg q5.2] at t4
    have e3' : |val q ^ 3 / 3 - C| ≤ 4 / 2 ^ 53 * val q ^ 3 := by rw [abs_sub_comm]; exact eC
    have e4 : |(Q ^ 3 - val q ^ 3) / 3| ≤ Q / 2 ^ 60 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sub_comm]
      linarith only [cube, Q0]
    have s : |Real.arctan Q - (Q - Q ^ 3 / 3 + Q ^ 5 / 5)| ≤ Q / 2 ^ 60 := by
      refine le_trans (le_of_eq (congrArg abs (by ring))) (series.trans tail)
    have d' : |val q - C| ≤ 1002 / 1000 * Q := by
      have qu : val q ≤ 1001 / 1000 * Q := by linarith only [a.2, Q0]
      exact db.trans (qu.trans (by linarith only [Q0]))
    have w : val q ^ 3 ≤ Q / 2 ^ 23 := by
      refine q3q.trans ?_
      norm_num
      linarith only [a.2, Q0]
    have eq : (η : ℝ) ≤ Q / 2 ^ 100 := by
      refine eta_small.trans (le_trans ?_ (div_le_div_of_nonneg_right hQ (by positivity)))
      norm_num
    generalize (η : ℝ) = h at e eq
    linarith only [t1, t2, t3, t4, t5, e, hq, e3', e4, s, d', w, q5.1, Q0, eq]
  have A := Real.arctan_le_self Q0.le
  have T := abs_le.1 main
  have lo : Q * (999 / 1000) ≤ Real.arctan Q := by
    have s := abs_le.1 (series.trans tail)
    have q3' : Q ^ 3 ≤ Q / 2 ^ 23 := by
      rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left (Q2.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 23))
        Q0.le).trans (le_of_eq (by ring))
    have p := q5.2
    norm_num at s q3' p ⊢
    linarith only [s.1, q3', p, Q0]
  have big : Q * (998 / 1000) ≤ val (sub64M m q Cw) := by
    norm_num at T lo ⊢
    linarith only [T.1, lo, Q0]
  refine ⟨f, main.trans ?_, le_trans (by linarith only [Q0]) big, ?_⟩
  · norm_num at big ⊢
    linarith only [big, Q0]
  · norm_num at T ⊢
    linarith only [T.2, A, Q12, Q0]

/-! ## The core's error -/

/-- **`t` is within `2^-48 t + e/2` of the angle.** -/
theorem tM_spec (nf : Bool) (m : Mode) {a b : Binary64} (haf : Fin64 a) (hbf : Fin64 b)
    (hag : F32.OnGrid (val a)) (ha0 : 0 < val a) (hb1 : val b < 2 ^ (128 : ℤ))
    (hab : val a ≤ val b) (xpos inv : Bool) :
    Fin64 (tM nf m xpos inv (div64M m a b)) ∧ Fin64 (eM (div64M m a b)) ∧
      |val (tM nf m xpos inv (div64M m a b)) - a2fG xpos inv (val a / val b)| ≤
        val (tM nf m xpos inv (div64M m a b)) / 2 ^ 48 + val (eM (div64M m a b)) / 2 ∧
      0 ≤ val (eM (div64M m a b)) ∧ val (eM (div64M m a b)) ≤ 1 / 2 ^ 46 ∧
      2 ^ 28 * val (eM (div64M m a b)) ≤ val (tM nf m xpos inv (div64M m a b)) ∧
      val (tM nf m xpos inv (div64M m a b)) ≤ 4 ∧
      1 / 2 ^ 300 ≤ val (tM nf m xpos inv (div64M m a b)) := by
  have hb0 : 0 < val b := lt_of_lt_of_le ha0 hab
  obtain ⟨-, -, -, -, hQlo, hQ1⟩ := quot_spec haf hbf hag ha0 hb0 hb1 hab
  have hQ0 : 0 < val a / val b := div_pos ha0 hb0
  generalize hQ : val a / val b = Q at *
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  obtain ⟨fq, qe, qu0, qu1⟩ : Fin64 (div64M m a b) ∧ |val (div64M m a b) - Q| ≤ Q / 2 ^ 52 ∧
      0 ≤ val (div64M m a b) ∧ val (div64M m a b) ≤ 1 := by
    have hr : |val a / val b| ≤ 2 ^ (1023 : ℤ) := by
      rw [hQ, abs_of_pos hQ0]
      exact hQ1.trans (one_le_zpow₀ (by norm_num) (by norm_num))
    obtain ⟨hf, hv⟩ := divM_spec m haf hbf hb0.ne' hr
    rw [hQ] at hv
    change val (div64M m a b) = _ at hv
    have he := roundAtM_relErr m (z := Q) (by
      rw [abs_of_pos hQ0]
      exact le_trans (by norm_num) ((show (1 : ℝ) / 2 ^ 277 = 2 ^ (-277 : ℤ) by norm_num) ▸ hQlo))
    have g1 : OnGrid (1 : ℝ) := ⟨1, 0, by simp, by norm_num, by norm_num⟩
    obtain ⟨l, h⟩ := roundAtM_between m onGrid_zero g1 hQ0.le hQ1
    refine ⟨hf, ?_, by rw [hv]; exact l, by rw [hv]; exact h⟩
    rw [hv]
    refine he.trans (le_of_eq ?_)
    rw [abs_of_pos hQ0, hu]; ring
  generalize div64M m a b = q at *
  have qa := abs_le.1 qe
  obtain ⟨f12, v12⟩ := t12_spec
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have A0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0.le
  have A1 : Real.arctan Q ≤ Q := Real.arctan_le_self hQ0.le
  have Ahalf : Q / 2 ≤ Real.arctan Q := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hQ0.le)
    have : Q ^ 2 ≤ 1 := pow_le_one₀ hQ0.le hQ1
    exact div_le_div_of_nonneg_left hQ0.le (by positivity) (by linarith only [this])
  have A4 : Real.arctan Q ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone hQ1
  have small : decide (q < f64w wT12) = true ↔ val q < 1 / 2 ^ 12 := by
    rw [decide_eq_true_iff, lt_iff fq f12, v12]
  have close := tiny_spec m fq (Q := Q)
    (le_trans (by norm_num) ((show (1 : ℝ) / 2 ^ 277 = 2 ^ (-277 : ℤ) by norm_num) ▸ hQlo)) qe
  by_cases ht : xpos = true ∧ inv = false ∧ val q < 1 / 2 ^ 12
  · obtain ⟨hx, hi, hlt⟩ := ht
    subst hx hi
    unfold tM eM
    rw [ite_eq_left (small.2 hlt), ite_eq_left (small.2 hlt), zero64.2]
    change Fin64 (tinyM m q) ∧ _
    obtain ⟨f, e, lo, hi⟩ := close hlt
    have G : a2fG true false Q = Real.arctan Q := by simp [a2fG]
    rw [G, zero_div, add_zero, mul_zero]
    refine ⟨f, zero64.1, e, le_rfl, by positivity,
      le_trans (by positivity) lo, hi, ?_⟩
    have h277 : (1 : ℝ) / 2 ^ 277 / 2 ≤ Q / 2 := div_le_div_of_nonneg_right hQlo (by norm_num)
    exact le_trans (by norm_num) (h277.trans lo)
  unfold tM
  obtain ⟨fe, e0, e1⟩ : Fin64 (eM q) ∧ 0 ≤ val (eM q) ∧ val (eM q) ≤ 1 / 2 ^ 46 := by
    unfold eM
    split
    · exact ⟨zero64.1, by rw [zero64.2], by rw [zero64.2]; positivity⟩
    · exact ⟨e46_spec.1, by rw [e46_spec.2]; positivity, e46_spec.2.le⟩
  have hK := kM_ok nf m
  -- A small ratio can also mean an angle near pi/2 or pi. Use the same cubic there.
  set k := if decide (q < f64w wT12) then tinyM m q else kM nf m q with hk
  have K : Fin64 k ∧ |val k - Real.arctan Q| ≤ 1 / 2 ^ 48 + Real.arctan Q / 2 ^ 50 +
      Real.arctan Q / 2 ^ 50 := by
    by_cases hc : val q < 1 / 2 ^ 12
    · rw [ite_eq_left (small.2 hc)] at hk
      obtain ⟨kf, ke, -, -⟩ := close hc
      rw [← hk] at kf ke
      have hk1 : val k ≤ 1 := by
        have := (abs_le.1 ke).2
        linarith only [this, qa.1, hc, A1]
      exact ⟨kf, by linarith only [ke, hk1, A0]⟩
    · rw [ite_eq_right (mt small.1 hc)] at hk
      obtain ⟨kf, ke⟩ := hK.spec fq qu0 qu1
      rw [← hk] at kf ke
      refine ⟨kf, ?_⟩
      -- `atan q` against `atan Q`
      have lip : |Real.arctan (val q) - Real.arctan Q| ≤ Q / 2 ^ 52 := by
        refine le_trans ?_ qe
        have p := mul_nonneg qu0 hQ0.le
        refine (Mathri.Real.abs_arctan_sub_le (by linarith only [p])).trans ?_
        exact div_le_self (abs_nonneg _) (by linarith only [p])
      have l := abs_le.1 lip
      have t := abs_sub_le (val k) (Real.arctan (val q)) (Real.arctan Q)
      norm_num at ke lip l t Ahalf ⊢
      linarith only [ke, lip, l.2, t, Ahalf, hQ0]
  -- With the cubic the absolute error is small enough to keep only the relative
  -- term even after adding or subtracting a multiple of pi/2.
  have Ksmall (hc : val q < 1 / 2 ^ 12) : |val k - Real.arctan Q| ≤ 1 / 2 ^ 52 := by
    obtain ⟨-, ke, -, -⟩ := close hc
    rw [ite_eq_left (small.2 hc)] at hk
    rw [← hk] at ke
    have kv : val k ≤ 1 / 16 := by
      linarith only [(abs_le.1 ke).2, qa.1, hc, A1]
    linarith only [ke, kv]
  obtain ⟨kf, ke⟩ := K
  have ka := abs_le.1 ke
  -- the constants
  have const : ∀ {w : ℕ} {c : ℝ}, Fin64 (f64w w) → |val (f64w w) - c| ≤ c / 2 ^ 54 →
      Real.pi / 2 ≤ c → c ≤ Real.pi → ∀ (sg : Bool),
      let r := if sg then add64M m (f64w w) k else sub64M m (f64w w) k
      let G := if sg then c + Real.arctan Q else c - Real.arctan Q
      Fin64 r ∧ |val r - G| ≤ 1 / 2 ^ 49 + val (eM q) / 2 ∧ 1 / 2 ≤ val r ∧ val r ≤ 4 := by
    intro w c fw ew c0 c1 sg
    have ea := abs_le.1 ew
    have cb : val (f64w w) ≤ 32 / 10 ∧ 14 / 10 ≤ val (f64w w) := by
      have d : c / 2 ^ 54 ≤ 1 / 1000 := by
        norm_num; linarith only [c1, p4]
      have p32 : Real.pi ≤ 315 / 100 := Real.pi_lt_d2.le.trans (by norm_num)
      constructor <;> linarith only [ea.1, ea.2, d, c0, c1, p3, p32]
    have kb : |val k| ≤ 8 / 10 := by
      have pi4 : Real.pi / 4 ≤ 79 / 100 := by
        have := Real.pi_lt_d2.le.trans (show (3.15 : ℝ) ≤ 315 / 100 by norm_num)
        linarith only [this]
      rw [abs_le]
      constructor <;> linarith only [ka.1, ka.2, A0, A4, pi4]
    have kb' := abs_le.1 kb
    have z : |val (f64w w) + (if sg then val k else -val k)| ≤ 4 := by
      rw [abs_le]; split_ifs <;> constructor <;> linarith only [cb.1, cb.2, kb'.1, kb'.2]
    obtain ⟨fr, er⟩ : Fin64 (if sg then add64M m (f64w w) k else sub64M m (f64w w) k) ∧
        |val (if sg then add64M m (f64w w) k else sub64M m (f64w w) k) -
          (val (f64w w) + (if sg then val k else -val k))| ≤
            2 * u * |val (f64w w) + (if sg then val k else -val k)| + 2 * η := by
      cases sg
      · simp only [Bool.false_eq_true, ite_false] at z ⊢
        rw [← sub_eq_add_neg] at z ⊢
        exact subM_err m fw kf (z.trans (by norm_num))
      · simp only [ite_true] at z ⊢
        exact addM_err m fw kf (z.trans (by norm_num))
    intro r G
    have t := abs_sub_le (val r) (val (f64w w) + (if sg then val k else -val k)) G
    have d : |val (f64w w) + (if sg then val k else -val k) - G| ≤
        |val (f64w w) - c| + |val k - Real.arctan Q| := by
      cases sg
      · simp only [G, Bool.false_eq_true, ite_false]
        refine le_trans (le_of_eq (congrArg abs (by ring : _ =
          (val (f64w w) - c) - (val k - Real.arctan Q)))) (abs_sub _ _)
      · simp only [G, ite_true]
        refine le_trans (le_of_eq (congrArg abs (by ring : _ =
          (val (f64w w) - c) + (val k - Real.arctan Q)))) (abs_add_le _ _)
    have ec : |val (f64w w) - c| ≤ 1 / 2 ^ 52 := by
      refine ew.trans ?_
      norm_num
      linarith only [c1, p4]
    have zb : 2 * u * |val (f64w w) + (if sg then val k else -val k)| + 2 * η ≤ 9 / 2 ^ 53 := by
      have e9 := eta_small
      rw [hu]
      generalize (η : ℝ) = h at e9 ⊢
      norm_num at z e9 ⊢
      linarith only [z, e9]
    have A79 : Real.arctan Q ≤ 79 / 100 := by
      have := Real.pi_lt_d2.le.trans (show (3.15 : ℝ) ≤ 315 / 100 by norm_num)
      linarith only [A4, this]
    have total : |val r - G| ≤ 1 / 2 ^ 49 + val (eM q) / 2 := by
      have er' := er.trans zb
      change |val r - _| ≤ _ at er'
      by_cases hc : val q < 1 / 2 ^ 12
      · linarith only [t, d, er', ec, Ksmall hc, e0]
      · rw [eM, ite_eq_right (mt small.1 hc), e46_spec.2]
        norm_num at t d er' ec ke ⊢
        linarith only [t, d, er', ec, ke, A79, A0]
    refine ⟨fr, total, ?_⟩
    have T := abs_le.1 total
    have Gb : 7 / 10 ≤ G ∧ G ≤ 395 / 100 := by
      have pi5 : (79 : ℝ) / 100 * 1 ≤ 8 / 10 := by norm_num
      have p32 : Real.pi ≤ 315 / 100 := Real.pi_lt_d2.le.trans (by norm_num)
      cases sg
      · simp only [G, Bool.false_eq_true, ite_false]
        constructor <;> linarith only [c0, c1, p3, p32, A0, A79]
      · simp only [G, ite_true]
        constructor <;> linarith only [c0, c1, p3, p32, A0, A79]
    have small : 1 / 2 ^ 49 + val (eM q) / 2 ≤ 1 / 100 := by linarith only [e1]
    constructor <;> linarith only [T.1, T.2, Gb.1, Gb.2, small]
  obtain ⟨fP2, vP2⟩ := wPI2_spec
  obtain ⟨fP, vP⟩ := wPI_spec
  -- the four quadrants
  suffices h : Fin64 (quadM m xpos inv k) ∧
      |val (quadM m xpos inv k) - a2fG xpos inv Q| ≤
        val (quadM m xpos inv k) / 2 ^ 48 + val (eM q) / 2 ∧
      1 / 2 ^ 18 ≤ val (quadM m xpos inv k) ∧ val (quadM m xpos inv k) ≤ 4 by
    obtain ⟨a1, a2, a3, a4⟩ := h
    exact ⟨a1, fe, a2, e0, e1, le_trans (by linarith only [e1]) a3, a4,
      le_trans (by norm_num) a3⟩
  have fin : ∀ {r : Binary64} {G : ℝ}, |val r - G| ≤ 1 / 2 ^ 49 + val (eM q) / 2 → 1 / 2 ≤ val r →
      |val r - G| ≤ val r / 2 ^ 48 + val (eM q) / 2 ∧ 1 / 2 ^ 18 ≤ val r := by
    intro r G h1 h2
    exact ⟨by linarith only [h1, h2], le_trans (by norm_num) h2⟩
  unfold quadM a2fG
  cases xpos <;> cases inv
  · simp only [Bool.false_eq_true, ite_false]
    have c := const fP vP (by linarith only [p3]) le_rfl false
    simp only [Bool.false_eq_true, ite_false] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    exact ⟨c1, (fin c2 c3).1, (fin c2 c3).2, c4⟩
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    have c := const fP2 vP2 le_rfl (by linarith only [p3]) true
    simp only [ite_true] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    exact ⟨c1, (fin c2 c3).1, (fin c2 c3).2, c4⟩
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    -- `atan Q` itself, `Q >= 2^-12` or so
    have hq12 : 1 / 2 ^ 12 ≤ val q := by
      by_contra c
      exact ht ⟨rfl, rfl, lt_of_not_ge c⟩
    rw [eM, ite_eq_right (mt small.1 (not_lt.2 hq12)), e46_spec.2]
    have Q13 : 1 / 2 ^ 13 ≤ Q := by
      norm_num at hq12 qa ⊢
      linarith only [hq12, qa.1, qa.2, hQ1]
    have kl : Real.arctan Q * (999 / 1000) - 1 / 2 ^ 48 ≤ val k := by
      norm_num at ka ⊢
      linarith only [ka.1, A0]
    have k0 : 1 / 2 ^ 15 ≤ val k := by
      norm_num at kl Ahalf Q13 ⊢
      linarith only [kl, Ahalf, Q13]
    refine ⟨kf, ?_, le_trans (by norm_num) k0, ?_⟩
    · have A2 : Real.arctan Q ≤ 101 / 100 * val k + 1 / 2 ^ 47 := by
        norm_num at kl ⊢
        linarith only [kl, A0]
      norm_num at ke A2 k0 ⊢
      linarith only [ke, A2, k0]
    · have := Real.pi_lt_d2
      norm_num at ka ⊢
      linarith only [ka.2, A0, A4, this]
  · simp only [ite_true]
    have c := const fP2 vP2 le_rfl (by linarith only [p3]) false
    simp only [Bool.false_eq_true, ite_false] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    exact ⟨c1, (fin c2 c3).1, (fin c2 c3).2, c4⟩

end Mathri.Atan2.Any
