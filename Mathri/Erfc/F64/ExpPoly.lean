/-
`w ≈ e^z - 1` for `|z| ≤ 0.00292`, in every rounding mode, without FMA (`Mathri.Erfc.c64W`):
`z + z²·(1/2 + C3·z + C4·z² + C5·z³)`, within `9·2^-62` (`c64W_spec`).
-/
module

public import Mathri.Erfc.F64.Fn
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerB hornerM_err hU hH)

set_option exponentiation.threshold 2000

/-- The Taylor polynomial of degree 5 of `e^z - 1`, with the coefficients of the program. -/
private theorem expT {z : ℝ} (hz : |z| ≤ 292 / 100000) :
    |z + z * z * (1 / 2 + z * ((6004799503160661 / 2 ^ 55) + z * ((6004799503160661 / 2 ^ 57) +
      z * (4803839602528529 / 2 ^ 59)))) - (Real.exp z - 1)| ≤ 5 / 2 ^ 62 := by
  have hb := Real.exp_bound (x := z) (hz.trans (by norm_num)) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have hz6 : |z| ^ 6 ≤ (292 / 100000) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hz 6
  have hz3 : |z| ^ 3 ≤ (292 / 100000) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz 3
  have hz4 : |z| ^ 4 ≤ (292 / 100000) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hz 4
  have hz5 : |z| ^ 5 ≤ (292 / 100000) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hz 5
  have e : z + z * z * (1 / 2 + z * ((6004799503160661 / 2 ^ 55) + z * ((6004799503160661 / 2 ^ 57) +
      z * (4803839602528529 / 2 ^ 59)))) - (Real.exp z - 1) =
      -(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)) +
        (6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3 + (6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4 +
        (4803839602528529 / 2 ^ 59 - 1 / 120) * z ^ 5 := by ring
  rw [e]
  have a1 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)) +
    (6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3 + (6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4)
    ((4803839602528529 / 2 ^ 59 - 1 / 120) * z ^ 5)
  have a2 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)) +
    (6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3) ((6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4)
  have a3 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)))
    ((6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3)
  rw [abs_neg] at a3
  simp only [abs_mul, abs_pow] at a1 a2 a3
  have hb' : |Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)| ≤
      |z| ^ 6 * (7 / 4320) := by
    convert hb using 2
  norm_num at a1 a2 a3 ⊢
  nlinarith only [a1, a2, a3, hb', hz6, hz3, hz4, hz5, abs_nonneg z]

/-- The roundings of `w`, on reals. -/
private theorem w_real {z P q s p w : ℝ} (hz : |z| ≤ 292 / 100000) (hP : |P| ≤ 501 / 1000)
    (hq : |q - P| ≤ 1 / 2 ^ 50)
    (hs : |s - z * z| ≤ 2 * (1 / 9007199254740992) * |z * z| + 2 * (1 / 2 ^ 200))
    (hp : |p - s * q| ≤ 2 * (1 / 9007199254740992) * |s * q| + 2 * (1 / 2 ^ 200))
    (hw : |w - (z + p)| ≤ 2 * (1 / 9007199254740992) * |z + p| + 2 * (1 / 2 ^ 200)) :
    |w - (z + z * z * P)| ≤ 4 / 2 ^ 62 ∧ |w| ≤ 293 / 100000 := by
  have zz : |z * z| ≤ 85265 / 10 ^ 10 := by
    rw [abs_mul]
    have := mul_le_mul hz hz (abs_nonneg _) (by norm_num); linarith only [this]
  have ss : |s| ≤ 85266 / 10 ^ 10 := by
    have := abs_sub_abs_le_abs_sub s (z * z); linarith only [this, hs, zz]
  have qq : |q| ≤ 502 / 1000 := by
    have := abs_sub_abs_le_abs_sub q P; linarith only [this, hq, hP]
  have sq : |s * q| ≤ 85266 / 10 ^ 10 * (502 / 1000) := by
    rw [abs_mul]; exact mul_le_mul ss qq (abs_nonneg _) (by norm_num)
  -- `|s·q - z²·P| ≤ |s|·|q - P| + |s - z²|·|P|`
  have e1 : s * q - z * z * P = s * (q - P) + (s - z * z) * P := by ring
  have t1 : |s * (q - P)| ≤ 85266 / 10 ^ 10 * (1 / 2 ^ 50) := by
    rw [abs_mul]; exact mul_le_mul ss hq (abs_nonneg _) (by norm_num)
  have hs' : |s - z * z| ≤ 1 / 2 ^ 68 := by linarith only [hs, zz]
  have t2 : |(s - z * z) * P| ≤ 1 / 2 ^ 68 * (501 / 1000) := by
    rw [abs_mul]; exact mul_le_mul hs' hP (abs_nonneg _) (by norm_num)
  have hsP : |s * q - z * z * P| ≤ 1 / 2 ^ 66 := by
    rw [e1]; have := abs_add_le (s * (q - P)) ((s - z * z) * P); linarith only [this, t1, t2]
  have hp' : |p - z * z * P| ≤ 1 / 2 ^ 65 := by
    have := abs_sub_le p (s * q) (z * z * P); linarith only [this, hp, sq, hsP]
  have pp : |p| ≤ 43 / 10 ^ 7 := by
    have := abs_sub_abs_le_abs_sub p (s * q); linarith only [this, hp, sq]
  have zp : |z + p| ≤ 29243 / 10 ^ 7 := by
    have := abs_add_le z p; linarith only [this, hz, pp]
  have k : w - (z + z * z * P) = (w - (z + p)) + (p - z * z * P) := by ring
  constructor
  · rw [k]; have := abs_add_le (w - (z + p)) (p - z * z * P); linarith only [this, hw, zp, hp']
  · have := abs_sub_abs_le_abs_sub w (z + p); linarith only [this, hw, zp]

private theorem expCs_decodes : List.Forall₂ (fun w c => decodes w c = true) expCs
    [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57, 4803839602528529 / 2 ^ 59] := by
  unfold expCs wHalf wC3 wC4 wC5
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))) <;> decide +kernel

/-- **`w ≈ e^z - 1`.** -/
theorem c64W_spec (m : Mode) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 292 / 100000) :
    Fin64 (c64W m z) ∧ |val (c64W m z) - (Real.exp (val z) - 1)| ≤ 9 / 2 ^ 62 ∧
      |val (c64W m z)| ≤ 293 / 100000 := by
  have h8 : ∀ c ∈ [(1 / 2 : ℚ), 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
      4803839602528529 / 2 ^ 59], |c| ≤ 8 := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h <;> subst h <;> norm_num
  have hzR : |val z| ≤ ((292 / 100000 : ℚ) : ℝ) := by push_cast; exact hz
  obtain ⟨fq, eq⟩ := hornerM_err m (R := 292 / 100000) (by norm_num) (by norm_num) fz hzR
    expCs_decodes h8 (by simp)
  have hE : (hornerE (292 / 100000) [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
      4803839602528529 / 2 ^ 59] : ℝ) ≤ 1 / 2 ^ 50 := by
    have : hornerE (292 / 100000) [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
        4803839602528529 / 2 ^ 59] ≤ 1 / 2 ^ 50 := by
      simp only [hornerE, hornerB, hU, hH]; norm_num
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; exact this
  set q := hornerM m z expCs
  set P := hornerR (val z) [1 / 2, 6004799503160661 / 2 ^ 55, 6004799503160661 / 2 ^ 57,
    4803839602528529 / 2 ^ 59]
  have hPe : P = 1 / 2 + val z * ((6004799503160661 / 2 ^ 55) + val z * ((6004799503160661 / 2 ^ 57) +
      val z * (4803839602528529 / 2 ^ 59))) := by
    simp only [P, hornerR]; push_cast; ring
  have hP : |P| ≤ 501 / 1000 := by
    have e : P = 1 / 2 + (6004799503160661 / 2 ^ 55) * val z +
        (6004799503160661 / 2 ^ 57) * (val z * val z) +
        (4803839602528529 / 2 ^ 59) * (val z * val z * val z) := by rw [hPe]; ring
    have z0 := abs_nonneg (val z)
    have z2 : |val z * val z| ≤ 1 / 100000 := by
      rw [abs_mul]; have := mul_le_mul hz hz z0 (by norm_num); linarith only [this]
    have z3 : |val z * val z * val z| ≤ 1 / 100000 := by
      rw [abs_mul]; have := mul_le_mul z2 hz z0 (by norm_num); linarith only [this]
    have a1 := abs_le.1 hz; have a2 := abs_le.1 z2; have a3 := abs_le.1 z3
    rw [e, abs_le]; constructor <;> norm_num <;>
      linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hq : |val q - P| ≤ 1 / 2 ^ 50 := by
    exact eq.trans hE
  have hzb : |val z| ≤ 1 := hz.trans (by norm_num)
  obtain ⟨fs, es, bs⟩ := rm_mul (m := m) fz fz hzb hzb (by norm_num)
  set s := ExecFloat.Binary.mul z z m
  have hqb : |val q| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val q) P; linarith only [this, hq, hP]
  obtain ⟨fp, ep, bp⟩ := rm_mul (m := m) fs fq bs hqb (by norm_num)
  set p := ExecFloat.Binary.mul s q m
  obtain ⟨fw, ew, -⟩ := rm_add (m := m) fz fp hzb bp (by norm_num)
  have hη := η_le
  rw [u_eq] at es ep ew
  have es' : |val s - val z * val z| ≤ 2 * (1 / 9007199254740992) * |val z * val z| + 2 * (1 / 2 ^ 200) := by
    linarith only [es, hη]
  have ep' : |val p - val s * val q| ≤ 2 * (1 / 9007199254740992) * |val s * val q| + 2 * (1 / 2 ^ 200) := by
    linarith only [ep, hη]
  have ew' : |val (ExecFloat.Binary.add z p m) - (val z + val p)| ≤
      2 * (1 / 9007199254740992) * |val z + val p| + 2 * (1 / 2 ^ 200) := by
    linarith only [ew, hη]
  obtain ⟨hw1, hw2⟩ := w_real hz hP hq es' ep' ew'
  have hT := expT hz
  rw [← hPe] at hT
  refine ⟨fw, ?_, hw2⟩
  have := abs_sub_le (val (ExecFloat.Binary.add z p m)) (val z + val z * val z * P) (Real.exp (val z) - 1)
  show |val (ExecFloat.Binary.add z p m) - _| ≤ _
  linarith only [this, hw1, hT]

/-- The roundings of `u`, on reals. -/
private theorem u_real {th tl w a b c u : ℝ} (ht0 : 0 ≤ th) (ht : th ≤ 1) (htl : |tl| ≤ 1 / 2 ^ 26)
    (hw : |w| ≤ 293 / 100000)
    (ha : |a - th * w| ≤ 2 * (1 / 9007199254740992) * |th * w| + 2 * (1 / 2 ^ 200))
    (hc : |c - (1 + w)| ≤ 2 * (1 / 9007199254740992) * |1 + w| + 2 * (1 / 2 ^ 200))
    (hb : |b - tl * c| ≤ 2 * (1 / 9007199254740992) * |tl * c| + 2 * (1 / 2 ^ 200))
    (hu : |u - (a + b)| ≤ 2 * (1 / 9007199254740992) * |a + b| + 2 * (1 / 2 ^ 200)) :
    |u - (th * w + tl * (1 + w))| ≤ 2 / 2 ^ 60 ∧ |u| ≤ 3 / 1000 := by
  have tw : |th * w| ≤ 293 / 100000 := by
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_mul ht hw (abs_nonneg _) zero_le_one; linarith only [this]
  have aa : |a| ≤ 2931 / 1000000 := by
    have := abs_sub_abs_le_abs_sub a (th * w); linarith only [this, ha, tw]
  have w1 : |1 + w| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hw).1, (abs_le.1 hw).2]
  have cc : |c| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub c (1 + w); linarith only [this, hc, w1]
  have tc : |tl * c| ≤ 3 / 2 ^ 26 := by
    rw [abs_mul]; have := mul_le_mul htl cc (abs_nonneg _) (by norm_num); linarith only [this]
  have bb : |b| ≤ 4 / 2 ^ 26 := by
    have := abs_sub_abs_le_abs_sub b (tl * c); linarith only [this, hb, tc]
  have ab : |a + b| ≤ 2932 / 1000000 := by
    have := abs_add_le a b; linarith only [this, aa, bb]
  have tlc : |tl * (c - (1 + w))| ≤ 1 / 2 ^ 26 * (2 * (1 / 9007199254740992) * 2 + 2 * (1 / 2 ^ 200)) := by
    rw [abs_mul]
    have : |c - (1 + w)| ≤ 2 * (1 / 9007199254740992) * 2 + 2 * (1 / 2 ^ 200) := by
      have := mul_le_mul_of_nonneg_left w1 (by norm_num : (0 : ℝ) ≤ 2 * (1 / 9007199254740992))
      linarith only [hc, this]
    exact mul_le_mul htl this (abs_nonneg _) (by norm_num)
  have k : u - (th * w + tl * (1 + w)) = (u - (a + b)) + (a - th * w) + (b - tl * c) +
      tl * (c - (1 + w)) := by ring
  have hk : |u - (th * w + tl * (1 + w))| ≤ 2 / 2 ^ 60 := by
    rw [k]
    have a1 := abs_add_le ((u - (a + b)) + (a - th * w) + (b - tl * c)) (tl * (c - (1 + w)))
    have a2 := abs_add_le ((u - (a + b)) + (a - th * w)) (b - tl * c)
    have a3 := abs_add_le (u - (a + b)) (a - th * w)
    linarith only [a1, a2, a3, hu, ha, hb, tlc, ab, tw, tc]
  refine ⟨hk, ?_⟩
  have := abs_sub_abs_le_abs_sub u (a + b); linarith only [this, hu, ab]

private theorem one_spec : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact_mod_cast this

/-- **`u ≈ th·w + tl·(1 + w)`**, `th + u ≈ (th + tl)·(1 + w)`. -/
theorem c64U_spec (m : Mode) {th tl w : Binary64} (fth : Fin64 th) (ftl : Fin64 tl) (fw : Fin64 w)
    (ht0 : 0 ≤ val th) (ht : val th ≤ 1) (htl : |val tl| ≤ 1 / 2 ^ 26) (hw : |val w| ≤ 293 / 100000) :
    Fin64 (c64U m th tl w) ∧
      |val (c64U m th tl w) - (val th * val w + val tl * (1 + val w))| ≤ 2 / 2 ^ 60 ∧
      |val (c64U m th tl w)| ≤ 3 / 1000 := by
  obtain ⟨f1, v1⟩ := one_spec
  have hthb : |val th| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht
  have hwb : |val w| ≤ 1 := hw.trans (by norm_num)
  have htlb : |val tl| ≤ 1 := htl.trans (by norm_num)
  have h1b : |val (f64w wOne64)| ≤ 1 := by rw [v1]; norm_num
  unfold c64U
  dsimp only [add64M, mul64M]
  obtain ⟨fa, ea, ba⟩ := rm_mul (m := m) fth fw hthb hwb (by norm_num)
  generalize ExecFloat.Binary.mul th w m = a at *
  obtain ⟨fc, ec, bc⟩ := rm_add (m := m) f1 fw h1b hwb (by norm_num)
  generalize ExecFloat.Binary.add (f64w wOne64) w m = c at *
  obtain ⟨fb, eb, bb⟩ := rm_mul (m := m) ftl fc htlb bc (by norm_num)
  generalize ExecFloat.Binary.mul tl c m = b at *
  obtain ⟨fu, eu, -⟩ := rm_add (m := m) fa fb ba bb (by norm_num)
  generalize ExecFloat.Binary.add a b m = uu at *
  have hη := η_le
  rw [u_eq] at ea ec eb eu
  rw [v1] at ec
  have ea' : |val a - val th * val w| ≤ 2 * (1 / 9007199254740992) * |val th * val w| +
      2 * (1 / 2 ^ 200) := by linarith only [ea, hη]
  have ec' : |val c - (1 + val w)| ≤ 2 * (1 / 9007199254740992) * |1 + val w| +
      2 * (1 / 2 ^ 200) := by linarith only [ec, hη]
  have eb' : |val b - val tl * val c| ≤ 2 * (1 / 9007199254740992) * |val tl * val c| +
      2 * (1 / 2 ^ 200) := by linarith only [eb, hη]
  have eu' : |val uu - (val a + val b)| ≤ 2 * (1 / 9007199254740992) * |val a + val b| +
      2 * (1 / 2 ^ 200) := by linarith only [eu, hη]
  obtain ⟨r1, r2⟩ := u_real ht0 ht htl hw ea' ec' eb' eu'
  exact ⟨fu, r1, r2⟩

end Mathri.Erfc
