/-
The rounding errors of the polynomials of `Mathri.Atanpi.Fold32` on `[0, 1]`, in units of `2^-24`: `g3_err`,
`g6_err`, `g8_err`, for coefficients of the signs and about the sizes of those of `arctan(√v)/(π·√v)`
(`CoefOK`). Each step is `stF` or `stM`: the errors of the operands and the rounding.
-/
module

public import Mathri.Atanpi.F32.FoldFn
public import Mathri.Atanpi.F32.ArcSpec
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Atanpi.Fold32

open Mathri.F32 FloatLib.Floats
open Mathri.Atanpi.Arc32 (c32 pm tri st_fma st_mul)

set_option exponentiation.threshold 2000

/-- `RN(a·b + c)` near `A·B + C`. -/
private theorem stF {a b c : Binary32} (fa : Fin32 a) (fb : Fin32 b) (fc : Fin32 c)
    {A B C MA MB M ea eb ec E : ℝ} (ha : |val a - A| ≤ ea / 2 ^ 24) (hb : |val b - B| ≤ eb / 2 ^ 24)
    (hc : |val c - C| ≤ ec / 2 ^ 24) (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hM : |A * B + C| ≤ M)
    (eb1 : eb ≤ 100) (ea0 : 0 ≤ ea) (h : MA * eb + ea * MB + ea / 1000 + ec + M + 1 / 1000 ≤ E) (hE : E ≤ 50)
    (hM0 : M ≤ 10) :
    Fin32 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (A * B + C)| ≤ E / 2 ^ 24 := by
  have hb' := tri hb hB
  have t1 := pm ha hb'
  have t2 := pm hA hb
  have e : val a * val b + val c - (A * B + C) = (val a - A) * val b + A * (val b - B) + (val c - C) := by ring
  have t3 := abs_add_le ((val a - A) * val b + A * (val b - B)) (val c - C)
  have t4 := abs_add_le ((val a - A) * val b) (A * (val b - B))
  have t5 : ea / 2 ^ 24 * (eb / 2 ^ 24) ≤ ea / 2 ^ 24 * (100 / 2 ^ 24) :=
    mul_le_mul_of_nonneg_left (by linarith only [eb1]) (by positivity)
  have hM1 : 0 ≤ M := (abs_nonneg _).trans hM
  obtain ⟨f, k⟩ := st_fma fa fb fc (X := A * B + C) (e := (E - M - 1 / 2000) / 2 ^ 24) (B := M) (by
    rw [e]; linarith only [t1, t2, t3, t4, t5, hc, h, ea0]) hM (by linarith only [hE, hM0, hM1])
  exact ⟨f, k.trans (by linarith only [hE, hM1])⟩

/-- `RN(a·a)`. -/
private theorem stS {a : Binary32} (fa : Fin32 a) {A ea E : ℝ} (ha : |val a - A| ≤ ea / 2 ^ 24)
    (hA : |A| ≤ 1) (ea0 : 0 ≤ ea) (ea1 : ea ≤ 10) (h : 2 * ea + 1 + 1 / 1000 ≤ E) :
    Fin32 (a * a) ∧ |val (a * a) - A * A| ≤ E / 2 ^ 24 := by
  have ha' := tri ha hA
  have t1 := pm ha ha'
  have t2 := pm hA ha
  have e : val a * val a - A * A = (val a - A) * val a + A * (val a - A) := by ring
  have t3 := abs_add_le ((val a - A) * val a) (A * (val a - A))
  have t5 : ea / 2 ^ 24 * (ea / 2 ^ 24) ≤ ea / 2 ^ 24 * (10 / 2 ^ 24) :=
    mul_le_mul_of_nonneg_left (by linarith only [ea1]) (by positivity)
  have hAA : |A * A| ≤ 1 := (pm hA hA).trans (by norm_num)
  rw [← e] at t3
  have hd : |val a * val a - A * A| ≤ (2 * ea + 1 / 10000) / 2 ^ 24 := by linarith only [t1, t2, t3, t5, ea1]
  have h4 := tri hd hAA
  obtain ⟨f, k⟩ := st_mul fa fa h4 (by linarith only [ea1])
  refine ⟨f, ?_⟩
  have t6 := abs_sub_le (val (a * a)) (val a * val a) (A * A)
  linarith only [t6, k, hd, h4, h, ea1]

/-- The coefficients: `c_k` within binary32, `|c_k| ≤ m_k`, of alternating signs. -/
structure CoefOK (w : Nat) (q lo hi : ℝ) : Prop where
  f : Fin32 (c32 w)
  v : val (c32 w) = q
  lo_le : lo ≤ q
  le_hi : q ≤ hi

private theorem val0 {w : Nat} {q lo hi : ℝ} (h : CoefOK w q lo hi) : |val (c32 w) - q| ≤ 0 / 2 ^ 24 := by
  rw [h.v, sub_self, abs_zero]; norm_num

section
variable {w : Binary32} (fw : Fin32 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1)
  {c0 c1 c2 c3 c4 c5 c6 c7 c8 : Nat} {q0 q1 q2 q3 q4 q5 q6 q7 q8 : ℝ}
include fw h0 h1

omit fw in
private theorem vv : 0 ≤ val w * val w ∧ val w * val w ≤ 1 ∧ val w * val w ≤ val w :=
  ⟨mul_self_nonneg _, (mul_le_mul h1 h1 h0 zero_le_one).trans (by norm_num),
    mul_le_of_le_one_left h0 h1⟩

omit fw in
private theorem range {q r lo hi lo' : ℝ} (a : lo ≤ q) (b : q ≤ hi) (c : lo' ≤ r) (d : r ≤ 0) :
    lo + lo' ≤ val w * r + q ∧ val w * r + q ≤ hi := by
  have k1 := mul_le_mul_of_nonneg_right h1 (neg_nonneg.2 d)
  have k2 := mul_nonneg h0 (neg_nonneg.2 d)
  constructor <;> linarith only [k1, k2, a, b, c]

/-- The square, the two lowest pairs and their sum. -/
private theorem low (C0 : CoefOK c0 q0 (31 / 100) (3184 / 10000)) (C1 : CoefOK c1 q1 (-107 / 1000) (-64 / 1000))
    (C2 : CoefOK c2 q2 (4 / 100) (64 / 1000)) (C3 : CoefOK c3 q3 (-46 / 1000) (-1 / 100)) :
    (Fin32 (w * w) ∧ |val (w * w) - val w * val w| ≤ 1001 / 1000 / 2 ^ 24) ∧
    Fin32 (ExecFloat.Binary.fma w (c32 c1) (c32 c0)) ∧ Fin32 (ExecFloat.Binary.fma w (c32 c3) (c32 c2)) ∧
    (Fin32 (ExecFloat.Binary.fma (w * w) (ExecFloat.Binary.fma w (c32 c3) (c32 c2))
      (ExecFloat.Binary.fma w (c32 c1) (c32 c0))) ∧
      |val (ExecFloat.Binary.fma (w * w) (ExecFloat.Binary.fma w (c32 c3) (c32 c2))
        (ExecFloat.Binary.fma w (c32 c1) (c32 c0))) -
          (val w * val w * (val w * q3 + q2) + (val w * q1 + q0))| ≤ 770 / 1000 / 2 ^ 24) ∧
    0 ≤ val w * val w * (val w * q3 + q2) + (val w * q1 + q0) ∧
    val w * val w * (val w * q3 + q2) + (val w * q1 + q0) ≤ 3184 / 10000 := by
  obtain ⟨s0, s1, s2⟩ := vv h0 h1
  have hw : |val w| ≤ 1 := by rwa [abs_of_nonneg h0]
  have hww : |val w * val w| ≤ 1 := by rwa [abs_of_nonneg s0]
  have ew : |val w - val w| ≤ 0 / 2 ^ 24 := by rw [sub_self, abs_zero]; norm_num
  obtain ⟨fs, es⟩ := stS fw ew hw le_rfl (by norm_num) (E := 1001 / 1000) (by norm_num)
  obtain ⟨a1, a2⟩ := range h0 h1 C0.lo_le C0.le_hi C1.lo_le (by linarith only [C1.le_hi])
  obtain ⟨b1, b2⟩ := range h0 h1 C2.lo_le C2.le_hi C3.lo_le (by linarith only [C3.le_hi])
  obtain ⟨fA, eA⟩ := stF fw C1.f C0.f (M := 3184 / 10000) (E := 32 / 100) ew (val0 C1) (val0 C0) hw
    (show |q1| ≤ 1 by rw [abs_le]; constructor <;> linarith only [C1.lo_le, C1.le_hi])
    (by rw [abs_le]; constructor <;> linarith only [a1, a2]) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨fB, eB⟩ := stF fw C3.f C2.f (M := 64 / 1000) (E := 65 / 1000) ew (val0 C3) (val0 C2) hw
    (show |q3| ≤ 1 by rw [abs_le]; constructor <;> linarith only [C3.lo_le, C3.le_hi])
    (by rw [abs_le]; constructor <;> linarith only [b1, b2]) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  have k1 : 0 ≤ val w * val w * (val w * q3 + q2 + 6 / 1000) := mul_nonneg s0 (by linarith only [b1])
  have k2 := mul_le_mul_of_nonneg_left b2 s0
  have k3 := mul_le_mul_of_nonneg_left C1.le_hi h0
  have r0 : 0 ≤ val w * val w * (val w * q3 + q2) + (val w * q1 + q0) := by linarith only [k1, a1, s1]
  have r1 : val w * val w * (val w * q3 + q2) + (val w * q1 + q0) ≤ 3184 / 10000 := by
    linarith only [k2, k3, C0.le_hi, s2, h0]
  obtain ⟨fR, eR⟩ := stF fs fB fA (M := 3184 / 10000) (E := 770 / 1000) es eB eA hww
    (show |val w * q3 + q2| ≤ 64 / 1000 by rw [abs_le]; constructor <;> linarith only [b1, b2])
    (by rw [abs_of_nonneg r0]; exact r1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨fs, es⟩, fA, fB, ⟨fR, eR⟩, r0, r1⟩

theorem g3_err (C0 : CoefOK c0 q0 (31 / 100) (3184 / 10000)) (C1 : CoefOK c1 q1 (-107 / 1000) (-64 / 1000))
    (C2 : CoefOK c2 q2 (4 / 100) (64 / 1000)) (C3 : CoefOK c3 q3 (-46 / 1000) (-1 / 100)) :
    Fin32 (g3 c0 c1 c2 c3 w) ∧
      |val (g3 c0 c1 c2 c3 w) - (q0 + val w * (q1 + val w * (q2 + val w * q3)))| ≤ 770 / 1000 / 2 ^ 24 := by
  obtain ⟨-, -, -, ⟨f, h⟩, -⟩ := low fw h0 h1 C0 C1 C2 C3
  refine ⟨f, ?_⟩
  rw [show q0 + val w * (q1 + val w * (q2 + val w * q3)) =
    val w * val w * (val w * q3 + q2) + (val w * q1 + q0) by ring]
  exact h

theorem g6_err (C0 : CoefOK c0 q0 (31 / 100) (3184 / 10000)) (C1 : CoefOK c1 q1 (-107 / 1000) (-64 / 1000))
    (C2 : CoefOK c2 q2 (4 / 100) (64 / 1000)) (C3 : CoefOK c3 q3 (-46 / 1000) (-1 / 100))
    (C4 : CoefOK c4 q4 (2 / 100) (34 / 1000)) (C5 : CoefOK c5 q5 (-23 / 1000) 0) (C6 : CoefOK c6 q6 0 (12 / 1000)) :
    Fin32 (g6 c0 c1 c2 c3 c4 c5 c6 w) ∧
      |val (g6 c0 c1 c2 c3 c4 c5 c6 w) - (q0 + val w * (q1 + val w * (q2 + val w * (q3 + val w * (q4 +
        val w * (q5 + val w * q6))))))| ≤ 150 / 100 / 2 ^ 24 := by
  obtain ⟨⟨fs, es⟩, fA, fB, ⟨fL, eL⟩, l0, l1⟩ := low fw h0 h1 C0 C1 C2 C3
  obtain ⟨s0, s1, s2⟩ := vv h0 h1
  have hw : |val w| ≤ 1 := by rwa [abs_of_nonneg h0]
  have hww : |val w * val w| ≤ 1 := by rwa [abs_of_nonneg s0]
  have ew : |val w - val w| ≤ 0 / 2 ^ 24 := by rw [sub_self, abs_zero]; norm_num
  obtain ⟨a1, a2⟩ := range h0 h1 C4.lo_le C4.le_hi C5.lo_le C5.le_hi
  obtain ⟨fC, eC⟩ := stF fw C5.f C4.f (M := 34 / 1000) (E := 35 / 1000) ew (val0 C5) (val0 C4) hw
    (show |q5| ≤ 1 by rw [abs_le]; constructor <;> linarith only [C5.lo_le, C5.le_hi])
    (by rw [abs_le]; constructor <;> linarith only [a1, a2]) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  have k1 := mul_nonneg s0 C6.lo_le
  have k2 := mul_le_mul s1 C6.le_hi C6.lo_le zero_le_one
  have m1 : |val w * val w * q6 + (val w * q5 + q4)| ≤ 46 / 1000 := by
    rw [abs_le]; constructor <;> linarith only [k1, k2, a1, a2]
  obtain ⟨fD, eD⟩ := stF fs C6.f fC (M := 46 / 1000) (E := 96 / 1000) es (val0 C6) eC hww
    (show |q6| ≤ 12 / 1000 by rw [abs_of_nonneg C6.lo_le]; exact C6.le_hi) m1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fq, eq⟩ := stS fs es hww (by norm_num) (by norm_num) (E := 301 / 100) (by norm_num)
  have hq4 : |val w * val w * (val w * val w)| ≤ 1 := (pm hww hww).trans (by norm_num)
  have m2 := pm hq4 m1
  have m3 := abs_add_le (val w * val w * (val w * val w) * (val w * val w * q6 + (val w * q5 + q4)))
    (val w * val w * (val w * q3 + q2) + (val w * q1 + q0))
  rw [abs_of_nonneg l0] at m3
  obtain ⟨fR, eR⟩ := stF fq fD fL (M := 366 / 1000) (E := 150 / 100) eq eD eL hq4 m1
    (by linarith only [m2, m3, l1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fR, ?_⟩
  rw [show q0 + val w * (q1 + val w * (q2 + val w * (q3 + val w * (q4 + val w * (q5 + val w * q6))))) =
    val w * val w * (val w * val w) * (val w * val w * q6 + (val w * q5 + q4)) +
      (val w * val w * (val w * q3 + q2) + (val w * q1 + q0)) by ring]
  exact eR

theorem g8_err (C0 : CoefOK c0 q0 (31 / 100) (3184 / 10000)) (C1 : CoefOK c1 q1 (-107 / 1000) (-106 / 1000))
    (C2 : CoefOK c2 q2 (4 / 100) (64 / 1000)) (C3 : CoefOK c3 q3 (-46 / 1000) (-1 / 100))
    (C4 : CoefOK c4 q4 (2 / 100) (34 / 1000)) (C5 : CoefOK c5 q5 (-23 / 1000) (-12 / 1000))
    (C6 : CoefOK c6 q6 (1 / 100) (12 / 1000)) (C7 : CoefOK c7 q7 (-4 / 1000) 0) (C8 : CoefOK c8 q8 0 (1 / 1000)) :
    Fin32 (g8 c0 c1 c2 c3 c4 c5 c6 c7 c8 w) ∧
      |val (g8 c0 c1 c2 c3 c4 c5 c6 c7 c8 w) - (q0 + val w * (q1 + val w * (q2 + val w * (q3 + val w * (q4 +
        val w * (q5 + val w * (q6 + val w * (q7 + val w * q8))))))))| ≤ 132 / 100 / 2 ^ 24 := by
  obtain ⟨⟨fs, es⟩, fA, fB, ⟨fL, eL⟩, l0, l1⟩ :=
    low fw h0 h1 C0 ⟨C1.f, C1.v, C1.lo_le, by linarith only [C1.le_hi]⟩ C2 C3
  obtain ⟨s0, s1, s2⟩ := vv h0 h1
  have hw : |val w| ≤ 1 := by rwa [abs_of_nonneg h0]
  have hww : |val w * val w| ≤ 1 := by rwa [abs_of_nonneg s0]
  have ew : |val w - val w| ≤ 0 / 2 ^ 24 := by rw [sub_self, abs_zero]; norm_num
  obtain ⟨a1, a2⟩ := range h0 h1 C4.lo_le C4.le_hi C5.lo_le (by linarith only [C5.le_hi])
  obtain ⟨b1, b2⟩ := range h0 h1 C6.lo_le C6.le_hi C7.lo_le C7.le_hi
  obtain ⟨fC, eC⟩ := stF fw C5.f C4.f (M := 34 / 1000) (E := 35 / 1000) ew (val0 C5) (val0 C4) hw
    (show |q5| ≤ 1 by rw [abs_le]; constructor <;> linarith only [C5.lo_le, C5.le_hi])
    (by rw [abs_le]; constructor <;> linarith only [a1, a2]) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨fD0, eD0⟩ := stF fw C7.f C6.f (M := 12 / 1000) (E := 13 / 1000) ew (val0 C7) (val0 C6) hw
    (show |q7| ≤ 1 by rw [abs_le]; constructor <;> linarith only [C7.lo_le, C7.le_hi])
    (by rw [abs_le]; constructor <;> linarith only [b1, b2]) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  have k1 := mul_nonneg s0 C8.lo_le
  have k2 := mul_le_mul s1 C8.le_hi C8.lo_le zero_le_one
  have d0 : 0 ≤ val w * val w * q8 + (val w * q7 + q6) := by linarith only [k1, b1]
  have d1 : val w * val w * q8 + (val w * q7 + q6) ≤ 13 / 1000 := by linarith only [k2, b2]
  obtain ⟨fD, eD⟩ := stF fs C8.f fD0 (M := 13 / 1000) (E := 30 / 1000) es (val0 C8) eD0 hww
    (show |q8| ≤ 1 / 1000 by rw [abs_of_nonneg C8.lo_le]; exact C8.le_hi)
    (by rw [abs_of_nonneg d0]; exact d1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- `v²·D ≤ v·13/1000`, less than `-v·q5` nearly
  have k3 := mul_nonneg s0 d0
  have k4 := mul_le_mul s2 d1 d0 h0
  have k5 := mul_le_mul_of_nonneg_left C5.le_hi h0
  have m1 : |val w * val w * (val w * val w * q8 + (val w * q7 + q6)) + (val w * q5 + q4)| ≤ 35 / 1000 := by
    rw [abs_le]; constructor <;> linarith only [k3, k4, k5, a1, C4.le_hi, h1]
  obtain ⟨fE, eE⟩ := stF fs fD fC (M := 35 / 1000) (E := 116 / 1000) (MB := 13 / 1000) es eD eC hww
    (by rw [abs_of_nonneg d0]; exact d1) m1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fq, eq⟩ := stS fs es hww (by norm_num) (by norm_num) (E := 3004 / 1000) (by norm_num)
  have hq4 : |val w * val w * (val w * val w)| ≤ 1 := (pm hww hww).trans (by norm_num)
  -- the sum: `v⁴·C ≤ v·35/1000`, below the slack of the low part
  have q40 : 0 ≤ val w * val w * (val w * val w) := mul_nonneg s0 s0
  have q41 : val w * val w * (val w * val w) ≤ val w := (mul_le_of_le_one_left s0 s1).trans s2
  have m2 : |val w * val w * (val w * val w) *
      (val w * val w * (val w * val w * q8 + (val w * q7 + q6)) + (val w * q5 + q4))| ≤ val w * (35 / 1000) :=
    pm (by rw [abs_of_nonneg q40]; exact q41) m1
  have m2' := abs_le.1 m2
  obtain ⟨b1', b2'⟩ := range h0 h1 C2.lo_le C2.le_hi C3.lo_le (by linarith only [C3.le_hi])
  have k6 := mul_le_mul_of_nonneg_left b2' s0
  have k7 := mul_le_mul_of_nonneg_left C1.le_hi h0
  have m4 : |val w * val w * (val w * val w) *
      (val w * val w * (val w * val w * q8 + (val w * q7 + q6)) + (val w * q5 + q4)) +
      (val w * val w * (val w * q3 + q2) + (val w * q1 + q0))| ≤ 3184 / 10000 := by
    rw [abs_le]; constructor <;> linarith only [m2'.1, m2'.2, l0, k6, k7, s2, C0.le_hi, h0, h1]
  obtain ⟨fR, eR⟩ := stF fq fE fL (M := 3184 / 10000) (E := 132 / 100) eq eE eL hq4 m1 m4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fR, ?_⟩
  rw [show q0 + val w * (q1 + val w * (q2 + val w * (q3 + val w * (q4 + val w * (q5 + val w * (q6 +
      val w * (q7 + val w * q8))))))) = val w * val w * (val w * val w) *
      (val w * val w * (val w * val w * q8 + (val w * q7 + q6)) + (val w * q5 + q4)) +
      (val w * val w * (val w * q3 + q2) + (val w * q1 + q0)) by ring]
  exact eR

end

end Mathri.Atanpi.Fold32
