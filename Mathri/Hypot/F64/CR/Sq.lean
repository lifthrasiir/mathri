/-
The squares of the correctly rounded binary64 `hypot`, on `X ≥ Y` with `2^-480 ≤ Y`, `X ≤ 2^424`:

    x2 = X·X, dx2 = X² - x2           exactly: fma(X, X, -x2), or Dekker's square without FMA
    y2 = Y·Y, dy2 = Y² - y2           exactly
    r2 = x2 + y2                      within 2.1·2^-53·S of S = X² + Y²
    e2 = (y2 - (r2 - x2)) + (dx2 + dy2)
                                      r2 + e2 within 2^-104·S of S (`sq_specW`, `sq_spec`)
-/
module

public import Mathri.F64.Dekker
public import Mathri.F64.FastSum
public import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(X² + Y²)`. -/
def sqR (X Y : Binary64) : Binary64 := X * X + Y * Y

/-- The rest: `X² + Y² - r2`, up to `2^-104·S`, from the errors `dx2`, `dy2` of the squares. -/
def sqEW (X Y dx dy : Binary64) : Binary64 := (Y * Y - (sqR X Y - X * X)) + (dx + dy)

/-- `a² - RN(a²)`: by FMA, or without FMA (`nf`) by Dekker's square. -/
def sqErr : Bool → Binary64 → Binary64
  | false, a => ExecFloat.Binary.fma a a (-(a * a))
  | true, a => dkE a

/-- The rest. -/
def sqE (nf : Bool) (X Y : Binary64) : Binary64 := sqEW X Y (sqErr nf X) (sqErr nf Y)

set_option maxRecDepth 8000 in
/-- `a·a = RN(a²) + fma(a, a, -RN(a²))` exactly, for `2^-480 ≤ a ≤ 2^424`. -/
private theorem two_sq {a : Binary64} (fa : Fin64 a) (ha0 : 2 ^ (-480 : ℤ) ≤ val a)
    (ha1 : val a ≤ 2 ^ (424 : ℤ)) :
    Fin64 (a * a) ∧ Fin64 (ExecFloat.Binary.fma a a (-(a * a))) ∧
      val (a * a) = Model.roundAt fmt (val a ^ 2) ∧
      val (ExecFloat.Binary.fma a a (-(a * a))) = val a ^ 2 - val (a * a) ∧
      val a ^ 2 ≤ 2 ^ (848 : ℤ) := by
  have hp := two_zpow_pos (-480 : ℤ)
  have ha0' : 0 ≤ val a := hp.le.trans ha0
  have hsq : val a ^ 2 ≤ 2 ^ (848 : ℤ) := by
    rw [show (848 : ℤ) = 424 + 424 by norm_num, zpow_add₀ (by norm_num), sq]
    exact mul_le_mul ha1 ha1 ha0' (two_zpow_pos _).le
  have hC : (2 : ℝ) ^ (848 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 848 + 175 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (two_zpow_pos _).le
  have hT := two_zpow_pos (848 : ℤ)
  have f1 : Fin64 (a * a) := mul_fin fa fa (by
    rw [← sq, abs_of_nonneg (sq_nonneg _)]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢
    generalize (2 : ℝ) ^ (848 : ℤ) = T at hsq hC hT
    linarith only [hsq, hC, hT])
  have v1 : val (a * a) = Model.roundAt fmt (val a ^ 2) := by rw [mul_val f1, sq]
  have r1 := round_err (val a ^ 2)
  rw [← v1, abs_of_nonneg (sq_nonneg (val a))] at r1
  have hu : u ≤ 1 := by
    show (2 : ℝ) ^ (-53 : ℤ) ≤ 1; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hη : η ≤ 1 := by
    show (2 : ℝ) ^ (-1075 : ℤ) ≤ 1; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hT1 : (1 : ℝ) ≤ 2 ^ (848 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hab : |val a * val a + val (-(a * a))| ≤ 2 ^ (1023 : ℤ) := by
    rw [val_neg f1, ← sq]
    have r1' := abs_le.1 r1
    have hm : u * val a ^ 2 ≤ val a ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hu
    rw [abs_le]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢
    generalize (2 : ℝ) ^ (848 : ℤ) = T at hsq hC hT hT1
    constructor <;> linarith only [r1'.1, r1'.2, hm, hη, hsq, hC, hT1, sq_nonneg (val a)]
  have f2 := fma_fin fa fa (neg_fin f1) hab
  have g : OnGrid (val a * val a + val (-(a * a))) := by
    rw [val_neg f1, v1, ← sq]
    have hab : (2 : ℝ) ^ (-480 : ℤ) ≤ |val a| := by rw [abs_of_nonneg ha0']; exact ha0
    have h1 : OnGrid (Model.roundAt fmt (val a * val a) - val a * val a) :=
      mul_err_onGrid (onGrid_val fa) (onGrid_val fa) hab hab (by norm_num)
    have h2 := onGrid_neg h1
    rw [← sq, neg_sub] at h2; exact h2
  refine ⟨f1, f2, v1, ?_, hsq⟩
  rw [fma_exact f2 g, val_neg f1, ← sq]; ring

set_option maxRecDepth 8000 in
/-- **The squares and their sum**, given the errors `dx`, `dy` of the squares. -/
private theorem sq_specW {X Y dx dy : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (hY : 2 ^ (-480 : ℤ) ≤ val Y)
    (hYX : val Y ≤ val X) (hX : val X ≤ 2 ^ (424 : ℤ)) (fdx : Fin64 dx)
    (vdx : val dx = val X ^ 2 - val (X * X)) (fdy : Fin64 dy)
    (vdy : val dy = val Y ^ 2 - val (Y * Y)) :
    Fin64 (sqR X Y) ∧ Fin64 (sqEW X Y dx dy) ∧
      |val (sqR X Y) - (val X ^ 2 + val Y ^ 2)| ≤ 21 / 10 / 2 ^ 53 * (val X ^ 2 + val Y ^ 2) ∧
      |val (sqR X Y) + val (sqEW X Y dx dy) - (val X ^ 2 + val Y ^ 2)| ≤
        (val X ^ 2 + val Y ^ 2) / 2 ^ 104 ∧
      |val (sqEW X Y dx dy)| ≤ (val X ^ 2 + val Y ^ 2) / 2 ^ 51 := by
  have hp := two_zpow_pos (-480 : ℤ)
  have hY0 : 0 ≤ val Y := hp.le.trans hY
  obtain ⟨fx2, -, vx2, -, bx⟩ := two_sq fX (hY.trans hYX) hX
  obtain ⟨fy2, -, vy2, -, -⟩ := two_sq fY hY (hYX.trans hX)
  have hYX2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
  have hy2x2 : val (Y * Y) ≤ val (X * X) := by
    rw [vx2, vy2]; exact Model.roundAt_mono fmt hYX2
  have hy20 : 0 ≤ val (Y * Y) := by rw [vy2]; exact roundAt_nonneg (sq_nonneg _)
  -- `2^848 ≤ 2^1000 / 4`: room for the sums
  have hR : (2 : ℝ) ^ (848 : ℤ) * 4 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (1000 : ℤ) = 848 + 152 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (two_zpow_pos _).le
  have hRC : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hT := two_zpow_pos (848 : ℤ)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  -- the squares within `u` and `η`
  have r1 := round_err (val X ^ 2)
  have r2 := round_err (val Y ^ 2)
  rw [← vx2, abs_of_nonneg (sq_nonneg (val X)), hu] at r1
  rw [← vy2, abs_of_nonneg (sq_nonneg (val Y)), hu] at r2
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  -- `η` against `S ≥ 2^-960`
  have hS0 : (2 : ℝ) ^ (-960 : ℤ) ≤ val X ^ 2 + val Y ^ 2 := by
    have : (2 : ℝ) ^ (-960 : ℤ) = 2 ^ (-480 : ℤ) * 2 ^ (-480 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    rw [this]
    nlinarith only [mul_le_mul hY hY hp.le hY0, sq_nonneg (val X), sq (val Y)]
  have hηS : η ≤ (val X ^ 2 + val Y ^ 2) / 2 ^ 115 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hS0 (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 115 = 2 ^ (115 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- `r2 = RN(x2 + y2)`
  have fr : Fin64 (sqR X Y) := add_fin fx2 fy2 (by
    rw [abs_of_nonneg (by linarith only [hy20, hy2x2])]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hRC ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = B at hR hRC
    generalize (2 : ℝ) ^ (848 : ℤ) = T at bx hR hT
    linarith only [r1'.2, r2'.2, bx, hYX2, hR, hRC, hT, hηS, hS0, sq_nonneg (val Y)])
  have vr : val (sqR X Y) = Model.roundAt fmt (val (X * X) + val (Y * Y)) := add_val fr
  have r3 := round_err (val (X * X) + val (Y * Y))
  rw [← vr, abs_of_nonneg (show 0 ≤ val (X * X) + val (Y * Y) by linarith only [hy20, hy2x2]),
    hu] at r3
  have r3' := abs_le.1 r3
  -- `e1 = y2 - (r2 - x2) = x2 + y2 - r2`, exactly (Fast2Sum)
  obtain ⟨fe1, ve1⟩ := f2s fx2 fy2 fr vr hy20 (.inl hy2x2) (by
      generalize (2 : ℝ) ^ (1000 : ℤ) = B at hR
      generalize (2 : ℝ) ^ (848 : ℤ) = T at bx hR hT
      linarith only [r1'.2, bx, hR, hT, hηS, hS0, hYX2, sq_nonneg (val Y)])
    (by
      generalize (2 : ℝ) ^ (1000 : ℤ) = B at hR
      generalize (2 : ℝ) ^ (848 : ℤ) = T at bx hR hT
      linarith only [r2'.2, bx, hR, hT, hηS, hS0, hYX2, sq_nonneg (val Y)])
  -- `sdd = RN(dx2 + dy2)`
  have hdx := abs_le.1 (show |val dx| ≤
      1 / 2 ^ 53 * val X ^ 2 + η by rw [vdx, abs_sub_comm]; exact r1)
  have hdy := abs_le.1 (show |val dy| ≤
      1 / 2 ^ 53 * val Y ^ 2 + η by rw [vdy, abs_sub_comm]; exact r2)
  have fs := add_fin fdx fdy (by
    rw [abs_le]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hRC ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = B at hR hRC
    generalize (2 : ℝ) ^ (848 : ℤ) = T at bx hR hT
    constructor <;> linarith only [hdx.1, hdx.2, hdy.1, hdy.2, bx, hYX2, hR, hRC, hT, hηS, hS0,
      sq_nonneg (val Y)])
  have r4 := round_err (val dx +
    val dy)
  rw [← add_val fs, hu] at r4
  -- `e2 = RN(e1 + sdd)`
  have he1 : |val (Y * Y - (sqR X Y - X * X))| ≤ 1 / 2 ^ 53 * (val (X * X) + val (Y * Y)) + η := by
    rw [ve1, abs_sub_comm]; exact r3
  set dd := val dx + val dy
    with hdd
  set sdd := val (dx + dy)
    with hsddE
  have hdd' : |dd| ≤ 1 / 2 ^ 53 * (val X ^ 2 + val Y ^ 2) + 2 * η := by
    rw [abs_le]; constructor <;> linarith only [hdx.1, hdx.2, hdy.1, hdy.2]
  have hdd'' := abs_le.1 hdd'
  have r4' := abs_le.1 r4
  have hdd0 := abs_nonneg dd
  have hsddB : |sdd| ≤ |dd| + (1 / 2 ^ 53 * |dd| + η) := by
    have := abs_sub_abs_le_abs_sub sdd dd
    linarith only [this, r4]
  have fe := add_fin fe1 fs (by
    have h1 := abs_add_le (val (Y * Y - (sqR X Y - X * X))) sdd
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hRC ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = B at hR hRC
    generalize (2 : ℝ) ^ (848 : ℤ) = T at bx hR hT
    linarith only [h1, he1, hsddB, hdd', hdd0, r1'.2, r2'.2, bx, hYX2, hR, hRC, hT, hηS, hS0,
      sq_nonneg (val Y)])
  have ve := add_val fe
  have r5 := round_err (val (Y * Y - (sqR X Y - X * X)) + sdd)
  rw [← ve, hu] at r5
  have r5' := abs_le.1 r5
  have hsum := abs_add_le (val (Y * Y - (sqR X Y - X * X))) sdd
  have hsum0 := abs_nonneg (val (Y * Y - (sqR X Y - X * X)) + sdd)
  -- assemble: `S = r2 + e1 + dd`
  have hS : val X ^ 2 + val Y ^ 2 = val (sqR X Y) + val (Y * Y - (sqR X Y - X * X)) + dd := by
    rw [ve1, hdd, vdx, vdy]; ring
  refine ⟨fr, fe, ?_, ?_, ?_⟩
  · -- `|r2 - S| = |e1 + dd|`
    have key : val (sqR X Y) - (val X ^ 2 + val Y ^ 2) =
        -(val (Y * Y - (sqR X Y - X * X)) + dd) := by rw [hS]; ring
    rw [key, abs_le]
    have := abs_le.1 he1
    constructor <;> linarith only [this.1, this.2, hdd''.1, hdd''.2, r1'.2, r2'.2, hηS, hS0,
      sq_nonneg (val X), sq_nonneg (val Y)]
  · unfold sqEW
    set e1 := val (Y * Y - (sqR X Y - X * X))
    set E2 := val (Y * Y - (sqR X Y - X * X) + (dx + dy))
    have key : val (sqR X Y) + E2 - (val X ^ 2 + val Y ^ 2) = (E2 - (e1 + sdd)) + (sdd - dd) := by
      rw [hS]; ring
    rw [key, abs_le]
    constructor <;> linarith only [r5'.1, r5'.2, r4'.1, r4'.2, he1, hsddB, hdd', hdd0, hsum, hsum0,
      r1'.2, r2'.2, hηS, hS0, sq_nonneg (val X), sq_nonneg (val Y), hη0]
  · unfold sqEW
    set e1 := val (Y * Y - (sqR X Y - X * X))
    set E2 := val (Y * Y - (sqR X Y - X * X) + (dx + dy))
    have l1 := le_abs_self (e1 + sdd)
    have l2 := neg_abs_le (e1 + sdd)
    rw [abs_le]
    constructor <;> linarith only [r5'.1, r5'.2, he1, hsddB, hdd', hdd0, hsum, hsum0, l1, l2,
      r1'.2, r2'.2, hηS, hS0, sq_nonneg (val X), sq_nonneg (val Y), hη0]

/-- The error of a square, either way. -/
private theorem sqErr_spec (nf : Bool) {a : Binary64} (fa : Fin64 a) (ha0 : 2 ^ (-480 : ℤ) ≤ val a)
    (ha1 : val a ≤ 2 ^ (424 : ℤ)) :
    Fin64 (sqErr nf a) ∧ val (sqErr nf a) = val a ^ 2 - val (a * a) := by
  cases nf
  · obtain ⟨-, f, -, v, -⟩ := two_sq fa ha0 ha1
    exact ⟨f, v⟩
  · obtain ⟨-, f, -, v⟩ := dk_spec fa ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ha0)
      (ha1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    exact ⟨f, v⟩

/-- **The squares and their sum.** -/
theorem sq_spec (nf : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (hY : 2 ^ (-480 : ℤ) ≤ val Y)
    (hYX : val Y ≤ val X) (hX : val X ≤ 2 ^ (424 : ℤ)) :
    Fin64 (sqR X Y) ∧ Fin64 (sqE nf X Y) ∧
      |val (sqR X Y) - (val X ^ 2 + val Y ^ 2)| ≤ 21 / 10 / 2 ^ 53 * (val X ^ 2 + val Y ^ 2) ∧
      |val (sqR X Y) + val (sqE nf X Y) - (val X ^ 2 + val Y ^ 2)| ≤
        (val X ^ 2 + val Y ^ 2) / 2 ^ 104 ∧
      |val (sqE nf X Y)| ≤ (val X ^ 2 + val Y ^ 2) / 2 ^ 51 := by
  obtain ⟨fdx, vdx⟩ := sqErr_spec nf fX (hY.trans hYX) hX
  obtain ⟨fdy, vdy⟩ := sqErr_spec nf fY hY (hYX.trans hX)
  exact sq_specW fX fY hY hYX hX fdx vdx fdy vdy

end Mathri.Hypot.F64
