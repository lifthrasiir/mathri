/-
A short binary64 kernel of `coshf` on the table and the reduction of the `_cr` programs
(`Mathri.Sinh.Tab.hypF`), in round-to-nearest: for `2^-7 ≤ |x| < 255/128`,

    x = k/128 + r,  |r| ≤ 1/256;  A, B = cosh, sinh of k/128
    y = fma(r, fma(A, r/2, B), A)                                    A·(1 + r²/2) + B·r

Without the term `B·r³/6` it is within `2^-26·cosh x` of `cosh x`, which makes it faithful
(`coshQuadFn_spec`). Elsewhere the program runs the other paths of `_cr`: `E/2 + 1/(2E)` up to 88, the
polynomial `Mathri.Sinh.Tab.smallF` from `2^-12` to `2^-7`, and one FMA below and for the overflow
(`Mathri.Sinh.Ends.endF`, which needs no axiom). `slow` is for 0, `±∞`, NaN and `88 ≤ |x| < 89.4`.
-/
module

public import Mathri.Sinh.F32.CR.SmallKer
public import Mathri.Sinh.F32.CR.TabSpec
public import Mathri.Sinh.Spec
import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.F32.Directed
import Mathri.F32.Class
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F64.Cvt
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh.Tab

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- `fma(r, fma(A, r/2, B), A)`. -/
noncomputable def quadY (m : Mode) (A B r : Binary64) : Binary64 :=
  fma64M m r (fma64M m A (mul64M m r (f64w wHalf)) B) A

/-- The kernel. -/
noncomputable def quadF (T : List (BitVec 64)) (m : Mode) (x : Binary32) : Binary64 :=
  let s := redS m 7 x
  quadY m (scRd T 1 s) (scRd T 0 s) (extM m (redR m 7 x))

/-- Its MathriIR, in the context `[ux, x]`. -/
def quadIR (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  .note (.rem "cosh x = A cosh r + B sinh r, x = k/128 + r (k in the low bits of s),") <|
  .note (.rem "A = cosh(k/128), B = sinh(k/128); cosh r ~ 1 + r^2/2, sinh r ~ r") <|
  .let_ "s" (.add (v# 1) (.f32 (FastM.wBig 7)))
  (.let_ "r" (.ext (.sub (v# 2) (.sub (v# 0) (.f32 (FastM.wBig 7)))))
  (.let_ "A" (scIR T 1 (v# 1))
  (.let_ "B" (scIR T 0 (v# 2))
    (.fma64 (v# 2) (.fma64 (v# 1) (.mul64 (v# 2) (.f64 wHalf)) (v# 0)) (v# 1)))))

theorem quadIR_evalM (T : List (BitVec 64)) (m : Mode) (ux : BitVec 32)
    (x : Binary32) :
    (quadIR T).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      quadF T m x := (rfl)

/-- The function. -/
def quadFn (T : List (BitVec 64)) (slow : Fn1) (name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (branchIR range (quadIR T) (branchIR rangeB (bigIR true)
    (maskBranchIR rangeS (smallMIR true) (Ends.endIR Ends.coshW true slow))))⟩

/-! ## The kernel's error -/

/-- `cosh r` and `sinh r` against `1 + r²/2` and `r`. -/
private theorem quad_polys {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |1 + r * r / 2 - Real.cosh r| ≤ 1 / 2 ^ 36 ∧ |r - Real.sinh r| ≤ r ^ 2 * |r| * (1701 / 10000) := by
  have b1 := Real.exp_bound (x := r) (hr.trans (by norm_num)) (n := 5) (by norm_num)
  have b2 := Real.exp_bound (x := -r) (by rw [abs_neg]; exact hr.trans (by norm_num)) (n := 5)
    (by norm_num)
  rw [abs_neg] at b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b1 b2
  have hr0 := abs_nonneg r
  have h2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  have h2' : |r| ^ 2 ≤ (1 / 256) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have h5 : |r| ^ 5 ≤ |r| ^ 2 * |r| * (1 / 256) ^ 2 := by
    rw [show |r| ^ 5 = |r| ^ 2 * |r| * |r| ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left h2' (by positivity)
  have h5' : |r| ^ 5 ≤ (1 / 256) ^ 5 := pow_le_pow_left₀ hr0 hr 5
  have h4 : |r| ^ 4 ≤ (1 / 256) ^ 4 := pow_le_pow_left₀ hr0 hr 4
  have e4 : r ^ 4 = |r| ^ 4 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, h2]; ring
  have h40 : 0 ≤ r ^ 4 := by positivity
  rw [← e4] at h4
  have h3 : |r ^ 3| = |r| ^ 2 * |r| := by rw [abs_pow]; ring
  obtain ⟨c1, c2⟩ := abs_le.1 h3.le
  have h30 : 0 ≤ |r| ^ 2 * |r| := by positivity
  obtain ⟨p1, p2⟩ := abs_le.1 b1
  obtain ⟨q1, q2⟩ := abs_le.1 b2
  push_cast at p1 p2 q1 q2
  rw [Real.cosh_eq, Real.sinh_eq, h2]
  constructor
  · rw [abs_le]; norm_num at p1 p2 q1 q2 h5' h4 ⊢
    constructor <;> linarith only [p1, p2, q1, q2, h5', h4, h40]
  · rw [abs_le]; norm_num at p1 p2 q1 q2 h5 c1 c2 ⊢
    constructor <;> linarith only [p1, p2, q1, q2, h5, c1, c2, h30]

private theorem half_val : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; ring)⟩

/-- **The kernel** in round-to-nearest, `A` and `B` near `As` and `Bs`. -/
private theorem quadY_spec {A B r : Binary64} (fA : Fin64 A) (fB : Fin64 B) (fr : Fin64 r)
    (A4 : |val A| ≤ 4) (B4 : |val B| ≤ 4) (hr : |val r| ≤ 1 / 256) {As Bs D : ℝ}
    (hA : |val A - As| ≤ 505 / 1000 / 2 ^ 52 * |val A|) (hB : |val B - Bs| ≤ 505 / 1000 / 2 ^ 52 * |val B|)
    (hAD : |val A| ≤ D) (hBD : |val B| ≤ 256 * D) (hD : 1 / 1000 ≤ D) (hAs : |As| ≤ 101 / 100 * D) :
    Fin64 (quadY .nearest A B r) ∧
      |val (quadY .nearest A B r) - (As * Real.cosh (val r) + Bs * Real.sinh (val r))| ≤
        1 / 2 ^ 35 * D + |Bs| * (val r ^ 2 * |val r| * (1701 / 10000)) := by
  obtain ⟨fh, vh⟩ := half_val
  obtain ⟨P1, P2⟩ := quad_polys hr
  have hh : |val (f64w wHalf)| ≤ 1 := by rw [vh]; norm_num [abs_of_pos]
  obtain ⟨f1, e1, a1⟩ := rn_mul fr fh hr hh (by norm_num)
  obtain ⟨f2, e2, a2⟩ := rn_fma fA f1 fB A4 a1 B4 (by norm_num)
  obtain ⟨f3, e3, -⟩ := rn_fma fr f2 fA hr a2 A4 (by norm_num)
  have e1' := weaken_η e1
  have e2' := weaken_η e2
  have e3' := weaken_η e3
  rw [vh] at e1'
  change Fin64 (ExecFloat.Binary.fma r (ExecFloat.Binary.fma A (r * f64w wHalf) B) A) ∧
    |val (ExecFloat.Binary.fma r (ExecFloat.Binary.fma A (r * f64w wHalf) B) A) - _| ≤ _
  set h := r * f64w wHalf
  set q := ExecFloat.Binary.fma A h B
  set y := ExecFloat.Binary.fma r q A
  have hD0 : 0 < D := by linarith only [hD]
  have hr2 : |val r * (1 / 2)| ≤ 1 / 512 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hr]
  have hh' : |val h| ≤ 1 / 500 := by have := abs_le_of_sub e1'; norm_num [-abs_mul] at this ⊢; linarith only [this, hr2]
  have hAh : |val A * val h| ≤ 1 / 500 * D := (pm hAD hh').trans (by linarith only [])
  have hq1 : |val A * val h + val B| ≤ 257 * D := (abs_add_le _ _).trans (by linarith only [hAh, hBD, hD0])
  have eq1 : |val q - (val A * (val r * (1 / 2)) + val B)| ≤ 1 / 2 ^ 44 * D := by
    have s : val q - (val A * (val r * (1 / 2)) + val B) = (val q - (val A * val h + val B)) +
      val A * (val h - val r * (1 / 2)) := by ring
    have b1 := abs_add_le (val q - (val A * val h + val B)) (val A * (val h - val r * (1 / 2)))
    have b2 := pm hAD e1'
    have b3 : D * (1 / 9007199254740992 * |val r * (1 / 2)| + 1 / 2 ^ 200) ≤
        D * (1 / 2 ^ 50) :=
      mul_le_mul_of_nonneg_left (by norm_num [-abs_mul]; linarith only [hr2]) hD0.le
    rw [s]; norm_num [-abs_mul] at e2' b2 b3 ⊢; linarith only [e2', b1, b2, b3, hq1, hD]
  have hq : |val q| ≤ 258 * D := by have := abs_le_of_sub e2'; norm_num at this; linarith only [this, hq1, hD]
  have hrq : |val r * val q + val A| ≤ 21 / 10 * D := by
    have := pm hr hq
    exact (abs_add_le _ _).trans (by linarith only [this, hAD, hD0])
  refine ⟨f3, ?_⟩
  set Y := As * Real.cosh (val r) + Bs * Real.sinh (val r)
  have s : val y - Y = (val y - (val r * val q + val A)) +
      val r * (val q - (val A * (val r * (1 / 2)) + val B)) +
      ((val A - As) * (1 + val r * val r / 2) + (val B - Bs) * val r) +
      (As * (1 + val r * val r / 2 - Real.cosh (val r)) + Bs * (val r - Real.sinh (val r))) := by ring
  have b1 := abs_add_le (val y - (val r * val q + val A)) (val r * (val q - (val A * (val r * (1 / 2)) + val B)))
  have b2 := abs_add_le ((val A - As) * (1 + val r * val r / 2)) ((val B - Bs) * val r)
  have b3 := abs_add_le (As * (1 + val r * val r / 2 - Real.cosh (val r))) (Bs * (val r - Real.sinh (val r)))
  have b4 := abs_add_le ((val y - (val r * val q + val A)) +
    val r * (val q - (val A * (val r * (1 / 2)) + val B)))
    ((val A - As) * (1 + val r * val r / 2) + (val B - Bs) * val r)
  have b5 := abs_add_le ((val y - (val r * val q + val A)) +
    val r * (val q - (val A * (val r * (1 / 2)) + val B)) +
    ((val A - As) * (1 + val r * val r / 2) + (val B - Bs) * val r))
    (As * (1 + val r * val r / 2 - Real.cosh (val r)) + Bs * (val r - Real.sinh (val r)))
  have c1 := pm hr eq1
  have hrr : |1 + val r * val r / 2| ≤ 2 := by
    have := pm hr hr
    obtain ⟨u1, u2⟩ := abs_le.1 this
    rw [abs_le]; constructor <;> linarith only [u1, u2]
  have c2 := pm (hA.trans (mul_le_mul_of_nonneg_left hAD (by norm_num))) hrr
  have c3 := pm (hB.trans (mul_le_mul_of_nonneg_left hBD (by norm_num))) hr
  have c4 := pm hAs P1
  have c5 := pm (le_refl |Bs|) P2
  rw [s]
  norm_num [-abs_mul] at e3' c1 c2 c3 c4 c5 ⊢
  linarith only [e3', c1, c2, c3, c4, c5, b1, b2, b3, b4, b5, hrq, hD]

/-- What both kernels need of the reduction. -/
private theorem quad_red {T : List (BitVec 64)} (hT : scOK T = true) {x : Binary32}
    (hx : F32.Fin32 x) (hlo : 1 / 128 ≤ |F32.val x|) (hhi : |F32.val x| < 255 / 128) :
    let S := scRd T 0 (redS .nearest 7 x)
    let C := scRd T 1 (redS .nearest 7 x)
    let r := val (extM .nearest (redR .nearest 7 x))
    let X := F32.val x
    Fin64 (extM .nearest (redR .nearest 7 x)) ∧ |r| ≤ 1 / 256 ∧ Fin64 S ∧ Fin64 C ∧
      |val S - Real.sinh (X - r)| ≤ 505 / 1000 / 2 ^ 52 * |val S| ∧
      |val C - Real.cosh (X - r)| ≤ 505 / 1000 / 2 ^ 52 * |val C| ∧
      |val S| ≤ 10001 / 10000 * |Real.sinh (X - r)| ∧ |val C| ≤ 10001 / 10000 * Real.cosh (X - r) ∧
      |Real.sinh (X - r)| ≤ Real.cosh (X - r) ∧ Real.cosh (X - r) ≤ 38 / 10 ∧
      |Real.sinh (X - r)| ≤ 2001 / 1000 * Real.sinh |X| ∧
      Real.cosh (X - r) * (1 / 128) ≤ 1001 / 1000 * Real.sinh |X| ∧
      Real.cosh (X - r) ≤ 101 / 100 * Real.cosh X := by
  obtain ⟨fr, -, hr, ht, fS, fC, eS, eC⟩ := hyp_red hT .nearest hx hlo hhi
  intro S C r X
  have hr' := hr rfl
  have n : (505 : ℝ) / 1000 / 2 ^ 52 ≤ 1 / 10 ^ 6 := by norm_num
  have grow : ∀ {A As : ℝ}, |A - As| ≤ 505 / 1000 / 2 ^ 52 * |A| → |A| ≤ 10001 / 10000 * |As| := by
    intro A As h
    have h1 := abs_sub_abs_le_abs_sub A As
    have h2 := mul_le_mul_of_nonneg_right n (abs_nonneg A)
    linarith only [h, h1, h2, abs_nonneg A]
  obtain ⟨t1, t2, t3⟩ := terms hlo (t := X - r)
    ((abs_sub _ _).trans (add_le_add le_rfl (hr'.trans (by norm_num))))
  rw [Real.cosh_abs] at t3
  have cg := grow eC
  rw [abs_of_pos (Real.cosh_pos _)] at cg
  exact ⟨fr, hr', fS, fC, eS, eC, grow eS, cg, by
    rw [Real.abs_sinh, ← Real.cosh_abs (X - r)]; exact (Real.sinh_lt_cosh _).le,
    cosh_two ht.le, t1, t2, t3⟩

/-- `r³/6` against the unit. -/
private theorem cube {r B : ℝ} (hr : |r| ≤ 1 / 256) (hB : 0 ≤ B) :
    B * (r ^ 2 * |r| * (1701 / 10000)) ≤ B * |r| * (1701 / 10000 / 65536) := by
  have h : r ^ 2 ≤ (1 / 256) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have := mul_le_mul_of_nonneg_right h (mul_nonneg hB (abs_nonneg r))
  linarith only [this]

/-- **`coshf`**: within `2^-26·cosh x`. -/
theorem quadC_spec {T : List (BitVec 64)} (hT : scOK T = true) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 128 ≤ |F32.val x|) (hhi : |F32.val x| < 255 / 128) :
    Fin64 (quadF T .nearest x) ∧ |val (quadF T .nearest x) - Real.cosh (F32.val x)| ≤
      1 / 2 ^ 26 * Real.cosh (F32.val x) := by
  obtain ⟨fr, hr, fS, fC, eS, eC, sg, cg, hsc, c2, -, -, t3⟩ := quad_red hT hx hlo hhi
  unfold quadF
  set r := val (extM .nearest (redR .nearest 7 x))
  set t := F32.val x - r
  have hc0 := Real.cosh_pos t
  have hc1 := Real.one_le_cosh t
  obtain ⟨fy, ey⟩ := quadY_spec (D := 10001 / 10000 * Real.cosh t) fC fS fr (by linarith only [cg, c2])
    (by linarith only [sg, hsc, c2]) hr eC eS cg (by linarith only [sg, hsc, hc0])
    (by linarith only [hc1]) (by rw [abs_of_pos hc0]; linarith only [hc0])
  rw [← Real.cosh_add, show t + r = F32.val x by ring] at ey
  refine ⟨fy, ey.trans ?_⟩
  have h1 := cube hr (abs_nonneg (Real.sinh t))
  have h2 := mul_le_mul hsc hr (abs_nonneg r) hc0.le
  norm_num at h1 h2 ⊢; linarith only [h1, h2, t3, hc0]

/-! ## The functions -/

private theorem range_ok : range.ok := by unfold Range.ok range; norm_num
private theorem rangeB_ok : rangeB.ok := by unfold Range.ok rangeB; norm_num

private theorem rangeS_ok : rangeS.ok := by unfold Range.ok rangeS; norm_num

private theorem quadFn_run (T : List (BitVec 64)) (slow : Fn1) (name : String)
    (x : Binary32) : (quadFn T slow name).run x =
      fastF range (quadF T .nearest) (fastF rangeB (bigF true .nearest) (fastF rangeS
        (smallF true .nearest) (Ends.endF Ends.coshW true .nearest slow.run) .nearest) .nearest)
        .nearest x := by
  rw [← Fn1.runM_nearest, show slow.run = slow.runM .nearest from (funext slow.runM_nearest).symm]
  exact branchIR_evalM .nearest range (quadIR_evalM T .nearest) _ x
    (branchIR_evalM .nearest rangeB (bigIR_evalM true .nearest) _ x
      (maskBranchIR_evalM .nearest rfl (smallMIR_evalM true .nearest) x
        (Ends.endIR_evalM _ true slow .nearest x)))

/-- The rounding of a kernel value within `b·|Y|` of `Y`, `b` at most `2^-25`, is faithful. -/
private theorem rnd_close {y : Binary64} {Y b : ℝ} (h : Fin64 y ∧ |val y - Y| ≤ b * |Y|)
    (hY : |Y| ≤ 3 / 2 * 2 ^ (126 : ℤ)) (hb : b ≤ 1 / 2 ^ 25) :
    F32.Fin32 (rndM .nearest y) ∧ |F32.val (rndM .nearest y) - Y| ≤ 2 ^ (0 : ℤ) * F32.ulp Y := by
  obtain ⟨fy, ey⟩ := h
  have hY0 := abs_nonneg Y
  have hb1 : b ≤ 1 / 1000 := hb.trans (by norm_num)
  have hy : |val y| ≤ 2 ^ (127 : ℤ) := by
    have h1 := abs_le_of_sub ey
    have h2 := mul_le_mul_of_nonneg_right hb1 hY0
    rw [show (127 : ℤ) = 126 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    linarith only [h1, h2, hY, hY0, zpow_pos (by norm_num : (0 : ℝ) < 2) 126]
  obtain ⟨f, v⟩ := rnd_spec fy hy
  change F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - Y| ≤ _
  refine ⟨f, ?_⟩
  have hu := F32.ulp_ge Y
  rw [zpow_neg] at hu
  norm_num at hu
  rw [zpow_zero, one_mul, v]
  refine F32.faithful (ey.trans ?_)
  have := mul_le_mul_of_nonneg_right hb hY0
  norm_num at this ⊢; linarith only [this, hu]

private theorem cosh_88 {x : ℝ} (hx : |x| < 88) : Real.cosh x ≤ 3 / 2 * 2 ^ (126 : ℤ) := by
  have h2 : Real.exp |x| ≤ 2 ^ (127 : ℤ) := by
    rw [Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_int]
    refine Mathri.Real.two_rpow_le ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]
    have := Real.log_two_gt_d9
    push_cast; linarith only [hx, this]
  have h3 : Real.exp (-|x|) ≤ 1 := by simp
  have h4 : (1 : ℝ) ≤ 2 ^ (126 : ℤ) := by norm_num
  rw [show (127 : ℤ) = 126 + 1 by norm_num, zpow_add_one₀ (by norm_num)] at h2
  rw [← Real.cosh_abs x, Real.cosh_eq]
  linarith only [h2, h3, h4]

/-- From 88 up, and at `±0`, the program is its end. -/
private theorem quad_end (T : List (BitVec 64)) (slow : Fn1) (name : String)
    {x : Binary32} (hx : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 ∨
      0x42b00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    (quadFn T slow name).run x = Ends.endF Ends.coshW true .nearest slow.run x := by
  rw [quadFn_run, fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
    fastF_off rangeB_ok _ _ (by unfold rangeB; dsimp only; omega),
    fastF_off rangeS_ok _ _ (by unfold rangeS; dsimp only; omega)]

/-- **Every finite input** on which `slow` is faithful. -/
private theorem quad_close {T : List (BitVec 64)} (hT : scOK T = true) {slow : Fn1} (name : String)
    {x : Binary32} (hx : F32.Fin32 x) (hlt : Real.cosh (F32.val x) < 2 ^ 128)
    (hs : F32.Fin32 (slow.run x) ∧ |F32.val (slow.run x) - Real.cosh (F32.val x)| ≤
      2 ^ (0 : ℤ) * F32.ulp (Real.cosh (F32.val x))) :
    F32.Fin32 ((quadFn T slow name).run x) ∧
      |F32.val ((quadFn T slow name).run x) - Real.cosh (F32.val x)| ≤
        2 ^ (0 : ℤ) * F32.ulp (Real.cosh (F32.val x)) := by
  have hi := (F32.fin_iff_word x).1 hx
  have size : ∀ {X : ℝ}, |X| < 88 → |Real.cosh X| ≤ 3 / 2 * 2 ^ (126 : ℤ) := fun h => by
    rw [abs_of_pos (Real.cosh_pos _)]; exact cosh_88 h
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x39800000 with h1 | h1
  · rw [quad_end _ _ _ (.inl h1)]
    by_cases h0 : F32.val x = 0
    · rw [Ends.endF_slow _ (by decide) _ _ _ (.inl (F32.word_zero hx h0))]; exact hs
    · have hv := (F32.word_cmp32 hx (c := 0x39800000) (by norm_num)).1 h1
      rw [show F32.wordAbs32 0x39800000 = 1 / 4096 by unfold F32.wordAbs32; norm_num] at hv
      rw [zpow_zero, one_mul]
      refine Mathri.Exp2.isRound_err_ulp_abs (Ends.cosh_tiny true .nearest _ hx h0 h1)
        ((size (hv.trans (by norm_num))).trans ?_)
      rw [F32.maxR, F32.posMax_eq]; norm_num
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3c000000 with h2 | h2
  · rw [quadFn_run, fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
      fastF_off rangeB_ok _ _ (by unfold rangeB; dsimp only; omega), fastF_on rfl rangeS_ok _ _ h1 h2]
    have hv := (range_val hx (by norm_num) (by norm_num) h1 h2).2
    rw [show F32.wordAbs32 0x3c000000 = 1 / 128 by unfold F32.wordAbs32; norm_num] at hv
    exact rnd_close (smallC_spec .nearest hx hv) (size (hv.trans (by norm_num))) (by norm_num)
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3fff0000 with h3 | h3
  · rw [quadFn_run, fastF_on rfl range_ok _ _ h2 h3]
    obtain ⟨hlo, hhi⟩ := range_val hx (by norm_num) (by norm_num) h2 h3
    rw [show F32.wordAbs32 0x3c000000 = 1 / 128 by unfold F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 0x3fff0000 = 255 / 128 by unfold F32.wordAbs32; norm_num] at hhi
    have h := quadC_spec hT hx hlo hhi
    exact rnd_close (b := 1 / 2 ^ 26) ⟨h.1, h.2.trans (le_of_eq (by rw [abs_of_pos (Real.cosh_pos _)]))⟩
      (size (hhi.trans (by norm_num))) (by norm_num)
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x42b00000 with h4 | h4
  · rw [quadFn_run, fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
      fastF_on rfl rangeB_ok _ _ h3 h4]
    obtain ⟨hlo, hhi⟩ := range_val hx (by norm_num) (by norm_num) h3 h4
    rw [show F32.wordAbs32 0x3fff0000 = 255 / 128 by unfold F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 0x42b00000 = 88 by unfold F32.wordAbs32; norm_num] at hhi
    have hb := bigF_spec true .nearest hx hlo hhi
    unfold hypR at hb
    simp only [ite_true] at hb
    exact rnd_close hb (size hhi) (by norm_num)
  rw [quad_end _ _ _ (.inr h4)]
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x42b2d4fd with h5 | h5
  · rw [Ends.endF_gap _ (by decide) _ _ _ (show 0x42b00000 ≤ _ from h4) h5]; exact hs
  · exact absurd hlt (not_lt.2 (Ends.cosh_bigI .nearest slow.run h5 (by omega)).1)

/-- On `±∞` and NaN the program is `slow`. -/
private theorem quad_off (T : List (BitVec 64)) (slow : Fn1) (name : String)
    {x : Binary32} (hx : 0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    (quadFn T slow name).run x = slow.run x := by
  rw [quad_end _ _ _ (.inr (by omega))]
  exact Ends.endF_slow _ (by decide) _ _ _ (.inr hx)

private theorem quad_nan (T : List (BitVec 64)) (slow : Fn1) (name : String)
    {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    (quadFn T slow name).run x = slow.run x := by
  refine quad_off T slow name ?_
  by_contra h
  exact F32.nan_not_fin hx (F32.fin_of_magword (by omega))

/-- `cosh x ≥ 2^128` lies past the word of 88. -/
private theorem big_off {x : Binary32} (hx : F32.Fin32 x) (h : 2 ^ 128 ≤ Real.cosh (F32.val x)) :
    0x42b00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  by_contra hc
  have h1 := (F32.word_cmp32 hx (c := 0x42b00000) (by norm_num)).1 (not_le.1 hc)
  rw [show F32.wordAbs32 0x42b00000 = 88 by unfold F32.wordAbs32; norm_num] at h1
  have h2 := cosh_88 h1
  norm_num at h h2; linarith only [h, h2]

/-- **`coshf` is faithful**, given a faithful `slow`. -/
theorem coshQuadFn_spec {T : List (BitVec 64)} (hT : scOK T = true) {slow : Fn1}
    (hs : CoshSpec32 slow.run 0) (name : String) : CoshSpec32 (quadFn T slow name).run 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact quad_close hT name hx h (h1 x hx h)
  · have hn := big_off hx h
    have hi := (F32.fin_iff_word x).1 hx
    rw [quad_end _ _ _ (.inr hn)]
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x42b2d4fd with h5 | h5
    · rw [Ends.endF_gap _ (by decide) _ _ _ (show 0x42b00000 ≤ _ from hn) h5]; exact h2 x hx h
    · exact (Ends.cosh_bigI .nearest slow.run h5 (by omega)).2
  · rw [quad_nan _ _ _ hx]; exact h3 x hx
  · rw [quad_off _ _ _ (by decide)]; exact h4
  · rw [quad_off _ _ _ (by decide)]; exact h5

end Mathri.Sinh.Tab
