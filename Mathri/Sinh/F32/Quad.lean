/-
A short binary64 kernel of `sinhf` and `coshf` on the table and the reduction of the `_cr` programs
(`Mathri.Sinh.Tab.hypF`), in round-to-nearest: for `2^-7 ≤ |x| < 255/128`,

    x = k/128 + r,  |r| ≤ 1/256;  A, B = sinh, cosh of k/128 (`coshf`: exchanged)
    y = fma(r, fma(A, r/2, B), A)                                    A·(1 + r²/2) + B·r

Without the term `B·r³/6` it is within `2^-26·|Y|` of `Y` for `coshf`, which makes it faithful
(`coshQuadFn_spec`), and within `22·2^-24·|Y|` for `sinhf` (`sinhQuadFn_spec`). Above, up to 88, the
programs run the second path of `_cr`, `±(E/2 ∓ 1/(2E))`; elsewhere `slow`. No axiom.
-/
module

public import Mathri.Promise.Far
public import Mathri.Sinh.F32.CR.TabSpec
public import Mathri.Sinh.Spec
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
noncomputable def quadF (T : List (BitVec 64)) (cosh : Bool) (m : Mode) (x : Binary32) : Binary64 :=
  let s := redS m 7 x
  quadY m (scRd T (if cosh then 1 else 0) s) (scRd T (if cosh then 0 else 1) s) (extM m (redR m 7 x))

/-- Its MathriIR, in the context `[ux, x]`. -/
def quadIR (T : List (BitVec 64)) (cosh : Bool) : Exp [.u32, .f32] .f64 :=
  .let_ (.add (v# 1) (.f32 (FastM.wBig 7)))
  (.let_ (.ext (.sub (v# 2) (.sub (v# 0) (.f32 (FastM.wBig 7)))))
  (.let_ (scIR T (if cosh then 1 else 0) (v# 1))
  (.let_ (scIR T (if cosh then 0 else 1) (v# 2))
    (.fma64 (v# 2) (.fma64 (v# 1) (.mul64 (v# 2) (.f64 wHalf)) (v# 0)) (v# 1)))))

theorem quadIR_evalM (T : List (BitVec 64)) (cosh : Bool) (m : Mode) (ux : BitVec 32)
    (x : Binary32) :
    (quadIR T cosh).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      quadF T cosh m x := (rfl)

/-- The function. -/
def quadFn (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) : Fn1 :=
  ⟨name, .let_ (.bits (v# 0)) (branchIR range (quadIR T cosh) (branchIR rangeB (bigIR cosh)
    (slow.far (slow.name.drop 7).toString (v# 1))))⟩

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
    Fin64 (quadF T true .nearest x) ∧ |val (quadF T true .nearest x) - Real.cosh (F32.val x)| ≤
      1 / 2 ^ 26 * Real.cosh (F32.val x) := by
  obtain ⟨fr, hr, fS, fC, eS, eC, sg, cg, hsc, c2, -, -, t3⟩ := quad_red hT hx hlo hhi
  unfold quadF
  simp only [ite_true]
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

/-- **`sinhf`**: within `22·2^-24·|sinh x|`. -/
theorem quadS_spec {T : List (BitVec 64)} (hT : scOK T = true) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 128 ≤ |F32.val x|) (hhi : |F32.val x| < 255 / 128) :
    Fin64 (quadF T false .nearest x) ∧ |val (quadF T false .nearest x) - Real.sinh (F32.val x)| ≤
      24 / 2 ^ 24 * |Real.sinh (F32.val x)| := by
  obtain ⟨fr, hr, fS, fC, eS, eC, sg, cg, hsc, c2, t1, t2, -⟩ := quad_red hT hx hlo hhi
  unfold quadF
  simp only [Bool.false_eq_true, ite_false]
  set r := val (extM .nearest (redR .nearest 7 x))
  set t := F32.val x - r
  have hc0 := Real.cosh_pos t
  have hs0 : 1 / 128 ≤ Real.sinh |F32.val x| := hlo.trans ((Real.self_le_sinh_iff).2 (abs_nonneg _))
  obtain ⟨fy, ey⟩ := quadY_spec (D := 21 / 10 * Real.sinh |F32.val x|) fS fC fr
    (by linarith only [sg, hsc, c2]) (by linarith only [cg, c2]) hr eS eC (by linarith only [sg, t1, hs0])
    (by linarith only [cg, t2, hs0]) (by linarith only [hs0]) (by linarith only [t1, hs0])
  rw [← Real.sinh_add, show t + r = F32.val x by ring] at ey
  refine ⟨fy, ey.trans ?_⟩
  rw [abs_of_pos hc0, Real.abs_sinh]
  have h1 := cube hr hc0.le
  have h2 := mul_le_mul_of_nonneg_left hr hc0.le
  norm_num at h1 h2 ⊢; linarith only [h1, h2, t2, hs0]

/-! ## The functions -/

private theorem range_ok : range.ok := by unfold Range.ok range; norm_num
private theorem rangeB_ok : rangeB.ok := by unfold Range.ok rangeB; norm_num

private theorem quadFn_run (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String)
    (x : Binary32) : (quadFn T cosh slow name).run x =
      fastF range (quadF T cosh .nearest) (fastF rangeB (bigF cosh .nearest) slow.run .nearest)
        .nearest x := by
  rw [← Fn1.runM_nearest, show slow.run = slow.runM .nearest from (funext slow.runM_nearest).symm]
  exact fast2Fn_runM .nearest range rangeB (quadIR_evalM T cosh .nearest)
    (bigIR_evalM cosh .nearest) slow name x

/-- The rounding of a kernel value within `b·|Y|` of `Y`, `b` at most `2^(p-1)·2^-24`. -/
private theorem rnd_close {y : Binary64} {Y b : ℝ} {p : ℕ} (h : Fin64 y ∧ |val y - Y| ≤ b * |Y|)
    (hYl : 1 / 1000 ≤ |Y|) (hY : |Y| ≤ 3 / 2 * 2 ^ (126 : ℤ)) (hb1 : b ≤ 1 / 1000)
    (hb : b ≤ 1 / 2 ^ 25 ∨ b ≤ 24 / 2 ^ 24 ∧ 5 ≤ p) :
    F32.Fin32 (rndM .nearest y) ∧ |F32.val (rndM .nearest y) - Y| ≤ 2 ^ (p : ℤ) * F32.ulp Y := by
  obtain ⟨fy, ey⟩ := h
  have hY0 := abs_nonneg Y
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
  have hu0 : 0 ≤ F32.ulp Y := (by positivity : (0 : ℝ) ≤ (2 ^ (24 : ℤ))⁻¹ * |Y|).trans hu
  norm_num at hu
  rcases hb with hb | ⟨hb, hp⟩
  · have h3 : |F32.val (rndF y) - Y| ≤ F32.ulp Y := by
      rw [v]
      refine F32.faithful (ey.trans ?_)
      have := mul_le_mul_of_nonneg_right hb hY0
      norm_num at this ⊢; linarith only [this, hu]
    have h4 : (1 : ℝ) ≤ 2 ^ (p : ℤ) := one_le_zpow₀ (by norm_num) (by positivity)
    have := mul_le_mul_of_nonneg_right h4 hu0
    linarith only [this, h3]
  · have h3 : (32 : ℝ) ≤ 2 ^ (p : ℤ) := by
      have : (2 : ℝ) ^ (5 : ℤ) ≤ 2 ^ (p : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hp)
      norm_num at this ⊢; exact this
    have h4 := mul_le_mul_of_nonneg_right h3 hu0
    have e1 := F32.round_err (val y)
    rw [← v] at e1
    have h5 := mul_le_mul_of_nonneg_right hb hY0
    have h6 := abs_le_of_sub ey
    have h7 := abs_add_le (F32.val (rndF y) - val y) (val y - Y)
    rw [sub_add_sub_cancel] at h7
    unfold F32.u F32.η at e1
    norm_num at e1 h4 h5 hYl ⊢; linarith only [e1, h4, h5, h6, h7, hYl, hu, ey, hY0]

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

private theorem hypR_size (cosh : Bool) {x : ℝ} (h1 : 1 / 128 ≤ |x|) (h2 : |x| < 88) :
    1 / 1000 ≤ |hypR cosh x| ∧ |hypR cosh x| ≤ 3 / 2 * 2 ^ (126 : ℤ) := by
  have hc := cosh_88 h2
  cases cosh with
  | false =>
    simp only [hypR, Bool.false_eq_true, ite_false]
    rw [Real.abs_sinh]
    refine ⟨(le_trans (by norm_num) h1).trans (Real.self_le_sinh_iff.2 (abs_nonneg x)), ?_⟩
    rw [← Real.cosh_abs x] at hc
    exact (Real.sinh_lt_cosh _).le.trans hc
  | true =>
    simp only [hypR, ite_true]
    rw [abs_of_pos (Real.cosh_pos x)]
    exact ⟨le_trans (by norm_num) (Real.one_le_cosh x), hc⟩

/-- **Every finite input** on which `slow` is within `2^p` ulp. -/
private theorem quad_close {T : List (BitVec 64)} (hT : scOK T = true) {cosh : Bool} {p : ℕ}
    (hp : cosh = true ∨ 5 ≤ p) {slow : Fn1} (name : String) {x : Binary32} (hx : F32.Fin32 x)
    (hs : F32.Fin32 (slow.run x) ∧ |F32.val (slow.run x) - hypR cosh (F32.val x)| ≤
      2 ^ (p : ℤ) * F32.ulp (hypR cosh (F32.val x))) :
    F32.Fin32 ((quadFn T cosh slow name).run x) ∧
      |F32.val ((quadFn T cosh slow name).run x) - hypR cosh (F32.val x)| ≤
        2 ^ (p : ℤ) * F32.ulp (hypR cosh (F32.val x)) := by
  rw [quadFn_run]
  let P : Binary32 → Binary32 → Prop := fun z y =>
    z = x → F32.Fin32 y ∧ |F32.val y - hypR cosh (F32.val x)| ≤
      2 ^ (p : ℤ) * F32.ulp (hypR cosh (F32.val x))
  refine fastF_spec range_ok (P := P) (fun z => ?_) (fun z hz _ hlo hhi e => ?_) x rfl
  · refine fastF_spec rangeB_ok (P := P) (fun z e => by rw [e]; exact hs)
      (fun z hz _ hlo hhi e => ?_) z
    subst e
    rw [show F32.wordAbs32 rangeB.lo = 255 / 128 by unfold rangeB F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 rangeB.hi = 88 by unfold rangeB F32.wordAbs32; norm_num] at hhi
    obtain ⟨y1, y2⟩ := hypR_size cosh (le_trans (by norm_num) hlo) hhi
    exact rnd_close (bigF_spec cosh .nearest hz hlo hhi) y1 y2 (by norm_num) (.inl (by norm_num))
  · subst e
    rw [show F32.wordAbs32 range.lo = 1 / 128 by unfold range F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 range.hi = 255 / 128 by unfold range F32.wordAbs32; norm_num] at hhi
    obtain ⟨y1, y2⟩ := hypR_size cosh hlo (hhi.trans (by norm_num))
    cases cosh with
    | true =>
      have h := quadC_spec hT hz hlo hhi
      refine rnd_close (b := 1 / 2 ^ 26) ⟨h.1, h.2.trans (le_of_eq ?_)⟩ y1 y2 (by norm_num)
        (.inl (by norm_num))
      simp only [hypR, ite_true]
      rw [abs_of_pos (Real.cosh_pos _)]
    | false =>
      exact rnd_close (quadS_spec hT hz hlo hhi) y1 y2 (by norm_num)
        (.inr ⟨le_rfl, hp.resolve_left (by simp)⟩)

/-- Outside both fast paths the program is `slow`. -/
private theorem quad_off (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String)
    {x : Binary32} (hx : ¬ (0x3c000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000)) :
    (quadFn T cosh slow name).run x = slow.run x := by
  rw [quadFn_run, fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
    fastF_off rangeB_ok _ _ (by unfold rangeB; dsimp only; omega)]

private theorem quad_nan (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String)
    {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    (quadFn T cosh slow name).run x = slow.run x := by
  rw [quadFn_run, fastF_nan range_ok _ _ hx, fastF_nan rangeB_ok _ _ hx]

/-- `|x| < 88` below the overflow threshold's words. -/
private theorem big_off {x : Binary32} (hx : F32.Fin32 x) (h : 2 ^ 128 ≤ Real.cosh (F32.val x)) :
    ¬ (0x3c000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000) := by
  intro hc
  have h1 := (F32.word_cmp32 hx (c := 0x42b00000) (by norm_num)).1 hc.2
  rw [show F32.wordAbs32 0x42b00000 = 88 by unfold F32.wordAbs32; norm_num] at h1
  have h2 := cosh_88 h1
  norm_num at h h2; linarith only [h, h2]

/-- **`coshf` is faithful**, given a faithful `slow`. -/
theorem coshQuadFn_spec {T : List (BitVec 64)} (hT : scOK T = true) {slow : Fn1}
    (hs : CoshSpec32 slow.run 0) (name : String) : CoshSpec32 (quadFn T true slow name).run 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact quad_close (cosh := true) (p := 0) hT (.inl rfl) name hx (h1 x hx h)
  · rw [quad_off _ _ _ _ (big_off hx h)]; exact h2 x hx h
  · rw [quad_nan _ _ _ _ hx]; exact h3 x hx
  · rw [quad_off _ _ _ _ (by decide)]; exact h4
  · rw [quad_off _ _ _ _ (by decide)]; exact h5

/-- **`sinhf` is within 32 ulp**, given a faithful `slow`. -/
theorem sinhQuadFn_spec {T : List (BitVec 64)} (hT : scOK T = true) {slow : Fn1}
    (hs : SinhSpec32 slow.run 0) (name : String) : SinhSpec32 (quadFn T false slow name).run 5 := by
  obtain ⟨h1, h2, h2', h3, h4, h5, h6⟩ := hs
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h => ?_⟩
  · obtain ⟨f, e⟩ := h1 x hx h
    exact quad_close (cosh := false) (p := 5) hT (.inr le_rfl) name hx
      ⟨f, e.trans (by
        change _ ≤ 2 ^ ((5 : ℕ) : ℤ) * F32.ulp (Real.sinh (F32.val x))
        have := (by positivity : (0 : ℝ) ≤ 2 ^ (-24 : ℤ) * |Real.sinh (F32.val x)|).trans (F32.ulp_ge _)
        norm_num; linarith only [this])⟩
  · rw [quad_off _ _ _ _ (big_off hx (h.trans (Real.sinh_lt_cosh _).le))]; exact h2 x hx h
  · rw [quad_off _ _ _ _ (big_off hx (by
      have h' : (2 : ℝ) ^ 128 ≤ Real.sinh (-F32.val x) := by rw [Real.sinh_neg]; linarith only [h]
      rw [← Real.cosh_neg]; exact h'.trans (Real.sinh_lt_cosh _).le))]
    exact h2' x hx h
  · rw [quad_off _ _ _ _ (by decide)]; exact h3
  · rw [quad_off _ _ _ _ (by decide)]; exact h4
  · rw [quad_nan _ _ _ _ hx]; exact h5 x hx
  · rw [quad_off _ _ _ _ (by rw [F32.word_zero hx h]; decide)]; exact h6 x hx h

end Mathri.Sinh.Tab
