/-
`mathri_cathetus_p0` outside round-to-nearest with FMA (`Mathri.TryMode`), with no change of mode and no division:
for `|y| < |x|`,

* `|x|` alone when its word is at least `28·2^52` above that of `|y|`;
* otherwise, for `|x|` in `[2^-300, 2^300)`, the root of `(a − b)(a + b)` by the ending of `Mathri.F64.ModeRoot`
  (`caKer`), within an ulp in every directed mode.

The other inputs return NaN to request the fallback.
-/
module

public import Mathri.Special.Cathetus.F64.P0.Gen
public import Mathri.Special.Cathetus.Promise
public import Mathri.F64.ModeRoot
public import Mathri.Promise.Try
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Special.Cathetus.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Hypot (IsInf64)
open Mathri.Hypot.F64 (wAbs)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The kernel -/

/-- The root of `a² − b²`, for `0 < b < a` in the kernel's range. -/
noncomputable def caKer (m : Mode) (a b : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.sub a b m
  let sl := ExecFloat.Binary.sub (ExecFloat.Binary.sub a s m) b m
  let t := ExecFloat.Binary.add a b m
  let tl := ExecFloat.Binary.sub b (ExecFloat.Binary.sub t a m) m
  let p := ExecFloat.Binary.mul s t m
  let E := ExecFloat.Binary.fma sl t (ExecFloat.Binary.fma s tl (ExecFloat.Binary.fma s t (-p) m) m) m
  rootFix m p E

/-- Zero, or at least `2^k`. -/
private def Low (k : ℤ) (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ k ≤ |x|

private theorem Low.weaken {k l : ℤ} {x : ℝ} (h : Low k x) (hl : l ≤ k) : Low l x :=
  h.imp id fun h => (zpow_le_zpow_right₀ (by norm_num) hl).trans h

private theorem Low.rel (m : Mode) {k : ℤ} (hk : -1022 ≤ k) {x : ℝ} (h : Low k x) :
    |Model.roundAt fmt x m - x| ≤ 1 / 2 ^ 52 * |x| := relM m (h.weaken hk)

/-- A value near one in `Low k`. -/
private theorem Low.near {k : ℤ} {x y : ℝ} (h : Low k x) (e : |y - x| ≤ 1 / 2 ^ 52 * |x|) : Low (k - 1) y := by
  rcases h with rfl | h
  · left; simpa using e
  · right
    have a := abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm x y] at a
    have : (2 : ℝ) ^ (k - 1) = 2 ^ k / 2 := by rw [zpow_sub₀ (by norm_num), zpow_one]
    rw [this]; linarith only [a, e, h, abs_nonneg x]

private theorem Low.mul {k l : ℤ} {x y : ℝ} (hx : Low k x) (hy : Low l y) : Low (k + l) (x * y) := by
  rcases hx with rfl | hx
  · left; simp
  rcases hy with rfl | hy
  · left; simp
  · right; rw [abs_mul, zpow_add₀ (by norm_num)]
    exact mul_le_mul hx hy (two_zpow_pos _).le (abs_nonneg _)

/-- A sum of two values of one sign. -/
private theorem Low.add {k : ℤ} {σ x y : ℝ} (hσ : ∀ z, |σ * z| = |z|) (hx : Low k x) (hy : Low k y)
    (sx : 0 ≤ σ * x) (sy : 0 ≤ σ * y) : Low k (x + y) := by
  have e : |x + y| = |x| + |y| := by
    rw [← hσ (x + y), ← hσ x, ← hσ y, mul_add, abs_of_nonneg sx, abs_of_nonneg sy, abs_of_nonneg (add_nonneg sx sy)]
  rcases hx with rfl | hx
  · rw [zero_add]; exact hy
  · right; rw [e]; exact hx.trans (le_add_of_nonneg_right (abs_nonneg _))

/-- A value near one of a sign has it. -/
private theorem sign_near {σ x y : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 ≤ σ * x) (e : |y - x| ≤ 1 / 2 ^ 52 * |x|) :
    0 ≤ σ * y := by
  obtain ⟨e1, e2⟩ := abs_le.1 e
  rcases hσ with rfl | rfl
  · rw [abs_of_nonneg (show 0 ≤ x by linarith only [h])] at e1; linarith only [e1, h]
  · rw [abs_of_nonpos (show x ≤ 0 by linarith only [h])] at e2; linarith only [e2, h]

/-- The errors of the three terms, of one sign, and of their sums; `F` is the product of the two errors, which is
left out. -/
private theorem sum_rel {σ A B C A' B' C' x y F : ℝ} (hσ : ∀ z, |σ * z| = |z|) (sA : 0 ≤ σ * A) (sB : 0 ≤ σ * B)
    (sC : 0 ≤ σ * C) (eA : |A' - A| ≤ 1 / 2 ^ 52 * |A|) (eB : |B' - B| ≤ 1 / 2 ^ 52 * |B|)
    (eC : |C' - C| ≤ 1 / 2 ^ 52 * |C|) (ex : |x - (B' + A')| ≤ 1 / 2 ^ 52 * |B' + A'|)
    (ey : |y - (C' + x)| ≤ 1 / 2 ^ 52 * |C' + x|) (hF : |F| ≤ 1 / 2 ^ 50 * |B|) :
    |y - (A + B + C + F)| ≤ 1 / 2 ^ 40 * |A + B + C + F| ∧ 0 ≤ σ * (A + B + C + F) ∧
      |A + B + C + F| ≤ (1 + 1 / 2 ^ 50) * (|A| + |B| + |C|) := by
  have e : |A + B + C| = |A| + |B| + |C| := by
    rw [← hσ (A + B + C), ← hσ A, ← hσ B, ← hσ C, abs_of_nonneg sA, abs_of_nonneg sB, abs_of_nonneg sC, mul_add,
      mul_add, abs_of_nonneg (add_nonneg (add_nonneg sA sB) sC)]
  have a0 := abs_nonneg A
  have b0 := abs_nonneg B
  have c0 := abs_nonneg C
  have f1 := abs_add_le (A + B + C) F
  have f2 : |A + B + C| ≤ |A + B + C + F| + |F| := by
    have := abs_sub (A + B + C + F) F; rwa [add_sub_cancel_right] at this
  have g1 : |B' + A'| ≤ 2 * (|A| + |B|) := by
    have h := abs_add_le B' A'
    have h1 := abs_le_of_sub eA
    have h2 := abs_le_of_sub eB
    linarith only [h, h1, h2, a0, b0]
  have g2 : |C' + x| ≤ 4 * (|A| + |B| + |C|) := by
    have h := abs_add_le C' x
    have h1 := abs_le_of_sub ex
    have h2 := abs_le_of_sub eC
    linarith only [h, h1, h2, g1, a0, b0, c0]
  refine ⟨?_, ?_, ?_⟩
  · have k : y - (A + B + C + F) =
        ((y - (C' + x)) + (x - (B' + A'))) + (((A' - A) + (B' - B)) + ((C' - C) - F)) := by ring
    have h1 := abs_add_le ((y - (C' + x)) + (x - (B' + A'))) (((A' - A) + (B' - B)) + ((C' - C) - F))
    have h2 := abs_add_le (y - (C' + x)) (x - (B' + A'))
    have h3 := abs_add_le ((A' - A) + (B' - B)) ((C' - C) - F)
    have h4 := abs_add_le (A' - A) (B' - B)
    have h5 := abs_sub (C' - C) F
    rw [k]
    rw [e] at f2
    linarith only [h1, h2, h3, h4, h5, f2, g1, g2, eA, eB, eC, ex, ey, hF, a0, b0, c0]
  · have h1 := neg_abs_le (σ * F)
    rw [hσ] at h1
    have h2 : |A| + |B| + |C| = σ * A + σ * B + σ * C := by
      rw [← hσ A, ← hσ B, ← hσ C, abs_of_nonneg sA, abs_of_nonneg sB, abs_of_nonneg sC]
    have h3 : σ * (A + B + C + F) = σ * A + σ * B + σ * C + σ * F := by ring
    rw [h3, ← h2]; linarith only [h1, hF, a0, b0, c0]
  · rw [e] at f1; linarith only [f1, hF, a0, b0, c0]

/-- **The kernel in a directed mode**: within an ulp of `√(a² − b²)`. -/
theorem caKer_spec {m : Mode} (hm : Directed m) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : (2 : ℝ) ^ (-300 : ℤ) ≤ val a) (ha1 : val a ≤ 2 ^ (300 : ℤ)) (hb0 : val a / 2 ^ 29 ≤ val b)
    (hb1 : val b < val a) :
    Fin64 (caKer m a b) ∧ |val (caKer m a b) - cath (val a) (val b)| ≤ ulp (cath (val a) (val b)) := by
  have ga : OnGrid (val a) := onGrid_val fa
  have gb : OnGrid (val b) := onGrid_val fb
  obtain ⟨A, hA⟩ : ∃ A, A = val a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = val b := ⟨_, rfl⟩
  rw [← hA] at ha0 ha1 hb0 hb1 ga ⊢
  rw [← hB] at hb0 hb1 gb ⊢
  have a0 : 0 < A := (two_zpow_pos _).trans_le ha0
  have hb3 : (2 : ℝ) ^ (-329 : ℤ) ≤ B := by
    refine le_trans ?_ hb0
    rw [le_div_iff₀ (by positivity), show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact ha0
  have b0 : 0 < B := (two_zpow_pos _).trans_le hb3
  have hσ := side_cases m
  have sab : ∀ z : ℝ, |-side m * z| = |z| := fun z => by rcases hσ with e | e <;> rw [e] <;> simp
  have hσ' : -side m = 1 ∨ -side m = -1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  -- ranges: `T` bounds everything
  have big : 16 * (2 : ℝ) ^ (1010 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hAT : A ≤ (2 : ℝ) ^ (1010 : ℤ) := ha1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hAAT : 16 * (A * A) ≤ (2 : ℝ) ^ (1010 : ℤ) := by
    have h1 := mul_le_mul ha1 ha1 a0.le (two_zpow_pos _).le
    rw [← zpow_add₀ (by norm_num)] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  generalize hT : (2 : ℝ) ^ (1010 : ℤ) = T at big hAT hAAT
  have mA := (mulOf_of_le ga (E := -329) (by
    rw [abs_of_pos a0]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ha0))
  have mB := mulOf_of_le gb (E := -329) (by rw [abs_of_pos b0]; exact hb3)
  have nA : (2 : ℝ) ^ (-1000 : ℤ) ≤ |A| := by
    rw [abs_of_pos a0]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ha0
  have g381 : OnGrid ((2 : ℝ) ^ (-381 : ℤ)) := by simpa using onGrid_of_int 1 (-381) (by norm_num) (by norm_num)
  -- the difference
  have d0 : 0 < A - B := sub_pos.2 hb1
  have d1 : (2 : ℝ) ^ (-381 : ℤ) ≤ A - B := by
    have := (mA.sub mB).zero_or
    rw [abs_of_pos d0] at this
    exact this.resolve_left d0.ne'
  obtain ⟨fs, vs⟩ := subM_spec m fa fb (by rw [← hA, ← hB, abs_of_pos d0]; linarith only [hAT, big, b0, a0])
  have es := relM_sub m ga gb
  have ss := side_round hm d0.le
  have s1 := Model.roundAt_mono fmt d1 m
  have gs := f2s_first_onGrid m ga (onGrid_neg gb)
    (by rw [abs_neg, abs_of_pos b0, abs_of_pos a0]; exact hb1.le) nA
  rw [← sub_eq_add_neg] at gs
  rw [roundAtM_of_onGrid m g381] at s1
  rw [← hA, ← hB] at vs
  rw [← vs] at es ss s1 gs
  rw [abs_of_pos d0] at es
  -- the sum
  have t0 : 0 < A + B := add_pos a0 b0
  obtain ⟨ft, vt⟩ := addM_spec m fa fb (by rw [← hA, ← hB, abs_of_pos t0]; linarith only [hAT, big, hb1, a0])
  have et := relM_add m ga gb
  have st := side_round hm t0.le
  have t1 := Model.roundAt_mono fmt (show A ≤ A + B by linarith only [b0]) m
  have gt := onGrid_neg (f2s_first_onGrid m ga gb (by rw [abs_of_pos b0, abs_of_pos a0]; exact hb1.le) nA)
  rw [neg_sub] at gt
  rw [roundAtM_of_onGrid m ga] at t1
  rw [← hA, ← hB] at vt
  rw [← vt] at et st t1 gt
  rw [abs_of_pos t0] at et
  unfold caKer
  dsimp only
  set s := ExecFloat.Binary.sub a b m with hsd
  set t := ExecFloat.Binary.add a b m with htd
  have gs' := onGrid_val fs
  have gt' := onGrid_val ft
  clear_value s t
  obtain ⟨es1, es2⟩ := abs_le.1 es
  obtain ⟨et1, et2⟩ := abs_le.1 et
  have s0 : 0 < val s := (two_zpow_pos _).trans_le s1
  have t2 : 0 < val t := a0.trans_le t1
  have s2 : val s ≤ 2 * A := by linarith only [es2, b0, a0, d0]
  have t3 : val t ≤ 3 * A := by linarith only [et2, hb1, a0]
  -- the error of the difference
  obtain ⟨fx, vx⟩ := subM_spec m fa fs (by
    rw [← hA, abs_le]; constructor <;> linarith only [s2, s0, hAT, big, a0])
  rw [← hA, roundAtM_of_onGrid m gs] at vx
  set x := ExecFloat.Binary.sub a s m
  clear_value x
  have hx : val x - B = A - B - val s := by rw [vx]; ring
  obtain ⟨fsl, vsl⟩ := subM_spec m fx fb (by
    rw [← hB, hx, abs_le]; constructor <;> linarith only [s2, s0, hAT, big, a0, b0, hb1])
  have esl := relM_sub m (onGrid_val fx) gb
  rw [← hB] at vsl
  rw [← vsl, hx] at esl
  set sl := ExecFloat.Binary.sub x b m
  clear_value sl
  -- that of the sum
  obtain ⟨fy, vy⟩ := subM_spec m ft fa (by
    rw [← hA, abs_le]; constructor <;> linarith only [t3, t2, hAT, big, a0])
  rw [← hA, roundAtM_of_onGrid m gt] at vy
  set y := ExecFloat.Binary.sub t a m
  clear_value y
  have hy : B - val y = A + B - val t := by rw [vy]; ring
  obtain ⟨ftl, vtl⟩ := subM_spec m fb fy (by
    rw [← hB, hy, abs_le]; constructor <;> linarith only [t3, t2, hAT, big, a0, b0, hb1])
  have etl := relM_sub m gb (onGrid_val fy)
  rw [← hB] at vtl
  rw [← vtl, hy] at etl
  set tl := ExecFloat.Binary.sub b y m
  clear_value tl
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = A - B - val s := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A + B - val t := ⟨_, rfl⟩
  rw [← hσ1] at esl
  rw [← hτ] at etl
  have bσ : |σ1| ≤ 1 / 2 ^ 52 * (A - B) := by rw [hσ1, abs_sub_comm]; exact es
  have bτ : |τ| ≤ 1 / 2 ^ 52 * (A + B) := by rw [hτ, abs_sub_comm]; exact et
  have sσ : 0 ≤ -side m * σ1 := by rw [hσ1]; linarith only [ss]
  have sτ : 0 ≤ -side m * τ := by rw [hτ]; linarith only [st]
  have mS := mulOf_of_le gs' (E := -381) (by rw [abs_of_pos s0]; exact s1)
  have mT := mulOf_of_le gt' (E := -329) (by
    rw [abs_of_pos t2]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (ha0.trans t1))
  have lσ : Low (-433) σ1 := by
    rw [hσ1]; exact (((mA.sub mB).weaken (by norm_num)).sub (mS.weaken (by norm_num))).zero_or
  have lτ : Low (-433) τ := by
    rw [hτ]; exact (((mA.add mB).weaken (by norm_num)).sub (mT.weaken (by norm_num))).zero_or
  have lsl := lσ.near esl
  have ltl := lτ.near etl
  have lS : Low (-381) (val s) := .inr (by rw [abs_of_pos s0]; exact s1)
  have lT : Low (-329) (val t) := .inr (by
    rw [abs_of_pos t2]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (ha0.trans t1))
  -- the product
  have st0 : 0 < val s * val t := mul_pos s0 t2
  have st1 : val s * val t ≤ 6 * (A * A) := by
    have := mul_le_mul s2 t3 t2.le (by linarith only [a0]); linarith only [this]
  obtain ⟨fp, vp⟩ := mulM_spec m fs ft (by
    rw [abs_of_pos st0]; linarith only [st1, hAAT, big, mul_pos a0 a0])
  have ep := (lS.mul lT).rel m (by norm_num)
  have sp := side_round hm st0.le
  have g681 : OnGrid ((2 : ℝ) ^ (-681 : ℤ)) := by simpa using onGrid_of_int 1 (-681) (by norm_num) (by norm_num)
  have p681 : (2 : ℝ) ^ (-681 : ℤ) ≤ val s * val t := by
    have := mul_le_mul s1 (ha0.trans t1) (two_zpow_pos _).le s0.le
    rwa [← zpow_add₀ (by norm_num)] at this
  have p1 := Model.roundAt_mono fmt p681 m
  rw [roundAtM_of_onGrid m g681] at p1
  rw [← vp] at ep sp p1
  rw [abs_of_pos st0] at ep
  set p := ExecFloat.Binary.mul s t m
  have gp := onGrid_val fp
  clear_value p
  obtain ⟨ep1, ep2⟩ := abs_le.1 ep
  have p0 : 0 < val p := (two_zpow_pos _).trans_le p1
  have AA0 := mul_pos a0 a0
  -- its error
  obtain ⟨fe, ve⟩ := fmaM_val m fs ft (neg_fin fp) (by
    rw [val_neg fp, abs_le]; constructor <;> linarith only [ep1, ep2, st0, st1, hAAT, big, AA0])
  rw [val_neg fp, ← sub_eq_add_neg] at ve
  have mP := mulOf_of_le gp (E := -681) (by rw [abs_of_pos p0]; exact p1)
  have lA : Low (-814) (val s * val t - val p) :=
    (((mS.mul mT).weaken (by norm_num)).sub (mP.weaken (by norm_num))).zero_or
  have eA := lA.rel m (by norm_num)
  rw [← ve] at eA
  have sA : 0 ≤ -side m * (val s * val t - val p) := by linarith only [sp]
  have lA' := lA.near eA
  have sA' := sign_near hσ' sA eA
  set e0 := ExecFloat.Binary.fma s t (-p) m
  clear_value e0
  have bA : |val s * val t - val p| ≤ 1 / 2 ^ 52 * (val s * val t) := by rw [abs_sub_comm]; exact ep
  have be0 : |val e0| ≤ A * A := by
    have := abs_le_of_sub eA; linarith only [this, bA, st1, AA0]
  -- `s·tl`
  have eB : |val s * val tl - val s * τ| ≤ 1 / 2 ^ 52 * |val s * τ| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos s0]
    have := mul_le_mul_of_nonneg_left etl s0.le; linarith only [this]
  have sB : 0 ≤ -side m * (val s * τ) := by
    have := mul_nonneg s0.le sτ; linarith only [this]
  have bB : |val s * τ| ≤ 1 / 2 ^ 52 * (val s * (A + B)) := by
    rw [abs_mul, abs_of_pos s0]
    have := mul_le_mul_of_nonneg_left bτ s0.le; linarith only [this]
  have sAB : val s * (A + B) ≤ (1 + 1 / 2 ^ 51) * (val s * val t) := by
    have := mul_le_mul_of_nonneg_left (show A + B ≤ (1 + 1 / 2 ^ 51) * val t by
      linarith only [et1, t0]) s0.le
    linarith only [this]
  have sB' := sign_near hσ' sB eB
  have lB' : Low (-816) (val s * val tl) := (lS.mul ltl).weaken (by norm_num)
  have bB' := abs_le_of_sub eB
  obtain ⟨fx1, vx1⟩ := fmaM_val m fs ftl fe ((abs_add_le _ _).trans (by
    linarith only [bB', bB, sAB, st1, be0, hAAT, big, AA0]))
  have l1 : Low (-816) (val s * val tl + val e0) := Low.add sab lB' (lA'.weaken (by norm_num)) sB' sA'
  have ex1 := l1.rel m (by norm_num)
  rw [← vx1] at ex1
  have s1' := sign_near hσ' (by rw [mul_add]; exact add_nonneg sB' sA') ex1
  have lx1 := l1.near ex1
  set x1 := ExecFloat.Binary.fma s tl e0 m
  clear_value x1
  have bx1 : |val x1| ≤ 3 * (A * A) := by
    have h := abs_le_of_sub ex1
    have h' := abs_add_le (val s * val tl) (val e0)
    linarith only [h, h', bB', bB, sAB, st1, be0, AA0]
  -- `sl·t`
  have eC : |val sl * val t - σ1 * val t| ≤ 1 / 2 ^ 52 * |σ1 * val t| := by
    rw [← sub_mul, abs_mul, abs_mul, abs_of_pos t2]
    have := mul_le_mul_of_nonneg_right esl t2.le; linarith only [this]
  have sC : 0 ≤ -side m * (σ1 * val t) := by
    have := mul_nonneg sσ t2.le; linarith only [this]
  have bC : |σ1 * val t| ≤ 1 / 2 ^ 52 * ((A - B) * val t) := by
    rw [abs_mul, abs_of_pos t2]
    have := mul_le_mul_of_nonneg_right bσ t2.le; linarith only [this]
  have hds : A - B ≤ (1 + 1 / 2 ^ 51) * val s := by linarith only [es1, d0]
  have sAC : (A - B) * val t ≤ (1 + 1 / 2 ^ 51) * (val s * val t) := by
    have := mul_le_mul_of_nonneg_right hds t2.le
    linarith only [this]
  have sC' := sign_near hσ' sC eC
  have lC' : Low (-817) (val sl * val t) := (lsl.mul lT).weaken (by norm_num)
  have bC' := abs_le_of_sub eC
  obtain ⟨fE, vE⟩ := fmaM_val m fsl ft fx1 ((abs_add_le _ _).trans (by
    linarith only [bC', bC, sAC, st1, bx1, hAAT, big, AA0]))
  have l2 : Low (-817) (val sl * val t + val x1) := Low.add sab lC' (lx1.weaken (by norm_num)) sC' s1'
  have eE := l2.rel m (by norm_num)
  rw [← vE] at eE
  set E := ExecFloat.Binary.fma sl t x1 m
  clear_value E
  -- the product of the errors
  have hF : |σ1 * τ| ≤ 1 / 2 ^ 50 * |val s * τ| := by
    rw [abs_mul, abs_mul, abs_of_pos s0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (bσ.trans ?_) (abs_nonneg _)
    linarith only [hds, s0]
  obtain ⟨r1, r2, r3⟩ := sum_rel sab sA sB sC eA eB eC ex1 eE hF
  have eS : val s * val t - val p + val s * τ + σ1 * val t + σ1 * τ = A ^ 2 - B ^ 2 - val p := by
    rw [hσ1, hτ]; ring
  rw [eS] at r1 r2 r3
  have := rootFix_spec hm fp fE (S := A ^ 2 - B ^ 2)
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans p1)
    (by rw [hT]; linarith only [ep2, st0, st1, hAAT, AA0]) (by linarith only [r2]) (by
      rw [abs_sub_comm]
      linarith only [r3, bA, bB, bC, sAB, sAC, ep1, st0]) r1
  exact ⟨this.1, this.2.1⟩

/-! ## The function -/

/-- The faithful function, or NaN. -/
noncomputable def caF (m : Mode) (x y : Binary64) : Binary64 :=
  let wa := wAbs x
  let wb := wAbs y
  if (wa - wb - 1#64).toNat < (0x01c0000000000000#64).toNat then
    if (wa - 0x2d30000000000000#64).toNat < (0x2580000000000000#64).toNat then
      caKer m (ExecFloat.Binary.ofNatBits wa.toNat) (ExecFloat.Binary.ofNatBits wb.toNat)
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if (wa - wb - 0x01c0000000000000#64).toNat < (0x7e40000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits wa.toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- What the function gives: NaN, the infinity of an infinite `x`, or a value within an ulp. -/
def PointOK (x y r : Binary64) : Prop :=
  ExecFloat.Binary.isNaN r = true ∨
  (IsInf64 x ∧ Fin64 y ∧ r = inf64) ∨
  Fin64 x ∧ Fin64 y ∧ |val y| < |val x| ∧ Fin64 r ∧
    |val r - cath (val x) (val y)| ≤ ulp (cath (val x) (val y))

private theorem nanq : ExecFloat.Binary.isNaN
    (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true := by decide

private theorem wlt (x : Binary64) : (wAbs x).toNat < 2 ^ 63 := by
  rw [show (wAbs x).toNat = _ from word64_abs_toNat x]; exact Nat.mod_lt _ (by norm_num)

/-- The binades of a word. -/
private theorem word_binade {x : Binary64} (hx : Fin64 x) :
    |val x| < 2 ^ (((wAbs x).toNat / 2 ^ 52 : ℕ) - 1022 : ℤ) ∧
      (1 ≤ (wAbs x).toNat / 2 ^ 52 → (2 : ℝ) ^ (((wAbs x).toNat / 2 ^ 52 : ℕ) - 1023 : ℤ) ≤ |val x|) := by
  have e : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x
  have w := (Mathri.Hypot.F64.fin_iff_wAbs x).1 hx
  constructor
  · have := abs_lt_of_word hx (T := (wAbs x).toNat / 2 ^ 52 + 1) (by omega) (by omega)
    refine this.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  · intro h
    exact (le_abs_of_word hx (T := (wAbs x).toNat / 2 ^ 52) h (by omega)).1

/-- `|x|` alone, for a far smaller `y`. -/
private theorem far_le {A B : ℝ} (A0 : 0 < A) (B0 : 0 ≤ B) (h : B ≤ A / 2 ^ 27) :
    |A - Real.sqrt (A ^ 2 - B ^ 2)| ≤ ulp (Real.sqrt (A ^ 2 - B ^ 2)) := by
  have hb2 : B ^ 2 ≤ A ^ 2 / 2 ^ 54 := by
    have := pow_le_pow_left₀ B0 h 2; rwa [div_pow, ← pow_mul] at this
  have A2 : 0 < A ^ 2 := pow_pos A0 2
  set v := Real.sqrt (A ^ 2 - B ^ 2)
  have vv : v ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt (by linarith only [hb2, A2])
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have v1 : v ≤ A := by
    refine le_of_sq_le_sq ?_ A0.le
    rw [vv]; linarith only [sq_nonneg B]
  have v2 : A * (1 - 1 / 2 ^ 54) ≤ v := by
    refine le_of_sq_le_sq ?_ v0
    rw [vv, mul_pow]; linarith only [hb2, A2]
  have u0 := ulp_ge v
  rw [abs_of_nonneg v0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; norm_num] at u0
  rw [abs_of_nonneg (sub_nonneg.2 v1)]
  linarith only [v2, u0, A0]

theorem caF_spec {m : Mode} (hm : Directed m) (x y : Binary64) : PointOK x y (caF m x y) := by
  have hx := wlt x
  have hy := wlt y
  unfold caF
  dsimp only
  have s1 : (1#64 : BitVec 64).toNat = 1 := rfl
  by_cases h1 : (wAbs x - wAbs y - 1#64).toNat < (0x01c0000000000000#64).toNat
  · rw [ite_eq_left h1]
    by_cases h2 : (wAbs x - 0x2d30000000000000#64).toNat < (0x2580000000000000#64).toNat
    swap
    · rw [ite_eq_right h2]; exact .inl nanq
    rw [ite_eq_left h2]
    rw [BitVec.toNat_sub, BitVec.toNat_sub, s1, show (0x01c0000000000000#64).toNat = 28 * 2 ^ 52 from rfl] at h1
    rw [BitVec.toNat_sub, show (0x2d30000000000000#64).toNat = 723 * 2 ^ 52 from rfl,
      show (0x2580000000000000#64).toNat = 600 * 2 ^ 52 from rfl] at h2
    obtain ⟨r1, r2⟩ : 723 * 2 ^ 52 ≤ (wAbs x).toNat ∧ (wAbs x).toNat < 1323 * 2 ^ 52 := by omega
    obtain ⟨r3, r4⟩ : (wAbs y).toNat < (wAbs x).toNat ∧ (wAbs x).toNat ≤ (wAbs y).toNat + 28 * 2 ^ 52 := by omega
    have fx : Fin64 x := (Mathri.Hypot.F64.fin_iff_wAbs x).2 (by omega)
    have fy : Fin64 y := (Mathri.Hypot.F64.fin_iff_wAbs y).2 (by omega)
    obtain ⟨eA, fa, va⟩ := wAbs_val fx
    obtain ⟨eB, fb, vb⟩ := wAbs_val fy
    have lt : |val y| < |val x| := by rw [eA, eB]; exact wordVal_lt r3
    obtain ⟨a1, a2⟩ := word_binade fx
    obtain ⟨-, b2⟩ := word_binade fy
    have := caKer_spec hm fa fb
      (by rw [va]; exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (a2 (by omega)))
      (by rw [va]; exact a1.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
      (by
        rw [va, vb, div_le_iff₀ (by positivity)]
        refine a1.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (b2 (by omega)) (by positivity)))
        rw [show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega))
      (by rw [va, vb]; exact lt)
    rw [va, vb, show cath |val x| |val y| = cath (val x) (val y) by unfold cath; rw [sq_abs, sq_abs]] at this
    exact .inr (.inr ⟨fx, fy, lt, this⟩)
  rw [ite_eq_right h1]
  by_cases h3 : (wAbs x - wAbs y - 0x01c0000000000000#64).toNat < (0x7e40000000000000#64).toNat
  swap
  · rw [ite_eq_right h3]; exact .inl nanq
  rw [ite_eq_left h3]
  rw [BitVec.toNat_sub, BitVec.toNat_sub, show (0x01c0000000000000#64).toNat = 28 * 2 ^ 52 from rfl,
    show (0x7e40000000000000#64).toNat = 2020 * 2 ^ 52 from rfl] at h3
  have r3 : (wAbs y).toNat + 28 * 2 ^ 52 ≤ (wAbs x).toNat := by omega
  by_cases hn : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (wAbs x).toNat : Binary64) = true
  · exact .inl hn
  have tw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (wAbs x).toNat : Binary64) = (wAbs x).toNat :=
    toNatBits_ofNatBits_lt _ (by omega)
  have le := word_not_nan (Bool.eq_false_iff.2 hn)
  rw [tw, Nat.mod_eq_of_lt hx] at le
  have fy : Fin64 y := (Mathri.Hypot.F64.fin_iff_wAbs y).2 (by omega)
  rcases le.lt_or_eq with c | c
  · have fx : Fin64 x := (Mathri.Hypot.F64.fin_iff_wAbs x).2 c
    obtain ⟨eA, fa, va⟩ := wAbs_val fx
    obtain ⟨eB, -, -⟩ := wAbs_val fy
    have lt : |val y| < |val x| := by rw [eA, eB]; exact wordVal_lt (by omega)
    refine .inr (.inr ⟨fx, fy, lt, fa, ?_⟩)
    have e : cath (val x) (val y) = Real.sqrt (|val x| ^ 2 - |val y| ^ 2) := by
      unfold cath; rw [sq_abs, sq_abs]
    rw [va, e]
    refine far_le ((abs_nonneg _).trans_lt lt) (abs_nonneg _) ?_
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right (word_binade fy).1.le (by positivity))
      (le_trans ?_ ((word_binade fx).2 (by omega)))
    rw [show (2 : ℝ) ^ 27 = 2 ^ (27 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · refine .inr (.inl ⟨?_, fy, by rw [c]; rfl⟩)
    have e : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 := by
      rw [← c]; exact (word64_abs_toNat x).symm
    have hw := toNatBits_lt64 x
    have : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by omega
    rcases this with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide

/-! ## The program -/

/-- `caKer`, on `[b, a]`. -/
def caKerIR : Exp [.f64, .f64] .f64 :=
  .note (.rem "sqrt(a^2 - b^2) = sqrt((a - b)(a + b)) for 0 < b < a in a directed mode, within an ulp. \
      s + sl ~ a - b,\nt + tl ~ a + b, and p + E ~ (s + sl)(t + tl).") <|
    .let_ "s" (.sub64 (v# 1) (v# 0))
  (.let_ "sl" (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1))
  (.let_ "t" (.add64 (v# 3) (v# 2))
  (.let_ "tl" (.sub64 (v# 3) (.sub64 (v# 0) (v# 4)))
  (.let_ "p" (.mul64 (v# 3) (v# 1))
  (.let_ "E" (.fma64 (v# 3) (v# 2) (.fma64 (v# 4) (v# 1) (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))))
    (rootFixIR (.succ .zero) .zero))))))

theorem caKerIR_evalM (m : Mode) (pool : Nat → Binary32) (a b : Binary64) :
    caKerIR.evalM m pool (.cons b (.cons a .nil)) = caKer m a b := by
  simp only [caKerIR, Exp.evalM, Env.get, rootFixIR_evalM, caKer]

/-- The program, on `[y, x]`. -/
def caIR : Exp [.f64, .f64] .f64 :=
  .note (.rem "In the caller's rounding mode. wx, wy: the bits of |x|, |y|; near: 0 < wx - wy <= 28 binades.") <|
    .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "d" (.isub (v# 1) (v# 0))
    (.ite (.expect (.ult (.isub (v# 0) (.word 1#64)) (.word 0x01c0000000000000#64)) true)
      (.ite (.expect (.ult (.isub (v# 2) (.word 0x2d30000000000000#64)) (.word 0x2580000000000000#64)) true)
        (.call (ps := [.f64, .f64]) (params := ["a", "b"]) "cathetus_any_core" .hot caKerIR
          (.tcons (.ofBits64 (v# 2)) (.tcons (.ofBits64 (v# 1)) .tnil)))
        (.ofBits64 (.word 0x7ff8000000000000#64)))
      (.note (.rem "|y| < 2^-27 |x|: |x| alone is faithful.") <|
       .ite (.ult (.isub (v# 0) (.word 0x01c0000000000000#64)) (.word 0x7e40000000000000#64))
        (.ofBits64 (v# 2)) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- The program. -/
def anyFn : Fn2D := ⟨"mathri_cathetus_p0_any", caIR⟩

theorem anyFn_runM (m : Mode) (x y : Binary64) : anyFn.runM m x y = caF m x y := by
  unfold anyFn Fn2D.runM caF caIR
  simp only [Exp.evalM, Env.get, wAbs, decide_eq_true_eq]
  refine ite_congr rfl (fun _ => ite_congr rfl (fun _ => ?_) fun _ => rfl) fun _ => rfl
  exact caKerIR_evalM m _ _ _

/-- `cathetus` after the program outside round-to-nearest. -/
theorem try_spec {f : Fn2D} (hf : Spec64 f.run 0) (m : Mode) (hm : m.InC) :
    Spec64 (fun x y => Kind.runTry .f64x2 f anyFn m (x, y)) 0 := by
  have key : ∀ x y, Kind.runTry .f64x2 f anyFn m (x, y) = f.run x y ∨
      (Fin64 x ∧ Fin64 y ∧ |val y| < |val x| ∧ Fin64 (Kind.runTry .f64x2 f anyFn m (x, y)) ∧
        |val (Kind.runTry .f64x2 f anyFn m (x, y)) - cath (val x) (val y)| ≤ ulp (cath (val x) (val y))) := by
    intro x y
    change (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anyFn.runM m x y) = false
      then anyFn.runM m x y else f.run x y) = f.run x y ∨ (_ ∧ _ ∧ _ ∧
        Fin64 (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anyFn.runM m x y) = false
          then anyFn.runM m x y else f.run x y) ∧
        |val (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anyFn.runM m x y) = false
          then anyFn.runM m x y else f.run x y) - _| ≤ _)
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hnan⟩ := h
    rw [anyFn_runM] at hnan ⊢
    rcases caF_spec (hm.resolve_left hn) x y with c | ⟨i, fy, hr⟩ | c
    · rw [c] at hnan; cases hnan
    · exact .inl (hr.trans (hf.2.1 x y i fy).symm)
    · exact .inr c
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hf
  have off : ∀ x y, ¬ (Fin64 x ∧ Fin64 y ∧ |val y| < |val x|) →
      Kind.runTry .f64x2 f anyFn m (x, y) = f.run x y :=
    fun x y h => (key x y).resolve_right fun c => h ⟨c.1, c.2.1, c.2.2.1⟩
  have inf_nf : ∀ x, IsInf64 x → ¬ Fin64 x := by
    rintro x (rfl | rfl) <;> unfold Fin64 <;> decide +kernel
  refine ⟨fun x y hx hy hle => ?_, fun x y hx hy => ?_, fun x y hy => ?_, fun x y hn => ?_,
    fun x y hx hy hlt => ?_, fun x y hx hy heq => ?_⟩
  · rcases key x y with h | ⟨-, -, -, fr, er⟩
    · simp only [h]; exact h0 x y hx hy hle
    · exact ⟨fr, by rw [zpow_zero, one_mul]; exact er⟩
  · simp only; rw [off x y fun c => inf_nf x hx c.1]; exact h1 x y hx hy
  · simp only; rw [off x y fun c => inf_nf y hy c.2.1]; exact h2 x y hy
  · simp only
    rw [off x y fun c => hn.elim (fun n => nan_not_fin n c.1) fun n => nan_not_fin n c.2.1]; exact h3 x y hn
  · simp only; rw [off x y fun c => absurd c.2.2 hlt.not_gt]; exact h4 x y hx hy hlt
  · simp only; rw [off x y fun c => c.2.2.ne heq.symm]; exact h5 x y hx hy heq

/-- What `mathri_cathetus_p0` with FMA runs outside round-to-nearest. -/
def alt : TryMode where
  F := Mathri.Special.Cathetus.cathetus
  onRun g _ := fun
    | .cr => False
    | .p n => Spec64 (fun x y => g (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofCathetus P0.Gen.p0
  alt := anyFn
  anyMode m hm := try_spec P0.Gen.p0.sound m hm
  theorem_ := "Mathri.Special.Cathetus.F64.AnyMode.alt"

end Mathri.Special.Cathetus.F64.AnyMode
