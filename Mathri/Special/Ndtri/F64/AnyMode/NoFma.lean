/-
`mathri_ndtri_p3` outside round-to-nearest (`Mathri.AltMode64`):
`Mathri.Special.Ndtri.F64.AnyMode.ndFn`, in the caller's mode on every input, within 8 ulp,
without FMA and without an axiom.
-/
module

public import Mathri.Special.Ndtri.F64.AnyMode.NoFmaFn
public import Mathri.Special.Ndtri.Promise
public import Mathri.Promise.Alt64
public import Mathri.Special.Erfinv.F64.AnyMode.Spec
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Mode
import Mathri.F64.Class
import Mathri.F64.Split
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.Special.Erfinv.F32.Cell

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.AnyMode FloatLib.Floats
  FloatLib.Numerics FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.F64
open Mathri.Special.Ndtri.F64.P3.Gen (wR2 wMR2 cuts two_mul_ok ndtri_eq ndtri_eq_low ndtri_eq_up
  r2_err mr2_err)
open Mathri.Special.Erfcinv.F64.P2.Gen (wTwo)
open Mathri.NoFma (IsMul)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

private abbrev pl : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

private noncomputable def lowM (m : Mode) (x : Binary64) : Binary64 :=
  mul64M m (f64w wMR2) (erfcinvTailM m (mul64M m (f64w wTwo) x))

private noncomputable def midM' (m : Mode) (x : Binary64) : Binary64 :=
  let t := sub64M m (mul64M m (f64w wTwo) x) (f64w wOne64)
  if bits64 t &&& 0x7fffffffffffffff#64 = 0#64 then f64w 0
  else mul64M m (f64w wR2) (cenM m Erfinv.F64.Data.Z t)

private noncomputable def upM' (m : Mode) (x : Binary64) : Binary64 :=
  mul64M m (f64w wR2) (erfcinvTailM m (sub64M m (f64w wTwo) (mul64M m (f64w wTwo) x)))

private theorem mid_eq (m : Mode) (x : Binary64) :
    (midIR Erfinv.F64.Data.Z).evalM m pl (.cons (bits64 x) (.cons x .nil)) = midM' m x := by
  change (midBody Erfinv.F64.Data.Z).evalM m pl
    (.cons (sub64M m (mul64M m (f64w wTwo) x) (f64w wOne64)) .nil) = _
  unfold midBody midM'
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cenWIR_evalM]

private theorem tails_eq (m : Mode) (x : Binary64) :
    (tailsIR Erfinv.F64.Data.T).evalM m pl (.cons (bits64 x) (.cons x .nil)) =
      if (bits64 x).toNat < 0x3fd0000000000000 then lowM m x else upM' m x := by
  have tl : ∀ (u : Exp [.u64, .f64] .f64) (ρ : Env [.u64, .f64]),
      (tailAllIR Erfinv.F64.Data.T u).evalM m pl ρ = erfcinvTailM m (u.evalM m pl ρ) := fun _ _ => rfl
  unfold tailsIR lowM upM'
  simp only [Exp.evalM, Env.get, tl, decide_eq_true_eq]
  by_cases h : (bits64 x).toNat < 0x3fd0000000000000
  · have h' : (bits64 x).toNat < (0x3fd0000000000000#64).toNat := h
    rw [ite_eq_left h, ite_eq_left h', ite_eq_left h']
  · have h' : ¬ (bits64 x).toNat < (0x3fd0000000000000#64).toNat := h
    rw [ite_eq_right h, ite_eq_right h', ite_eq_right h']

private theorem run_eq (m : Mode) (x : Binary64) :
    ndFn.runM m x = invF 0x3fd0000000000000 0x3fe8000000000000 0x3ff0000000000000
      0xfff0000000000000 0x7ff0000000000000 (lowM m) (midM' m) (upM' m) x := by
  change (body Erfinv.F64.Data.T Erfinv.F64.Data.Z).evalM m pl (.cons x .nil) = _
  have hn : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := word64_toNat x
  have lt := toNatBits_lt64 x
  have c1 : (bits64 x - 0x3fd0000000000000#64 < 0x0018000000000001#64) ↔
      0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧
        ExecFloat.Binary.toNatBits x < 0x3fe8000000000001 := by
    rw [BitVec.lt_def, BitVec.toNat_sub, hn,
      show (0x3fd0000000000000#64).toNat = 0x3fd0000000000000 from rfl,
      show (0x0018000000000001#64).toNat = 0x0018000000000001 from rfl]
    omega
  have c2 : (bits64 x - 1#64 < 0x3fefffffffffffff#64) ↔
      1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
    rw [BitVec.lt_def, BitVec.toNat_sub, hn, show (1#64).toNat = 1 from rfl,
      show (0x3fefffffffffffff#64).toNat = 0x3fefffffffffffff from rfl]
    omega
  have e0 : (bits64 x = 0#64) ↔ ExecFloat.Binary.toNatBits x = 0 := by
    rw [← BitVec.toNat_inj, hn]; rfl
  have e1 : (bits64 x = 0x3ff0000000000000#64) ↔
      ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
    rw [← BitVec.toNat_inj, hn]; rfl
  have e2 : (bits64 x = wSgn64) ↔ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by
    rw [← BitVec.toNat_inj, hn]; rfl
  unfold body
  change (if decide (bits64 x - 0x3fd0000000000000#64 < 0x0018000000000001#64) = true then
      (midIR Erfinv.F64.Data.Z).evalM m pl (.cons (bits64 x) (.cons x .nil))
    else if decide (bits64 x - 1#64 < 0x3fefffffffffffff#64) = true then
      (tailsIR Erfinv.F64.Data.T).evalM m pl (.cons (bits64 x) (.cons x .nil))
    else endsIR.evalM m pl (.cons (bits64 x) (.cons x .nil))) = _
  rw [mid_eq, tails_eq, hn]
  simp only [endsIR, nanIR, Exp.evalM, Env.get, decide_eq_true_eq, c1, c2, e0, e1, e2, invF]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A product by `RN(±√2)` in the mode `m`. -/
theorem mul_r2M (m : Mode) {w : ℕ} {σ : ℝ} (hσ : |σ| = 1) {q : ℚ} (hw : decodes w q = true)
    (hq : |(q : ℝ) - σ * √2| ≤ u) {r : Binary64} {y : ℝ} (fr : Fin64 r) (hy : |y| ≤ 33)
    (hy0 : 1 / 2 ^ 70 ≤ |y|) (h : |val r - y| ≤ 37 / 10 / 2 ^ 53 * |y|) :
    Fin64 (mul64M m (f64w w) r) ∧
      |val (mul64M m (f64w w) r) - σ * √2 * y| ≤ 2 ^ (3 : ℤ) * ulp (σ * √2 * y) := by
  obtain ⟨fw, vw⟩ := of_decodes hw
  have r0 : (14 / 10 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have r1 : √2 ≤ (15 / 10 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have eu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hs : |σ * √2| = √2 := by rw [abs_mul, hσ, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have u1 : u ≤ 1 / 10 := by rw [eu]; norm_num
  have q1 : |(q : ℝ)| ≤ √2 + u := by
    have := abs_sub_abs_le_abs_sub (q : ℝ) (σ * √2)
    rw [hs] at this; linarith only [this, hq]
  have y0 := abs_nonneg y
  set Y := σ * √2 * y with hY
  have hYa : |Y| = √2 * |y| := by rw [hY, abs_mul, hs]
  have rb : |val r| ≤ |y| * (1 + 37 / 10 / 2 ^ 53) := by
    have := abs_sub_abs_le_abs_sub (val r) y
    linarith only [this, h]
  have rb' : |val r| ≤ 34 := by
    have a : |y| * (1 + 37 / 10 / 2 ^ 53) ≤ 33 * (1 + 37 / 10 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_right hy (by positivity)
    have c : (33 : ℝ) * (1 + 37 / 10 / 2 ^ 53) ≤ 34 := by norm_num
    linarith only [rb, a, c]
  have big200 : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ)) (zpow_le_zpow_right₀ (by norm_num)
      (by norm_num))
  have p1 : |val (f64w w : Binary64) * val r| ≤ 100 := by
    change |val (ExecFloat.Binary.ofNatBits w : Binary64) * val r| ≤ 100
    rw [vw, abs_mul]
    have a : |(q : ℝ)| ≤ 2 := q1.trans ((add_le_add r1 u1).trans (by norm_num))
    exact (mul_le_mul a rb' (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fm, vm⟩ := mulM_spec m fw fr (p1.trans big200)
  refine ⟨fm, ?_⟩
  have ez : |(q : ℝ) * val r - Y| ≤ 52 / 10 * u * |Y| := by
    have e : (q : ℝ) * val r - Y = q * (val r - y) + (q - σ * √2) * y := by rw [hY]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hYa]
    have h' : |val r - y| ≤ 37 / 10 * u * |y| := by rw [eu]; refine h.trans (le_of_eq (by ring))
    have a2 := mul_le_mul q1 h' (abs_nonneg _) (by
      have := Real.sqrt_nonneg 2; have : 0 ≤ u := by rw [eu]; positivity
      linarith only [‹0 ≤ √2›, this])
    have a3 := mul_le_mul_of_nonneg_right hq y0
    have u0 : 0 ≤ u := by rw [eu]; positivity
    have uy : 0 ≤ u * |y| := mul_nonneg u0 y0
    have a4 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 100 by rw [eu]; norm_num) uy
    have a5 := mul_le_mul_of_nonneg_right r0 uy
    have e2 : (√2 + u) * (37 / 10 * u * |y|) = 37 / 10 * (√2 * (u * |y|)) +
        37 / 10 * (u * (u * |y|)) := by ring
    have e3 : 52 / 10 * u * (√2 * |y|) = 52 / 10 * (√2 * (u * |y|)) := by ring
    rw [e2] at a2
    rw [e3]
    have k : |(q : ℝ)| * |val r - y| + |(q : ℝ) - σ * √2| * |y| ≤
        37 / 10 * (√2 * (u * |y|)) + 37 / 10 * (u * (u * |y|)) + u * |y| := add_le_add a2 a3
    refine k.trans ?_
    linarith only [a4, a5, uy]
  have u0 : 0 ≤ u := by rw [eu]; positivity
  have zlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ |(q : ℝ) * val r| := by
    have a : |Y| * (1 / 2) ≤ |(q : ℝ) * val r| := by
      have := abs_sub_abs_le_abs_sub Y ((q : ℝ) * val r)
      rw [abs_sub_comm] at this
      have c : 52 / 10 * u ≤ 1 / 2 := by rw [eu]; norm_num
      have := mul_le_mul_of_nonneg_right c (abs_nonneg Y)
      linarith only [‹|Y| - |(q : ℝ) * val r| ≤ |(q : ℝ) * val r - Y|›, ez, this]
    refine le_trans ?_ a
    have b : 1 / 2 ^ 70 ≤ |Y| := by
      rw [hYa]
      have := mul_le_mul_of_nonneg_right (show 1 ≤ √2 by linarith only [r0]) y0
      linarith only [this, hy0]
    have c : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 70 * (1 / 2) := by
      refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -71)) ?_
      norm_num
    linarith only [b, c]
  have er := qm_rel m (z := (q : ℝ) * val r) zlo
  have vm' : val (mul64M m (f64w w) r) = Model.roundAt fmt ((q : ℝ) * val r) m := by
    rw [← vw]; exact vm
  rw [one_div_mul_eq_div] at er
  have qa : |(q : ℝ) * val r| ≤ |Y| * (1 + 52 / 10 * u) := by
    have := abs_sub_abs_le_abs_sub ((q : ℝ) * val r) Y
    linarith only [this, ez]
  have tot : |val (mul64M m (f64w w) r) - Y| ≤ 75 / 10 * u * |Y| := by
    have a := abs_sub_le (val (mul64M m (f64w w) r)) ((q : ℝ) * val r) Y
    rw [vm'] at a ⊢
    have b : |(q : ℝ) * val r| / 2 ^ 52 = 2 * u * |(q : ℝ) * val r| := by rw [eu]; ring
    have c := mul_le_mul_of_nonneg_left qa (show 0 ≤ 2 * u by positivity)
    have d := mul_le_mul_of_nonneg_right (show u ≤ 1 / 100 by rw [eu]; norm_num)
      (mul_nonneg u0 (abs_nonneg Y))
    have uy := mul_nonneg u0 (abs_nonneg Y)
    linarith only [a, er, b, c, d, ez, uy]
  have g : u * |Y| ≤ ulp Y := by
    refine le_trans (le_of_eq ?_) (ulp_ge Y)
    rw [eu]; norm_num
  have uy := mul_nonneg u0 (abs_nonneg Y)
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  generalize u = U at tot g uy
  linarith only [tot, g, uy]

private theorem big1 : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
  le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- `2x` in the mode `m`. -/
theorem twoM (m : Mode) {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 1) :
    Fin64 (mul64M m (f64w wTwo) x) ∧ val (mul64M m (f64w wTwo) x) = 2 * val x := by
  obtain ⟨f2, v2⟩ := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
  push_cast at v2
  change Fin64 (f64w wTwo) at f2
  change val (f64w wTwo) = 2 at v2
  have g : OnGrid (val (f64w wTwo : Binary64) * val x) := by rw [v2]; exact onGrid_two_mul (onGrid_val fx)
  obtain ⟨f, v⟩ := mulM_exact m f2 fx (by
    rw [v2, abs_mul, abs_two]; exact le_trans (by linarith only [h]) big1) g
  exact ⟨f, by rw [show val (mul64M m (f64w wTwo) x) = _ from v, v2]⟩

/-- The tail times `RN(±√2)`, for `0 < U < 1/2`. -/
private theorem tail_r2 (m : Mode) {w : ℕ} {σ : ℝ} (hσ : |σ| = 1) {q : ℚ} (hw : decodes w q = true)
    (hq : |(q : ℝ) - σ * √2| ≤ u) {U : Binary64} (fU : Fin64 U) (h0 : 0 < val U)
    (h1 : val U < 1 / 2) :
    Fin64 (mul64M m (f64w w) (erfcinvTailM m U)) ∧
      |val (mul64M m (f64w w) (erfcinvTailM m U)) - σ * √2 * erfcInv (val U)| ≤
        2 ^ (3 : ℤ) * ulp (σ * √2 * erfcInv (val U)) := by
  obtain ⟨f, y, e⟩ := erfcinvTailM_ok m fU h0 h1
  have y0 : 0 ≤ erfcInv (val U) := by linarith only [y]
  have y33 := erfcInv_abs_le fU h0 (by linarith only [h1])
  refine mul_r2M m hσ hw hq f y33 ?_ ?_
  · rw [abs_of_nonneg y0]
    exact le_trans (by norm_num) y
  · rw [abs_of_nonneg y0]
    exact e.trans (mul_le_mul_of_nonneg_right (by norm_num) y0)

private theorem close (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x < 1) :
    Fin64 (ndFn.runM m x) ∧
      |val (ndFn.runM m x) - ndtri (val x)| ≤ 2 ^ (3 : ℤ) * ulp (ndtri (val x)) := by
  rw [run_eq]
  have ax : |val x| ≤ 1 := by rw [abs_of_pos h0]; exact h1.le
  obtain ⟨f2, v2⟩ := twoM m fx ax
  refine invF_dom cuts fx h0 h1 (fun r => Fin64 r ∧ |val r - ndtri (val x)| ≤
    2 ^ (3 : ℤ) * ulp (ndtri (val x))) (fun h => ?_) (fun h h' => ?_) (fun h => ?_)
  · have k := tail_r2 m (σ := -1) (by norm_num) (w := wMR2) (by decide +kernel) mr2_err f2
      (by rw [v2]; linarith only [h0]) (by rw [v2]; linarith only [h])
    rw [v2, show -1 * √2 * erfcInv (2 * val x) = ndtri (val x) by
      rw [ndtri_eq_low h0 h1]; ring] at k
    exact k
  · obtain ⟨fo, vo⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    push_cast at vo
    change Fin64 (f64w wOne64) at fo
    change val (f64w wOne64) = 1 at vo
    have g : OnGrid (2 * val x - 1) := by
      rw [← v2, ← sterbenz (onGrid_val f2) onGrid_one (by rw [v2]; linarith only [h'])
        (by rw [v2]; linarith only [h])]
      exact onGrid_roundAt _
    have hb : |2 * val x - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith only [h, h']
    obtain ⟨ft, vt⟩ := subM_exact m f2 fo (by
      rw [v2, vo]; exact le_trans (hb.trans (by norm_num)) big1) (by rw [v2, vo]; exact g)
    rw [v2, vo] at vt
    have vt' : val (sub64M m (mul64M m (f64w wTwo) x) (f64w wOne64)) = 2 * val x - 1 := vt
    have ft' : Fin64 (sub64M m (mul64M m (f64w wTwo) x) (f64w wOne64)) := ft
    unfold midM'
    dsimp only
    obtain ⟨t, ht⟩ : ∃ v, v = sub64M m (mul64M m (f64w wTwo) x) (f64w wOne64) := ⟨_, rfl⟩
    rw [← ht] at ft' vt' ⊢
    have hz : (bits64 t &&& 0x7fffffffffffffff#64 = 0#64) ↔ val t = 0 := by
      rw [← BitVec.toNat_inj, word64_abs_toNat]
      constructor
      · intro e
        have e' : ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 := e
        exact (zero_of_magword (x := t) e').2
      · intro e
        by_contra c
        exact val_ne_zero_of_word ft' c e
    by_cases z : val t = 0
    · rw [ite_eq_left (hz.2 z)]
      have x2 : val x = 1 / 2 := by linarith only [z, vt']
      have n0 : ndtri (val x) = 0 := by rw [ndtri_eq h0 h1, x2]; norm_num [erfInv_zero]
      obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      push_cast at vz
      change Fin64 (f64w 0) at fz
      change val (f64w 0) = 0 at vz
      refine ⟨fz, ?_⟩
      rw [vz, n0, sub_zero, abs_zero]
      exact mul_nonneg (zpow_nonneg (by norm_num) _)
        ((two_zpow_pos (-1074)).le.trans (ulp64_ge_min _))
    · rw [ite_eq_right (fun c => z (hz.1 c))]
      have tlo : 1 / 2 ^ 60 ≤ |val t| := by
        have gx : IsMul (-55) (val x) := by
          obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (-3) (by
            rw [abs_of_pos h0, show (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 by norm_num]
            linarith only [h])
          exact ⟨n, by rw [hn]; norm_num⟩
        have mt : IsMul (-55) (val t) := by
          obtain ⟨n, hn⟩ := gx
          refine ⟨2 * n - 2 ^ 55, ?_⟩
          rw [vt', hn]; push_cast
          rw [show (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 by rw [zpow_neg, one_div]; norm_cast]
          ring
        rcases mt.ge with c | c
        · exact absurd c z
        · refine le_trans ?_ c
          refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-60 : ℤ) ≤ -55))
          rw [zpow_neg, one_div]; norm_cast
      have tb : |val t| ≤ 1 / 2 := by rw [vt']; exact hb
      obtain ⟨fc, ec⟩ := cenM_spec m ft' tlo tb
      have yb : |erfInv (val t)| ≤ 33 := (erfInv_abs_lt tb).trans (by norm_num)
      have ylo : 1 / 2 ^ 70 ≤ |erfInv (val t)| := by
        have a := Erfinv.erfInv_ge (lt_of_le_of_lt tb (by norm_num : (1 : ℝ) / 2 < 1))
        refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left tlo (by norm_num : (0:ℝ) ≤ 7 / 8)) a)
        norm_num
      have k := mul_r2M m (σ := 1) (by norm_num) (w := wR2) (by decide +kernel) r2_err fc yb ylo ec
      rw [show 1 * √2 * erfInv (val t) = ndtri (val x) by rw [ndtri_eq h0 h1, vt']; ring] at k
      exact k
  · obtain ⟨fw, vw⟩ := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
    push_cast at vw
    change Fin64 (f64w wTwo) at fw
    change val (f64w wTwo) = 2 at vw
    have g : OnGrid (2 - 2 * val x) := by
      have s := sterbenz (u := 2) (v := 2 * val x)
        (by simpa using onGrid_two_mul onGrid_one) (by rw [← v2]; exact onGrid_val f2)
        (by linarith only [h]) (by linarith only [h1])
      rw [← s]; exact onGrid_roundAt _
    obtain ⟨fu, vu⟩ := subM_exact m fw f2 (by
      rw [vw, v2]
      refine le_trans ?_ big1
      rw [abs_le]; constructor <;> linarith only [h, h1]) (by rw [vw, v2]; exact g)
    rw [vw, v2] at vu
    have vu' : val (sub64M m (f64w wTwo) (mul64M m (f64w wTwo) x)) = 2 - 2 * val x := vu
    have k := tail_r2 m (σ := 1) (by norm_num) (w := wR2) (by decide +kernel) r2_err fu
      (by rw [show val (sub64M m (f64w wTwo) (mul64M m (f64w wTwo) x)) = _ from vu']
          linarith only [h1])
      (by rw [show val (sub64M m (f64w wTwo) (mul64M m (f64w wTwo) x)) = _ from vu']
          linarith only [h])
    rw [show val (ExecFloat.Binary.sub (f64w wTwo) (mul64M m (f64w wTwo) x) m) = _ from vu',
      show 1 * √2 * erfcInv (2 - 2 * val x) = ndtri (val x) by rw [ndtri_eq_up h0 h1]; ring] at k
    exact k

theorem ends (m : Mode) : NdtriEnds64 (ndFn.runM m) := by
  rw [show ndFn.runM m = invF 0x3fd0000000000000 0x3fe8000000000000 0x3ff0000000000000
    0xfff0000000000000 0x7ff0000000000000 (lowM m) (midM' m) (upM' m) from funext (run_eq m)]
  obtain ⟨a, b, c, d, e, f⟩ := invF_ends (z := 0xfff0000000000000) (o := 0x7ff0000000000000)
    (tl := lowM m) (mid := midM' m) (tr := upM' m) cuts
  refine ⟨fun x fx h => ?_, a, b, c, d, e, f⟩
  refine invF_dom cuts fx (by rw [h]; norm_num) (by rw [h]; norm_num)
    (fun r => r = ExecFloat.Binary.ofNatBits 0) (fun h' => ?_) (fun _ _ => ?_) (fun h' => ?_)
  · rw [h] at h'; norm_num at h'
  · obtain ⟨f2, v2⟩ := twoM m fx (by rw [h]; norm_num)
    obtain ⟨fo, vo⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    push_cast at vo
    change Fin64 (f64w wOne64) at fo
    change val (f64w wOne64) = 1 at vo
    have z : (2 : ℝ) * val x - 1 = 0 := by rw [h]; norm_num
    obtain ⟨ft, vt⟩ := subM_exact m f2 fo (by
      rw [v2, vo, z, abs_zero]; exact (two_zpow_pos _).le) (by rw [v2, vo, z]; exact onGrid_zero)
    rw [v2, vo, z] at vt
    unfold midM'
    dsimp only
    refine ite_eq_left ?_
    rw [← BitVec.toNat_inj, word64_abs_toNat]
    show _ % 2 ^ 63 = 0
    by_contra c'
    exact val_ne_zero_of_word ft c' vt
  · rw [h] at h'; norm_num at h'

/-- **`ndtri` in every mode.** -/
theorem nd_spec (m : Mode) : NdtriSpec64 (ndFn.runM m) 3 :=
  ⟨fun _ fx h0 h1 => close m fx h0 h1, ends m⟩

theorem nd_alt (m : Mode) :
    NdtriSpec64 (Ndtri.F64.P3.Gen.p3.fn.runAlt64 ndFn wEvery64 m) 3 := by
  by_cases hm : m = .nearest
  · rw [hm, runAlt64_wEvery64_nearest]; exact Ndtri.F64.P3.Gen.p3.sound
  · rw [runAlt64_wEvery64 _ _ _ hm]; exact nd_spec m

/-- The entry for `Mathri.Registry.altModes64`. -/
def p3 : AltMode64 where
  F := ndtri64
  onRun g := fun | .cr => NdtriSpec64CR g | .p n => NdtriSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofNdtri Ndtri.F64.P3.Gen.p3
  alt := ndFn
  bound := wEvery64
  anyMode m _ := nd_alt m
  theorem_ := "Mathri.Special.Ndtri.F64.AnyMode.p3"

end Mathri.Special.Ndtri.F64.AnyMode
