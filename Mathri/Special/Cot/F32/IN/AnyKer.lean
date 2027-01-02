/-
The binary64 kernels of the binary32 `cot`, `csc` and `sec` (`Mathri.Special.Cot.Kind`) in the caller's
rounding mode, as MathriIR in the context `[ux, x]`, each within `2^-42` of the function, relatively:

* with FMA, for `2^-12 ≤ |x| < 2^20`, the row kernels of `sinf` and `tanf` (`Mathri.Sin.Row`,
  `Mathri.Tan.Row`), one division: `csc` and `sec` divide 1 by the sine or cosine; `cot x = tan(π/2 - x)`
  is the tangent's quotient of two cubics at the reduction of `-x`, a quarter turn of rows on (`kerFma`,
  `kerFma_spec`);
* without FMA, for `|x| ≥ 2^-12`, the kernel of the `CellPoly` program of `sinf` (`Mathri.Sin.scpKerM`),
  once for the sine or cosine, twice for `cot` (`kerPlain`, `kerPlain_spec`);
* below `2^-12`, `1/x - x/3` for `cot` and `1/x + x/6` for `csc` (`kerTiny`; `kerTiny_spec` in
  `Mathri.Special.Cot.F32.IN.AnyTiny`).
-/
module

public import Mathri.Special.Cot.F32.CR.Fn
public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.Tan.F32.AnyMode.Row
public import Mathri.Sin.F32.CR.CellPoly.Gen
import Mathri.Special.Cot.F32.CR.Small
import Mathri.Tan.F32.CR.RowFn
import Mathri.Tan.F32.Lower
import Mathri.F64.ModeDiv
import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F32.Decode
import Mathri.F32.Ops
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Cot

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin.Row (rdM rdIR rdIR_evalM rdM_err rdOK_64 rdOK_128 kerI kerD ksinIR ksinM)
open Mathri.Tan.Row (ktanIR ktanM ktanM_err)

/-- `1` in binary64. -/
noncomputable def one64 : Binary64 := ExecFloat.Binary.ofNatBits wOne

/-- The words of the sine kernel without FMA. -/
abbrev scpW : ScpWords := Mathri.Sin.F32.CR.CellPoly.Data.W

/-! ## The programs -/

/-- The sine (`c`: the cosine) without FMA, as a program of `x`. -/
def scpXIR (c : Bool) : Exp [.f32] .f64 := .let_ "ux" (.bits (v# 0)) (scpKerIR c scpW)

/-- Its call, on `x`. -/
def scpCall (c : Bool) : Exp [.u32, .f32] .f64 :=
  .call (ps := [.f32]) (params := ["x"]) (if c then "trigf_any_cos" else "trigf_any_sin") .hot (scpXIR c)
    (.tcons (v# 1) .tnil)

/-- The kernel without FMA. -/
def kerPlainIR : Kind → Exp [.u32, .f32] .f64
  | .cot => .div64 (scpCall true) (scpCall false)
  | .csc => .div64 (.f64 wOne) (scpCall false)
  | .sec => .div64 (.f64 wOne) (scpCall true)

/-- The kernel with FMA. -/
def kerFmaIR : Kind → Exp [.u32, .f32] .f64
  | .cot =>
    .note (.rem "cot x = tan(pi/2 - x): reduce -x and go a quarter turn of rows on.") <|
    rdIR 0x40445f306dc9c883 0x3f80000000000000 (.neg (v# 1))
      (.let_ "i4" (.shl (.and (.iadd (v# 1) (.word 64#32)) (.word 127#32)) 2) ktanIR)
  | .csc => rdIR 0x40345f306dc9c883 0x3f90000000000000 (v# 1)
      (.let_ "i8" (.shl (.and (v# 1) (.word 127#32)) 3) (.let_ "s" ksinIR (.div64 (.f64 wOne) (v# 0))))
  | .sec => rdIR 0x40345f306dc9c883 0x3f90000000000000 (v# 1)
      (.let_ "i8" (.shl (.and (.iadd (v# 1) (.word 32#32)) (.word 127#32)) 3)
        (.let_ "c" ksinIR (.div64 (.f64 wOne) (v# 0))))

/-- The kernel of `cot` and `csc` below `2^-12`. -/
def kerTinyIR (k : Kind) : Exp [.u32, .f32] .f64 :=
  .let_ "xd" (.ext (v# 1))
  (.let_ "r" (.div64 (.f64 wOne) (v# 0))
    (match k with
    | .cot => .sub64 (v# 0) (.mul64 (v# 1) (.f64 wThird))
    | _ => .add64 (v# 0) (.mul64 (v# 1) (.f64 wSixth))))

/-! ## Their models -/

/-- `kerPlainIR` in the mode `m`. -/
noncomputable def kerPlain (k : Kind) (m : Mode) (x : Binary32) : Binary64 :=
  match k with
  | .cot => ExecFloat.Binary.div (scpKerM m true scpW x) (scpKerM m false scpW x) m
  | .csc => ExecFloat.Binary.div one64 (scpKerM m false scpW x) m
  | .sec => ExecFloat.Binary.div one64 (scpKerM m true scpW x) m

/-- The tangent's kernel for `cot x`. -/
noncomputable def kerCot (m : Mode) (x : Binary32) : Binary64 :=
  let q := rdM m 0x40445f306dc9c883 0x3f80000000000000 (-x)
  ktanM m (((q.2 + 64#32) &&& 127#32) <<< 2) q.1

/-- `kerFmaIR` in the mode `m`. -/
noncomputable def kerFma (k : Kind) (m : Mode) (x : Binary32) : Binary64 :=
  match k with
  | .cot => kerCot m x
  | .csc => ExecFloat.Binary.div one64 (kerD m false x) m
  | .sec => ExecFloat.Binary.div one64 (kerD m true x) m

/-- `kerTinyIR` in the mode `m`. -/
noncomputable def kerTiny (k : Kind) (m : Mode) (x : Binary32) : Binary64 :=
  let r := ExecFloat.Binary.div one64 (extM m x) m
  match k with
  | .cot => ExecFloat.Binary.sub r (ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wThird) m) m
  | _ => ExecFloat.Binary.add r (ExecFloat.Binary.mul (extM m x) (ExecFloat.Binary.ofNatBits wSixth) m) m

private theorem scpXIR_evalM (m : Mode) (c : Bool) (x : Binary32) :
    (scpXIR c).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = scpKerM m c scpW x := by
  have hred : ∀ (ax ux : BitVec 32), (scpRedIR c scpW.cs).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
        scpTailM m scpW.cs (scpRedM m c x).1 ((scpRedM m c x).2.setWidth 32 ^^^ scpSgn c ux) := by
    intro ax ux
    cases c <;>
    · simp only [scpRedIR, scpSgnIR, scpSgn, Exp.evalM, Env.get, scpTailIR_evalM, Bool.false_eq_true,
        ite_false,
        ite_true]
      rfl
  have hph : ∀ (ax : BitVec 32), (scpPHIR c scpW).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
        scpTailM m scpW.cs (scpPHU m c (crPHFM m scpW.T0 scpW.T1 scpW.T2 scpW.T3
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
          ((scpPHU m c (crPHFM m scpW.T0 scpW.T1 scpW.T2 scpW.T3
            (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2 ^^^
            scpSgn c (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) := by
    intro ax
    cases c <;>
    · simp only [scpPHIR, scpSgnIR, scpSgn, Exp.evalM, Env.get, scpTailIR_evalM, Bool.false_eq_true,
        ite_false,
        ite_true]
      rfl
  simp only [scpXIR, scpKerIR, Exp.evalM, Env.get, decide_eq_true_eq, hred, hph]
  rfl

private theorem scpCall_evalM (m : Mode) (c : Bool) (ux : BitVec 32) (x : Binary32) :
    (scpCall c).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = scpKerM m c
        scpW x :=
  scpXIR_evalM m c x

theorem kerPlainIR_evalM (k : Kind) (m : Mode) (ux : BitVec 32) (x : Binary32) :
    (kerPlainIR k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerPlain k m
        x := by
  cases k <;> simp only [kerPlainIR, Exp.evalM, scpCall_evalM] <;> rfl

theorem kerFmaIR_evalM (k : Kind) (m : Mode) (ux : BitVec 32) (x : Binary32) :
    (kerFmaIR k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerFma k m
        x := by
  cases k
  · simp only [kerFmaIR, Exp.evalM]
    rw [rdIR_evalM m _ _ _ _ _ (-x) rfl]
    simp only [Exp.evalM, Env.get, Mathri.Tan.Row.ktanIR_evalM, kerFma, kerCot]
  all_goals
    simp only [kerFmaIR]
    rw [rdIR_evalM m _ _ _ _ _ x rfl]
    simp only [Exp.evalM, Env.get, Mathri.Sin.Row.ksinIR_evalM, kerFma, kerD, kerI, one64, Bool.false_eq_true,
      ite_false, ite_true]

theorem kerTinyIR_evalM (k : Kind) (m : Mode) (ux : BitVec 32) (x : Binary32) :
    (kerTinyIR k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerTiny k m
        x := by
  cases k <;> rfl

/-! ## Their errors -/

/-- A kernel within `2^-42` of the function, which is not too small or too large for `cutF_spec`. -/
def KerOK (y : Binary64) (f : ℝ) : Prop :=
  (2 : ℝ) ^ (-120 : ℤ) ≤ |f| ∧ |f| ≤ 2 ^ (127 : ℤ) ∧ Fin64 y ∧ |val y - f| ≤ 1 / 2 ^ 42 * |f|

theorem range_of {f : ℝ} (h1 : 1 / 2 ^ 100 ≤ |f|) (h2 : |f| ≤ 2 ^ 127) :
    (2 : ℝ) ^ (-120 : ℤ) ≤ |f| ∧ |f| ≤ 2 ^ (127 : ℤ) := by
  refine ⟨le_trans ?_ h1, by exact_mod_cast h2⟩
  norm_num

theorem two_eta_le : 2 * η ≤ 1 / 2 ^ 200 := by
  have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-201 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e : (2 : ℝ) * 2 ^ (-201 : ℤ) = 1 / 2 ^ 200 := by norm_num
  unfold η; linarith only [this, e]

theorem two_u_52 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num

/-- The quotient of two values within `2^-44`, in any mode. -/
private theorem quot_spec (m : Mode) {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (hA : |val a - A| ≤ 1 / 2 ^ 44 * |A|) (hB : |val b - B| ≤ 1 / 2 ^ 44 * |B|)
    (A0 : 1 / 2 ^ 40 ≤ |A|) (B0 : 1 / 2 ^ 40 ≤ |B|) (A1 : |A| ≤ 1) (B1 : |B| ≤ 1) :
    KerOK (ExecFloat.Binary.div a b m) (A / B) := by
  have hBp : 0 < |B| := lt_of_lt_of_le (by positivity) B0
  have hQ1 : 1 / 2 ^ 40 ≤ |A / B| := by
    rw [abs_div, le_div_iff₀ hBp]
    have := mul_le_mul_of_nonneg_left B1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 40)
    linarith only [this, A0]
  have hQ2 : |A / B| ≤ 2 ^ 40 := by
    rw [abs_div, div_le_iff₀ hBp]
    have := mul_le_mul_of_nonneg_left B0 (by positivity : (0 : ℝ) ≤ 2 ^ 40)
    have e : (2 : ℝ) ^ 40 * (1 / 2 ^ 40) = 1 := by norm_num
    linarith only [this, e, A1]
  have hbl : (1 - 1 / 2 ^ 44) * |B| ≤ |val b| := by
    have := abs_sub_abs_le_abs_sub B (val b)
    rw [abs_sub_comm] at this
    linarith only [this, hB]
  have hbp : 0 < |val b| := lt_of_lt_of_le (mul_pos (by norm_num) hBp) hbl
  have hb0 : val b ≠ 0 := abs_pos.1 hbp
  have hB0 : B ≠ 0 := abs_pos.1 hBp
  have hq : |val a / val b - A / B| ≤ 1 / 2 ^ 42 * (3 / 4) * |A / B| := by
    have e : val a / val b - A / B = ((val a - A) * B - A * (val b - B)) / (val b * B) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, div_le_iff₀ (mul_pos hbp hBp)]
    have t := abs_sub ((val a - A) * B) (A * (val b - B))
    rw [abs_mul, abs_mul] at t
    have t1 := mul_le_mul_of_nonneg_right hA (abs_nonneg B)
    have t2 := mul_le_mul_of_nonneg_left hB (abs_nonneg A)
    have t3 : |A / B| * |val b| * |B| = |A| * |val b| := by
      rw [abs_div]; field_simp
    have t4 : 1 / 2 ^ 42 * (3 / 4) * |A / B| * (|val b| * |B|) = 1 / 2 ^ 42 * (3 / 4) * (|A| * |val b|) := by
      rw [← t3]; ring
    rw [t4]
    have t5 := mul_le_mul_of_nonneg_left hbl (abs_nonneg A)
    have t6 : 0 ≤ |A| * |B| := by positivity
    linarith only [t, t1, t2, t5, t6]
  have hqa : |val a / val b| ≤ 2 * |A / B| := by
    have := abs_sub_abs_le_abs_sub (val a / val b) (A / B)
    linarith only [this, hq, abs_nonneg (A / B)]
  obtain ⟨f, e⟩ := divM_err m fa fb hb0 (by
    refine hqa.trans (le_trans (?_ : _ ≤ (2 : ℝ) ^ 41) (by
      rw [show (2 : ℝ) ^ 41 = 2 ^ (41 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    linarith only [hQ2])
  rw [two_u_52] at e
  obtain ⟨r1, r2⟩ := range_of (f := A / B) (le_trans (by norm_num) hQ1) (hQ2.trans (by norm_num))
  refine ⟨r1, r2, f, ?_⟩
  have t := abs_sub_le (val (ExecFloat.Binary.div a b m)) (val a / val b) (A / B)
  have hη : 2 * η ≤ 1 / 2 ^ 160 * |A / B| := by
    refine two_eta_le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hQ1 (by positivity)))
    norm_num
  linarith only [t, e, hq, hqa, hη, abs_nonneg (A / B)]

theorem one_spec : Fin64 one64 ∧ val one64 = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold one64; rw [v]; norm_num⟩

/-- `cot`, `csc` and `sec` as quotients of the two values `s` and `c`. -/
private theorem div_spec (k : Kind) (m : Mode) {s c : Binary64} {x : ℝ}
    (hs : k ≠ .sec → Fin64 s ∧ |val s - Real.sin x| ≤ 1 / 2 ^ 44 * |Real.sin x| ∧ 1 / 2 ^ 40 ≤ |Real.sin x|)
    (hc : k ≠ .csc → Fin64 c ∧ |val c - Real.cos x| ≤ 1 / 2 ^ 44 * |Real.cos x| ∧ 1 / 2 ^ 40 ≤ |Real.cos x|) :
    KerOK (match k with
      | .cot => ExecFloat.Binary.div c s m
      | .csc => ExecFloat.Binary.div one64 s m
      | .sec => ExecFloat.Binary.div one64 c m) (k.F x) := by
  obtain ⟨f1, v1⟩ := one_spec
  have e1 : |val one64 - 1| ≤ 1 / 2 ^ 44 * |(1 : ℝ)| := by
    rw [v1, sub_self, abs_zero]; positivity
  have h1 : (1 : ℝ) / 2 ^ 40 ≤ |(1 : ℝ)| := by rw [abs_one]; norm_num
  cases k
  · obtain ⟨fs, es, ls⟩ := hs (by decide)
    obtain ⟨fc, ec, lc⟩ := hc (by decide)
    exact quot_spec m fc fs ec es lc ls (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  · obtain ⟨fs, es, ls⟩ := hs (by decide)
    exact quot_spec m f1 fs e1 es h1 ls abs_one.le (Real.abs_sin_le_one _)
  · obtain ⟨fc, ec, lc⟩ := hc (by decide)
    exact quot_spec m f1 fc e1 ec h1 lc abs_one.le (Real.abs_cos_le_one _)

private theorem scp_val (m : Mode) (c : Bool) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val
    x|) :
    Fin64 (scpKerM m c scpW x) ∧
      |val (scpKerM m c scpW x) - scpFun c (F32.val x)| ≤ 1 / 2 ^ 44 * |scpFun c (F32.val x)| ∧
      1 / 2 ^ 40 ≤ |scpFun c (F32.val x)| := by
  obtain ⟨f, e, l⟩ := scpKer_spec Mathri.Sin.F32.CR.CellPoly.Gen.ker m c hx hlo
  refine ⟨f, ?_, le_trans (by norm_num) l⟩
  have hη : 2 * η ≤ 1 / 2 ^ 60 * |scpFun c (F32.val x)| :=
    two_eta_le.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left l (by positivity)))
  linarith only [e, hη, abs_nonneg (scpFun c (F32.val x))]

theorem kerPlain_spec (k : Kind) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    KerOK (kerPlain k m x) (k.F (F32.val x)) := by
  have := div_spec k m (s := scpKerM m false scpW x) (c := scpKerM m true scpW x) (x := F32.val x)
    (fun _ => scp_val m false hx hlo) (fun _ => scp_val m true hx hlo)
  cases k <;> exact this

private theorem row_val (m : Mode) (c : Bool) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 1048576) :
    Fin64 (kerD m c x) ∧ |val (kerD m c x) - scpFun c (F32.val x)| ≤ 1 / 2 ^ 44 * |scpFun c (F32.val x)| ∧
      1 / 2 ^ 40 ≤ |scpFun c (F32.val x)| := by
  obtain ⟨f, l, e⟩ := Mathri.Sin.Row.kerD_err m c hx hlo hhi
  refine ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), le_trans (by norm_num) l⟩

set_option maxHeartbeats 1000000 in
/-- **The tangent's kernel for `cot`.** -/
private theorem kerCot_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 1048576) : KerOK (kerCot m x) (Real.cot (F32.val x)) := by
  have hnx : F32.val (-x) = -F32.val x := F32.val_neg hx
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := rdM_err m rdOK_128 (F32.neg_fin hx) (by rw [hnx, abs_neg]; exact hlo)
    (by rw [hnx, abs_neg]; exact hhi)
  rw [hnx] at hρ hRρ
  rw [abs_neg] at hRρ
  obtain ⟨hs32, hc32, hsc⟩ := Mathri.Tan.f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact hlo)
    (by norm_num; exact hhi)
  unfold kerCot
  dsimp only
  generalize rdM m 0x40445f306dc9c883 0x3f80000000000000 (-x) = q at *
  obtain ⟨r, k⟩ := q
  dsimp only at *
  have hp := Real.pi_pos
  have hj128 : (k.toNat + 64) % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hi : (((k + 64#32) &&& 127#32) <<< 2).toNat = 4 * ((k.toNat + 64) % 128) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, BitVec.toNat_add, show (64#32).toNat = 64 from rfl]
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (((k.toNat + 64) % 128 : ℕ) : ℤ) = K + 64 - 128 * t :=
    ⟨(K + 64) / 128, by push_cast; omega⟩
  generalize (k.toNat + 64) % 128 = j at hj128 hi ht
  have hjr : (j : ℝ) = K + 64 - 128 * t := by exact_mod_cast ht
  set X := F32.val x
  set R := val r
  set ρ := -X / Real.pi - K / 128 with hρd
  have hρ' : |ρ| ≤ 1 / 2 ^ 8 + 1 / 70000 := hρ.trans (by norm_num)
  have hRb : |R| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub R ρ
    linarith only [a, hRρ, hρ', hhi]
  -- the angle of the row is `π/2 - x` but for a multiple of `π`
  have hang : Real.pi * (j / 128 + ρ) = Real.pi / 2 - X - t * Real.pi := by
    rw [hjr, hρd]; field_simp; ring
  have hcos : |Real.cos (Real.pi * (j / 128 + ρ))| = |Real.sin X| := by
    rw [hang, Real.cos_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      Real.cos_pi_div_two_sub]
  have htan : Real.tan (Real.pi * (j / 128 + ρ)) = Real.cot X := by
    rw [hang, Real.tan_sub_int_mul_pi, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos,
      Real.cot_eq_cos_div_sin, inv_div]
  have hsin : |Real.sin (Real.pi * (j / 128 + ρ))| = |Real.cos X| := by
    rw [hang, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      Real.sin_pi_div_two_sub]
  have hφs := Mathri.Tan.Row.phi_le_sin (by omega : j < 192) (hρ'.trans (by norm_num))
  have hφc := Mathri.Tan.Row.phi_le_sin (by omega : j + 64 < 192) (hρ'.trans (by norm_num))
  rw [hsin] at hφs
  rw [Mathri.Tan.Row.sin_row64, hcos] at hφc
  have hs0 : 0 < |Real.sin X| := lt_of_lt_of_le (by positivity) hs32
  have hc0 : 0 < |Real.cos X| := lt_of_lt_of_le (by positivity) hc32
  have hS1 := Real.abs_sin_le_one X
  have hC1 := Real.abs_cos_le_one X
  -- `π|ρ|` against the product of the sine and the cosine
  have hπρ : Real.pi * |ρ| ≤ 4 * (|Real.sin X| * |Real.cos X|) := by
    have h2 := Real.sin_sq_add_cos_sq X
    rw [← sq_abs (Real.sin X), ← sq_abs (Real.cos X)] at h2
    have hone : 1 ≤ |Real.sin X| + |Real.cos X| := by
      have a := mul_le_of_le_one_right (abs_nonneg (Real.sin X)) hS1
      have b := mul_le_of_le_one_right (abs_nonneg (Real.cos X)) hC1
      rw [← sq] at a b
      linarith only [h2, a, b]
    have a := mul_le_mul_of_nonneg_right hφs hs0.le
    have b := mul_le_mul_of_nonneg_right hφc hc0.le
    have c := mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ Real.pi * |ρ|)
    linarith only [a, b, c]
  have hδ : |Real.pi * (R - ρ)| ≤ 1 / 2 ^ 48 * (|Real.sin X| * |Real.cos X|) := by
    rw [abs_mul, abs_of_pos hp]
    have a := mul_le_mul_of_nonneg_left hRρ hp.le
    have b := mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : 0 ≤ |X| / 2 ^ 105)
    linarith only [a, b, hπρ, hhi, hsc]
  have hsm : |Real.pi * (j / 128 + R) - Real.pi * (j / 128 + ρ)| ≤
      1 / 2 ^ 38 * |Real.cos (Real.pi * (j / 128 + ρ))| := by
    rw [← mul_sub, add_sub_add_left_eq_sub, hcos]
    refine hδ.trans ?_
    have a := mul_le_mul_of_nonneg_left hC1 hs0.le
    linarith only [a, hs0]
  have hcn : Real.cos (Real.pi * (j / 128 + ρ)) ≠ 0 := abs_pos.1 (hcos ▸ hs0)
  obtain ⟨m1, m2⟩ := Mathri.Tan.Row.tan_move hcn hsm
  rw [← mul_sub, add_sub_add_left_eq_sub, hcos, htan] at m2
  rw [hcos] at m1
  have hT : |Real.cot X| = |Real.cos X| / |Real.sin X| := by rw [Real.cot_eq_cos_div_sin, abs_div]
  have hT0 := abs_nonneg (Real.cot X)
  have hT32 : |Real.cot X| ≤ 2 ^ 32 := by
    rw [hT, div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hs32 (by positivity : (0 : ℝ) ≤ 2 ^ 32)
    linarith only [this, hC1]
  have hTl : 1 / 2 ^ 32 ≤ |Real.cot X| := by
    rw [hT, le_div_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 32)
    linarith only [this, hc32]
  have hd : |Real.tan (Real.pi * (j / 128 + R)) - Real.cot X| ≤ 1 / 2 ^ 47 * |Real.cot X| := by
    refine m2.trans ?_
    have a : |Real.pi * (R - ρ)| / |Real.sin X| ^ 2 ≤ 1 / 2 ^ 48 * |Real.cot X| := by
      rw [div_le_iff₀ (by positivity), hT]
      have e : 1 / 2 ^ 48 * (|Real.cos X| / |Real.sin X|) * |Real.sin X| ^ 2 =
          1 / 2 ^ 48 * (|Real.sin X| * |Real.cos X|) := by field_simp
      rw [e]; exact hδ
    have b := mul_le_mul_of_nonneg_left a (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 37)
    linarith only [b, hT0]
  have hc' : 1 / 2 ^ 33 ≤ |Real.cos (Real.pi * (j / 128 + R))| := by linarith only [m1, hs32]
  have hT1 : |Real.tan (Real.pi * (j / 128 + R))| ≤ 2 ^ 33 := by
    have a := abs_sub_abs_le_abs_sub (Real.tan (Real.pi * (j / 128 + R))) (Real.cot X)
    linarith only [a, hd, hT32]
  obtain ⟨kf, ke⟩ := ktanM_err m hi hj128 hR hRb rfl rfl (le_trans (by norm_num) hc')
    (hT1.trans (by norm_num))
  generalize Real.tan (Real.pi * (j / 128 + R)) = T1 at ke hd hT1
  have hW : (1 + |T1|) / |Real.cos (Real.pi * (j / 128 + R))| ≤ 2 ^ 70 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hc')]
    have := mul_le_mul_of_nonneg_left hc' (by positivity : (0 : ℝ) ≤ 2 ^ 70)
    linarith only [this, hT1]
  obtain ⟨r1, r2⟩ := range_of (f := Real.cot X) (le_trans (by norm_num) hTl) (hT32.trans (by norm_num))
  refine ⟨r1, r2, kf, ?_⟩
  have t := abs_sub_le (val (ktanM m (((k + 64#32) &&& 127#32) <<< 2) r)) T1 (Real.cot X)
  have a := abs_sub_abs_le_abs_sub T1 (Real.cot X)
  linarith only [t, a, ke, hd, hW, hTl, hT0]

theorem kerFma_spec (k : Kind) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 1048576) : KerOK (kerFma k m x) (k.F (F32.val x)) := by
  have := div_spec k m (s := kerD m false x) (c := kerD m true x) (x := F32.val x)
    (fun _ => row_val m false hx hlo hhi) (fun _ => row_val m true hx hlo hhi)
  cases k
  · have := kerCot_spec m hx hlo hhi
    rwa [Real.cot_eq_cos_div_sin] at this
  · exact this
  · exact this

end Mathri.Special.Cot
