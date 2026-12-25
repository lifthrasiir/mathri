/-
`cbrt` from the magic-constant cube root `Mathri.Cbrt.Magic.mgCore`: the core itself on a normal
`x`; on a subnormal `x`, `2^-18·mgCore(2^54·x)` (both scalings exact); `x + x` on `±0`, `±∞` and
NaN. In every rounding mode: the core is within `ρ·|∛x|` of `∛x` (`Mathri.Cbrt.Magic.core_tier`), so
`ρ·2^53 ≤ 2^p` gives `CbrtSpec64 _ p`.
-/
module

public import Mathri.Cbrt.Magic.Tier
public import Mathri.Cbrt.F64.Spec
public import Mathri.IR.Mode64
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.ModeZiv
import Mathri.F64.EndsX
import Mathri.F64.EFT
import Mathri.Cbrt.F64.CR.Spec

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Cbrt.Magic Mathri.Cbrt

set_option exponentiation.threshold 4000

/-! ## The model and the program -/

/-- The word of `2^54`. -/
def w54 : ℕ := 0x4350000000000000

/-- The word of `2^-18`. -/
def wm18 : ℕ := 0x3ed0000000000000

/-- The model of `cbrt` from the core `mgCore`. -/
noncomputable def mgD (m : Mode) (fma : Bool) (ws : List ℕ) (x : Binary64) : Binary64 :=
  let a := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if (a - 0x10000000000000#64).toNat < (0x7fe0000000000000#64).toNat then mgCore m fma ws x
  else if (a - 1#64).toNat < (0xfffffffffffff#64).toNat then
    mul64M m (mgCore m fma ws (mul64M m x (f64w w54))) (f64w wm18)
  else ExecFloat.Binary.add x x m

/-- The program, on `x` in context `[x]`. -/
def mgDIR (fma : Bool) (ws : List ℕ) : Exp [.f64] .f64 :=
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrt by a magic-constant cube root.") (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64))
    (.let_ "xs" (v# 2) (mgCoreIR fma ws))
    (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0xfffffffffffff#64))
      (.let_ "xs" (.note (.rem "\nSubnormal x: cbrt(x) = 2^-18 * cbrt(x * 2^54).")
          (.mul64 (v# 2) (.f64 w54))) (.mul64 (mgCoreIR fma ws) (.f64 wm18)))
      (.note (.rem "\nZero, infinities and NaN: x + x.") (.add64 (v# 2) (v# 2))))))

/-- The program. -/
def mgDn (name : String) (fma : Bool) (ws : List ℕ) : Fn1D := ⟨name, mgDIR fma ws⟩

theorem mgDn_runM (name : String) (fma : Bool) (ws : List ℕ) (m : Mode) (x : Binary64) :
    (mgDn name fma ws).runM m x = mgD m fma ws x := by
  unfold mgDn Fn1D.runM mgDIR mgD
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, mgCoreIR_evalM]


/-! ## The scalings -/

theorem w54_spec : Fin64 (f64w w54) ∧ val (f64w w54) = 2 ^ 54 := by
  obtain ⟨f, v⟩ := val_ofNatBits_normal false 1077 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f, ?_⟩
  simp only [w54, f64w]
  rw [show (0x4350000000000000 : ℕ) = (if false = true then 2 ^ 63 else 0) + 1077 * 2 ^ 52 + 0 by
    norm_num, v]
  norm_num

theorem wm18_spec : Fin64 (f64w wm18) ∧ val (f64w wm18) = 2 ^ (-18 : ℤ) := by
  obtain ⟨f, v⟩ := val_ofNatBits_normal false 1005 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f, ?_⟩
  simp only [wm18, f64w]
  rw [show (0x3ed0000000000000 : ℕ) = (if false = true then 2 ^ 63 else 0) + 1005 * 2 ^ 52 + 0 by
    norm_num, v]
  norm_num

/-- A finite binary64 of magnitude at least `2^-1022` is a normal word. -/
theorem decode64 {y : Binary64} (hy : Fin64 y) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 ∧
    ExecFloat.Binary.toNatBits y % 2 ^ 63 < 2047 * 2 ^ 52 ∧
    val y = (if ExecFloat.Binary.toNatBits y < 2 ^ 63 then 1 else -1) *
      wordAbs (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
  have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    by_contra hc
    exact absurd (abs_val_lt_of_word (x := y) (by omega)) (not_lt.2 h)
  exact ⟨h52, sp64_fin_lt hy, val_word hy h52⟩


/-! ## The promise -/

theorem guard_normal {x : Binary64} (hx : Fin64 x) :
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      0x10000000000000#64).toNat < (0x7fe0000000000000#64).toNat) ↔
      2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have := sp64_fin_lt hx
  rw [BitVec.toNat_sub, word64_abs_toNat, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl]
  omega

theorem guard_sub {x : Binary64} (hx : Fin64 x) :
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      1#64).toNat < (0xfffffffffffff#64).toNat) ↔
      1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52 :=
          by
  have := sp64_fin_lt hx
  rw [BitVec.toNat_sub, word64_abs_toNat, show (1#64).toNat = 1 from rfl,
    show (0xfffffffffffff#64).toNat = 0xfffffffffffff from rfl]
  omega

/-- **`cbrt` on finite nonzero inputs.** -/
theorem mgD_main (m : Mode) (fma : Bool) {ws : List ℕ} {phi : List ℚ} {psi rho : ℚ}
    (h : tierOK fma ws phi psi rho = true) (hρ : (rho : ℝ) ≤ 1 / 100) (_hρ0 : (0 : ℝ) ≤ rho)
    {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    Fin64 (mgD m fma ws x) ∧ |val (mgD m fma ws x) - cbrt (val x)| ≤ (rho : ℝ) * |cbrt
        (val x)| := by
  unfold mgD
  simp only
  by_cases h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
  · rw [ite_eq_left ((guard_normal hx).2 h1)]
    exact core_tier m fma h hx h1 (sp64_fin_lt hx) (val_word hx h1)
  · rw [ite_eq_right (fun hh => h1 ((guard_normal hx).1 hh))]
    have hw1 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      by_contra hc
      apply h0
      have he : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0 := by omega
      rw [val_of_word_sub x he, show ExecFloat.Binary.toNatBits x % 2 ^ 52 = 0 by omega]
      simp
    rw [ite_eq_left ((guard_sub hx).2 ⟨hw1, by omega⟩)]
    obtain ⟨f54, v54⟩ := w54_spec
    obtain ⟨f18, v18⟩ := wm18_spec
    have hg := onGrid_val hx
    have hxlt : |val x| < 2 ^ (-1022 : ℤ) := abs_val_lt_of_word (by omega)
    have hxge : (2 : ℝ) ^ (-1074 : ℤ) ≤ |val x| := abs_ge_of_grid hg h0
    have hsc : OnGrid (val x * val (f64w w54)) := by
      rw [v54]
      obtain ⟨M, e, hv, hM, he⟩ := hg
      exact ⟨M, e + 54, by rw [hv, zpow_add₀ (by norm_num)]; norm_num; ring, hM, by omega⟩
    have h54 : |val x * val (f64w w54)| ≤ 2 ^ (1023 : ℤ) := by
      rw [v54, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
      have : |val x| * 2 ^ 54 ≤ 2 ^ (-1022 : ℤ) * 2 ^ 54 :=
        mul_le_mul_of_nonneg_right hxlt.le (by positivity)
      refine this.trans ?_
      refine le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^
          (1023 : ℤ))
    obtain ⟨fx', vx'⟩ := mulM_exact m hx f54 h54 hsc
    rw [v54] at vx'
    set x' := mul64M m x (f64w w54) with hx'd
    have hx'ge : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x'| := by
      rw [vx', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
      calc (2 : ℝ) ^ (-1020 : ℤ) = 2 ^ (-1074 : ℤ) * 2 ^ 54 := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hxge (by positivity)
    have hx'lt : |val x'| < 1 := by
      rw [vx', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
      have hlt : |val x| * 2 ^ 54 < 2 ^ (-1022 : ℤ) * 2 ^ 54 :=
        mul_lt_mul_of_pos_right hxlt (by positivity)
      calc |val x| * 2 ^ 54 < 2 ^ (-1022 : ℤ) * 2 ^ 54 := hlt
        _ ≤ 1 := by norm_num
    obtain ⟨d1, d2, d3⟩ := decode64 fx' (le_trans (by norm_num) hx'ge)
    obtain ⟨fy, ey⟩ := core_tier m fma h fx' d1 d2 d3
    have hc : cbrt (val x') = 2 ^ (18 : ℤ) * cbrt (val x) := by
      rw [vx', show (2 : ℝ) ^ 54 = 2 ^ (3 * 18 : ℤ) by norm_num, mul_comm, cbrt_mul,
        cbrt_two_zpow_three]
    have hcge : (2 : ℝ) ^ (-340 : ℤ) ≤ |cbrt (val x')| := by
      rw [← cbrt_abs, ← cbrt_two_zpow_three (-340)]
      exact cbrt_le_cbrt (by rw [show (2 : ℝ) ^ (3 * (-340 : ℤ)) = 2 ^
          (-1020 : ℤ) by norm_num]; exact hx'ge)
    have hcle : |cbrt (val x')| ≤ 1 := by
      rw [← cbrt_abs, ← (cbrt_eq_of_pow3 (by norm_num : (1 : ℝ) ^ 3 = 1))]
      exact cbrt_le_cbrt hx'lt.le
    set y' := mgCore m fma ws x' with hy'd
    have ey' : |val y' - cbrt (val x')| ≤ (rho : ℝ) * |cbrt (val x')| := ey
    have h3 : (rho : ℝ) * |cbrt (val x')| ≤ 1 / 100 * |cbrt (val x')| :=
      mul_le_mul_of_nonneg_right hρ (abs_nonneg _)
    have hy1 : (2 : ℝ) ^ (-341 : ℤ) ≤ |val y'| := by
      have := abs_sub_abs_le_abs_sub (cbrt (val x')) (val y')
      have h2 := abs_sub_comm (val y') (cbrt (val x'))
      have h4 : (2 : ℝ) ^ (-341 : ℤ) * 2 = 2 ^ (-340 : ℤ) := by norm_num
      have h5 : (0 : ℝ) < 2 ^ (-340 : ℤ) := by positivity
      linarith only [this, h2, ey', h3, hcge, h4, h5]
    have hy2 : |val y'| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (val y') (cbrt (val x'))
      linarith only [this, ey', h3, hcle]
    have hz : |val y' * val (f64w wm18)| ≤ 2 ^ (1023 : ℤ) := by
      rw [v18, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-18 : ℤ))]
      have : |val y'| * 2 ^ (-18 : ℤ) ≤ 2 * 1 :=
        mul_le_mul hy2 (by norm_num) (by positivity) (by norm_num)
      exact this.trans (by norm_num)
    obtain ⟨fz, vz⟩ := mulM_spec m fy f18 hz
    have hlo1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y'| :=
      le_trans (by norm_num) hy1
    have hlo2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y' * 2 ^ (-18 : ℤ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-18 : ℤ))]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-341 : ℤ) * 2 ^ (-18 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hy1 (by positivity)
    have hvz : val (mul64M m y' (f64w wm18)) = val y' * 2 ^ (-18 : ℤ) := by
      rw [vz, v18, roundAtM_mul_two_zpow m (-18) hlo1 hlo2,
        roundAtM_of_onGrid m (onGrid_val fy)]
    refine ⟨fz, ?_⟩
    rw [hvz]
    have h18 : (2 : ℝ) ^ (-18 : ℤ) * 2 ^ (18 : ℤ) = 1 := by norm_num
    have e1 : val y' * 2 ^ (-18 : ℤ) - cbrt (val x) = 2 ^ (-18 : ℤ) * (val y' - cbrt (val x')) := by
      rw [hc]; linear_combination (cbrt (val x)) * h18
    have e2 : |cbrt (val x)| = 2 ^ (-18 : ℤ) * |cbrt (val x')| := by
      rw [hc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (18 : ℤ))]
      linear_combination (-|cbrt (val x)|) * h18
    rw [e1, e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-18 : ℤ))]
    calc 2 ^ (-18 : ℤ) * |val y' - cbrt (val x')| ≤ 2 ^ (-18 : ℤ) * (rho * |cbrt (val x')|) :=
          mul_le_mul_of_nonneg_left ey' (by positivity)
      _ = _ := by ring


/-- `±∞`. -/
theorem mgD_inf (m : Mode) (fma : Bool) (ws : List ℕ) :
    mgD m fma ws inf64 = inf64 ∧ mgD m fma ws ninf64 = ninf64 := by
  constructor <;>
  · unfold mgD
    simp +decide only [inf64, ninf64, ite_false]
    cases m <;> decide

/-- NaN. -/
theorem mgD_nan (m : Mode) (fma : Bool) (ws : List ℕ) {x : Binary64}
    (hx : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (mgD m fma ws x) = true := by
  have hn := sp64_nan_word hx
  have hw := toNatBits_lt64 x
  unfold mgD
  simp only
  have h1 : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      0x10000000000000#64).toNat < (0x7fe0000000000000#64).toNat := by
    rw [BitVec.toNat_sub, word64_abs_toNat, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
      show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl]
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
    omega
  have h2 : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      1#64).toNat < (0xfffffffffffff#64).toNat := by
    rw [BitVec.toNat_sub, word64_abs_toNat, show (1#64).toNat = 1 from rfl,
      show (0xfffffffffffff#64).toNat = 0xfffffffffffff from rfl]
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
    omega
  rw [ite_eq_right h1, ite_eq_right h2]
  exact add_nan hx m

/-- `±0`. -/
theorem mgD_zero (m : Mode) (fma : Bool) (ws : List ℕ) {x : Binary64} (hx : Fin64 x)
    (h0 : val x = 0) : mgD m fma ws x = x := by
  have hw := toNatBits_lt64 x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := sp64_zero hx h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x8000000000000000
      := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold mgD
    simp +decide only [ite_false]
    cases m <;> decide

/-- **The promise** of a tier, in every rounding mode. -/
theorem mgD_spec (m : Mode) (fma : Bool) {ws : List ℕ} {phi : List ℚ} {psi rho : ℚ} {p : ℤ}
    (h : tierOK fma ws phi psi rho = true) (hρ : (rho : ℝ) ≤ 1 / 100) (hρ0 : (0 : ℝ) ≤ rho)
    (hp : (rho : ℝ) * 2 ^ 53 ≤ 2 ^ p) : CbrtSpec64 (mgD m fma ws) p := by
  obtain ⟨i1, i2⟩ := mgD_inf m fma ws
  refine ⟨fun x hx => ?_, i1, i2, fun x hx => mgD_nan m fma ws hx,
    fun x hx h0 => mgD_zero m fma ws hx h0⟩
  have hu : 0 ≤ ulp (cbrt (val x)) := by
    obtain ⟨c, -, hc, -⟩ := ulp_spec (cbrt (val x))
    rw [hc]; positivity
  by_cases h0 : val x = 0
  · rw [mgD_zero m fma ws hx h0]
    refine ⟨hx, ?_⟩
    rw [h0, cbrt_zero] at hu ⊢
    simp only [sub_self, abs_zero]
    exact mul_nonneg (by positivity) hu
  · obtain ⟨f, e⟩ := mgD_main m fma h hρ hρ0 hx h0
    refine ⟨f, e.trans ?_⟩
    have h1 := ulp_ge (cbrt (val x))
    calc (rho : ℝ) * |cbrt (val x)| ≤ rho * (2 ^ 53 * ulp (cbrt (val x))) := by
          refine mul_le_mul_of_nonneg_left ?_ hρ0
          have : (2 : ℝ) ^ 53 * (2 ^ (-53 : ℤ) * |cbrt (val x)|) ≤ 2 ^ 53 * ulp (cbrt (val x)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have e2 : (2 : ℝ) ^ 53 * (2 ^ (-53 : ℤ) * |cbrt (val x)|) = |cbrt (val x)| := by
            rw [← mul_assoc]; norm_num
          linarith only [this, e2]
      _ = (rho * 2 ^ 53) * ulp (cbrt (val x)) := by ring
      _ ≤ 2 ^ p * ulp (cbrt (val x)) := mul_le_mul_of_nonneg_right hp hu

/-- The program keeps the promise in every rounding mode. -/
theorem mgDn_specM (name : String) (m : Mode) (fma : Bool) {ws : List ℕ} {phi : List ℚ}
    {psi rho : ℚ} {p : ℤ} (h : tierOK fma ws phi psi rho = true) (hρ : (rho : ℝ) ≤ 1 / 100)
    (hρ0 : (0 : ℝ) ≤ rho) (hp : (rho : ℝ) * 2 ^ 53 ≤ 2 ^ p) :
    CbrtSpec64 ((mgDn name fma ws).runM m) p := by
  rw [show (mgDn name fma ws).runM m = mgD m fma ws from funext (mgDn_runM name fma ws m)]
  exact mgD_spec m fma h hρ hρ0 hp

/-- The program keeps the promise (round-to-nearest). -/
theorem mgDn_spec (name : String) (fma : Bool) {ws : List ℕ} {phi : List ℚ} {psi rho : ℚ}
    {p : ℤ} (h : tierOK fma ws phi psi rho = true) (hρ : (rho : ℝ) ≤ 1 / 100)
    (hρ0 : (0 : ℝ) ≤ rho) (hp : (rho : ℝ) * 2 ^ 53 ≤ 2 ^ p) :
    CbrtSpec64 (mgDn name fma ws).run p := by
  have e : (mgDn name fma ws).run = (mgDn name fma ws).runM .nearest :=
    funext fun x => (Fn1D.runM_nearest _ x).symm
  rw [e]
  exact mgDn_specM name .nearest fma h hρ hρ0 hp

end Mathri.Cbrt.F64
