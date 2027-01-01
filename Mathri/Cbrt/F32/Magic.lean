/-
`cbrtf` from a cube root in binary64 (`coreF`), here the magic-constant cube root `Mathri.Cbrt.Magic.mgCore` in binary64 (the input extended
exactly, so a subnormal is a normal binary64): `rnd(mgCore(ext x))` on a finite nonzero `x`, `x + x`
on `±0`, `±∞` and NaN. In every rounding mode: the core is within `ρ·|∛x|` of `∛x`
(`Mathri.Cbrt.Magic.core_tier`), and rounding it adds at most two binary32 ulp of `∛x`
(`round_close`), so `ρ·2^24 + 2 ≤ 2^p` gives `CbrtSpec32 _ p`.
-/
module

public import Mathri.Cbrt.Magic.Tier
public import Mathri.Cbrt.Spec
public import Mathri.IR.Mode
import Mathri.Cbrt.F32.CR.Spec
import Mathri.Cbrt.F32.Dec
import Mathri.F32.CellIn
import Mathri.F32.RoundUlp
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.F32 (inf32 ninf32)
open Mathri.Cbrt.Magic

/-! ## The model and the program -/

/-- The model of `cbrtf` from a core in binary64. -/
noncomputable def coreF (m : Mode) (core : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let a := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  if (a - 1#32).toNat < (0x7f7fffff#32).toNat then rndM m (core (extM m x))
  else ExecFloat.Binary.add x x m

/-- The model of `cbrtf` from the core `mgCore`. -/
noncomputable def mgF (m : Mode) (fma : Bool) (ws : List ℕ) : Binary32 → Binary32 :=
  coreF m (mgCore m fma ws)

/-- The program around a core on `xd` in `v# 0`. -/
def coreFIR (core : Exp [.f64, .u32, .u32, .f32] .f64) : Exp [.f32] .f32 :=
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrtf by a magic-constant cube root in binary64.") (.bits (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.let_ "xd" (.ext (v# 2)) (.rnd core))
    (.note (.rem "Zero, infinities and NaN: x + x.") (.add (v# 2) (v# 2)))))

/-- The program. -/
def mgFn (name : String) (fma : Bool) (ws : List ℕ) : Fn1 := ⟨name, coreFIR (mgCoreIR fma ws)⟩

theorem mgFn_runM (name : String) (fma : Bool) (ws : List ℕ) (m : Mode) (x : Binary32) :
    (mgFn name fma ws).runM m x = mgF m fma ws x := by
  unfold mgFn Fn1.runM coreFIR mgF coreF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, mgCoreIR_evalM]
  rfl

/-! ## From the core to binary32 -/

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
/-- `ulp v ≤ 2^(E-24)` for a nonzero `v` below `2^E`, `E ≥ -125`. -/
private theorem ulp_le_of_lt {v : ℝ} {E : ℤ} (hv : v ≠ 0) (hE : -125 ≤ E) (h : |v| < 2 ^ E) :
    Mathri.F32.ulp v ≤ 2 ^ (E - 24) := by
  set M := magnitude binaryRadix v
  have hME : M ≤ E := magnitude_le_of_abs_lt_bpow binaryRadix v E hv (by
    rw [Mathri.F32.bpow_two]; exact h)
  have : Mathri.F32.ulp v = 2 ^ (max (M - 24) (-149)) := by
    unfold Mathri.F32.ulp Model.ulpAt
    rw [ulp.of_ne_zero _ _ _ hv]
    unfold cexp Model.fexpOf fltExp
    simp only [bpow, binaryRadix, Radix.toReal, Mathri.F32.fmt_frac, Mathri.F32.fmt_minSub]
    push_cast; rfl
  rw [this]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **A rounding in any mode of a real within `ρ·|c|` of `c`** is within `ρ·2^24 + 2` ulp of `c`. -/
theorem round_close (m : Mode) {c y ρ : ℝ} (hc : (2 : ℝ) ^ (-50 : ℤ) ≤ |c|) (hρ : ρ ≤ 1 / 100)
    (hρ0 : 0 ≤ ρ) (hy : |y - c| ≤ ρ * |c|) :
    |Model.roundAt Mathri.F32.fmt y m - c| ≤ (ρ * 2 ^ 24 + 2) * Mathri.F32.ulp c := by
  obtain ⟨k, hk, hu, hck, -⟩ := Mathri.F32.ulp_spec c
  have hc0 : 0 < |c| := lt_of_lt_of_le (by positivity) hc
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hy1 : |y| ≤ 101 / 100 * |c| := by
    have := abs_sub_abs_le_abs_sub y c
    nlinarith only [this, hy, hρ, hc0]
  have hy2 : |y| < 2 ^ (k + 25) := by
    have : (2 : ℝ) ^ (k + 25) = 2 * 2 ^ (k + 24) := by
      rw [show k + 25 = (k + 24) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
    rw [this]; nlinarith only [hy1, hck, hc0]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_sub, abs_neg] at hy
    have : ρ * |c| < |c| := by nlinarith only [hρ, hc0]
    linarith only [hy, this, hc0]
  have h1 := Mathri.F32.roundAt_err_ulp m y
  have h2 : Mathri.F32.ulp y ≤ 2 ^ (k + 25 - 24) := ulp_le_of_lt hy0 (by omega) hy2
  have h3 : (2 : ℝ) ^ (k + 25 - 24) = 2 * 2 ^ k := by
    rw [show k + 25 - 24 = k + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have h4 : |c| < 2 ^ 24 * 2 ^ k := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    simpa [add_comm] using hck
  calc |Model.roundAt Mathri.F32.fmt y m - c|
      ≤ |Model.roundAt Mathri.F32.fmt y m - y| + |y - c| := abs_sub_le _ _ _
    _ ≤ 2 * 2 ^ k + ρ * |c| := by linarith only [h1, h2, h3, hy]
    _ ≤ 2 * 2 ^ k + ρ * (2 ^ 24 * 2 ^ k) := by
        have := mul_le_mul_of_nonneg_left h4.le hρ0
        linarith only [this]
    _ = (ρ * 2 ^ 24 + 2) * Mathri.F32.ulp c := by rw [hu]; ring


/-! ## The promise -/

/-- A core within `ρ·|∛x|` of `∛x` on a normal `x`. -/
def CoreOK (core : Binary64 → Binary64) (rho : ℝ) : Prop :=
  ∀ x : Binary64, Fin64 x → 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 →
    val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) →
    Fin64 (core x) ∧ |val (core x) - cbrt (val x)| ≤ rho * |cbrt (val x)|

/-- **`cbrtf` on finite nonzero inputs.** -/
theorem coreF_main (m : Mode) {core : Binary64 → Binary64} {rho : ℝ} (h : CoreOK core rho) (hρ : rho ≤ 1 / 100) (hρ0 : 0 ≤ rho)
    {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x ≠ 0) :
    Mathri.F32.Fin32 (coreF m core x) ∧
      |Mathri.F32.val (coreF m core x) - cbrt (Mathri.F32.val x)| ≤
        (rho * 2 ^ 24 + 2) * Mathri.F32.ulp (cbrt (Mathri.F32.val x)) := by
  unfold coreF
  simp only
  rw [ite_eq_left (cb_test hx h0)]
  obtain ⟨hw, hE1, hE2, -, hv⟩ := dec m hx h0
  obtain ⟨fe, ve⟩ := extM_spec m hx
  obtain ⟨fy, ey⟩ := h _ fe (by omega) (by omega) (by rw [ve]; exact hv)
  rw [ve] at ey
  obtain ⟨hT1, hT2⟩ := cbrt_range hx h0
  have hyb : |val (core (extM m x))| ≤ 2 ^ 44 := by
    have := abs_sub_abs_le_abs_sub (val (core (extM m x))) (cbrt (Mathri.F32.val x))
    have h1 : rho * |cbrt (Mathri.F32.val x)| ≤ 1 / 100 * 2 ^ 43 := by
      calc rho * |cbrt (Mathri.F32.val x)| ≤ 1 / 100 * |cbrt (Mathri.F32.val x)| :=
            mul_le_mul_of_nonneg_right hρ (abs_nonneg _)
        _ ≤ 1 / 100 * 2 ^ 43 := by linarith only [hT2]
    nlinarith only [this, ey, h1, hT2]
  have hmax : (2 : ℝ) ^ 44 ≤ (Model.posMaxFinite Mathri.F32.fmt).toReal := by
    rw [Mathri.F32.posMax_eq]; norm_num
  obtain ⟨f32, v32⟩ := Mathri.F32.rndM_roundAt m fy (hyb.trans hmax)
  refine ⟨f32, ?_⟩
  rw [v32]
  exact round_close m hT1 hρ hρ0 ey

/-- `±∞`. -/
theorem coreF_inf (m : Mode) (core : Binary64 → Binary64) :
    coreF m core inf32 = inf32 ∧ coreF m core ninf32 = ninf32 := by
  constructor <;>
  · unfold coreF
    simp +decide only [Mathri.F32.inf32, Mathri.F32.ninf32, ite_false]
    cases m <;> decide

/-- NaN. -/
theorem coreF_nan (m : Mode) (core : Binary64 → Binary64) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (coreF m core x) = true := by
  unfold coreF
  simp only
  rw [ite_eq_right (cb_test_nan hx)]
  exact add_nan hx m

/-- `±0`. -/
theorem coreF_zero (m : Mode) (core : Binary64 → Binary64) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (h0 : Mathri.F32.val x = 0) : coreF m core x = x := by
  have hw := Mathri.F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (Mathri.F32.val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold coreF
    simp +decide only [ite_false]
    cases m <;> decide

/-- **The promise** from a core's error, in every rounding mode. -/
theorem coreF_spec (m : Mode) {core : Binary64 → Binary64} {rho : ℝ} {p : ℤ}
    (h : CoreOK core rho) (hρ : rho ≤ 1 / 100) (hρ0 : 0 ≤ rho)
    (hp : rho * 2 ^ 24 + 2 ≤ 2 ^ p) : CbrtSpec32 (coreF m core) p := by
  obtain ⟨i1, i2⟩ := coreF_inf m core
  refine ⟨fun x hx => ?_, i1, i2, fun x hx => coreF_nan m core hx,
      fun x hx h0 => coreF_zero m core hx h0⟩
  by_cases h0 : Mathri.F32.val x = 0
  · rw [coreF_zero m core hx h0, h0, cbrt_zero]
    refine ⟨hx, ?_⟩
    simp only [sub_self, abs_zero]
    obtain ⟨c, -, hc, -⟩ := Mathri.F32.ulp_spec (0 : ℝ)
    rw [hc]; positivity
  · obtain ⟨f, e⟩ := coreF_main m h hρ hρ0 hx h0
    refine ⟨f, e.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hp (by
      obtain ⟨c, -, hc, -⟩ := Mathri.F32.ulp_spec (cbrt (Mathri.F32.val x))
      rw [hc]; positivity)


/-- **The promise** of a tier, in every rounding mode. -/
theorem mgF_spec (m : Mode) (fma : Bool) {ws : List ℕ} {phi : List ℚ} {psi rho : ℚ} {p : ℤ}
    (h : tierOK fma ws phi psi rho = true) (hρ : (rho : ℝ) ≤ 1 / 100) (hρ0 : (0 : ℝ) ≤ rho)
    (hp : (rho : ℝ) * 2 ^ 24 + 2 ≤ 2 ^ p) : CbrtSpec32 (mgF m fma ws) p :=
  coreF_spec m (fun _ hx h1 h2 hv => core_tier m fma h hx h1 h2 hv) hρ hρ0 hp

/-- The program keeps the promise in every rounding mode. -/
theorem mgFn_specM (name : String) (m : Mode) (fma : Bool) {ws : List ℕ} {phi : List ℚ}
    {psi rho : ℚ} {p : ℤ} (h : tierOK fma ws phi psi rho = true) (hρ : (rho : ℝ) ≤ 1 / 100)
    (hρ0 : (0 : ℝ) ≤ rho) (hp : (rho : ℝ) * 2 ^ 24 + 2 ≤ 2 ^ p) :
    CbrtSpec32 ((mgFn name fma ws).runM m) p := by
  rw [show (mgFn name fma ws).runM m = mgF m fma ws from funext (mgFn_runM name fma ws m)]
  exact mgF_spec m fma h hρ hρ0 hp

/-- The program keeps the promise (round-to-nearest). -/
theorem mgFn_spec (name : String) (fma : Bool) {ws : List ℕ} {phi : List ℚ} {psi rho : ℚ}
    {p : ℤ} (h : tierOK fma ws phi psi rho = true) (hρ : (rho : ℝ) ≤ 1 / 100)
    (hρ0 : (0 : ℝ) ≤ rho) (hp : (rho : ℝ) * 2 ^ 24 + 2 ≤ 2 ^ p) :
    CbrtSpec32 (mgFn name fma ws).run p := by
  have e : (mgFn name fma ws).run = (mgFn name fma ws).runM .nearest :=
    funext fun x => (Fn1.runM_nearest _ x).symm
  rw [e]
  exact mgFn_specM name .nearest fma h hρ hρ0 hp

end Mathri.Cbrt.F32
