/-
The programs that the table-free `sinpi`, `cospi` and `tanpi` (`Mathri.Pi.F64.Mod1.Shell`, `TanShell`) call
outside `2^-60 ≤ |x| < 2^43`, light enough to run on all lanes at once:

    |x| < 2^-60:  x·RN(π), and 1 for cospi
    |x| < 2^53:   the main path at x - ((x + B) - B), B = 1.5·2^54: x less a multiple of 4, exactly
    beyond:       x is an even integer: the zero of its sign, 1 for cospi
    otherwise     NaN
-/
module

public import Mathri.Pi.F64.Mod1.TanShell
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Pi.Mod1D

open Mathri.IR Mathri.F64 Mathri.Pi Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `1.5·2^54`. -/
def wFour : Nat := 0x4358000000000000

/-- `x` less the multiple of 4 nearest to it. -/
def mod4 (x : Binary64) : Binary64 := x - (x + f64w wFour - f64w wFour)

/-- The main path of `fn`, and its program. -/
def mainU (fn : PiFn) (k : Binary64 → Binary64 → Binary64) (ux : BitVec 64) (x : Binary64) : Binary64 :=
  match fn with
  | .sin => sinMainU k ux x
  | .cos => cosMainF k x
  | .tan => tanMainU k ux x

def mainIR {Γ : List Ty} (fn : PiFn) (k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64) :
    Exp (.u64 :: .u64 :: .f64 :: Γ) .f64 :=
  match fn with
  | .sin => sinMainIR k
  | .cos => cosMainIR k
  | .tan => tanMainIR k

theorem mainIR_eval {Γ : List Ty} (fn : PiFn) {e : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64}
    {k : Binary64 → Binary64 → Binary64} (hk : KerIR e k) (ax ux : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (mainIR fn e).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x ρ))) =
      mainU fn k ux x := by
  cases fn
  exacts [sinMainU_eval hk ax ux x ρ, cosMainU_eval hk ax ux x ρ, tanMainU_eval hk ax ux x ρ]

/-- The function at an even integer, by its sign. -/
def evenF (fn : PiFn) (ux : BitVec 64) : Binary64 :=
  match fn with
  | .cos => f64w 0x3ff0000000000000
  | _ => ExecFloat.Binary.ofNatBits (ux &&& 0x8000000000000000#64).toNat

def evenIR {Γ : List Ty} (fn : PiFn) : Exp (.u64 :: .u64 :: .f64 :: Γ) .f64 :=
  match fn with
  | .cos => .f64 0x3ff0000000000000
  | _ => .ofBits64 (.and (v# 1) (.word 0x8000000000000000#64))

/-- The whole function on every argument. -/
def farF (fn : PiFn) (k : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ax := bits64 x &&& 0x7fffffffffffffff#64
  if ax.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x3c30000000000000#64).toNat then ppTiny fn x
    else if ax.toNat < (0x4340000000000000#64).toNat then mainU fn k (bits64 x) (mod4 x)
    else evenF fn (bits64 x)
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

def farIR (fn : PiFn) (k : Exp [.f64, .f64, .u64, .u64, .f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "The program for every argument, by the word of |x|: below 2^-60, below 2^53 (reduced") <|
  .note (.rem "first by a multiple of 4, exactly), even integers, and infinities and NaN.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c30000000000000#64)) (.let_ "y" (ppTinyIR fn) (.flag .underflow (v# 0) (v# 0)))
      (.ite (.ult (v# 0) (.word 0x4340000000000000#64))
        (.let_ "x4" (.sub64 (v# 2) (.sub64 (.add64 (v# 2) (.f64 wFour)) (.f64 wFour))) <|
         .let_ "ux" (v# 2) <| .let_ "ax" (v# 2) <| mainIR fn k)
        (evenIR fn)))
    (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- The function an instance names. -/
def farFn (fn : PiFn) (k : Exp [.f64, .f64, .u64, .u64, .f64, .u64, .u64, .f64] .f64) (name : String) : Fn1D :=
  ⟨name, farIR fn k⟩

theorem farFn_run (fn : PiFn) {e : Exp [.f64, .f64, .u64, .u64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64} (hk : KerIR e k) (name : String) (x : Binary64) :
    (farFn fn e name).run x = farF fn k x := by
  have h := mainIR_eval fn hk
  unfold Fn1D.run Exp.eval farFn farIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold farF; dsimp only
  split_ifs
  · cases fn <;> rfl
  · exact h _ _ _ _
  · cases fn <;> rfl
  · rfl

/-! ## The reduction modulo 4 -/

private theorem four_val : Fin64 (f64w wFour) ∧ val (f64w wFour) = 3 * 2 ^ 53 := by
  have h : Fin64 (f64w wFour) ∧ val (f64w wFour) = ((3 * 2 ^ 53 : ℚ) : ℝ) := of_decodes (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- **`mod4`** is exact: `x - 4m`, at most 2 in magnitude, and 0 or not below `2^-60`, as `x`. -/
theorem mod4_spec {x : Binary64} (fx : Fin64 x) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|) (hx : |val x| < 2 ^ 53) :
    ∃ m : ℤ, Fin64 (mod4 x) ∧ val (mod4 x) = val x - 4 * m ∧ |val (mod4 x)| ≤ 2 ∧
      (val (mod4 x) = 0 ∨ (2 : ℝ) ^ (-60 : ℤ) ≤ |val (mod4 x)|) := by
  obtain ⟨fC, vC⟩ := four_val
  unfold mod4
  set C := f64w wFour
  have hY := abs_lt.1 hx
  set k0 : ℤ := round (val x / 4) with hk0
  have hk1 : |val x / 4 - k0| ≤ 1 / 2 := abs_sub_round _
  have hk1' := abs_le.1 hk1
  have hk3 : |k0| ≤ 2 ^ 51 := by
    have : |(k0 : ℝ)| < 2 ^ 51 + 1 := by rw [abs_lt]; constructor <;> linarith only [hk1'.1, hk1'.2, hY.1, hY.2]
    rw [← Int.cast_abs] at this
    have h : |k0| < 2 ^ 51 + 1 := by exact_mod_cast this
    omega
  have hk3' := abs_le.1 hk3
  have gk : OnGrid (((3 * 2 ^ 51 + k0 : ℤ) : ℝ) * 2 ^ (2 : ℤ)) :=
    onGrid_of_int_le _ _ (by rw [abs_le]; omega) (by norm_num)
  have hz : |val x + val C| ≤ 2 ^ (1023 : ℤ) := by
    have : |val x + val C| ≤ 2 ^ 60 := by rw [vC, abs_le]; constructor <;> linarith only [hY.1, hY.2]
    exact this.trans (by norm_num)
  have fkf : Fin64 (x + C) := add_fin fx fC hz
  have hnear : |val (x + C) - (val x + val C)| ≤ 2 := by
    rw [add_val fkf]
    refine (round_nearest gk _).trans ?_
    rw [vC, show ((3 * 2 ^ 51 + k0 : ℤ) : ℝ) * 2 ^ (2 : ℤ) - (val x + 3 * 2 ^ 53) = -(4 * (val x / 4 - k0)) by
      push_cast; norm_num; ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [hk1]
  have hlo2 : (2 : ℝ) ^ (54 : ℤ) ≤ |val (x + C)| := by
    -- `x + C > 2^54`, and `2^54` is a grid point
    have g54 : OnGrid ((2 : ℝ) ^ (54 : ℤ)) := by
      have := onGrid_of_int 1 54 (by norm_num) (by norm_num); simpa using this
    rw [add_val fkf]
    refine le_trans (rn_ge g54 ?_) (le_abs_self _)
    rw [vC]; norm_num; linarith only [hY.1]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fkf) _ hlo2
  rw [show (54 : ℤ) - 52 = 2 by norm_num, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at hn
  set m : ℤ := n - 3 * 2 ^ 51 with hm
  have hKy : |val x - 4 * m| ≤ 2 := by
    rw [show val x - 4 * m = -(val (x + C) - (val x + val C)) by rw [hn, vC, hm]; push_cast; ring, abs_neg]
    exact hnear
  have hKy' := abs_le.1 hKy
  have hv : val (x + C) - val C = m * 4 := by rw [hn, vC, hm]; push_cast; ring
  have hmb : |m| ≤ 2 ^ 52 := by
    have : |(m : ℝ)| ≤ 2 ^ 52 := by rw [abs_le]; constructor <;> linarith only [hKy'.1, hKy'.2, hY.1, hY.2]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have gm : OnGrid ((m : ℝ) * 4) := by
    have := onGrid_of_int_le m 2 (hmb.trans (by norm_num)) (by norm_num)
    rwa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at this
  have fs : Fin64 (x + C - C) := sub_fin fkf fC (by
    rw [hv]
    have : |(m : ℝ) * 4| ≤ 2 ^ 60 := by
      rw [abs_le]; constructor <;> linarith only [hKy'.1, hKy'.2, hY.1, hY.2]
    exact this.trans (by norm_num))
  have vs : val (x + C - C) = m * 4 := by rw [sub_exact fs (by rw [hv]; exact gm), hv]
  -- `x - 4m`
  have hd : OnGrid (val x - 4 * m) ∧ (val x - 4 * m = 0 ∨ (2 : ℝ) ^ (-60 : ℤ) ≤ |val x - 4 * m|) := by
    by_cases h0 : m = 0
    · rw [h0]; simp only [Int.cast_zero, mul_zero, sub_zero]
      exact ⟨onGrid_val fx, .inr hlo⟩
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ |val x| := by
        have h3 := abs_sub_abs_le_abs_sub (4 * (m : ℝ)) (val x)
        rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h3
        rw [zpow_one]; linarith only [h1, h3, hKy]
      obtain ⟨q, hq⟩ := exists_int_of_le (onGrid_val fx) _ h2
      have e : val x - 4 * m = ((q - m * 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-51 : ℤ) := by rw [hq]; push_cast; norm_num; ring
      rw [e] at hKy ⊢
      have hp : (0 : ℝ) < 2 ^ (-51 : ℤ) := by positivity
      have hb : |q - m * 2 ^ 53| ≤ 2 ^ 52 := by
        rw [abs_mul, abs_of_pos hp] at hKy
        have : |((q - m * 2 ^ 53 : ℤ) : ℝ)| ≤ 2 ^ 52 := by
          have h4 : |((q - m * 2 ^ 53 : ℤ) : ℝ)| * 2 ^ (-51 : ℤ) ≤ 2 ^ 52 * 2 ^ (-51 : ℤ) := hKy.trans (by norm_num)
          exact le_of_mul_le_mul_right h4 hp
        rw [← Int.cast_abs] at this; exact_mod_cast this
      refine ⟨onGrid_of_int_le _ _ (hb.trans (by norm_num)) (by norm_num), ?_⟩
      by_cases hz : q - m * 2 ^ 53 = 0
      · left; rw [hz]; simp
      · right
        have h5 : (1 : ℝ) ≤ |((q - m * 2 ^ 53 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
        rw [abs_mul, abs_of_pos hp]
        calc (2 : ℝ) ^ (-60 : ℤ) ≤ 1 * 2 ^ (-51 : ℤ) := by norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right h5 hp.le
  have ev : val x - val (x + C - C) = val x - 4 * m := by rw [vs]; ring
  have ft : Fin64 (x - (x + C - C)) := sub_fin fx fs (by rw [ev]; exact hKy.trans (by norm_num))
  have vt : val (x - (x + C - C)) = val x - 4 * m := by rw [sub_exact ft (by rw [ev]; exact hd.1), ev]
  exact ⟨m, ft, vt, vt ▸ hKy, vt ▸ hd.2⟩

/-! ## Correctness -/

/-- What `mainU` is asked for: `sinMainU_spec` and so on. -/
def MainOK (fn : PiFn) (k : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {x : Binary64}, Fin64 x → (val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|) → |val x| < 2 ^ 43 → ∀ ux : BitVec 64,
    match fn with
    | .sin => ((∀ n : ℤ, val x ≠ n) → Acc64 (some p) (sinMainU k ux x) (Real.sin (Real.pi * val x))) ∧
        ∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (sinMainU k ux x) = ux.toNat / 2 ^ 63 * 2 ^ 63
    | .cos => ((∀ n : ℤ, val x ≠ n + 1 / 2) → Acc64 (some p) (cosMainF k x) (Real.cos (Real.pi * val x))) ∧
        ∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (cosMainF k x) = 0
    | .tan => ((∀ n : ℤ, 2 * val x ≠ n) → Acc64 (some p) (tanMainU k ux x) (Real.tan (Real.pi * val x))) ∧
        (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (tanMainU k ux x) =
          (ux.toNat / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
        ∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (tanMainU k ux x) =
          0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63

private theorem ulp_nn (v : ℝ) : 0 ≤ ulp v :=
  (mul_nonneg (two_zpow_pos (-53)).le (abs_nonneg v)).trans (ulp_ge v)

private theorem acc_one {y : Binary64} {v : ℝ} {p : ℤ} (hp : 0 ≤ p) (fy : Fin64 y) (h : |val y - v| ≤ ulp v) :
    Acc64 (some p) y v := by
  refine ⟨fy, h.trans ?_⟩
  have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have h2 := mul_le_mul_of_nonneg_right h1 (ulp_nn v)
  rwa [one_mul] at h2

/-- The ranges of `farF`. -/
private theorem far_cases (fn : PiFn) (k : Binary64 → Binary64 → Binary64) {x : Binary64} (hx : Fin64 x) :
    (farF fn k x = ppTiny fn x ∧ |val x| < 1 / 2 ^ 60) ∨
    (farF fn k x = mainU fn k (bits64 x) (mod4 x) ∧ (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| ∧ |val x| < 2 ^ 53) ∨
    (farF fn k x = evenF fn (bits64 x) ∧ ∃ m : ℤ, val x = 2 * m) := by
  have hw := toNatBits_lt64 x
  have hfw := (fin_iff_word64 x).1 hx
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [toNat_and_mag64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have c1 := word_cmp hx (c := 0x3c30000000000000) (by norm_num)
  have c2 := word_cmp hx (c := 0x4340000000000000) (by norm_num)
  rw [show wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 by unfold wordAbs; norm_num] at c1
  rw [show wordAbs 0x4340000000000000 = 2 ^ 53 by unfold wordAbs; norm_num] at c2
  have h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  unfold farF; dsimp only
  rw [hax, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl, ite_eq_left h0,
    show (0x3c30000000000000#64).toNat = 0x3c30000000000000 from rfl,
    show (0x4340000000000000#64).toNat = 0x4340000000000000 from rfl]
  split_ifs with h1 h2
  · exact .inl ⟨rfl, c1.1 h1⟩
  · refine .inr (.inl ⟨rfl, ?_, c2.1 h2⟩)
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]
    rcases Nat.lt_or_ge 0x3c30000000000000 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with h | h
    · exact (c1.2.2 h).le
    · exact (c1.2.1 (by omega)).ge
  · refine .inr (.inr ⟨rfl, ?_⟩)
    have hge : (2 : ℝ) ^ (53 : ℤ) ≤ |val x| := by
      rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num]
      rcases Nat.lt_or_ge 0x4340000000000000 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with h | h
      · exact (c2.2.2 h).le
      · exact (c2.2.1 (by omega)).ge
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) _ hge
    exact ⟨n, by rw [hn]; norm_num; ring⟩

private theorem sign_word (x : Binary64) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (bits64 x &&& 0x8000000000000000#64).toNat : Binary64) =
      ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
  have hw := toNatBits_lt64 x
  have hb : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  rw [toNatBits_ofNatBits64 _ (BitVec.isLt _)]
  by_cases hs : bits64 x < 0x8000000000000000#64
  · rw [and_sign_lt _ hs]
    rw [BitVec.lt_def, hb] at hs
    change _ < 2 ^ 63 at hs
    show 0 = _; omega
  · rw [and_sign_ge _ hs]
    rw [BitVec.lt_def, hb] at hs
    change ¬ _ < 2 ^ 63 at hs
    show 2 ^ 63 = _; omega

/-- **The function on every argument.** -/
theorem farFn_spec (fn : PiFn) {e : Exp [.f64, .f64, .u64, .u64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64} (hk : KerIR e k) {p : ℤ} (hp : 0 ≤ p) (hm : MainOK fn k p) (name : String) :
    PiSpec64 fn (farFn fn e name).run (some p) := by
  have hrun := farFn_run fn hk name
  have nan : ∀ x : Binary64, ¬ Fin64 x → ExecFloat.Binary.isNaN ((farFn fn e name).run x) = true := by
    intro x hx
    have hw := toNatBits_lt64 x
    have hfw := (fin_iff_word64 x).not.1 hx; push Not at hfw
    rw [hrun]; unfold farF; dsimp only
    rw [ite_eq_right]
    · decide
    · rw [toNat_and_mag64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
        show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]
      omega
  have hb : ∀ x : Binary64, (bits64 x).toNat = ExecFloat.Binary.toNatBits x := fun x => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  -- the main path at `x - 4m`
  have mid : ∀ x : Binary64, Fin64 x → (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| → |val x| < 2 ^ 53 →
      ∃ m : ℤ, val x = val (mod4 x) + 4 * m ∧ Fin64 (mod4 x) ∧
        (val (mod4 x) = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val (mod4 x)|) ∧ |val (mod4 x)| < 2 ^ 43 := by
    intro x hx h1 h2
    obtain ⟨m, f, v, b, d⟩ := mod4_spec hx h1 h2
    exact ⟨m, by rw [v]; ring, f, d.imp_right fun h => (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h,
      b.trans_lt (by norm_num)⟩
  have small : ∀ {x : Binary64} {n : ℤ}, val x = n → |val x| < 1 / 2 ^ 60 → n = 0 := by
    intro x n hn hs
    have : |(n : ℝ)| < 1 := by rw [← hn]; exact hs.trans (by norm_num)
    rw [← Int.cast_abs] at this
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  have half : ∀ {x : Binary64} {n : ℤ}, val x = n + 1 / 2 → ¬ |val x| < 1 / 2 ^ 60 := by
    intro x n hn hs
    have := (abs_lt.1 hs)
    rw [hn] at this
    have h1 : (-1 : ℝ) < n := by linarith only [this.1]
    have h2 : (n : ℝ) < 0 := by linarith only [this.2]
    have h1' : -1 < n := by exact_mod_cast h1
    have h2' : n < 0 := by exact_mod_cast h2
    omega
  have halfe : ∀ {x : Binary64} {n m : ℤ}, val x = n + 1 / 2 → val x = 2 * m → False := by
    intro x n m h1 h2
    have : ((2 * n + 1 : ℤ) : ℝ) = ((4 * m : ℤ) : ℝ) := by push_cast; linarith only [h1, h2]
    have : 2 * n + 1 = 4 * m := by exact_mod_cast this
    omega
  cases fn
  · refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, nan⟩ <;> rw [hrun]
    · rcases far_cases .sin k hx with ⟨e, hs⟩ | ⟨e, h1, h2⟩ | ⟨-, m, hm'⟩
      · obtain ⟨f, h⟩ := tiny_mulpi hx hs (rel110_100 (tiny_sin hs))
        rw [e]; exact acc_one hp f h
      · obtain ⟨m, v, f, d, b⟩ := mid x hx h1 h2
        have := (hm f d b (bits64 x)).1 fun n h => hn (n + 4 * m) (by rw [v, h]; push_cast; ring)
        rw [e, v, show Real.pi * (val (mod4 x) + 4 * m) = Real.pi * val (mod4 x) + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_int_mul_two_pi]
        exact this
      · exact absurd (by rw [hm']; push_cast; ring) (hn (2 * m))
    · unfold zeroOf64
      rcases far_cases .sin k hx with ⟨e, hs⟩ | ⟨e, h1, h2⟩ | ⟨e, -⟩
      · rw [e]; exact tiny_zero_word hx (by rw [hn, small hn hs]; simp)
      · obtain ⟨m, v, f, d, b⟩ := mid x hx h1 h2
        have := (hm f d b (bits64 x)).2 (n - 4 * m) (by push_cast; linarith only [v, hn])
        rw [hb] at this; rw [e]; exact this
      · rw [e]; exact sign_word x
  · refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, nan⟩ <;> rw [hrun]
    · have h1' := one_decodes64
      rcases far_cases .cos k hx with ⟨e, hs⟩ | ⟨e, h1, h2⟩ | ⟨e, m, hm'⟩
      · rw [e]; refine acc_one hp h1'.1 ?_
        change |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) - _| ≤ _
        rw [h1'.2]; exact tiny_cos hs
      · obtain ⟨m, v, f, d, b⟩ := mid x hx h1 h2
        have := (hm f d b (bits64 x)).1 fun n h => hn (n + 4 * m) (by rw [v, h]; push_cast; ring)
        rw [e, v, show Real.pi * (val (mod4 x) + 4 * m) = Real.pi * val (mod4 x) + ((2 * m : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_int_mul_two_pi]
        exact this
      · rw [e]; refine acc_one hp h1'.1 ?_
        change |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) - _| ≤ _
        rw [h1'.2, hm', show Real.pi * (2 * (m : ℝ)) = 0 + m * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi,
          Real.cos_zero, sub_self, abs_zero]
        exact ulp_nn _
    · rcases far_cases .cos k hx with ⟨-, hs⟩ | ⟨e, h1, h2⟩ | ⟨-, m, hm'⟩
      · exact absurd hs (half hn)
      · obtain ⟨m, v, f, d, b⟩ := mid x hx h1 h2
        rw [e]; exact (hm f d b (bits64 x)).2 (n - 4 * m) (by push_cast; linarith only [v, hn])
      · exact (halfe hn hm').elim
  · have par : ∀ n m : ℤ, (n - 4 * m).natAbs % 2 = n.natAbs % 2 := fun n m => by omega
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, nan⟩ <;> rw [hrun]
    · rcases far_cases .tan k hx with ⟨e, hs⟩ | ⟨e, h1, h2⟩ | ⟨-, m, hm'⟩
      · obtain ⟨f, h⟩ := tiny_mulpi hx hs (rel110_100 (tiny_tan hs))
        rw [e]; exact acc_one hp f h
      · obtain ⟨m, v, f, d, b⟩ := mid x hx h1 h2
        have := (hm f d b (bits64 x)).1 fun n h => hn (n + 8 * m) (by rw [v]; push_cast; linarith only [h])
        rw [e, v, show Real.pi * (val (mod4 x) + 4 * m) = Real.pi * val (mod4 x) + ((4 * m : ℤ) : ℝ) * Real.pi by
          push_cast; ring, Real.tan_add_int_mul_pi]
        exact this
      · exact absurd (by rw [hm']; push_cast; ring) (hn (4 * m))
    · rcases far_cases .tan k hx with ⟨e, hs⟩ | ⟨e, h1, h2⟩ | ⟨e, m, hm'⟩
      · have h0 := small hn hs
        have hw := toNatBits_lt64 x
        rw [e]; refine (tiny_zero_word hx (by rw [hn, h0]; simp)).trans ?_
        rw [h0]; simp only [Int.natAbs_zero, add_zero]; omega
      · obtain ⟨m, v, f, d, b⟩ := mid x hx h1 h2
        have := (hm f d b (bits64 x)).2.1 (n - 4 * m) (by push_cast; linarith only [v, hn])
        rw [hb, Nat.add_mod, par, ← Nat.add_mod] at this; rw [e]; exact this
      · have hw := toNatBits_lt64 x
        have : n = 2 * m := by
          have : (n : ℝ) = ((2 * m : ℤ) : ℝ) := by rw [← hn, hm']; push_cast; ring
          exact_mod_cast this
        rw [e]; refine (sign_word x).trans ?_
        omega
    · rcases far_cases .tan k hx with ⟨-, hs⟩ | ⟨e, h1, h2⟩ | ⟨-, m, hm'⟩
      · exact absurd hs (half hn)
      · obtain ⟨m, v, f, d, b⟩ := mid x hx h1 h2
        have := (hm f d b (bits64 x)).2.2 (n - 4 * m) (by push_cast; linarith only [v, hn])
        rw [par] at this; rw [e]; exact this
      · exact (halfe hn hm').elim

end Mathri.Pi.Mod1D
