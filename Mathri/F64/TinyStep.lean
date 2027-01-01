/-
One step off a binary64 value, in a directed mode: the value `v` of a function at a tiny argument is strictly
between a binary64 `x` (the argument of an odd function, or the constant `1`) and `x`'s neighbour, on a known
side, at most `|x|/2^54` away (or strictly below `|x|/2^53` in `subStepM_isRound_lt`). Then `x + t` or `x - t`, `t = ±2^-1022` or `±2^-1074`, computed in the mode, is `v` rounded in
the mode (`stepM_isRound`, `subStepM_isRound`, `oneStepM_isRound`), and so is `x - x·2^-60` by one FMA (`fmaStepM_isRound`): no grid point separates the two (`roundAtM_gap`). No flag but
inexact, and no table or polynomial.
-/
module

public import Mathri.F64.Directed
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.Sign
import Mathri.F64.SignBit
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics
open Mathri.IR

set_option exponentiation.threshold 2000

/-- Toward zero is down on the nonnegative reals. -/
private theorem rz_down {v : ℝ} (hv : 0 ≤ v) :
    Model.roundAt fmt v .towardZero = Model.roundAt fmt v .down := by
  have h1 := ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).1 hv)
  have h2 := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v
  rw [show Model.roundAt fmt v .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound v from rfl]
  exact le_antisymm (h2.2.2 _ h1.1 h1.2.1) (h1.2.2 _ h2.1 h2.2.1)

/-- Toward zero is up on the nonpositive reals. -/
private theorem rz_up {v : ℝ} (hv : v ≤ 0) :
    Model.roundAt fmt v .towardZero = Model.roundAt fmt v .up := by
  have h1 := ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).2 hv)
  have h2 := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v
  rw [show Model.roundAt fmt v .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound v from rfl]
  exact le_antisymm (h1.2.2 _ h2.1 h2.2.1) (h2.2.2 _ h1.1 h1.2.1)

private theorem down_gap {a b : ℝ} (hab : a ≤ b) (h : ∀ g, OnGrid g → a ≤ g → g ≤ b → False) :
    Model.roundAt fmt a .down = Model.roundAt fmt b .down := by
  refine le_antisymm (Model.roundAt_mono fmt hab .down) ?_
  have pb := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) b
  have hg : OnGrid (Model.roundAt fmt b .down) := onGrid_roundAtM _ _
  have hle : Model.roundAt fmt b .down ≤ b := pb.2.1
  have hlt : Model.roundAt fmt b .down ≤ a := by
    by_contra hn
    exact h _ hg (le_of_lt (not_le.1 hn)) hle
  have := Model.roundAt_mono fmt hlt .down
  rwa [roundAtM_of_onGrid .down hg] at this

private theorem up_gap {a b : ℝ} (hab : a ≤ b) (h : ∀ g, OnGrid g → a ≤ g → g ≤ b → False) :
    Model.roundAt fmt a .up = Model.roundAt fmt b .up := by
  refine le_antisymm (Model.roundAt_mono fmt hab .up) ?_
  have pa := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) a
  have hg : OnGrid (Model.roundAt fmt a .up) := onGrid_roundAtM _ _
  have hle : a ≤ Model.roundAt fmt a .up := pa.2.1
  have hlt : b ≤ Model.roundAt fmt a .up := by
    by_contra hn
    exact h _ hg hle (le_of_lt (not_le.1 hn))
  have := Model.roundAt_mono fmt hlt .up
  rwa [roundAtM_of_onGrid .up hg] at this

/-- **No grid point between `u` and `v`**: they round alike in every directed mode. -/
theorem roundAtM_gap {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {u v : ℝ}
    (h : ∀ g, OnGrid g → min u v ≤ g → g ≤ max u v → False) :
    Model.roundAt fmt u m = Model.roundAt fmt v m := by
  have key : ∀ a b : ℝ, a ≤ b → (∀ g, OnGrid g → a ≤ g → g ≤ b → False) →
      Model.roundAt fmt a m = Model.roundAt fmt b m := by
    intro a b hab hg
    rcases hm with rfl | rfl | rfl
    · exact down_gap hab hg
    · exact up_gap hab hg
    · rcases lt_or_ge 0 a with ha | ha
      · rw [rz_down ha.le, rz_down (ha.le.trans hab)]
        exact down_gap hab hg
      · have hb : b < 0 := by
          by_contra hn
          exact hg 0 onGrid_zero ha (not_lt.1 hn)
        rw [rz_up (hab.trans hb.le), rz_up hb.le]
        exact up_gap hab hg
  rcases le_total u v with huv | huv
  · rw [min_eq_left huv, max_eq_right huv] at h
    exact key u v huv h
  · rw [min_eq_right huv, max_eq_left huv] at h
    exact (key v u huv h).symm

/-- Above the bottom of a binade, two distinct grid points are separated by at least its spacing. -/
private theorem grid_sep {x g : ℝ} (hx : OnGrid x) (hg : OnGrid g) (hne : g ≠ x)
    (E : ℤ) (lx : (2 : ℝ) ^ E ≤ |x|) (lg : (2 : ℝ) ^ E ≤ |g|) :
    (2 : ℝ) ^ (E - 52) ≤ |g - x| := by
  obtain ⟨M, hM⟩ := exists_int_of_le hg E lg
  obtain ⟨N, hN⟩ := exists_int_of_le hx E lx
  have hMN : M ≠ N := fun h => hne (by rw [hM, hN, h])
  have h1 : (1 : ℝ) ≤ |((M - N : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hMN)
  rw [hM, hN, ← sub_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
  push_cast at h1
  exact le_mul_of_one_le_left (two_zpow_pos _).le h1

/-- The relative spacing is at least `2^-53`, including the step toward zero at a power of two. -/
theorem grid_dist {x g : ℝ} (hx : OnGrid x) (hg : OnGrid g) (h0 : x ≠ 0) (hne : g ≠ x) :
    |x| / 2 ^ 53 ≤ |g - x| := by
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow (abs_pos.2 h0) (one_lt_two : (1 : ℝ) < 2)
  have e1 : (2 : ℝ) ^ (E + 1) = 2 ^ (E - 52) * 2 ^ 53 := by
    rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have e2 : (2 : ℝ) ^ E = 2 ^ (E - 52) * 2 ^ 52 := by
    rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have hq := two_zpow_pos (E - 52)
  have hlt : |x| / 2 ^ 53 < 2 ^ (E - 52) := by
    rw [div_lt_iff₀ (by norm_num), ← e1]; exact hE2
  by_cases hglo : (2 : ℝ) ^ E ≤ |g|
  · exact hlt.le.trans (grid_sep hx hg hne E hE1 hglo)
  have close := abs_sub_abs_le_abs_sub x g
  rw [abs_sub_comm] at close
  rcases hE1.eq_or_lt with he | he
  · have prev : (2 : ℝ) ^ (E - 1) = |x| / 2 := by
      rw [← he, zpow_sub₀ (by norm_num), zpow_one]
    by_cases h : (2 : ℝ) ^ (E - 1) ≤ |g|
    · have p := grid_sep hx hg hne (E - 1) (by rw [prev]; linarith only [abs_nonneg x]) h
      rw [← he, ← zpow_natCast (2 : ℝ) 53, ← zpow_sub₀ (by norm_num)]
      exact le_trans (le_of_eq (by congr 1; omega)) p
    · rw [prev] at h
      linarith only [h, close, abs_nonneg x]
  · -- Unless x is the boundary itself, it is at least one spacing above the boundary.
    obtain ⟨N, hN⟩ := exists_int_of_le hx E hE1
    have hw : |x| = 2 ^ (E - 52) * (|N| : ℤ) := by
      rw [hN, abs_mul, abs_of_pos hq, Int.cast_abs, mul_comm]
    have hn : (2 : ℤ) ^ 52 < |N| := by
      rw [e2, hw] at he
      exact_mod_cast (lt_of_mul_lt_mul_left he hq.le)
    have hn1 : (2 : ℝ) ^ 52 + 1 ≤ (|N| : ℤ) := by exact_mod_cast (show (2 : ℤ) ^ 52 + 1 ≤ |N| by omega)
    have t := mul_le_mul_of_nonneg_left hn1 hq.le
    rw [← hw, mul_add, ← e2, mul_one] at t
    linarith only [t, close, hglo, hlt]

/-- The word of `2^-1022`. -/
def minNormalW : BitVec 64 := 0x0010000000000000#64

/-- The sign of `x` if `out` (away from zero), the opposite sign otherwise, with magnitude `mag`. -/
def stepW (out : Bool) (ux : BitVec 64) (mag : BitVec 64 := minNormalW) : BitVec 64 :=
  ((if out then ux else ux ^^^ 0x8000000000000000#64) &&& 0x8000000000000000#64) ||| mag

/-- Add a signed step of magnitude `mag` in mode `m`. -/
def stepM (m : Mode) (out : Bool) (x : Binary64) (mag : BitVec 64 := minNormalW) : Binary64 :=
  ExecFloat.Binary.add x (ExecFloat.Binary.ofNatBits
    (stepW out (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) mag).toNat) m

/-- `stepM`, from the argument `x` and its word `ux`. -/
def stepIR {Γ : List Ty} (out : Bool) (ux : Exp Γ .u64) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "x plus or minus the least normal number: x or its neighbour, as the mode rounds.")
    (.add64 x (.ofBits64 (.or (.and (if out then ux else .xor ux (.word 0x8000000000000000#64))
      (.word 0x8000000000000000#64)) (.word minNormalW))))

theorem stepIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (out : Bool) (ux : Exp Γ .u64)
    (x : Exp Γ .f64) (ρ : Env Γ)
    (h : ux.evalM m pool ρ = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x.evalM m pool ρ))) :
    (stepIR out ux x).evalM m pool ρ = stepM m out (x.evalM m pool ρ) := by
  cases out <;> simp only [stepIR, stepM, stepW, Exp.evalM, Bool.false_eq_true, ite_true, ite_false, h]

/-- Using the smallest subnormal brings the lower cutoff down to `2^-1020`. -/
abbrev subStepM (m : Mode) (out : Bool) (x : Binary64) := stepM m out x 1

/-- `subStepM`, from the argument `x` and its word `ux`. -/
def subStepIR {Γ : List Ty} (out : Bool) (ux : Exp Γ .u64) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "x plus or minus 2^-1074: x or its neighbour, as the mode rounds.")
    (.add64 x (.ofBits64 (.or (.and (if out then ux else .xor ux (.word 0x8000000000000000#64))
      (.word 0x8000000000000000#64)) (.word 1))))

theorem subStepIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (out : Bool) (ux : Exp Γ .u64)
    (x : Exp Γ .f64) (ρ : Env Γ)
    (h : ux.evalM m pool ρ = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x.evalM m pool ρ))) :
    (subStepIR out ux x).evalM m pool ρ = subStepM m out (x.evalM m pool ρ) := by
  cases out <;> simp only [subStepIR, subStepM, stepM, stepW, Exp.evalM, Bool.false_eq_true, ite_true, ite_false, h]

/-- `1 + t` or `1 - t` in the mode `m`, `t = 2^-1022`. -/
def oneStepM (m : Mode) (out : Bool) : Binary64 :=
  if out then ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    (ExecFloat.Binary.ofNatBits 0x0010000000000000) m
  else ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    (ExecFloat.Binary.ofNatBits 0x0010000000000000) m

/-- `oneStepM`, from a word `ax` below `2^62` (that of `|x|`, `|x| < 2`). The `1` is made from it, zero above bit
`62`: the compiler must not fold the operation, and vector code has no other barrier. -/
def oneStepIR {Γ : List Ty} (out : Bool) (ax : Exp Γ .u64) : Exp Γ .f64 :=
  .let_ "one" (.opq64 (.ofBits64 (.or (.word 0x3ff0000000000000#64) (.shr ax 62))))
    (.note (.rem "1 plus or minus the least normal number: 1 or its neighbour, as the mode rounds.")
      (if out then .add64 (v# 0) (.f64 0x0010000000000000)
        else .sub64 (v# 0) (.f64 0x0010000000000000)))

theorem oneStepIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (out : Bool) (ax : Exp Γ .u64)
    (ρ : Env Γ) (h : (ax.evalM m pool ρ : BitVec 64).toNat < 2 ^ 62) :
    (oneStepIR out ax).evalM m pool ρ = oneStepM m out := by
  have e : (ax.evalM m pool ρ : BitVec 64) >>> 62 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl
  have w : (ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 ||| 0#64).toNat : Binary64) =
      ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := rfl
  cases out <;>
    simp only [oneStepIR, oneStepM, Exp.evalM, Env.get, e, w, Bool.false_eq_true, ite_true, ite_false]

private theorem tPos : Fin64 (ExecFloat.Binary.ofNatBits 0x0010000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x0010000000000000 : Binary64) = 2 ^ (-1022 : ℤ) := by
  have := of_decodes (w := 0x0010000000000000) (q := 1 / 2 ^ 1022) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩
  push_cast; rw [zpow_neg, one_div]; rfl

private theorem tNeg : Fin64 (ExecFloat.Binary.ofNatBits 0x8010000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x8010000000000000 : Binary64) = -2 ^ (-1022 : ℤ) := by
  have := of_decodes (w := 0x8010000000000000) (q := -(1 / 2 ^ 1022)) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩
  push_cast; rw [zpow_neg, one_div]; rfl

private theorem subPos : Fin64 (ExecFloat.Binary.ofNatBits 1 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 1 : Binary64) = 2 ^ (-1074 : ℤ) := by
  have := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩
  push_cast; rw [zpow_neg, one_div]; rfl

private theorem subNeg : Fin64 (ExecFloat.Binary.ofNatBits 0x8000000000000001 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x8000000000000001 : Binary64) = -2 ^ (-1074 : ℤ) := by
  have := of_decodes (w := 0x8000000000000001) (q := -(1 / 2 ^ 1074)) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩
  push_cast; rw [zpow_neg, one_div]; rfl

private theorem oneVal : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at this; exact this

/-- The core: `v` on the side of `x` where `x + t` lies, less than `|x|/2^53` away, rounds as `x + t`. -/
private theorem step_core {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x v t : ℝ}
    (hx : OnGrid x) (hlo : 2 ^ (-1020 : ℤ) ≤ |x|) (hhi : |x| ≤ 2 ^ (900 : ℤ))
    (htx : |t| < |x| / 2 ^ 53) (hside : 0 < (v - x) * t) (hclose : |v - x| < |x| / 2 ^ 53)
    {y : Binary64} (fy : Fin64 y) (vy : val y = Model.roundAt fmt (x + t) m) : IsRound m v y := by
  have hloPos := two_zpow_pos (-1020)
  have hx0 : x ≠ 0 := abs_pos.1 (hloPos.trans_le hlo)
  -- no grid point between `x + t` and `v`
  have gap : Model.roundAt fmt (x + t) m = Model.roundAt fmt v m := by
    refine roundAtM_gap hm fun g hg h1 h2 => ?_
    have hgx : 0 < (g - x) * t ∧ |g - x| < |x| / 2 ^ 53 := by
      have a := abs_lt.1 htx
      have b := abs_lt.1 hclose
      rcases mul_pos_iff.1 hside with ⟨hv, ht0⟩ | ⟨hv, ht0⟩
      · have l : x < min (x + t) v := lt_min (by linarith only [ht0]) (by linarith only [hv])
        have r : max (x + t) v < x + |x| / 2 ^ 53 := max_lt (by linarith only [a.2]) (by linarith only [b.2])
        have hgp : 0 < g - x := by linarith only [l, h1]
        exact ⟨mul_pos hgp ht0, by rw [abs_of_pos hgp]; linarith only [r, h2]⟩
      · have l : max (x + t) v < x := max_lt (by linarith only [ht0]) (by linarith only [hv])
        have r : x - |x| / 2 ^ 53 < min (x + t) v := lt_min (by linarith only [a.1]) (by linarith only [b.1])
        have hgn : g - x < 0 := by linarith only [l, h2]
        exact ⟨mul_pos_of_neg_of_neg hgn ht0, by rw [abs_of_neg hgn]; linarith only [r, h1]⟩
    have hne : g ≠ x := fun h => by rw [h, sub_self, zero_mul] at hgx; exact lt_irrefl _ hgx.1
    exact absurd hgx.2 (not_lt.2 (grid_dist hx hg hx0 hne))
  rw [gap] at vy
  have hv1 : |x| - |x| / 2 ^ 53 ≤ |v| := by
    have := abs_sub_abs_le_abs_sub x v
    rw [abs_sub_comm x v] at this
    linarith only [this, hclose]
  have hv2 : |v| ≤ |x| + |x| / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub v x
    linarith only [this, hclose]
  have g1 : OnGrid ((2 : ℝ) ^ (-1021 : ℤ)) := by
    simpa using onGrid_of_int 1 (-1021) (by norm_num) (by norm_num)
  have g2 : OnGrid ((2 : ℝ) ^ (901 : ℤ)) := by
    simpa using onGrid_of_int 1 901 (by norm_num) (by norm_num)
  have e1 : (2 : ℝ) ^ (-1020 : ℤ) = 2 * 2 ^ (-1021 : ℤ) := by
    rw [show (-1020 : ℤ) = -1021 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have e2 : (2 : ℝ) ^ (901 : ℤ) = 2 * 2 ^ (900 : ℤ) := by
    rw [show (901 : ℤ) = 900 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have low : (2 : ℝ) ^ (-1021 : ℤ) ≤ |v| := by
    have p := two_zpow_pos (-1021)
    linarith only [hv1, hlo, e1, p]
  have high : |v| ≤ (2 : ℝ) ^ (901 : ℤ) := by
    have p := abs_nonneg x
    linarith only [hv2, hhi, e2, p]
  have p1 := two_zpow_pos (-1021)
  have p2 : (2 : ℝ) ^ (901 : ℤ) ≤ maxR := by
    rw [maxR, posMax_eq]
    calc (2 : ℝ) ^ (901 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (two_zpow_pos _).le (by norm_num)
  have key : |Model.roundAt fmt v m| ≤ maxR ∧ Model.roundAt fmt v m ≠ 0 := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h] at low high
      obtain ⟨a, b⟩ := roundAtM_between m g1 g2 low high
      exact ⟨by rw [abs_of_pos (p1.trans_le a)]; exact b.trans p2, (p1.trans_le a).ne'⟩
    · rw [abs_of_nonpos h] at low high
      obtain ⟨a, b⟩ := roundAtM_between m (onGrid_neg g2) (onGrid_neg g1)
        (by linarith only [high] : -(2 : ℝ) ^ (901 : ℤ) ≤ v) (by linarith only [low])
      have hn : Model.roundAt fmt v m < 0 := by linarith only [b, p1]
      exact ⟨by rw [abs_of_neg hn]; linarith only [a, p2], hn.ne⟩
  unfold IsRound
  rw [ite_eq_left key.1]
  exact ⟨fy, vy, fun h => absurd h key.2⟩

private theorem step_mag (mag : BitVec 64) (e : ℤ)
    (tPos : Fin64 (ExecFloat.Binary.ofNatBits mag.toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits mag.toNat : Binary64) = 2 ^ e)
    (tNeg : Fin64 (ExecFloat.Binary.ofNatBits (0x8000000000000000#64 ||| mag).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (0x8000000000000000#64 ||| mag).toNat : Binary64) = -2 ^ e)
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {out : Bool}
    {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|) (hhi : |val x| ≤ 2 ^ (900 : ℤ))
    (hsmall : (2 : ℝ) ^ e ≤ |val x| / 2 ^ 54)
    {v : ℝ} (hside : 0 < (v - val x) * (if out then val x else -val x))
    (hclose : |v - val x| < |val x| / 2 ^ 53) : IsRound m v (stepM m out x mag) := by
  have hx0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos (-1020)).trans_le hlo)
  set ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) with hux
  have hw : ux.toNat = ExecFloat.Binary.toNatBits x := by
    rw [hux, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  -- `t` and its sign
  obtain ⟨ft, ht, hts⟩ :
      Fin64 (ExecFloat.Binary.ofNatBits (stepW out ux mag).toNat : Binary64) ∧
        |val (ExecFloat.Binary.ofNatBits (stepW out ux mag).toNat : Binary64)| = 2 ^ e ∧
        0 < val (ExecFloat.Binary.ofNatBits (stepW out ux mag).toNat : Binary64) *
          (if out then val x else -val x) := by
    have p := two_zpow_pos e
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
    have pos : ux < 0x8000000000000000#64 → 0 < val x := fun h => by
      rw [BitVec.lt_def, hw] at h
      exact lt_of_le_of_ne (s1 h) hx0.symm
    have neg : ¬ ux < 0x8000000000000000#64 → val x < 0 := fun h => by
      rw [BitVec.lt_def, hw, Nat.not_lt] at h
      exact lt_of_le_of_ne (s2 h) hx0
    have wp : (0 ||| mag).toNat = mag.toNat := by simp
    by_cases h : ux < 0x8000000000000000#64
    · have s := pos h
      cases out
      · have e : stepW false ux mag = 0x8000000000000000#64 ||| mag := by
          have : ¬ (ux ^^^ 0x8000000000000000#64) < 0x8000000000000000#64 := by
            rw [xor_sign_lt_iff64]; exact not_not_intro h
          unfold stepW
          rw [ite_eq_right Bool.false_ne_true, and_sign_ge _ this]
        rw [e]
        refine ⟨tNeg.1, by rw [tNeg.2, abs_neg, abs_of_pos p], ?_⟩
        rw [tNeg.2, ite_eq_right Bool.false_ne_true]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos p) (neg_neg_of_pos s)
      · have e : stepW true ux mag = 0 ||| mag := by
          unfold stepW; rw [ite_eq_left rfl, and_sign_lt _ h]
        rw [e, wp]
        refine ⟨tPos.1, by rw [tPos.2, abs_of_pos p], ?_⟩
        rw [tPos.2, ite_eq_left rfl]; exact mul_pos p s
    · have s := neg h
      cases out
      · have e : stepW false ux mag = 0 ||| mag := by
          have : (ux ^^^ 0x8000000000000000#64) < 0x8000000000000000#64 :=
            (xor_sign_lt_iff64 ux).2 h
          unfold stepW
          rw [ite_eq_right Bool.false_ne_true, and_sign_lt _ this]
        rw [e, wp]
        refine ⟨tPos.1, by rw [tPos.2, abs_of_pos p], ?_⟩
        rw [tPos.2, ite_eq_right Bool.false_ne_true]; exact mul_pos p (neg_pos.2 s)
      · have e : stepW true ux mag = 0x8000000000000000#64 ||| mag := by
          unfold stepW; rw [ite_eq_left rfl, and_sign_ge _ h]
        rw [e]
        refine ⟨tNeg.1, by rw [tNeg.2, abs_neg, abs_of_pos p], ?_⟩
        rw [tNeg.2, ite_eq_left rfl]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos p) s
  unfold stepM
  rw [← hux]
  set t : Binary64 := ExecFloat.Binary.ofNatBits (stepW out ux mag).toNat with htdef
  have hside' : 0 < (v - val x) * val t := by
    have := mul_pos hside hts
    have e : (v - val x) * (if out then val x else -val x) * (val t * (if out then val x else -val x)) =
        (v - val x) * val t * ((if out then val x else -val x) ^ 2) := by ring
    rw [e] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have big : |val x + val t| ≤ 2 ^ (1023 : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    rw [ht]
    have a : (2 : ℝ) ^ e ≤ 2 ^ (900 : ℤ) := by linarith only [hsmall, hhi, two_zpow_pos 900]
    have b : (2 : ℝ) ^ (901 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (901 : ℤ) = 900 + 1 by norm_num, zpow_add_one₀ (by norm_num)] at b
    linarith only [hhi, a, b]
  obtain ⟨fy, vy⟩ := addM_spec m hx ft big
  exact step_core hm (onGrid_val hx) hlo hhi (by
    rw [ht]
    linarith only [hsmall, abs_pos.2 hx0]) hside' hclose fy vy

/-- **One step off the argument**, in a directed mode: `v` strictly on the side `out` of `x` (away from zero or
toward it) and within `|x|/2^54` of it rounds to `stepM m out x`. -/
theorem stepM_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {out : Bool}
    {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-960 : ℤ) ≤ |val x|) (hhi : |val x| ≤ 2 ^ (900 : ℤ))
    {v : ℝ} (hside : 0 < (v - val x) * (if out then val x else -val x))
    (hclose : |v - val x| ≤ |val x| / 2 ^ 54) : IsRound m v (stepM m out x) := by
  refine step_mag minNormalW (-1022) tPos tNeg hm hx
    (le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1020 : ℤ) ≤ -960)) hlo)
    hhi ?_ hside (by linarith only [hclose, hlo, two_zpow_pos (-960)])
  rw [le_div_iff₀ (by norm_num)]
  exact le_trans (by norm_num) hlo

/-- **One step using the smallest subnormal**, in a directed mode: `v` strictly on the side `out` of `x` (away from zero or
toward it) and within `|x|/2^54` of it rounds to `subStepM m out x`. -/
theorem subStepM_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {out : Bool}
    {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|) (hhi : |val x| ≤ 2 ^ (900 : ℤ))
    {v : ℝ} (hside : 0 < (v - val x) * (if out then val x else -val x))
    (hclose : |v - val x| ≤ |val x| / 2 ^ 54) : IsRound m v (subStepM m out x) := by
  refine step_mag 1 (-1074) subPos subNeg hm hx hlo hhi ?_ hside (by linarith only [hclose, hlo, two_zpow_pos (-1020)])
  rw [le_div_iff₀ (by norm_num)]
  exact le_trans (by norm_num) hlo

/-- The sharp relative cutoff is useful up to the top of a binade. -/
theorem subStepM_isRound_lt {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {out : Bool}
    {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|) (hhi : |val x| ≤ 2 ^ (900 : ℤ))
    {v : ℝ} (hside : 0 < (v - val x) * (if out then val x else -val x))
    (hclose : |v - val x| < |val x| / 2 ^ 53) : IsRound m v (subStepM m out x) := by
  refine step_mag 1 (-1074) subPos subNeg hm hx hlo hhi ?_ hside hclose
  rw [le_div_iff₀ (by norm_num)]
  exact le_trans (by norm_num) hlo

/-- **One step by an FMA**, in a directed mode: `v` strictly below `x` in magnitude and within `|x|/2^54` of it
rounds to `x + x·(-2^-60)`, rounded once. No operand is subnormal. -/
theorem fmaStepM_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|) (hhi : |val x| ≤ 2 ^ (900 : ℤ))
    {v : ℝ} (hside : 0 < (v - val x) * (-val x)) (hclose : |v - val x| ≤ |val x| / 2 ^ 54) :
    IsRound m v (ExecFloat.Binary.fma x (ExecFloat.Binary.ofNatBits 0xbc30000000000000) x m) := by
  have h0 : 0 < |val x| := (two_zpow_pos (-1020)).trans_le hlo
  obtain ⟨fc, vc⟩ := of_decodes (w := 0xbc30000000000000) (q := -1 / 2 ^ 60) (by decide +kernel)
  push_cast at vc
  have e : val x * val (ExecFloat.Binary.ofNatBits 0xbc30000000000000 : Binary64) + val x =
      val x + val x * (-1 / 2 ^ 60) := by rw [vc]; ring
  have ht : |val x * (-1 / 2 ^ 60)| = |val x| / 2 ^ 60 := by
    rw [abs_mul, show (-1 : ℝ) / 2 ^ 60 = -(1 / 2 ^ 60) by ring, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 60)]; ring
  obtain ⟨fy, vy⟩ := fmaM_val m hx fc hx (by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have b : (2 : ℝ) ^ (901 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (901 : ℤ) = 900 + 1 by norm_num, zpow_add_one₀ (by norm_num)] at b
    rw [ht]; linarith only [hhi, b, h0])
  rw [e] at vy
  refine step_core hm (onGrid_val hx) hlo hhi (by rw [ht]; linarith only [h0]) ?_
    (by linarith only [hclose, h0]) fy vy
  have : (v - val x) * (val x * (-1 / 2 ^ 60)) = (v - val x) * (-val x) * (1 / 2 ^ 60) := by ring
  rw [this]; exact mul_pos hside (by norm_num)

/-- **One step off `1`**, in a directed mode: `v` strictly above (`out`) or below `1` and within `2^-54` of it
rounds to `oneStepM m out`. -/
theorem oneStepM_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {out : Bool} {v : ℝ}
    (hside : 0 < (v - 1) * (if out then 1 else -1)) (hclose : |v - 1| ≤ 1 / 2 ^ 54) :
    IsRound m v (oneStepM m out) := by
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_int 1 (by norm_num)
  have p := two_zpow_pos (-1022)
  have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have lo : (2 : ℝ) ^ (-1020 : ℤ) ≤ |(1 : ℝ)| := by
    rw [abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hi : |(1 : ℝ)| ≤ (2 : ℝ) ^ (900 : ℤ) := by
    rw [abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num)
  have two : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)
    rwa [zpow_one] at this
  have hc : |v - 1| < |(1 : ℝ)| / 2 ^ 53 := by rw [abs_one]; linarith only [hclose]
  cases out
  · have big : |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) -
        val (ExecFloat.Binary.ofNatBits 0x0010000000000000 : Binary64)| ≤ 2 ^ (1023 : ℤ) := by
      rw [oneVal.2, tPos.2, abs_of_nonneg (by linarith only [small])]
      linarith only [two, p]
    obtain ⟨fy, vy⟩ := subM_spec m oneVal.1 tPos.1 big
    rw [oneVal.2, tPos.2, sub_eq_add_neg] at vy
    refine step_core hm g1 lo hi (by rw [abs_neg, abs_of_pos p]; norm_num) ?_ hc fy vy
    rw [ite_eq_right Bool.false_ne_true, mul_neg_one] at hside
    exact mul_pos_of_neg_of_neg (by linarith only [hside]) (neg_neg_of_pos p)
  · have big : |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) +
        val (ExecFloat.Binary.ofNatBits 0x0010000000000000 : Binary64)| ≤ 2 ^ (1023 : ℤ) := by
      rw [oneVal.2, tPos.2, abs_of_pos (by linarith only [p])]
      linarith only [two, small]
    obtain ⟨fy, vy⟩ := addM_spec m oneVal.1 tPos.1 big
    rw [oneVal.2, tPos.2] at vy
    refine step_core hm g1 lo hi (by rw [abs_of_pos p]; norm_num) ?_ hc fy vy
    rw [ite_eq_left rfl, mul_one] at hside
    exact mul_pos hside p

end Mathri.F64
