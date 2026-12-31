/-
What `Mathri.Pow.F64.AnyMode.NoFma.wideIR` returns when it is not NaN: within an ulp of `x^y` or an
`∞` or `0` standing for a result past the range (`wide_alt`); and `crIR`: `x^y` rounded in the mode
(`cr_dir`).
-/
module

public import Mathri.Pow.F64.AnyMode.NoFma.Wide
public import Mathri.Pow.F64.AnyMode.Inst
import Mathri.Pow.F64.Far
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.EndsZ
import Mathri.F64.Sign
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (tinyG tinyG_dom tiny_close powG')
open Mathri.Pow.F64.AnyMode.Inst (PowAlt alt_of_dom fix_of nan_isNaN)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The magnitude word of `x`. -/
abbrev mag (x : Binary64) : ℕ := ExecFloat.Binary.toNatBits x % 2 ^ 63

/-- The value of `farIR`. -/
def far (x y : Binary64) : Binary64 :=
  if 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 then
    if ExecFloat.Binary.toNatBits y < 2 ^ 63 then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
    else ExecFloat.Binary.ofNatBits 0
  else
    if ExecFloat.Binary.toNatBits y < 2 ^ 63 then ExecFloat.Binary.ofNatBits 0
    else ExecFloat.Binary.ofNatBits 0x7ff0000000000000

private theorem w64n (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

/-- What `hugeG` tests. -/
private theorem huge_words {any : Bool} {x y : Binary64}
    (h : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true) :
    (0 < (if any then mag x else ExecFloat.Binary.toNatBits x) ∧
      (if any then mag x else ExecFloat.Binary.toNatBits x) < 0x7ff0000000000000) ∧
    mag x ≠ 0x3ff0000000000000 ∧ 0x43f0000000000000 ≤ mag y ∧ mag y < 0x7ff0000000000000 := by
  obtain ⟨h12, h3⟩ := Mathri.Pow.F64.Fs.or_zero (of_decide_eq_true h)
  obtain ⟨h1, h2⟩ := Mathri.Pow.F64.Fs.or_zero h12
  have h3 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64) -
      0x43f0000000000000#64).toNat < (0x3c00000000000000#64).toNat := Mathri.Pow.F64.Fs.ite_zero h3
  have ne : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 ≠
      0x3ff0000000000000#64 := fun e => by
    have h2 : (if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 =
        0x3ff0000000000000#64) then 1#64 else 0#64) = 0#64 := h2
    rw [ite_eq_left (decide_eq_true e)] at h2
    exact absurd h2 (by decide)
  have ne' : mag x ≠ 0x3ff0000000000000 := fun e => ne (BitVec.eq_of_toNat_eq (by
    rw [word64_abs_toNat]; exact e))
  have my : mag y < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.toNat_sub, word64_abs_toNat, show (0x43f0000000000000#64).toNat = 0x43f0000000000000 from rfl,
    show (0x3c00000000000000#64).toNat = 0x3c00000000000000 from rfl] at h3
  refine ⟨?_, ne', by simp only [mag] at *; omega, by simp only [mag] at *; omega⟩
  cases any
  · have h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat := Mathri.Pow.F64.Fs.ite_zero h1
    rw [BitVec.toNat_sub, w64n, show (1#64).toNat = 1 from rfl,
      show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at h1
    have := toNatBits_lt64 x
    simp only [Bool.false_eq_true, ite_false]
    omega
  · have h1 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat := Mathri.Pow.F64.Fs.ite_zero h1
    rw [BitVec.toNat_sub, word64_abs_toNat, show (1#64).toNat = 1 from rfl,
      show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at h1
    have : mag x < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    simp only [ite_true, mag] at *
    omega

/-- `|log2 |x||` of a double other than `±1` is at least `2^-53`. -/
private theorem logb_far {x : Binary64} (fx : Fin64 x) (x0 : val x ≠ 0) :
    (0x3ff0000000000000 < mag x → 1 / 2 ^ 53 ≤ Real.logb 2 |val x|) ∧
      (mag x < 0x3ff0000000000000 → Real.logb 2 |val x| ≤ -(1 / 2 ^ 53)) := by
  have a : |val x| = wordVal (mag x) := abs_val_word fx
  have p : 0 < |val x| := abs_pos.2 x0
  have l2 := Mathri.Real.log2_lt
  have l0 := Mathri.Real.log2_gt
  have l20 : 0 < Real.log 2 := by linarith only [l0]
  constructor
  · intro h
    have v : (1 : ℝ) + 1 / 2 ^ 52 ≤ |val x| := by
      rw [a]
      refine le_trans (le_of_eq ?_) (wordVal_le (show 0x3ff0000000000001 ≤ mag x by omega))
      unfold wordVal wordAbs
      norm_num
    have m : (1 : ℝ) / 2 ^ 53 ≤ Real.log |val x| := by
      have q : (0 : ℝ) < 1 + 1 / 2 ^ 52 := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos q
      refine le_trans ?_ (h1.trans (Real.log_le_log q v))
      norm_num
    rw [Real.logb, le_div_iff₀ l20]
    refine le_trans ?_ m
    have : 1 / 2 ^ 53 * Real.log 2 ≤ 1 / 2 ^ 53 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [l2]) (by positivity)
    linarith only [this]
  · intro h
    have v : |val x| ≤ 1 - 1 / 2 ^ 53 := by
      rw [a]
      refine le_trans (wordVal_le (show mag x ≤ 0x3fefffffffffffff by omega)) (le_of_eq ?_)
      unfold wordVal wordAbs
      norm_num
    have m : Real.log |val x| ≤ -(1 / 2 ^ 53) := by
      have h1 := Real.log_le_sub_one_of_pos p
      linarith only [h1, v]
    rw [Real.logb, div_le_iff₀ l20]
    refine m.trans ?_
    have : 1 / 2 ^ 53 * Real.log 2 ≤ 1 / 2 ^ 53 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [l2]) (by positivity)
    linarith only [this]

/-- **The huge exponents**: `x^y` is `2^X`, `X = y·log2 |x|`, past `±2048` on the side of `|x| > 1 ↔ y > 0`. -/
theorem huge_facts {any : Bool} {x y : Binary64}
    (h : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true) :
    Fin64 x ∧ val x ≠ 0 ∧ Fin64 y ∧ (∃ k : ℤ, val y = ((k + k : ℤ) : ℝ)) ∧ val y ≠ 0 ∧
      mag x ≠ 0x3ff0000000000000 ∧ (any = false → 0 < val x) ∧
      ∃ X : ℝ, powR (val x) (val y) = (2 : ℝ) ^ X ∧
        ((0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) → 2048 ≤ X) ∧
        (¬ (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) → X ≤ -2048) := by
  obtain ⟨⟨x1, x2⟩, x3, y1, y2⟩ := huge_words h
  have mx : 0 < mag x ∧ mag x < 0x7ff0000000000000 := by
    cases any
    · simp only [Bool.false_eq_true, ite_false] at x1 x2
      simp only [mag]; omega
    · simp only [ite_true] at x1 x2
      exact ⟨x1, x2⟩
  have nx := toNatBits_lt64 x
  have ny := toNatBits_lt64 y
  have fx : Fin64 x := (fin_iff_word64 x).2 (by simp only [mag] at mx; omega)
  have fy : Fin64 y := (fin_iff_word64 y).2 (by simp only [mag] at y2; omega)
  have x0 : val x ≠ 0 := (val_word_sign x fx).2.2.1 (by simp only [mag] at mx; omega)
  have pos : any = false → 0 < val x := fun ha => by
    rw [ha] at x1 x2
    simp only [Bool.false_eq_true, ite_false] at x1 x2
    exact lt_of_le_of_ne ((val_word_sign x fx).1 (by omega)) x0.symm
  -- `|y| = a word past `2^64`: an even integer
  have ay : |val y| = wordVal (mag y) := abs_val_word fy
  have Y : (2 : ℝ) ^ 64 ≤ |val y| := by
    rw [ay]
    refine le_trans (le_of_eq ?_) (wordVal_le y1)
    unfold wordVal wordAbs
    norm_num
  have even : ∃ k : ℤ, val y = ((k + k : ℤ) : ℝ) := by
    have e : |val y| = ((2 ^ 52 + mag y % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((mag y / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
      rw [ay, wordVal, ite_eq_right (by omega), wordAbs]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, ((mag y / 2 ^ 52 : ℕ) : ℤ) - 1075 = (t : ℤ) + 1 := by
      refine ⟨(((mag y / 2 ^ 52 : ℕ) : ℤ) - 1076).toNat, ?_⟩
      have : 1087 ≤ mag y / 2 ^ 52 := by omega
      omega
    rw [ht, zpow_add_one₀ (by norm_num), zpow_natCast] at e
    generalize 2 ^ 52 + mag y % 2 ^ 52 = M at e
    obtain ⟨n, hn⟩ : ∃ n : ℤ, |val y| = ((n + n : ℤ) : ℝ) :=
      ⟨(M : ℤ) * 2 ^ t, by rw [e]; push_cast; ring⟩
    rcases abs_cases (val y) with ⟨c, -⟩ | ⟨c, -⟩
    · exact ⟨n, by rw [← c, hn]⟩
    · refine ⟨-n, ?_⟩
      have : val y = -|val y| := by linarith only [c]
      rw [this, hn]; push_cast; ring
  obtain ⟨k, hk⟩ := even
  have P : powR (val x) (val y) = (2 : ℝ) ^ (val y * Real.logb 2 |val x|) := by
    have q : 0 < |val x| := abs_pos.2 x0
    have e1 : powR (val x) (val y) = |val x| ^ (val y) := by
      unfold powR
      rw [hk, Real.rpow_intCast, Real.rpow_intCast]
      exact ((Even.add_self k).zpow_abs (val x)).symm
    rw [e1, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) q]
  have yne : val y ≠ 0 := fun e => by
    rw [e, abs_zero] at Y; norm_num at Y
  have L := logb_far fx x0
  have big : ∀ {a b : ℝ}, 2 ^ 64 ≤ a → 1 / 2 ^ 53 ≤ b → 2048 ≤ a * b := fun ha hb => by
    refine le_trans (by norm_num) (mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha))
  have s := val_word_sign y fy
  refine ⟨fx, x0, fy, ⟨k, hk⟩, yne, x3, pos, _, P, ?_, ?_⟩
  · intro c
    by_cases c1 : 0x3ff0000000000000 < mag x
    · have yp : |val y| = val y := abs_of_nonneg (s.1 (c.1 c1))
      exact big (yp ▸ Y) (L.1 c1)
    · have c2 : ¬ ExecFloat.Binary.toNatBits y < 2 ^ 63 := fun h => c1 (c.2 h)
      have yn : |val y| = -val y := abs_of_nonpos (s.2.1 (not_lt.1 c2))
      have c1' : mag x < 0x3ff0000000000000 := by simp only [mag] at x3 c1 ⊢; omega
      have := big (yn ▸ Y) (show 1 / 2 ^ 53 ≤ -Real.logb 2 |val x| by linarith only [L.2 c1'])
      linarith only [this]
  · intro c
    by_cases c1 : 0x3ff0000000000000 < mag x
    · have c2 : ¬ ExecFloat.Binary.toNatBits y < 2 ^ 63 := fun h => c ⟨fun _ => h, fun _ => c1⟩
      have yn : |val y| = -val y := abs_of_nonpos (s.2.1 (not_lt.1 c2))
      have := big (yn ▸ Y) (L.1 c1)
      linarith only [this]
    · have c2 : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
        by_contra h
        exact c ⟨fun h' => absurd h' c1, fun h' => absurd h' h⟩
      have yp : |val y| = val y := abs_of_nonneg (s.1 c2)
      have c1' : mag x < 0x3ff0000000000000 := by simp only [mag] at x3 c1 ⊢; omega
      have := big (yp ▸ Y) (show 1 / 2 ^ 53 ≤ -Real.logb 2 |val x| by linarith only [L.2 c1'])
      linarith only [this]

/-- `far` is `x^y` within every number of ulp. -/
private theorem huge_alt {any : Bool} {x y : Binary64} {p : ℤ} (hp : 0 ≤ p)
    (h : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true) :
    PowAlt p x y (far x y) ∧ (any = false → 0 < val x) := by
  obtain ⟨fx, x0, fy, even, yne, x3, pos, X, P, hi, lo⟩ := huge_facts h
  have far_close : Close64 (far x y) (powR (val x) (val y)) p := by
    have hi' : ∀ X : ℝ, 2048 ≤ X → Close64 (ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
        ((2 : ℝ) ^ X) p := fun X h => Mathri.Pow.F64.high_close p (by linarith only [h])
    have lo' : ∀ X : ℝ, X ≤ -2048 → Close64 (ExecFloat.Binary.ofNatBits 0) ((2 : ℝ) ^ X) p :=
      fun X h => Mathri.Pow.F64.low_close hp (by linarith only [h])
    rw [P]
    unfold far
    split_ifs with c1 c2 c2
    · exact hi' _ (hi ⟨fun _ => c2, fun _ => c1⟩)
    · exact lo' _ (lo fun h => c2 (h.1 c1))
    · exact lo' _ (lo fun h => c1 (h.2 c2))
    · exact hi' _ (hi ⟨fun h => absurd h c1, fun h => absurd h c2⟩)
  obtain ⟨k, hk⟩ := even
  refine ⟨⟨fx, x0, fy, fun _ => ⟨k + k, hk⟩, yne, fun e => x3 ?_, far_close⟩, pos⟩
  simp only [mag]; rw [e]; norm_num

private theorem farUpIR_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    farUpIR.evalM m pool (.cons y (.cons x .nil)) = true ↔
      (0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 ↔
        ExecFloat.Binary.toNatBits y < 2 ^ 63) := by
  have top (w : BitVec 64) : (0x7fffffffffffffff#64).toNat < w.toNat ↔ w.msb = true := by
    rw [BitVec.msb_eq_decide, decide_eq_true_eq, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
    omega
  have xor (a b : Bool) : (a ^^ b) = true ↔ (a = true ↔ b = false) := by
    cases a <;> cases b <;> decide
  simp only [farUpIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rw [top, BitVec.msb_xor, xor, BitVec.msb_eq_decide, BitVec.msb_eq_decide,
    BitVec.toNat_sub, word64_abs_toNat, w64n, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl]
  have h := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (by norm_num : 0 < 2 ^ 63)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- `farIR` on its words. -/
private theorem farIR_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    farIR.evalM m pool (.cons y (.cons x .nil)) = far x y := by
  unfold far farIR
  have h := farUpIR_evalM m pool x y
  simp only [Exp.evalM]
  split_ifs <;> first | rfl | tauto

/-- What `outIR` returns when it is not NaN. -/
private theorem out_alt {any : Bool} {x y : Binary64} {p : ℤ} (hp : 0 ≤ p) (m : Mode)
    (pool : Nat → Binary32)
    (h : ExecFloat.Binary.isNaN ((outIR any).evalM m pool (.cons y (.cons x .nil))) = false) :
    PowAlt p x y ((outIR any).evalM m pool (.cons y (.cons x .nil))) ∧ (any = false → 0 < val x) := by
  have t : tinyG.evalM m pool (.cons y (.cons x .nil)) =
      tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := rfl
  have g : (hugeG any).evalM m pool (.cons y (.cons x .nil)) =
      (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
    cases any <;> rfl
  have e : (outIR any).evalM m pool (.cons y (.cons x .nil)) =
      if tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true then
        ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else if (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
      then far x y else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
    rw [← t, ← g, ← farIR_evalM m pool x y]
    rfl
  rw [e] at h ⊢
  by_cases c1 : tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
  · rw [ite_eq_left c1]
    obtain ⟨fx, x0, hb, fy, y0, -, -⟩ := tinyG_dom c1
    exact ⟨⟨fx, x0.ne', fy, fun c => absurd c (not_lt.2 x0.le), y0, hb, tiny_close c1 hp⟩, fun _ => x0⟩
  rw [ite_eq_right c1] at h ⊢
  by_cases c2 : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
  · rw [ite_eq_left c2]
    exact huge_alt hp c2
  rw [ite_eq_right c2] at h
  exact absurd (show ExecFloat.Binary.isNaN
    (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true by decide +kernel)
    (by rw [h]; decide)

/-- The program under the guard, and the rest elsewhere. -/
private theorem guard_runM (name : String) (k o : Exp [.f64, .f64] .f64) (m : Mode) (x y : Binary64) :
    (⟨name, .ite powG' k o⟩ : Fn2D).runM m x y =
      if powDom x y = true then k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
      else o.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  have g : powG'.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = powDom x y := rfl
  change (if powG'.evalM m _ (.cons y (.cons x .nil)) = true then _ else _) = _
  rw [g]

private theorem endNaN (cr : Bool) (m : Mode) :
    ExecFloat.Binary.isNaN (endV cr m nanD (d64 0) (d64 0)) = true := by
  cases cr <;> cases m <;> decide +kernel

/-- What the kernel gives under the guard: the two facts of a sure result. -/
theorem sure_dom (m : Mode) {x y : Binary64} (hd : powDom x y = true)
    (hs : SureW (kTh m y (rM m false Tl x) (s0M m Tl x))) :
    ∃ X : ℝ, powR (val x) (val y) = (2 : ℝ) ^ X ∧
      (ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63 → 1076 ≤ X) ∧
      (¬ ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63 → X ≤ -1076) := by
  obtain ⟨H, -, x0, fy, -, -, y2⟩ := pow_red false m hd
  obtain ⟨u, l⟩ := sure_th m H.toM fy y2 hs
  exact ⟨_, (rpow_eq x0).symm, fun h => le_trans (by norm_num) (u h), fun h => (l h).trans (by norm_num)⟩

/-- **What the faithful programs of `pow` and `powr` return** when not NaN. -/
theorem wide_alt (any : Bool) (name : String) {p : ℤ} (hp : 0 ≤ p) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64)
    (h : ExecFloat.Binary.isNaN ((⟨name, wideIR any⟩ : Fn2D).runM m x y) = false) :
    PowAlt p x y ((⟨name, wideIR any⟩ : Fn2D).runM m x y) ∧ (any = false → 0 < val x) := by
  unfold wideIR at h ⊢
  rw [guard_runM] at h ⊢
  by_cases hd : powDom x y = true
  swap
  · rw [ite_eq_right hd] at h ⊢
    exact out_alt hp m _ h
  rw [ite_eq_left hd, kIR1_evalM] at h ⊢
  obtain ⟨fx, x0, b, fy, y0⟩ := Mathri.Pow.F64.Fs.powG'_dom (show powG'.evalP Mathri.Pow.F64.Fs.P0
    (.cons y (.cons x .nil)) = true from hd)
  have mk : ∀ z : Binary64, Close64 z (powR (val x) (val y)) p → PowAlt p x y z ∧ (any = false → 0 < val x) :=
    fun z c => ⟨⟨fx, x0.ne', fy, fun c => absurd c (not_lt.2 x0.le), y0, b, c⟩, fun _ => x0⟩
  by_cases hr : kRange (kTh m y (rM m false Tl x) (s0M m Tl x)) (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
  · rw [ite_eq_left hr] at h ⊢
    obtain ⟨f, e⟩ := powFix_near false hm hd hr
    exact mk _ (alt_of_dom (p := p) hp hd f e).2.2.2.2.2.2
  rw [ite_eq_right hr] at h ⊢
  by_cases hs : SureW (kTh m y (rM m false Tl x) (s0M m Tl x))
  swap
  · rw [ite_eq_right hs, endNaN] at h; exact absurd h (by simp)
  rw [ite_eq_left hs]
  obtain ⟨X, eX, u, l⟩ := sure_dom m hd hs
  refine mk _ ?_
  have C := sure_close false (up := decide (ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63))
    hp (X := X) (fun h => u (of_decide_eq_true h)) (fun h => l (of_decide_eq_false h))
  simpa only [sg, Bool.false_eq_true, ite_false, eX, sureV] using C

/-- `nextIR` on its words. -/
private theorem nextIR_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    nextIR.evalM m pool (.cons y (.cons x .nil)) =
      ExecFloat.Binary.add (d64 0x3ff0000000000000)
        (d64 (wMin (!decide (0x3ff0000000000000 < ExecFloat.Binary.toNatBits x ↔
          ExecFloat.Binary.toNatBits y < 2 ^ 63)))) m := by
  have e : ∀ (a b : Prop) [Decidable a] [Decidable b],
      ((if a then 1#64 else 0#64) = (if b then 1#64 else 0#64)) ↔ (a ↔ b) := by
    intro a b _ _
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  simp only [nextIR, Exp.evalM, Env.get, decide_eq_true_eq, e, wOneW, wSgn,
    w64n, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  by_cases c : (0x3ff0000000000000 < ExecFloat.Binary.toNatBits x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63)
  · simp only [c, ite_true]; rfl
  · simp only [c, ite_false]; rfl

/-- `farCrIR` on its words. -/
private theorem farCrIR_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    farCrIR.evalM m pool (.cons y (.cons x .nil)) =
      ExecFloat.Binary.mul
        (d64 (if decide (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) then wHuge false
          else wMin false))
        (d64 (if decide (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) then wHuge false
          else wMin false)) m := by
  have e : ∀ (a b : Prop) [Decidable a] [Decidable b],
      ((if a then 1#64 else 0#64) = (if b then 1#64 else 0#64)) ↔ (a ↔ b) := by
    intro a b _ _
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  simp only [farCrIR, Exp.evalM, Env.get, decide_eq_true_eq, e, wOneW, wSgn, wMag,
    w64n, word64_abs_toNat, show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  by_cases c : (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63)
  · simp only [c, ite_true]; rfl
  · simp only [c, ite_false]; rfl

private theorem nanD_isNaN (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    ExecFloat.Binary.isNaN ((nanIR (Γ := [.f64, .f64])).evalM m pool (.cons y (.cons x .nil))) = true := by
  change ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64) = true
  decide +kernel

/-- **What the correctly rounded programs return**: NaN, or `x^y` rounded in the mode. -/
theorem cr_dir (any : Bool) (name : String) (m : Mode) (x y : Binary64) :
    ExecFloat.Binary.isNaN ((⟨name, crIR any⟩ : Fn2D).runM m x y) = true ∨
      (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ (0 < val x ∨ IsInt (val y)) ∧ (any = false → 0 < val x) ∧
        IsRound m (powR (val x) (val y)) ((⟨name, crIR any⟩ : Fn2D).runM m x y)) := by
  unfold crIR
  rw [guard_runM]
  by_cases hd : powDom x y = true
  · rw [ite_eq_left hd, kIR1_evalM]
    obtain ⟨fx, x0, -, fy, -⟩ := Mathri.Pow.F64.Fs.powG'_dom (show powG'.evalP Mathri.Pow.F64.Fs.P0
      (.cons y (.cons x .nil)) = true from hd)
    have mk : ∀ z : Binary64, IsRound m (powR (val x) (val y)) z →
        Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ (0 < val x ∨ IsInt (val y)) ∧ (any = false → 0 < val x) ∧
          IsRound m (powR (val x) (val y)) z := fun z r => ⟨fx, fy, x0.ne', .inl x0, fun _ => x0, r⟩
    by_cases hr : kRange (kTh m y (rM m false Tl x) (s0M m Tl x)) (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
    · rw [ite_eq_left hr]
      rcases powCr_near false m hd hr with e | e
      · exact .inl ((congrArg ExecFloat.Binary.isNaN e).trans (by decide +kernel))
      · exact .inr (mk _ e)
    rw [ite_eq_right hr]
    by_cases hs : SureW (kTh m y (rM m false Tl x) (s0M m Tl x))
    swap
    · rw [ite_eq_right hs]; exact .inl (endNaN true m)
    rw [ite_eq_left hs]
    obtain ⟨X, eX, u, l⟩ := sure_dom m hd hs
    refine .inr (mk _ ?_)
    have C := sure_round m false (up := decide (ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63))
      (X := X) (fun h => u (of_decide_eq_true h)) (fun h => l (of_decide_eq_false h))
    rw [eX]
    exact C
  rw [ite_eq_right hd]
  have t : tinyG.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := rfl
  have g : (hugeG any).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
    cases any <;> rfl
  have e : (outCrIR any).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      if tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true then
        nextIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
      else if (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
      then farCrIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
      else (nanIR (Γ := [.f64, .f64])).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
    rw [← t, ← g]
    rfl
  rw [e]
  by_cases c1 : tinyG.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
  · rw [ite_eq_left c1, nextIR_evalM]
    obtain ⟨fx, x0, hb, fy, y0, -, t⟩ := tinyG_dom c1
    refine .inr ⟨fx, fy, x0.ne', .inl x0, fun _ => x0, ?_⟩
    have mx : mag x = ExecFloat.Binary.toNatBits x := by
      have := toNatBits_lt64 x
      have s := val_word_sign x fx
      have : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
        by_contra h
        exact absurd (s.2.1 (not_lt.1 h)) (not_le.2 x0)
      exact Nat.mod_eq_of_lt this
    have L := logb_far fx x0.ne'
    rw [abs_of_pos x0, mx] at L
    have s := val_word_sign y fy
    have ys : (ExecFloat.Binary.toNatBits y < 2 ^ 63 → 0 < val y) ∧
        (¬ ExecFloat.Binary.toNatBits y < 2 ^ 63 → val y < 0) :=
      ⟨fun h => lt_of_le_of_ne (s.1 h) y0.symm, fun h => lt_of_le_of_ne (s.2.1 (not_lt.1 h)) y0⟩
    have xne : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 := hb
    have V : powR (val x) (val y) = (2 : ℝ) ^ (val y * Real.logb 2 (val x)) := (rpow_eq x0).symm
    rw [V]
    set X := val y * Real.logb 2 (val x) with hX
    have b : |X| < 1 / 2 ^ 56 := t
    have l2 := Mathri.Real.log2_lt
    have l0 := Mathri.Real.log2_gt
    have ex : (2 : ℝ) ^ X = Real.exp (X * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    have a : |X * Real.log 2| ≤ 1 / 2 ^ 56 := by
      rw [abs_mul, abs_of_pos (show 0 < Real.log 2 by linarith only [l0])]
      exact (mul_le_mul b.le (by linarith only [l2] : Real.log 2 ≤ 1) (by linarith only [l0])
        (by positivity)).trans_eq (mul_one _)
    have near := Real.abs_exp_sub_one_le (x := X * Real.log 2) (a.trans (by norm_num))
    have c56 : (2 : ℝ) * (1 / 2 ^ 56) = 1 / 2 ^ 55 := by norm_num
    have n2 : |(2 : ℝ) ^ X - 1| ≤ 1 / 2 ^ 55 := by
      rw [ex, ← c56]; exact near.trans (by linarith only [a])
    have strict : |(2 : ℝ) ^ X - 1| < 1 / 2 ^ 55 := by
      refine lt_of_le_of_ne n2 fun h => ?_
      have : |Real.exp (X * Real.log 2) - 1| ≤ 2 * |X * Real.log 2| := near
      rw [← ex, h, ← c56] at this
      have lt : |X * Real.log 2| < 1 / 2 ^ 56 := by
        rw [abs_mul, abs_of_pos (show 0 < Real.log 2 by linarith only [l0])]
        exact (mul_le_mul_of_nonneg_left (by linarith only [l2] : Real.log 2 ≤ 1) (abs_nonneg X)).trans_lt
          (by rw [mul_one]; exact b)
      linarith only [this, lt]
    obtain ⟨s1, s2⟩ := abs_lt.1 strict
    refine next_round m _ (fun h => ?_) (fun h => ?_)
    · have c := of_decide_eq_true h
      have X0 : 0 < X := by
        by_cases k : 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x
        · exact mul_pos (ys.1 (c.1 k)) (lt_of_lt_of_le (by positivity) (L.1 k))
        · have k' : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by omega
          exact mul_pos_of_neg_of_neg (ys.2 fun h => k (c.2 h))
            ((L.2 k').trans_lt (neg_neg_of_pos (by positivity)))
      exact ⟨Real.one_lt_rpow one_lt_two X0, by linarith only [s2]⟩
    · have c := of_decide_eq_false h
      have X0 : X < 0 := by
        by_cases k : 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x
        · exact mul_neg_of_neg_of_pos (ys.2 fun h => c ⟨fun _ => h, fun _ => k⟩)
            (lt_of_lt_of_le (by positivity) (L.1 k))
        · have k' : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by omega
          have yp : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
            by_contra h
            exact c ⟨fun h' => absurd h' k, fun h' => absurd h' h⟩
          exact mul_neg_of_pos_of_neg (ys.1 yp) ((L.2 k').trans_lt (neg_neg_of_pos (by positivity)))
      exact ⟨by linarith only [s1], Real.rpow_lt_one_of_one_lt_of_neg one_lt_two X0⟩
  rw [ite_eq_right c1]
  by_cases c2 : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = true
  · rw [ite_eq_left c2, farCrIR_evalM]
    obtain ⟨fx, x0, fy, even, -, -, pos, X, P, hi, lo⟩ := huge_facts c2
    obtain ⟨k, hk⟩ := even
    refine .inr ⟨fx, fy, x0, .inr ⟨k + k, hk⟩, pos, ?_⟩
    rw [P]
    exact sure_round m false (X := X) (fun h => le_trans (by norm_num) (hi (of_decide_eq_true h)))
      (fun h => (lo (of_decide_eq_false h)).trans (by norm_num))
  rw [ite_eq_right c2]
  exact .inl (nanD_isNaN m _ x y)

end Mathri.Pow.F64.AnyMode.NoFma
