/-
The binary64 `pown` for `|n| ≤ 4` by multiplication: `x^n` is the product of two of `1`, `b` and `b^2`, `b = x` or
`1/x`. Each of its few roundings is within an ulp in every mode, and for `|x|` between `2^-100` and `2^100` nothing
leaves the normal range, so the result is within `64` ulp of `x^n` (`small_spec`).

`smallE`: an expression on `[n, x]` with this in front, and `b` where `|n| ≤ 4` but `x` is out of that range.
-/
module

public import Mathri.Pow.F64.SelP0Fns
public import Mathri.Pow.F64.Front
public import Mathri.Pow.F64.CR.FastFns
public import Mathri.Promise.Try
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (P0)

set_option exponentiation.threshold 2000

/-- On `[n, x]`: `|n| ≤ 4`. -/
def smallN : Exp [.u64, .f64] .bool := .ult (.iadd (v# 0) (.word 4#64)) (.word 9#64)

/-- On `[n, x]`: `2^-100 ≤ |x| < 2^100`. -/
def smallX : Exp [.u64, .f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 1)) (.word mask)) (.word 0x39b0000000000000#64)) (.word 0x0c80000000000000#64)

/-- `x^n` by multiplication. -/
def mulE : Exp [.u64, .f64] .f64 :=
  .note (.rem "|n| <= 4: the product of two of 1, b and b^2, b = x or 1/x") <|
  .let_ "inv" (.div64 (.f64 0x3ff0000000000000) (v# 1))
  (.let_ "s" (.isub (.word 0#64) (.shr (v# 1) 63))
  (.let_ "m" (.isub (.xor (v# 2) (v# 0)) (v# 0))
  (.let_ "b" (.ite (.ult (v# 3) (.word 0x8000000000000000#64)) (v# 4) (v# 2))
  (.let_ "b2" (.mul64 (v# 0) (v# 0))
  (.let_ "one" (.f64 0x3ff0000000000000)
  (.let_ "p0" (.ite (.eq (v# 3) (.word 0#64)) (v# 0) (v# 2))
  (.let_ "p" (.ite (.ult (.word 1#64) (v# 4)) (v# 2) (v# 0))
  (.let_ "q0" (.ite (.ult (.word 2#64) (v# 5)) (v# 4) (v# 2))
  (.let_ "q" (.ite (.ult (.word 3#64) (v# 6)) (v# 4) (v# 0))
  (.mul64 (v# 2) (v# 0)))))))))))

def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- `|n|`. -/
def magN (n : BitVec 64) : BitVec 64 := (n ^^^ (0#64 - n >>> 63)) - (0#64 - n >>> 63)

/-- What `mulE` computes in the mode `m`, from `b`. -/
noncomputable def mulB (m : Mode) (k : BitVec 64) (b : Binary64) : Binary64 :=
  let b2 := ExecFloat.Binary.mul b b m
  ExecFloat.Binary.mul
    (if (1#64).toNat < k.toNat then b2 else if k = 0#64 then one64 else b)
    (if (3#64).toNat < k.toNat then b2 else if (2#64).toNat < k.toNat then b else one64) m

noncomputable def mulV (m : Mode) (x : Binary64) (n : BitVec 64) : Binary64 :=
  mulB m (magN n) (if n.toNat < (0x8000000000000000#64).toNat then x else ExecFloat.Binary.div one64 x m)

theorem mulE_eval (m : Mode) (x : Binary64) (n : BitVec 64) :
    mulE.evalM m P0 (.cons n (.cons x .nil)) = mulV m x n := by
  unfold mulE mulV mulB magN one64
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]

/-- `z` is `v` after `k` roundings, and `|v|` is within `2^(100 e)` of `1`. -/
def Near (k e : ℕ) (z : Binary64) (v : ℝ) : Prop :=
  Fin64 z ∧ (1 / 2 ^ 100 : ℝ) ^ e ≤ |v| ∧ |v| ≤ (2 ^ 100 : ℝ) ^ e ∧
    ∃ t : ℝ, val z = v * (1 + t) ∧ |t| ≤ k / 2 ^ 51

private theorem pow_lo {e : ℕ} (he : e ≤ 7) : (1 / 2 ^ 700 : ℝ) ≤ (1 / 2 ^ 100 : ℝ) ^ e := by
  have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100) (by norm_num) he
  refine le_trans ?_ this; norm_num

private theorem pow_hi {e : ℕ} (he : e ≤ 7) : (2 ^ 100 : ℝ) ^ e ≤ 2 ^ 700 := by
  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2 ^ 100) he
  refine this.trans ?_; norm_num

private theorem near_round {k e : ℕ} (hk : k ≤ 16) (he : e ≤ 7) {m : Mode} {v w t : ℝ} {z : Binary64}
    (H : |w| ≤ 2 ^ (1023 : ℤ) → Fin64 z ∧ val z = Model.roundAt fmt w m) (v1 : (1 / 2 ^ 100 : ℝ) ^ e ≤ |v|)
    (v2 : |v| ≤ (2 ^ 100 : ℝ) ^ e) (hw : w = v * (1 + t)) (ht : |t| ≤ (k + 1 / 4 : ℝ) / 2 ^ 51) :
    Near (k + 1) e z v := by
  have hk' : (k : ℝ) ≤ 16 := by exact_mod_cast hk
  have t1 : |t| ≤ 1 / 2 ^ 46 := ht.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [hk'])
  obtain ⟨t2, t3⟩ := abs_le.1 t1
  have l := (pow_lo he).trans v1
  have h := v2.trans (pow_hi he)
  have tp : |1 + t| = 1 + t := abs_of_pos (by norm_num at t2 ⊢; linarith only [t2])
  have wa : |w| = |v| * (1 + t) := by rw [hw, abs_mul, tp]
  have w1 : |v| / 2 ≤ |w| := by
    rw [wa, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by norm_num at t2 ⊢; linarith only [t2]) (abs_nonneg v)
  have w2 : |w| ≤ |v| * 2 := by
    rw [wa]; exact mul_le_mul_of_nonneg_left (by norm_num at t3 ⊢; linarith only [t3]) (abs_nonneg v)
  obtain ⟨fz, vz⟩ := H (w2.trans (by
    have : (2 : ℝ) ^ 700 * 2 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [h, this]))
  have r := roundAtM_relErr m (z := w) (by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 700 / 2 := by norm_num
    exact this.trans ((div_le_div_of_nonneg_right l (by norm_num)).trans w1))
  rw [← vz] at r
  have w0 : w ≠ 0 := by
    intro h0; rw [h0, abs_zero] at w1
    have : (0 : ℝ) < 1 / 2 ^ 700 := by positivity
    linarith only [w1, l, this]
  refine ⟨fz, v1, v2, t + (val z - w) / w * (1 + t), ?_, ?_⟩
  · have v0 : v ≠ 0 := fun h0 => w0 (by rw [hw, h0, zero_mul])
    have t0 : 1 + t ≠ 0 := fun h0 => w0 (by rw [hw, h0, mul_zero])
    rw [hw]; field_simp; ring
  · have d : |(val z - w) / w| ≤ 1 / 2 ^ 52 := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 w0)]
      refine r.trans (le_of_eq ?_)
      rw [u]; norm_num
    have e1 := mul_le_mul d (show |1 + t| ≤ 1 + 1 / 2 ^ 46 by rw [tp]; linarith only [t3]) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at e1
    refine (abs_add_le _ _).trans ((add_le_add ht e1).trans ?_)
    push_cast
    rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
    have : (1 : ℝ) / 2 ^ 52 * (1 + 1 / 2 ^ 46) * 2 ^ 51 ≤ 3 / 4 := by norm_num
    linarith only [this]

private theorem near_mul {i j e f : ℕ} (hk : i + j ≤ 16) (he : e + f ≤ 7) (m : Mode) {a b : Binary64} {v w : ℝ}
    (ha : Near i e a v) (hb : Near j f b w) :
    Near (i + j + 1) (e + f) (ExecFloat.Binary.mul a b m) (v * w) := by
  obtain ⟨fa, a1, a2, s, hs, s1⟩ := ha
  obtain ⟨fb, b1, b2, t, ht, t1⟩ := hb
  refine near_round (w := val a * val b) (t := s + t + s * t) hk he (fun h => mulM_spec m fa fb h) ?_ ?_ ?_ ?_
  · rw [abs_mul, pow_add]; exact mul_le_mul a1 b1 (by positivity) (abs_nonneg _)
  · rw [abs_mul, pow_add]; exact mul_le_mul a2 b2 (abs_nonneg _) (by positivity)
  · rw [hs, ht]; ring
  · have hi : (i : ℝ) ≤ 16 := by exact_mod_cast (by omega : i ≤ 16)
    have hj : (j : ℝ) ≤ 16 := by exact_mod_cast (by omega : j ≤ 16)
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have p : |s * t| ≤ 1 / 4 / 2 ^ 51 := by
      rw [abs_mul]
      refine (mul_le_mul s1 t1 (abs_nonneg _) (by positivity)).trans ?_
      have : (i : ℝ) * j ≤ 16 * 16 := mul_le_mul hi hj j0 (by norm_num)
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num; linarith only [this]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add s1 t1)) p).trans (le_of_eq ?_))
    push_cast; ring

private theorem near_one : Near 0 0 one64 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  refine ⟨this.1, by simp, by simp, 0, ?_, by simp⟩
  rw [show val one64 = ((1 : ℚ) : ℝ) from this.2]; norm_num

private theorem near_mono {k e k' e' : ℕ} {z : Binary64} {v : ℝ} (h : Near k e z v) (hk : k ≤ k') (he : e ≤ e') :
    Near k' e' z v := by
  obtain ⟨a, b, c, t, d, g⟩ := h
  refine ⟨a, (pow_le_pow_of_le_one (by positivity) (by norm_num) he).trans b,
    c.trans (pow_le_pow_right₀ (by norm_num) he), t, d, g.trans ?_⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)

private theorem near_sel {k e : ℕ} {y z : Binary64} {v w : ℝ} (c : Prop) [Decidable c] (h : Near k e y v)
    (g : Near k e z w) : Near k e (if c then y else z) (if c then v else w) := by
  split_ifs
  exacts [h, g]

private theorem mulB_near (m : Mode) (k : BitVec 64) {b : Binary64} {v : ℝ} (h : Near 1 1 b v) :
    Near 7 4 (mulB m k b) ((if (1#64).toNat < k.toNat then v * v else if k = 0#64 then 1 else v) *
      (if (3#64).toNat < k.toNat then v * v else if (2#64).toNat < k.toNat then v else 1)) := by
  have h2 : Near 3 2 _ _ := near_mul (by norm_num) (by norm_num) m h h
  have h1 : Near 3 2 _ _ := near_mono h (by norm_num) (by norm_num)
  have h0 : Near 3 2 _ _ := near_mono near_one (by norm_num) (by norm_num)
  exact near_mul (by norm_num) (by norm_num) m (near_sel _ h2 (near_sel _ h0 h1)) (near_sel _ h2 (near_sel _ h1 h0))

private theorem base_near (m : Mode) {x : Binary64} (fx : Fin64 x) (x1 : 1 / 2 ^ 100 ≤ |val x|) (x2 : |val x| ≤ 2 ^ 100)
    (c : Prop) [Decidable c] : Near 1 1 (if c then x else ExecFloat.Binary.div one64 x m) (if c then val x else 1 / val x) := by
  have x0 : 0 < |val x| := lt_of_lt_of_le (by positivity) x1
  split_ifs
  · exact ⟨fx, by rwa [pow_one], by rwa [pow_one], 0, by ring, by rw [abs_zero]; positivity⟩
  · obtain ⟨o1, -, -, t, o2, o3⟩ := near_one
    have t0 : t = 0 := by rw [Nat.cast_zero, zero_div] at o3; exact abs_nonpos_iff.1 o3
    have ov : val one64 = 1 := by rw [o2, t0]; ring
    refine near_round (k := 0) (w := val one64 / val x) (t := 0) (by norm_num) (by norm_num)
      (fun h => divM_spec m o1 fx (abs_pos.1 x0) h) ?_ ?_ (by rw [ov]; ring) (by rw [abs_zero]; positivity)
    · rw [pow_one, abs_div, abs_one]; exact one_div_le_one_div_of_le x0 x2
    · rw [pow_one, abs_div, abs_one, div_le_iff₀ x0]
      have := mul_le_mul_of_nonneg_left x1 (by positivity : (0 : ℝ) ≤ 2 ^ 100)
      norm_num at this ⊢; linarith only [this]

private theorem prod_zero (m : Mode) (b : Binary64) : mulB m 0#64 b = one64 := by
  unfold mulB
  simp only [show ¬ (1#64).toNat < (0#64).toNat by decide, show ¬ (2#64).toNat < (0#64).toNat by decide,
    show ¬ (3#64).toNat < (0#64).toNat by decide, ite_true, ite_false]
  cases m <;> decide +kernel

/-- The power from its factors. -/
private theorem factors {n : BitVec 64} (h : (n + 4#64).toNat < 9) {v w : ℝ} (v0 : v ≠ 0)
    (hw : w = if n.toNat < (0x8000000000000000#64).toNat then v else 1 / v) :
    (if (1#64).toNat < (magN n).toNat then w * w else if magN n = 0#64 then 1 else w) *
      (if (3#64).toNat < (magN n).toNat then w * w else if (2#64).toNat < (magN n).toNat then w else 1) =
        v ^ n.toInt := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 9 ∧ n = BitVec.ofNat 64 k - 4#64 := by
    refine ⟨(n + 4#64).toNat, h, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (add_sub_cancel_right n 4#64).symm
  subst hw
  interval_cases k
  all_goals first | (simp [magN]; done) | (simp [magN]; field_simp)

/-- **`x^n` by multiplication is within `64` ulp**, and `1` for `n = 0`. -/
theorem small_spec (m : Mode) {x : Binary64} {n : BitVec 64}
    (hn : smallN.evalM m P0 (.cons n (.cons x .nil)) = true) (hx : smallX.evalM m P0 (.cons n (.cons x .nil)) = true)
    {p : ℤ} (hp : 6 ≤ p) :
    Fin64 x ∧ val x ≠ 0 ∧ Close64 (mulV m x n) (val x ^ n.toInt) p ∧ (n = 0#64 → mulV m x n = one64) := by
  have hn : (n + 4#64).toNat < 9 := of_decide_eq_true hn
  have hx : (absW x - 0x39b0000000000000#64).toNat < 0x0c80000000000000 := of_decide_eq_true hx
  have hl := (absW x).isLt
  rw [BitVec.toNat_sub, show (0x39b0000000000000#64).toNat = 0x39b0000000000000 from rfl] at hx
  have w : 0x39b0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4630000000000000 := by rw [← absW_toNat]; omega
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have x2 := (word_cmp fx (c := 0x4630000000000000) (by norm_num)).1 w.2
  rw [show wordAbs 0x4630000000000000 = 2 ^ 100 by unfold wordAbs; norm_num] at x2
  have x1 : 1 / 2 ^ 100 ≤ |val x| := by
    obtain ⟨-, h1, h2⟩ := word_cmp fx (c := 0x39b0000000000000) (by norm_num)
    rw [show wordAbs 0x39b0000000000000 = 1 / 2 ^ 100 by unfold wordAbs; norm_num] at h1 h2
    rcases w.1.eq_or_lt with h | h
    · exact (h1 h.symm).ge
    · exact (h2 h).le
  have x0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) x1)
  refine ⟨fx, x0, ?_, fun h => ?_⟩
  · have N := mulB_near m (magN n) (base_near m fx x1 x2.le (n.toNat < (0x8000000000000000#64).toNat))
    rw [factors hn x0 rfl] at N
    obtain ⟨fz, -, -, t, hz, ht⟩ := N
    refine .inl ⟨fz, ?_⟩
    change |val (mulB _ _ _) - _| ≤ _
    rw [hz, show val x ^ n.toInt * (1 + t) - val x ^ n.toInt = val x ^ n.toInt * t by ring, abs_mul]
    have g := ulp_ge (val x ^ n.toInt)
    have a := abs_nonneg (val x ^ n.toInt)
    have q : (2 : ℝ) ^ (6 : ℤ) ≤ 2 ^ p := zpow_le_zpow_right₀ (by norm_num) hp
    have g' : 0 ≤ ulp (val x ^ n.toInt) := le_trans (by positivity) g
    refine le_trans ?_ (mul_le_mul_of_nonneg_right q g')
    refine (mul_le_mul_of_nonneg_left ht a).trans (le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity)))
    generalize |val x ^ n.toInt| = A at *
    have : (2 : ℝ) ^ (6 : ℤ) * (2 ^ (-53 : ℤ) * A) = A * (16 / 2 ^ 51) := by norm_num; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by norm_num) a
  · rw [h]; exact prod_zero m _

/-- The multiplications for `|n| ≤ 4`, `b` where `x` is then out of their range, `e` for the other `n`. -/
def smallE (e b : Exp [.u64, .f64] .f64) : Exp [.u64, .f64] .f64 := .ite smallN (.ite smallX mulE b) e

/-- What a result of `mulE` under its guards satisfies. -/
def MulOK (p : ℤ) (x : Binary64) (n : BitVec 64) (z : Binary64) : Prop :=
  Fin64 x ∧ val x ≠ 0 ∧ Close64 z (val x ^ n.toInt) p ∧ (n = 0#64 → z = one64)

theorem smallE_eval (m : Mode) (e b : Exp [.u64, .f64] .f64) (x : Binary64) (n : BitVec 64) {p : ℤ} (hp : 6 ≤ p) :
    (smallE e b).evalM m P0 (.cons n (.cons x .nil)) = e.evalM m P0 (.cons n (.cons x .nil)) ∨
      (smallE e b).evalM m P0 (.cons n (.cons x .nil)) = b.evalM m P0 (.cons n (.cons x .nil)) ∨
      MulOK p x n ((smallE e b).evalM m P0 (.cons n (.cons x .nil))) := by
  have h : (smallE e b).evalM m P0 (.cons n (.cons x .nil)) =
      if smallN.evalM m P0 (.cons n (.cons x .nil)) = true then
        if smallX.evalM m P0 (.cons n (.cons x .nil)) = true then mulE.evalM m P0 (.cons n (.cons x .nil)) else
          b.evalM m P0 (.cons n (.cons x .nil)) else e.evalM m P0 (.cons n (.cons x .nil)) := rfl
  rw [h, mulE_eval]
  split_ifs with h1 h2
  · exact .inr (.inr (small_spec m h1 h2 hp))
  · exact .inr (.inl rfl)
  · exact .inl rfl

/-! ## In front of a certified program -/

/-- The special values of a program that gives the result of one of two programs that have them. -/
theorem pownEnds_mix {f g h : Binary64 → BitVec 64 → Binary64} (hf : PownEnds64 f) (hg : PownEnds64 g)
    (H : ∀ x n, h x n = f x n ∨ h x n = g x n) : PownEnds64 h := by
  dsimp only [PownEnds64, PownEnds, PZero, PInf] at hf hg ⊢
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨g1, g2, g3, g4⟩ := hg
  refine ⟨fun x => ?_, fun x n => ?_, fun x n => ?_, fun x n => ?_⟩
  · rcases H x 0 with e | e <;> rw [e]
    exacts [f1 x, g1 x]
  · rcases H x n with e | e <;> rw [e]
    exacts [f2 x n, g2 x n]
  · rcases H x n with e | e <;> rw [e]
    exacts [f3 x n, g3 x n]
  · rcases H x n with e | e <;> rw [e]
    exacts [f4 x n, g4 x n]

/-- A program that gives the result of one of two programs of `pown`, or a product of `mulE`. -/
theorem pown_mix {p : ℤ} {r f g : Binary64 → BitVec 64 → Binary64} (hf : PownSpec64 f p) (hg : PownSpec64 g p)
    (cases : ∀ x n, r x n = f x n ∨ r x n = g x n ∨ MulOK p x n (r x n)) : PownSpec64 r p := by
  refine ⟨fun x n fx x0 => ?_, ?_⟩
  · rcases cases x n with e | e | e
    · rw [e]; exact hf.1 x n fx x0
    · rw [e]; exact hg.1 x n fx x0
    · exact e.2.2.1
  · classical
    refine PownEnds.patchExact (f := fun x n => if r x n = f x n then f x n else g x n)
      (pownEnds_mix hf.2 hg.2 fun x n => ?_) Fs.nan_fin64 fun x n => ?_
    · by_cases c : r x n = f x n
      · exact .inl (ite_eq_left c)
      · exact .inr (ite_eq_right c)
    · rcases cases x n with e | e | e
      · exact .inl (e.trans (ite_eq_left e).symm)
      · left
        by_cases c : r x n = f x n
        · exact c.trans (ite_eq_left c).symm
        · exact e.trans (ite_eq_right c).symm
      · exact .inr ⟨e.1, e.2.1, e.2.2.2⟩

theorem pownSpec_mono {f : Binary64 → BitVec 64 → Binary64} {p q : ℤ} (h : PownSpec64 f p) (hpq : p ≤ q) :
    PownSpec64 f q := ⟨fun x n fx x0 => (h.1 x n fx x0).mono hpq, h.2⟩

/-- The cold call of `slow`. -/
def coldCallN (name : String) (slow : Exp [.u64, .f64] .f64) : Exp [.u64, .f64] .f64 :=
  .call (ps := [.f64, .u64]) (params := argNames .u64) name .cold slow (.tcons (v# 1) (.tcons (v# 0) .tnil))

/-- `C`, which runs `D` in a cold call under the name `slowName`, with the multiplications in front. -/
def pownE (C D : CertifiedPown) (hD : D.p ≤ C.p) (hp : 6 ≤ C.p) (slowName thm : String) : CertifiedPown where
  fn := ⟨C.fn.name, smallE C.fn.body (coldCallN slowName D.fn.body)⟩
  p := C.p
  theorem_ := thm
  sound := pown_mix C.sound (pownSpec_mono D.sound hD) fun x n => by
    have := smallE_eval .nearest C.fn.body (coldCallN slowName D.fn.body) x n hp
    rw [Exp.evalM_nearest, Exp.evalM_nearest, Exp.evalM_nearest] at this
    exact this
  noFail x n := by
    have a : C.fn.body.failsP P0 (.cons n (.cons x .nil)) = false := C.noFail x n
    have b : D.fn.body.failsP P0 (.cons n (.cons x .nil)) = false := D.noFail x n
    change (smallE C.fn.body (coldCallN slowName D.fn.body)).failsP P0 (.cons n (.cons x .nil)) = false
    have g1 := Exp.failsP_of_hasFail P0 smallN (by rfl) (.cons n (.cons x .nil))
    have g2 := Exp.failsP_of_hasFail P0 smallX (by rfl) (.cons n (.cons x .nil))
    have g3 := Exp.failsP_of_hasFail P0 mulE (by rfl) (.cons n (.cons x .nil))
    have g4 : (coldCallN slowName D.fn.body).failsP P0 (.cons n (.cons x .nil)) = false := by
      simp only [coldCallN, Exp.failsP, Exp.evalP, Env.get, Env.pushT, Bool.false_or]
      exact b
    unfold smallE
    rw [Exp.failsP, Exp.failsP, g1, g2, g3, g4, a]
    simp

end Mathri.Pow.F64.Sel
