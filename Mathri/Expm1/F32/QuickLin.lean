/-
The trivial results of the binary32 `exp2m1` and `exp10m1`, `b^x - 1 = e^(c·x) - 1`, in any rounding mode and
with no guard, for the finite `|x| < 2^-26` and `|x|` from a bound up (`Mathri.F32.quickCond`):

    v = x·fma(x, C, L)          L a little below c, C ≈ c²/2: |v| is just below |b^x - 1|
    w = v for a tiny x, 2^200 or a value next to -1 for a large one        by selects
    z = (float)w                if (float)(w·(1 + 2^-48)) is the same; else the program `slow`, a cold call

For a tiny `x` the result is between `v` and `v·(1 + 2^-48)` (`lin_tiny`), so that both round as it does
(`Mathri.F32.isRound_squeeze`). Small against large, which no branch predictor learns on inputs of every
magnitude, is left to the selects. With `sat` a large `x` gives `+∞` in every mode, as the `_pN` promise.
-/
module

public import Mathri.F32.Squeeze
public import Mathri.F32.Quick
public import Mathri.F32.Special
public import Mathri.Exp2.F32.CR.Tail8
import Mathri.Exp2.F32.CR.Spec
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem _root_.Mathri.F32.quickCond_of_small (m : Mode) (pool : ℕ → Binary32) (x : Binary32) {S B : ℕ}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < S) (hSB : S < B) (hB : B < 0x7f800000) :
    (F32.quickCond S B).evalM m pool (.cons x .nil) = true := by
  have ha := F32.axE_toNat m pool x
  have h1 : ¬ ((F32.axE.evalM m pool (.cons x .nil) - BitVec.ofNat 32 S).toNat < (BitVec.ofNat 32 (B - S)).toNat) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha]; omega
  have h2 : (F32.axE.evalM m pool (.cons x .nil)).toNat < (0x7f800000#32).toNat := by
    rw [ha]; exact (h.trans hSB).trans hB
  unfold F32.quickCond
  simp only [Exp.evalM, h1, h2, decide_false, decide_true, Bool.false_eq_true, ite_true, ite_false]
  decide

/-- `Mathri.F32.quickAt_or` for a program whose first test is `L ≤ |x| < H`. -/
theorem quickAt_or_from (f : Fn1) {L S H B : ℕ} {val : Exp [.f32] .f32} (name : String) (hLS : L ≤ S) (hSH : S < H)
    (hH : H < 2 ^ 31) (hSB : S < B) (hB : B < 0x7f800000)
    (ht : ∀ m pool (x : Binary32),
      f.body.testM m pool (.cons x .nil) = some ((F32.rangeE L H).evalM m pool (.cons x .nil))) :
    f.QuickOr (f.quickAt (F32.rangeE S H) ⟨F32.quickCond S B, val⟩ name) ⟨F32.quickCond S B, val⟩ := by
  refine f.quickAt_or name ht (fun m pool x h => ?_) fun m pool x h h' => ?_
  · have h := (F32.rangeE_iff m pool x hSH hH).1 h
    exact (F32.rangeE_iff m pool x (by omega) hH).2 ⟨by omega, h.2⟩
  · have h' := (F32.rangeE_iff m pool x (by omega) hH).1 h'
    have h := mt (F32.rangeE_iff m pool x hSH hH).2 (by rw [h]; decide)
    exact F32.quickCond_of_small m pool x (by omega) hSB hB

/-- `quickAt_or_from` for a program whose first test is `0 < |x| < H`. -/
theorem quickAt_or_pos (f : Fn1) {S H B : ℕ} {val : Exp [.f32] .f32} (name : String) (hS : 2 ^ 23 ≤ S) (hSH : S < H)
    (hH : H < 2 ^ 31) (hSB : S < B) (hB : B < 0x7f800000)
    (ht : ∀ m pool (x : Binary32),
      f.body.testM m pool (.cons x .nil) = some ((F32.rangeE 1 H).evalM m pool (.cons x .nil))) :
    f.QuickOr (f.quickAt (F32.rangeE S H) ⟨F32.quickCond S B, val⟩ name) ⟨F32.quickCond S B, val⟩ :=
  quickAt_or_from f name (by omega) hSH hH hSB hB ht

/-- `1 + 2^-48`. -/
def wK48 : ℕ := 0x3ff0000000000010

/-- The words of a block: `L`, `C`; the results of a large `x`, whose word is from `B` up. -/
structure LinW where
  wL : ℕ
  wC : ℕ
  wPos : ℕ
  wNeg : ℕ
  B : ℕ

/-- `2^-26`. -/
def wLinS : ℕ := 0x32800000

/-- `x·(L + C·x)`. -/
noncomputable def linV (m : Mode) (W : LinW) (x : Binary32) : Binary64 :=
  mul64M m (extM m x) (fma64M m (extM m x) (f64w W.wC) (f64w W.wL))

/-- The results, on `[x]`. -/
def linVal (W : LinW) (sat : Bool) (slow : Fn1) (slowName : String) : Exp [.f32] .f32 :=
  .note (.rem "Trivial results by one rounding test: about c*x for a tiny x, and constants for a") <|
  .note (.rem "large one. Selects tell them apart.") <|
  -- X: [X, x]
  .let_ "X" (.ext (v# 0))
  -- v: [v, X, x]
  (.let_ "v" (.mul64 (v# 0) (.fma64 (v# 0) (.f64 W.wC) (.f64 W.wL)))
  -- w: [w, v, X, x]
  (.let_ "w" (.ite (.ult (.and (.bits (v# 2)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wLinS))) (v# 0)
      (.ite (.ult (.bits (v# 2)) (.word 0x80000000#32)) (.f64 W.wPos) (.f64 W.wNeg)))
  -- z: [z, w, v, X, x]
  (.let_ "z" (.rnd (v# 0))
  (.ite (.expect (.eq (.bits (v# 0)) (.bits (.rnd (.mul64 (v# 1) (.f64 wK48))))) true)
    (if sat then .ite (.ult (.isub (.bits (v# 4)) (.word (BitVec.ofNat 32 W.B)))
        (.word (BitVec.ofNat 32 (2 ^ 31 - W.B)))) (.ofBits (.word 0x7f800000#32)) (v# 0)
      else v# 0)
    (.call (ps := [.f32]) (params := ["x"]) slowName .cold slow.body (.tcons (v# 4) .tnil))))))

/-- The block. -/
def linQuick (W : LinW) (sat : Bool) (slow : Fn1) (slowName : String) : Quick [.f32] .f32 :=
  ⟨F32.quickCond wLinS W.B, linVal W sat slow slowName⟩

/-- `w`. -/
noncomputable def linWF (m : Mode) (W : LinW) (x : Binary32) : Binary64 :=
  if ExecFloat.Binary.toNatBits x % 2 ^ 31 < wLinS then linV m W x
  else if ExecFloat.Binary.toNatBits x < 2 ^ 31 then f64w W.wPos else f64w W.wNeg

/-- **The model**: `slow`, or `(float)w` after the test, or with `sat` `+∞` from `B` up. -/
theorem linVal_cases (m : Mode) (W : LinW) (hB : W.B < 2 ^ 31) (sat : Bool) (slow : Fn1) (slowName : String)
    (x : Binary32) :
    let y := (linVal W sat slow slowName).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    y = slow.runM m x ∨
      rndM m (linWF m W x) = rndM m (mul64M m (linWF m W x) (f64w wK48)) ∧
        (sat = true ∧ W.B ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ y = F32.inf32 ∨
          ¬ (sat = true ∧ W.B ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31) ∧
            y = rndM m (linWF m W x)) := by
  have hw := F32.bits32_lt x
  have h1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.word_abs_toNat _ hw
  have h2 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := F32.word32_toNat x
  have h3 : (BitVec.ofNat 32 wLinS).toNat = wLinS := rfl
  have h4 : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl
  have hsat : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - BitVec.ofNat 32 W.B).toNat <
      (BitVec.ofNat 32 (2 ^ 31 - W.B)).toNat) ↔
      W.B ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have e : (linVal W sat slow slowName).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m (linWF m W x))) =
          BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m (mul64M m (linWF m W x) (f64w wK48)))) then
        (if sat = true ∧ W.B ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31 then F32.inf32
          else rndM m (linWF m W x))
      else slow.runM m x := by
    have hl : linWF m W x = if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (BitVec.ofNat 32 wLinS).toNat then linV m W x
        else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x80000000#32 : BitVec 32).toNat then
          f64w W.wPos else f64w W.wNeg := by
      simp only [h1, h2, h3, h4]; rfl
    cases sat
    · simp only [linVal, Exp.evalM, Env.get, decide_eq_true_eq, Bool.false_eq_true, ite_false, false_and, hl]
      rfl
    · simp only [linVal, Exp.evalM, Env.get, decide_eq_true_eq, ite_true, true_and, ← hsat, hl]
      rfl
  intro y
  have hy : y = _ := e
  rw [hy]
  split_ifs with t1 t2
  · exact .inr ⟨F32.eq_of_bits t1, .inl ⟨t2.1, t2.2.1, t2.2.2, rfl⟩⟩
  · exact .inr ⟨F32.eq_of_bits t1, .inr ⟨t2, rfl⟩⟩
  · exact .inl rfl

/-- `e^t - 1` against `t·(1 + t/2)`. -/
private theorem expm1_quad {t : ℝ} (ht : |t| ≤ 1 / 2 ^ 24) :
    |Real.exp t - 1 - t * (1 + t / 2)| ≤ |t| * (t ^ 2 / 4) := by
  have hT := Real.exp_bound (x := t) (ht.trans (by norm_num)) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
  norm_num at hT
  have e1 : Real.exp t - (1 + t + t ^ 2 / 2) = Real.exp t - 1 - t * (1 + t / 2) := by ring
  rw [e1] at hT
  have e2 : |t| ^ 3 = |t| * t ^ 2 := by rw [pow_succ, sq_abs]; ring
  rw [e2] at hT
  have := mul_nonneg (abs_nonneg t) (sq_nonneg t)
  linarith only [hT, this]

/-- The two ends, divided by `X`. -/
private theorem lin_real {c L C X G h V K W e e' : ℝ} (hc1 : 69 / 100 ≤ c) (hc2 : c ≤ 231 / 100)
    (hL1 : c * (1 - 8 / 2 ^ 52) ≤ L) (hL2 : L ≤ c * (1 - 35 / 10 / 2 ^ 52)) (hC : |C - c ^ 2 / 2| ≤ 1 / 2 ^ 40)
    (hX : |X| ≤ 1 / 2 ^ 26) (hG : |G - (c + c ^ 2 / 2 * X)| ≤ 134 / 100 / 2 ^ 52 * c)
    (he : e ≤ 1 / 2 ^ 200) (he' : e' ≤ 1 / 2 ^ 200) (hK : K = 1 + 1 / 2 ^ 48)
    (hh : |h - (X * C + L)| ≤ 1 / 2 ^ 52 * |X * C + L| + e) (hV : |V - h| ≤ 1 / 2 ^ 52 * |h| + e)
    (hW : |W - V * K| ≤ 1 / 2 ^ 52 * |V * K| + e') : 0 < V ∧ V ≤ G ∧ G ≤ W ∧ W ≤ 3 := by
  have c2 : c ^ 2 ≤ 534 / 100 := by nlinarith only [hc1, hc2]
  have c20 : 0 ≤ c ^ 2 := sq_nonneg c
  have hCX : |X * (C - c ^ 2 / 2)| ≤ 1 / 2 ^ 26 * (1 / 2 ^ 40) := by
    rw [abs_mul]; exact mul_le_mul hX hC (abs_nonneg _) (by norm_num)
  have hq : |c ^ 2 / 2 * X| ≤ 267 / 100 * (1 / 2 ^ 26) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [c20])]
    exact mul_le_mul (by linarith only [c2]) hX (abs_nonneg _) (by norm_num)
  obtain ⟨a1, a2⟩ := abs_le.1 hCX
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨g1, g2⟩ := abs_le.1 hG
  set A := X * C + L with hA
  have hAe : A = L + c ^ 2 / 2 * X + X * (C - c ^ 2 / 2) := by rw [hA]; ring
  have A1 : 0 < A := by rw [hAe]; norm_num at hL1 q1 a1 ⊢; linarith only [hL1, q1, a1, hc1]
  have A2 : A ≤ 1000001 / 1000000 * c := by
    rw [hAe]; norm_num at hL2 q2 a2 ⊢; linarith only [hL2, q2, a2, hc1]
  rw [abs_of_pos A1] at hh
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  have H1 : 0 < h := by norm_num at h1 he hL1 q1 a1 ⊢; linarith only [h1, he, hL1, q1, a1, hc1, hAe]
  have H2 : h ≤ 1000002 / 1000000 * c := by norm_num at h2 he A2 ⊢; linarith only [h2, he, A2, hc1]
  rw [abs_of_pos H1] at hV
  obtain ⟨v1, v2⟩ := abs_le.1 hV
  have V1 : 0 < V := by
    norm_num at v1 h1 he hL1 q1 a1 H2 ⊢; linarith only [v1, h1, he, hL1, q1, a1, hc1, hAe, H2]
  have V2 : V ≤ 1000003 / 1000000 * c := by norm_num at v2 he H2 ⊢; linarith only [v2, he, H2, hc1]
  have hVK : V * K = V + V * (1 / 2 ^ 48) := by rw [hK]; ring
  have hp : 0 < V + V * (1 / 2 ^ 48) := by have := mul_pos V1 (show (0 : ℝ) < 1 / 2 ^ 48 by positivity); linarith only [this, V1]
  rw [hVK, abs_of_pos hp] at hW
  obtain ⟨w1, w2⟩ := abs_le.1 hW
  have V3 : 999999 / 1000000 * c ≤ V := by
    norm_num at v1 h1 he hL1 q1 a1 H2 A2 ⊢; linarith only [v1, h1, he, hL1, q1, a1, hc1, hAe, H2, A2]
  refine ⟨V1, ?_, ?_, ?_⟩
  · norm_num at v2 h2 he hL2 a2 g1 H2 A2 ⊢
    linarith only [v2, h2, he, hL2, a2, g1, H2, A2, hc1, hAe]
  · norm_num at w1 v1 h1 he he' hL1 a1 g2 H2 A2 V2 V3 ⊢
    linarith only [w1, v1, h1, he, he', hL1, a1, g2, H2, A2, V2, V3, hc1, hAe]
  · norm_num at w2 he' V2 ⊢
    linarith only [w2, he', V2, hc2, V1]

/-- **A tiny `x`**: if `v` and `v·(1 + 2^-48)` round alike, they round as `e^(c·x) - 1`. -/
theorem lin_tiny (m : Mode) {W : LinW} {c : ℝ} {qL qC : ℚ} (dL : decodes W.wL qL = true)
    (dC : decodes W.wC qC = true) (hc1 : 69 / 100 ≤ c) (hc2 : c ≤ 231 / 100) (hL1 : c * (1 - 8 / 2 ^ 52) ≤ qL)
    (hL2 : (qL : ℝ) ≤ c * (1 - 35 / 10 / 2 ^ 52)) (hC : |(qC : ℝ) - c ^ 2 / 2| ≤ 1 / 2 ^ 40) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) (hX : |F32.val x| < 1 / 2 ^ 26)
    (hz : rndM m (linV m W x) = rndM m (mul64M m (linV m W x) (f64w wK48))) :
    F32.IsRound m (Real.exp (c * F32.val x) - 1) (rndM m (linV m W x)) := by
  obtain ⟨fL, vL⟩ := of_decodes dL
  obtain ⟨fC, vC⟩ := of_decodes dC
  obtain ⟨fK, vK⟩ := of_decodes (w := wK48) (q := 1 + 1 / 2 ^ 48) (by decide +kernel)
  replace vK : val (f64w wK48) = 1 + 1 / 2 ^ 48 := by rw [f64w, vK]; push_cast; ring
  obtain ⟨fX, vX⟩ := extM_spec m hx
  set X := F32.val x with hXd
  have hXa : 1 / 2 ^ 149 ≤ |X| := by
    obtain ⟨n, e, hn, -, he⟩ := F32.onGrid_val hx
    rw [← hXd] at hn
    have hn0 : n ≠ 0 := fun h => h0 (by rw [hn, h]; simp)
    have h2 : (1 : ℝ) / 2 ^ 149 ≤ 2 ^ e := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
      rwa [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at this
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
    exact h2.trans (le_mul_of_one_le_left (by positivity) h3)
  have hXp : 0 < |X| := lt_of_lt_of_le (by positivity) hXa
  have hqC : |(qC : ℝ)| ≤ 3 := by
    have c2 : c ^ 2 ≤ 534 / 100 := by nlinarith only [hc1, hc2]
    obtain ⟨a, b⟩ := abs_le.1 hC
    have := sq_nonneg c
    rw [abs_le]; constructor <;> (norm_num at a b ⊢; linarith only [a, b, c2, this])
  have hqL : |(qL : ℝ)| ≤ 3 := by
    rw [abs_le]; constructor <;> (norm_num at hL1 hL2 ⊢; linarith only [hL1, hL2, hc1, hc2])
  have hXC : |X * qC| ≤ 1 / 2 ^ 26 * 3 := by
    rw [abs_mul]; exact mul_le_mul hX.le hqC (abs_nonneg _) (by norm_num)
  have hA : |X * (qC : ℝ) + qL| ≤ 4 := by
    refine (abs_add_le _ _).trans ?_
    norm_num at hXC ⊢; linarith only [hXC, hqL]
  -- the operations
  obtain ⟨fh, eh⟩ := fmaM_err' m fX fC fL (by
    rw [vX, vC, vL]; exact hA.trans (by norm_num))
  rw [vX, vC, vL, two_u] at eh
  set h := ExecFloat.Binary.fma (extM m x) (f64w W.wC) (f64w W.wL) m with hhd
  have hhb : |val h| ≤ 5 := by
    have := abs_add_le (val h - (X * qC + qL)) (X * qC + qL)
    rw [sub_add_cancel] at this
    have t := two_η
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
    norm_num at eh ⊢; linarith only [this, eh, t, n, hA]
  have hvb : |X * val h| ≤ 1 / 2 ^ 26 * 5 := by
    rw [abs_mul]; exact mul_le_mul hX.le hhb (abs_nonneg _) (by norm_num)
  obtain ⟨fv, ev⟩ := mulM_err m fX fh (by rw [vX]; exact hvb.trans (by norm_num))
  rw [vX, two_u] at ev
  have hlv : linV m W x = mul64M m (extM m x) h := rfl
  rw [hlv] at hz ⊢
  set v := mul64M m (extM m x) h with hvd
  replace ev : |val v - X * val h| ≤ 1 / 2 ^ 52 * |X * val h| + 2 * η := ev
  have hη : 2 * η ≤ 1 / 2 ^ 200 * |X| := by
    refine two_η.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hXa (by positivity)))
  have hvb2 : |val v| ≤ 1 := by
    have := abs_add_le (val v - X * val h) (X * val h)
    rw [sub_add_cancel] at this
    have t := two_η
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
    norm_num [-abs_mul] at ev hvb ⊢; linarith only [this, ev, t, n, hvb]
  obtain ⟨fw, ew⟩ := mulM_err m fv fK (by
    rw [vK, abs_mul]
    refine (mul_le_mul hvb2 (show |(1 + 1 / 2 ^ 48 : ℝ)| ≤ 2 by norm_num [abs_le]) (abs_nonneg _) (by norm_num)).trans ?_
    norm_num)
  rw [vK, two_u] at ew
  set w := mul64M m v (f64w wK48)
  replace ew : |val w - val v * (1 + 1 / 2 ^ 48)| ≤ 1 / 2 ^ 52 * |val v * (1 + 1 / 2 ^ 48)| + 2 * η := ew
  -- divided by `X`
  have hX0 : X ≠ 0 := h0
  have dv : ∀ a b : ℝ, |a / X - b| = |a - X * b| / |X| := by
    intro a b; rw [← abs_div]; congr 1; field_simp
  have hV : |val v / X - val h| ≤ 1 / 2 ^ 52 * |val h| + 1 / 2 ^ 200 := by
    rw [dv, div_le_iff₀ hXp]
    rw [abs_mul] at ev
    linarith only [ev, hη]
  have hW : |val w / X - val v / X * (1 + 1 / 2 ^ 48)| ≤
      1 / 2 ^ 52 * |val v / X * (1 + 1 / 2 ^ 48)| + 1 / 2 ^ 200 := by
    have e1 : X * (val v / X * (1 + 1 / 2 ^ 48)) = val v * (1 + 1 / 2 ^ 48) := by field_simp
    have e2 : |val v / X * (1 + 1 / 2 ^ 48)| * |X| = |val v * (1 + 1 / 2 ^ 48)| := by
      rw [← abs_mul, mul_comm _ X, e1]
    rw [dv, e1, div_le_iff₀ hXp, add_mul, mul_assoc, e2]
    linarith only [ew, hη]
  have hG : |(Real.exp (c * X) - 1) / X - (c + c ^ 2 / 2 * X)| ≤ 134 / 100 / 2 ^ 52 * c := by
    have hcX : |c * X| ≤ 231 / 100 * (1 / 2 ^ 26) := by
      rw [abs_mul, abs_of_pos (by linarith only [hc1])]
      exact mul_le_mul hc2 hX.le (abs_nonneg _) (by norm_num)
    have hq := expm1_quad (hcX.trans (by norm_num))
    rw [dv, div_le_iff₀ hXp]
    rw [show c * X * (1 + c * X / 2) = X * (c + c ^ 2 / 2 * X) by ring, abs_mul c X,
      abs_of_pos (show 0 < c by linarith only [hc1])] at hq
    refine hq.trans ?_
    have hs : (c * X) ^ 2 ≤ (231 / 100 * (1 / 2 ^ 26)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcX 2
    have hs' : (c * X) ^ 2 / 4 ≤ 134 / 100 / 2 ^ 52 := by
      refine (div_le_div_of_nonneg_right hs (by norm_num)).trans (by norm_num)
    have := mul_le_mul_of_nonneg_left hs' (show 0 ≤ c * |X| by positivity)
    linarith only [this]
  have eh' : |val h - (X * qC + qL)| ≤ 1 / 2 ^ 52 * |X * (qC : ℝ) + qL| + 1 / 2 ^ 200 :=
    eh.trans (by have t := two_η.trans (show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 by norm_num); linarith only [t])
  obtain ⟨r1, r2, r3, r4⟩ := lin_real hc1 hc2 hL1 hL2 hC hX.le hG le_rfl le_rfl rfl eh' hV hW
  have ev1 : val v / X * X = val v := div_mul_cancel₀ _ hX0
  have ew1 : val w / X * X = val w := div_mul_cancel₀ _ hX0
  have eG1 : (Real.exp (c * X) - 1) / X * X = Real.exp (c * X) - 1 := div_mul_cancel₀ _ hX0
  have big : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hX1 : |X| ≤ 1 := hX.le.trans (by norm_num)
  have bnd : ∀ a : ℝ, 0 < a / X → a / X ≤ 3 → a / X * X = a → |a| ≤ F32.maxR := by
    intro a h1 h2 h3
    rw [← h3, abs_mul, abs_of_pos h1]
    have := mul_le_mul h2 hX1 (abs_nonneg _) (by norm_num)
    linarith only [this, big]
  have bv := bnd _ r1 (r2.trans (r3.trans r4)) ev1
  have bw := bnd _ (r1.trans_le (r2.trans r3)) r4 ew1
  refine F32.isRound_squeeze m fv fw bv bw hz ?_
  rcases lt_or_gt_of_ne hX0 with hs | hs
  · refine .inr ⟨?_, ?_, ?_⟩
    · rw [← ev1]; exact mul_neg_of_pos_of_neg r1 hs
    · rw [← ew1, ← eG1]; exact mul_le_mul_of_nonpos_right r3 hs.le
    · rw [← ev1, ← eG1]; exact mul_le_mul_of_nonpos_right r2 hs.le
  · refine .inl ⟨?_, ?_, ?_⟩
    · rw [← ev1]; exact mul_pos r1 hs
    · rw [← ev1, ← eG1]; exact mul_le_mul_of_nonneg_right r2 hs.le
    · rw [← ew1, ← eG1]; exact mul_le_mul_of_nonneg_right r3 hs.le

/-- The facts of an instance: `c` the logarithm of the base, `F x = b^x - 1`. -/
structure LinOK (W : LinW) (F : ℝ → ℝ) (c : ℝ) (qL qC : ℚ) : Prop where
  eF : ∀ X, F X = Real.exp (c * X) - 1
  dL : decodes W.wL qL = true
  dC : decodes W.wC qC = true
  hc1 : 69 / 100 ≤ c
  hc2 : c ≤ 231 / 100
  hL1 : c * (1 - 8 / 2 ^ 52) ≤ qL
  hL2 : (qL : ℝ) ≤ c * (1 - 35 / 10 / 2 ^ 52)
  hC : |(qC : ℝ) - c ^ 2 / 2| ≤ 1 / 2 ^ 40
  hB : wLinS < W.B ∧ W.B < 0x7f800000
  pos : ∀ (m : Mode) (X : ℝ), F32.wordAbs32 W.B ≤ X → F32.IsRound m (F X) (rndM m (f64w W.wPos))
  neg : ∀ (m : Mode) (X : ℝ), X ≤ -F32.wordAbs32 W.B → F32.IsRound m (F X) (rndM m (f64w W.wNeg))
  zero : ∀ m : Mode, rndM m (linV m W (ExecFloat.Binary.ofNatBits 0)) = ExecFloat.Binary.ofNatBits 0 ∧
    rndM m (linV m W (ExecFloat.Binary.ofNatBits 0x80000000)) = ExecFloat.Binary.ofNatBits 0x80000000

/-- **The block where it applies**: `slow`'s result, `x` at a zero, the rounding of `F x`, or with `sat` `+∞`
for a large `x`. -/
theorem linQuick_at (m : Mode) {W : LinW} {F : ℝ → ℝ} {c : ℝ} {qL qC : ℚ} (h : LinOK W F c qL qC) (sat : Bool)
    (slow : Fn1) (slowName : String) {x : Binary32}
    (hc : (linQuick W sat slow slowName).cond.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true) :
    let y := (linQuick W sat slow slowName).val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
    F32.Fin32 x ∧ (y = slow.runM m x ∨ F32.val x = 0 ∧ y = x ∨
      F32.val x ≠ 0 ∧ F32.IsRound m (F (F32.val x)) y ∧ (sat = true → F32.val x < 1 / 2 ^ 26) ∨
      sat = true ∧ F32.wordAbs32 W.B ≤ F32.val x ∧ y = F32.inf32) := by
  intro y
  obtain ⟨hx, hq⟩ := F32.quickCond_spec (S := wLinS) (B := W.B) (by decide) h.hB.1 h.hB.2 hc
  refine ⟨hx, ?_⟩
  have hB2 : W.B < 2 ^ 31 := h.hB.2.trans (by norm_num)
  have hSB := h.hB.1
  have hwS : F32.wordAbs32 wLinS = 1 / 2 ^ 26 := by unfold F32.wordAbs32 wLinS; norm_num
  rcases linVal_cases m W hB2 sat slow slowName x with e | ⟨hz, ⟨hs, b1, b2, e⟩ | ⟨hs, e⟩⟩
  · exact .inl e
  · refine .inr (.inr (.inr ⟨hs, ?_, e⟩))
    rcases hq with ⟨q1, -⟩ | ⟨-, q2⟩
    · rw [Nat.mod_eq_of_lt b2] at q1; omega
    · rwa [abs_of_nonneg ((F32.val_word_sign x hx).1 b2)] at q2
  · have he : y = rndM m (linWF m W x) := e
    by_cases h0 : F32.val x = 0
    · refine .inr (.inl ⟨h0, ?_⟩)
      have hw := F32.word_zero hx h0
      have hl : linWF m W x = linV m W x := by
        unfold linWF; exact ite_eq_left (by rw [hw]; decide)
      rw [he, hl]
      have hb := F32.bits32_lt x
      have hx2 : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h' | h'
        · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
        · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
      rcases hx2 with hx2 | hx2
      · rw [hx2]; exact (h.zero m).1
      · rw [hx2]; exact (h.zero m).2
    refine .inr (.inr (.inl ⟨h0, ?_, fun hsat => ?_⟩))
    · rw [he]
      rcases hq with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · have hl : linWF m W x = linV m W x := by unfold linWF; exact ite_eq_left q1
        rw [hl] at hz ⊢
        rw [h.eF]
        exact lin_tiny m h.dL h.dC h.hc1 h.hc2 h.hL1 h.hL2 h.hC hx h0 (hwS ▸ q2) hz
      · have hn : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < wLinS := by omega
        by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
        · have hl : linWF m W x = f64w W.wPos := by
            unfold linWF; rw [ite_eq_right hn, ite_eq_left hp]
          rw [hl]
          rw [abs_of_nonneg ((F32.val_word_sign x hx).1 hp)] at q2
          exact h.pos m _ q2
        · have hl : linWF m W x = f64w W.wNeg := by
            unfold linWF; rw [ite_eq_right hn, ite_eq_right hp]
          rw [hl]
          rw [abs_of_nonpos ((F32.val_word_sign x hx).2.1 (not_lt.1 hp))] at q2
          exact h.neg m _ (by linarith only [q2])
    · rcases hq with ⟨-, q2⟩ | ⟨q1, q2⟩
      · rw [hwS] at q2; exact (abs_lt.1 q2).2
      · have hp : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
          by_contra hp
          push Not at hp
          rw [Nat.mod_eq_of_lt hp] at q1
          exact hs ⟨hsat, q1, hp⟩
        have := (F32.val_word_sign x hx).2.1 hp
        have n : (0 : ℝ) < 1 / 2 ^ 26 := by positivity
        linarith only [this, n]

end Mathri.Expm1
