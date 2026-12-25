/-
The ends of the quick binary64 kernels of `tgamma` and `lgamma`, to nearest, on a kernel's value
`q + o` of a real `Y`:

* `qTest q o e` and `quick_rn`: the test of `_cr`. `q + (o - e)` and `q + (o + e)` have the same word,
  `e` above the error: that word is `RN(Y)`.
* `quick_faithful`: `RN(q + o)` is within an ulp of `Y` (`_p0`).
* `nbrABxIR`: the neighbour test of `Mathri.F64.NbrIR` for a word `K` read from a table (`_in`).
-/
module

public import Mathri.F64.Result
public import Mathri.F64.NbrIR
public import Mathri.Lgamma.F64.CR.FastIRKer
import Mathri.F64.TwoSum
import Mathri.F64.Word
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `q + (o - e)` and `q + (o + e)` have the same word. -/
def qTest (q o e : Binary64) : Prop :=
  ExecFloat.Binary.toNatBits (q + (o - e)) = ExecFloat.Binary.toNatBits (q + (o + e))

instance (q o e : Binary64) : Decidable (qTest q o e) := by unfold qTest; infer_instance

private theorem ovf_big : (2 : ℝ) ^ 1000 < ovf64 := by
  rw [ovf64_def]
  have h1 : (2 : ℝ) ^ 1024 = 2 ^ 1000 * 2 ^ 24 := by rw [← pow_add]
  have h2 : (2 : ℝ) ^ 970 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) < 2 ^ 1000 := by positivity
  rw [h1]
  linarith only [h2, h3]

private theorem pow900 : (2 : ℝ) ^ 1000 = 2 ^ 900 * 2 ^ 100 := by rw [← pow_add]

private theorem tiny1000 : (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ 900 := by
  have h1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  exact h1.trans (one_le_pow₀ (by norm_num))

/-- **The test of `_cr`**: for `q + o` within `d` of `Y` and `e` above `d` and the roundings of
`o ± e`, the common word is `RN(Y)`. -/
theorem quick_rn {q o e : Binary64} {Y d : ℝ} (fq : Fin64 q) (fo : Fin64 o) (fe : Fin64 e)
    (hq : |val q| ≤ 2 ^ 900) (ho : |val o| ≤ 2 ^ 900) (he : val e ≤ 2 ^ 900)
    (hd : |val q + val o - Y| ≤ d) (hde : d + (|val o| + val e) / 2 ^ 53 + 1 / 2 ^ 1000 ≤ val e)
    (ht : qTest q o e) : RN64 (q + (o - e)) Y := by
  have p9 : (0 : ℝ) < 2 ^ 900 := by positivity
  have d0 : 0 ≤ d := (abs_nonneg _).trans hd
  have o0 := abs_nonneg (val o)
  have e0 : 0 ≤ val e := by
    have h1 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
    by_contra hc
    have h2 : 0 ≤ |val o| / 2 ^ 53 := by positivity
    have h3 : (|val o| + val e) / 2 ^ 53 = |val o| / 2 ^ 53 + val e / 2 ^ 53 := by ring
    have h4 : val e ≤ val e / 2 ^ 53 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonpos_left (show (1 : ℝ) ≤ 2 ^ 53 by norm_num) (not_le.1 hc).le
      linarith only [this]
    linarith only [hde, h1, h2, h3, h4, d0]
  have t1 := tiny1000
  have b1 : |val o - val e| ≤ |val o| + val e := by
    have := abs_sub (val o) (val e); rwa [abs_of_nonneg e0] at this
  have b2 : |val o + val e| ≤ |val o| + val e := by
    have := abs_add_le (val o) (val e); rwa [abs_of_nonneg e0] at this
  have big : ∀ k : ℝ, k ≤ 8 * 2 ^ 900 → k ≤ 2 ^ 1000 := fun k hk => hk.trans (by
    rw [pow900, mul_comm]; exact mul_le_mul_of_nonneg_left (by norm_num) p9.le)
  obtain ⟨f1, -, e1⟩ := op_sub fo fe (big _ (by linarith only [b1, ho, he, p9]))
  obtain ⟨f2, -, e2⟩ := op_add fo fe (big _ (by linarith only [b2, ho, he, p9]))
  have m1 := mul_le_mul_of_nonneg_left b1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
  have m2 := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
  have hr : (|val o| + val e) / 2 ^ 53 = 1 / 2 ^ 53 * (|val o| + val e) := by ring
  have hu : 1 / 2 ^ 53 * (|val o| + val e) ≤ |val o| + val e := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 53 ≤ 1 by norm_num) (add_nonneg o0 e0)
    linarith only [this]
  obtain ⟨u1, u2⟩ := abs_le.1 e1
  obtain ⟨w1, w2⟩ := abs_le.1 e2
  obtain ⟨y1, y2⟩ := abs_le.1 hd
  have lo : val q + val (o - e) ≤ Y := by linarith only [u2, m1, hr, hde, y2]
  have hi : Y ≤ val q + val (o + e) := by linarith only [w1, m2, hr, hde, y1]
  have z1 : |val (o - e)| ≤ 5 * 2 ^ 900 := by
    have := abs_le_of_sub e1
    linarith only [this, m1, hu, b1, ho, he, t1, o0]
  have z2 : |val (o + e)| ≤ 5 * 2 ^ 900 := by
    have := abs_le_of_sub e2
    linarith only [this, m2, hu, b2, ho, he, t1, o0]
  obtain ⟨g1, v1, -⟩ := op_add fq f1
    (big _ (by linarith only [abs_add_le (val q) (val (o - e)), hq, z1, p9]))
  obtain ⟨-, v2, -⟩ := op_add fq f2
    (big _ (by linarith only [abs_add_le (val q) (val (o + e)), hq, z2, p9]))
  have heq : val (q + (o - e)) = val (q + (o + e)) := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (q + (o - e)), ht,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have r1 := Model.roundAt_mono fmt lo
  have r2 := Model.roundAt_mono fmt hi
  rw [← v1] at r1
  rw [← v2, ← heq] at r2
  have Yb : |Y| < ovf64 := by
    have hd' : d ≤ val e := by
      have : (0 : ℝ) ≤ (|val o| + val e) / 2 ^ 53 := by positivity
      have t : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
      linarith only [this, hde, t]
    have h1 := abs_add_le (val q) (val o)
    have h2 := abs_sub_abs_le_abs_sub Y (val q + val o)
    rw [abs_sub_comm Y] at h2
    exact (big _ (by linarith only [h1, h2, hd, hd', hq, ho, he, p9])).trans_lt ovf_big
  exact ⟨fun _ => ⟨g1, le_antisymm r1 r2⟩, fun h => absurd Yb (not_lt.2 h)⟩

/-- `q + o`, when it does not overflow, is within an ulp of a `Y` within `2^-54·|Y|` of the sum. -/
theorem quick_faithful_fin {q o : Binary64} {Y : ℝ} (f : Fin64 (q + o))
    (hd : |val q + val o - Y| ≤ 1 / 2 ^ 54 * |Y|) : |val (q + o) - Y| ≤ ulp Y := by
  rw [add_val f]
  refine faithful (hd.trans ?_)
  have h1 := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h1
  have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 54 ≤ 1 / 2 ^ 53 / 2 by norm_num)
    (abs_nonneg Y)
  linarith only [h1, h2]

/-- **`RN(q + o)` within an ulp of `Y`**, for `q + o` within `2^-54·|Y|` of it. -/
theorem quick_faithful {q o : Binary64} {Y : ℝ} (fq : Fin64 q) (fo : Fin64 o)
    (hq : |val q| ≤ 2 ^ 900) (ho : |val o| ≤ 2 ^ 900)
    (hd : |val q + val o - Y| ≤ 1 / 2 ^ 54 * |Y|) : Close64 (q + o) Y 0 := by
  have p9 : (0 : ℝ) < 2 ^ 900 := by positivity
  obtain ⟨f, -⟩ := op_add fq fo (by
    rw [pow900]
    have h1 := abs_add_le (val q) (val o)
    have h2 : (2 : ℝ) ^ 900 * 2 ≤ 2 ^ 900 * 2 ^ 100 :=
      mul_le_mul_of_nonneg_left (by norm_num) p9.le
    linarith only [h1, h2, hq, ho])
  refine Or.inl ⟨f, ?_⟩
  rw [zpow_zero, one_mul]
  exact quick_faithful_fin f hd

/-! ## In MathriIR -/

theorem word_eq_iff (a b : Binary64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) ↔
      ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  rwa [word64_toNat, word64_toNat] at this

/-- The end of `_cr`: `q + (o - e)` when it passes, `slow` otherwise. -/
def qCrIR {Γ : List Ty} (e o q : Var Γ .f64) (slow : Exp (.f64 :: Γ) .f64) : Exp Γ .f64 :=
  .let_ (.add64 (.var q) (.sub64 (.var o) (.var e))) <|
  .ite (.expect (.eq (.bits64 (v# 0)) (.bits64 (.add64 (.var q.succ) (.add64 (.var o.succ)
    (.var e.succ))))) true) (v# 0) slow

theorem qCrIR_eval {Γ : List Ty} (e o q : Var Γ .f64) (slow : Exp (.f64 :: Γ) .f64)
    (pool : Nat → Binary32) (ρ : Env Γ) {z : Binary64}
    (hz : ∀ a, slow.evalP pool (.cons (t := .f64) a ρ) = z) :
    (qCrIR e o q slow).evalP pool ρ =
      if qTest (ρ.get q) (ρ.get o) (ρ.get e) then ρ.get q + (ρ.get o - ρ.get e) else z := by
  unfold qCrIR qTest
  simp only [ev_let, ev_ite, ev_expect, ev_eq, ev_bits, ev_add, ev_sub, ev_var, get0, getS, hz,
    decide_eq_true_eq, word_eq_iff]

theorem qCrIR_nofail {Γ : List Ty} (e o q : Var Γ .f64) (slow : Exp (.f64 :: Γ) .f64)
    (h : slow.hasFail = false) : (qCrIR e o q slow).hasFail = false := by
  simp [qCrIR, Exp.hasFail, h]

/-- `nbrHalfIR` for a word `K` in scope. -/
def nbrHalfxIR {Γ : List Ty} (K : Var Γ .u64) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.isub (.and (.bits64 a) (.word 0x7ff0000000000000#64)) (.var K))

/-- The ends of `a + b` of either sign, `w` from the binade of `a`, `K` in scope, `slow` in the
context `[hi, lo, w, …]`. -/
def nbrABxIR {Γ : List Ty} (K : Var Γ .u64) (a b : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ (nbrHalfxIR K (.var a))
  (.let_ (.add64 (.var a.succ) (.sub64 (.var b.succ) (v# 0)))
  (.let_ (.add64 (.var a.succ.succ) (.add64 (.var b.succ.succ) (v# 1)))
    (nbrEndSIR slow)))

theorem nbrABxIR_eval {Γ : List Ty} (K : Var Γ .u64) (a b : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = (z.1, z.2, ())) :
    (nbrABxIR K a b slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSelS (nbrAB (ρ.get K) (ρ.get a) (ρ.get a) (ρ.get b)) z).1,
        (nbrSelS (nbrAB (ρ.get K) (ρ.get a) (ρ.get a) (ρ.get b)) z).2, ()) := by
  simp only [nbrABxIR, nbrHalfxIR, nbrEndSIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSelS nbrAB nbrOKS nbrHalf
  dsimp only
  split_ifs <;> rfl

end Mathri.Lgamma
