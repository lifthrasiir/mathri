/-
The operations of the binary64 powers that use FMA, and their FMA-free replacements, chosen by
`nf` (`true`: without FMA):

    pdEK   exp2's kernel          `e64Ker`, or `e64nKer`
    pdTP   ab - RN(ab) from RN(ab) `fma(a, b, -p)`, or Dekker's product (`dkP`)
    pdMA   ab + c                 `fma(a, b, c)`, or `RN(RN(ab) + c)`

with their programs (`pdEKIR`, `pdTPIR`, `pdMAIR`) and the bounds the proofs take from them, the
same for both (`pdEK_spec`, `pdTP_spec`, `pdMA_spec`):

* log2's kernel is `Mathri.Log2.l64KerN`, which keeps its bound, `37·2^-69`, without FMA too;
* exp2's kernel without FMA keeps `37·2^-69` (`Mathri.Exp2.e64nKer_spec`);
* `pdTP` is within `2^-94` of `ab - RN(ab)` (an FMA rounds that difference; Dekker's product is
  exact unless a factor is below `2^-484`, then within `2^-300`);
* `pdMA` without FMA rounds twice: within `u·|ab + c| + 2u·|ab| + 2^-199` of `ab + c`.
-/
module

public import Mathri.Log2.F64.NoFma.Kernel
public import Mathri.Exp2.F64.NoFma
public import Mathri.F64.TwoProd
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval l64KerN_main)
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words E64Inst e64Ker e64nKer e64KerIR e64nKerIR e64KerIR_eval e64nKerIR_Eval
  e64Ker_spec e64nKer_spec)

set_option exponentiation.threshold 2000

/-! ## log2's kernel -/

/-! ## exp2's kernel -/

/-- exp2's kernel: with FMA, or without. -/
def pdEK : Bool → E64Words → Binary64 → Binary64 × Binary64 × BitVec 64
  | false => e64Ker
  | true => e64nKer

/-- **exp2's kernel**, as `Mathri.Exp2.e64Ker_spec`, with or without FMA. -/
theorem pdEK_spec (nf : Bool) {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4)
    {x : Binary64} (hx : Fin64 x) (hlo : -1075 < val x) (hhi : val x < 1024 + 1 / 8192) :
    ∃ ie : ℤ, val x - 1 + 1 / 8192 ≤ ie ∧ ie ≤ val x + 1 / 8192 ∧
      ((pdEK nf W x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (pdEK nf W x).1 ∧ Fin64 (pdEK nf W x).2.1 ∧
      |val (pdEK nf W x).1 + val (pdEK nf W x).2.1 - (2 : ℝ) ^ (val x - ie)| ≤
        37 / 2 ^ 69 * (2 : ℝ) ^ (val x - ie) ∧
      |val (pdEK nf W x).2.1| ≤ (2 : ℝ) ^ (val x - ie) / 2 ^ 12 := by
  cases nf
  · exact e64Ker_spec hI hx hlo hhi
  · exact e64nKer_spec hI hx hlo hhi

/-- exp2's kernel as a program, on `[x, …]`. -/
def pdEKIR (nf : Bool) (W : E64Words) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  match nf with
  | false => e64KerIR W
  | true => e64nKerIR W

theorem pdEKIR_eval (nf : Bool) (W : E64Words) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) :
    (pdEKIR nf W).evalP pool (.cons x ρ) = ((pdEK nf W x).1, (pdEK nf W x).2.1, (pdEK nf W x).2.2, ()) := by
  cases nf
  · exact e64KerIR_eval W pool x ρ
  · exact e64nKerIR_Eval W pool x ρ

/-! ## The error of a product -/

/-- `ab - p` for `p = RN(ab)`: by FMA, or by Dekker's product. -/
def pdTP : Bool → Binary64 → Binary64 → Binary64 → Binary64
  | false, a, b, p => ExecFloat.Binary.fma a b (-p)
  | true, a, b, p => dkP a b p

/-- **The error of a product** of factors up to `2^64`, at most `2^11`: within `2^-94`. -/
theorem pdTP_spec (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha : |val a| ≤ 2 ^ 64) (hb : |val b| ≤ 2 ^ 64) (hab : |val a * val b| ≤ 2 ^ 11) :
    Fin64 (a * b) ∧ Fin64 (pdTP nf a b (a * b)) ∧
      |val (pdTP nf a b (a * b)) - (val a * val b - val (a * b))| ≤ 1 / 2 ^ 94 := by
  have hu := u_eq
  have hη := η_le
  cases nf
  · have fp : Fin64 (a * b) := mul_fin fa fb (hab.trans (by norm_num))
    have ep : |val (a * b) - val a * val b| ≤ u * |val a * val b| + η := by
      rw [mul_val fp]; exact roundAt_err _
    have hd : |val a * val b - val (a * b)| ≤ 1 / 2 ^ 42 + 1 / 2 ^ 200 := by
      rw [abs_sub_comm]
      have := mul_le_mul_of_nonneg_left hab (show (0 : ℝ) ≤ u by rw [hu]; norm_num)
      rw [hu] at this ep; linarith only [this, ep, hη]
    have hz : val a * val b + val (-(a * b)) = val a * val b - val (a * b) := by
      rw [val_neg fp]; ring
    have ff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := fma_fin fa fb (neg_fin fp) (by
      rw [hz]; exact hd.trans (by norm_num))
    have ef : |val (ExecFloat.Binary.fma a b (-(a * b))) - (val a * val b - val (a * b))| ≤
        u * |val a * val b - val (a * b)| + η := by rw [fma_val ff, hz]; exact roundAt_err _
    refine ⟨fp, ff, ?_⟩
    have := mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ u by rw [hu]; norm_num)
    show |val (ExecFloat.Binary.fma a b (-(a * b))) - _| ≤ _
    rw [hu] at this ef; linarith only [this, ef, hη]
  · have e : (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) := by norm_num
    have e' : (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) := by norm_num
    obtain ⟨f1, f2, h⟩ := dkP_near fa fb (e ▸ ha) (e ▸ hb) (e' ▸ hab)
    exact ⟨f1, f2, h.trans (by norm_num)⟩

/-- `pdTP` as a program. -/
def pdTPIR (nf : Bool) {Γ : List Ty} (a b p : Exp Γ .f64) : Exp Γ .f64 :=
  match nf with
  | false => .fma64 a b (.neg64 p)
  | true => dkPCall a b p

theorem pdTPIR_eval (nf : Bool) {Γ : List Ty} (a b p : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (pdTPIR nf a b p).evalP pool ρ = pdTP nf (a.evalP pool ρ) (b.evalP pool ρ) (p.evalP pool ρ) := by
  cases nf
  · rfl
  · exact dkPCall_eval a b p pool ρ

/-! ## A product plus a term -/

/-- `ab + c`: by FMA, or rounded twice. -/
def pdMA : Bool → Binary64 → Binary64 → Binary64 → Binary64
  | false, a, b, c => ExecFloat.Binary.fma a b c
  | true, a, b, c => a * b + c

/-- **A product plus a term**, for `|a| ≤ 2^11` and `|b|, |c| ≤ 1`: within
`u·|ab + c| + 2u·|ab| + 2^-199` of `ab + c`. -/
theorem pdMA_spec (nf : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha : |val a| ≤ 2 ^ 11) (hb : |val b| ≤ 1) (hc : |val c| ≤ 1) :
    Fin64 (pdMA nf a b c) ∧
      |val (pdMA nf a b c) - (val a * val b + val c)| ≤
        1 / 9007199254740992 * |val a * val b + val c| + 2 / 9007199254740992 * |val a * val b| +
          1 / 2 ^ 199 := by
  have hu := u_eq
  have hη := η_le
  have hab : |val a * val b| ≤ 2 ^ 11 := by
    rw [abs_mul]; have := mul_le_mul ha hb (abs_nonneg _) (by norm_num); linarith only [this]
  cases nf
  · obtain ⟨f, e, -⟩ := rn_fma fa fb fc ha hb hc (by norm_num)
    refine ⟨f, ?_⟩
    show |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    rw [hu] at e
    linarith only [e, hη, abs_nonneg (val a * val b)]
  · obtain ⟨fp, ep, -⟩ := rn_mul fa fb ha hb (by norm_num)
    have hp : |val (a * b)| ≤ 2 ^ 12 := by
      have := abs_le_of_sub ep; rw [hu] at this
      linarith only [this, hab, hη]
    obtain ⟨fs, es, -⟩ := rn_add fp fc hp hc (by norm_num)
    refine ⟨fs, ?_⟩
    show |val (a * b + c) - _| ≤ _
    rw [hu] at ep es
    have h1 : |val (a * b) + val c| ≤ |val a * val b + val c| + |val (a * b) - val a * val b| := by
      have := abs_add_le (val a * val b + val c) (val (a * b) - val a * val b)
      rwa [show val a * val b + val c + (val (a * b) - val a * val b) = val (a * b) + val c by ring]
        at this
    have h2 := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (val a * val b + val c)
    rw [show val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b by ring] at h2
    have h3 : 1 / 9007199254740992 * |val (a * b) - val a * val b| ≤
        1 / 9007199254740992 * |val a * val b| + 1 / 2 ^ 250 := by
      have := mul_le_mul_of_nonneg_left ep (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
      linarith only [this, hη, abs_nonneg (val a * val b)]
    linarith only [h1, h2, h3, ep, es, hη]

/-- `pdMA` as a program. -/
def pdMAIR (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  match nf with
  | false => .fma64 a b c
  | true => .add64 (.mul64 a b) c

theorem pdMAIR_eval (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (pdMAIR nf a b c).evalP pool ρ = pdMA nf (a.evalP pool ρ) (b.evalP pool ρ) (c.evalP pool ρ) := by
  cases nf <;> rfl

/-! ## Where the programs fail -/

theorem l64KerNIR_nf (nf : Bool) (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (ρ : Env (.f64 :: .f64 :: Γ)) : (l64KerNIR nf W).failsP pool ρ = false :=
  Exp.failsP_of_hasFail pool _ (by cases nf <;> rfl) ρ

theorem pdEKIR_nf (nf : Bool) (W : E64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (ρ : Env (.f64 :: Γ)) : (pdEKIR nf W).failsP pool ρ = false :=
  Exp.failsP_of_hasFail pool _ (by cases nf <;> rfl) ρ

theorem pdTPIR_fails (nf : Bool) {Γ : List Ty} (a b p : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (pdTPIR nf a b p).failsP pool ρ = (a.failsP pool ρ || b.failsP pool ρ || p.failsP pool ρ) := by
  cases nf
  · rfl
  · simp only [pdTPIR, dkPCall, Exp.failsP]
    erw [Exp.failsP_of_hasFail pool (dkPIR (Γ := Γ)) (by rfl)]
    simp only [Bool.or_false, Bool.or_assoc]

theorem pdMAIR_fails (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (pdMAIR nf a b c).failsP pool ρ = (a.failsP pool ρ || b.failsP pool ρ || c.failsP pool ρ) := by
  cases nf <;> rfl

end Mathri.Pow
