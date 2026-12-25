/-
`atanhf` on the kernel `LK` of the binary32 logarithms (docs/asinhf.md), in any rounding mode:

* `2^-5 ≤ |x| < 1`: `artanh x = log(v)/2` at `v = (1 + x)/(1 - x)` in binary64, the `1/2` in the words of
  the kernel (`Mathri.Log.LK.lkShell`); the three roundings of `v` move the result by at most `2^-49`;
* `2^-12 ≤ |x| < 2^-5`: Taylor's polynomial (`oddArm`), within `2^-44·|r|`.

The program `atFn` runs the slow program `f` elsewhere and where a bracket test fails.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Asinh
public import Mathri.Log.F32.CR.LK.Spec
import Mathri.Asinh.HalfReal
import Mathri.Asinh.Spec
import Mathri.Log.F32.CR.LK.OnePlus
import Mathri.F64.ModeDiv
import Mathri.F64.Err
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (Words OK lkFn lkShell lkFn_runM lkShell_isRound lkShell_rest slowIR slowIR_evalM
  log_near)

/-- `±2^-44`. -/
def wT44 : Nat := 0x3d30000000000000
def wTm44 : Nat := 0xbd30000000000000

section
variable (m : Mode)

/-- `2^-5 ≤ |x| < 1`. -/
def atTest (x : Binary32) : Bool :=
  decide (((F32.wordOf x &&& 0x7fffffff#32) - 0x3d000000#32).toNat < (0x02800000#32).toNat)

/-- `(1 + x)/(1 - x)` in binary64. -/
def atArg (x : Binary32) : Binary64 :=
  div64M m (add64M m (f64w wOne64) (extM m x)) (sub64M m (f64w wOne64) (extM m x))

/-- The other inputs: Taylor's polynomial for `2^-12 ≤ |x| < 2^-5`, else `f`. -/
def atRest (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x03800000#32).toNat then
    oddArm m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c
      wTm44 wT44 f x
  else f x

end

/-! ## The program -/

/-- `atanhf` with the words `W` of the kernel and the slow program `f`. -/
def atFn (W : Words) (f : Fn1) (slow name : String) : Fn1 :=
  lkFn W (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3d000000#32)) (.word 0x02800000#32))
    (.note (.rem "atanhf, correctly rounded. 2^-5 <= |x| < 1: artanh x = log(v)/2 at v = (1 +") <|
      .note (.rem "x)/(1 - x) in binary64, by the logarithm kernel with the 1/2 in its") <|
      .note (.rem "constants") <|
      .let_ "xd" (.ext (v# 1))
        (.div64 (.add64 (.f64 wOne64) (v# 0)) (.sub64 (.f64 wOne64) (v# 0)))) f slow
    (.note (.rem "\n2^-12 <= |x| < 2^-5: Taylor's polynomial, taken where r*(1 -+ 2^-44) round") <|
    .note (.rem "to the same float; every other x goes to the slow program") <|
    .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32))
        (.word 0x03800000#32))
      (oddArmIR 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c
        wTm44 wT44 (v# 1) (slowIR slow f (v# 3)))
      (slowIR slow f (v# 1))) name

/-- **The program in the mode `m` is the model.** -/
theorem atFn_runM (m : Mode) (W : Words) (f : Fn1) (slow name : String) :
    (atFn W f slow name).runM m = lkShell m W atTest (atArg m) (f.runM m) (atRest m (f.runM m)) :=
  lkFn_runM m W f slow name (fun _ => rfl) (fun _ => rfl) (fun x => by
    let ρ : Env [.u32, .f32] := .cons (F32.wordOf x) (.cons x .nil)
    have h2 := oddArmIR_evalM m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492
      0x3fbc71c71c71c71c wTm44 wT44 (f := f.runM m) (Γ := [.u32, .f32]) (xe := v# 1)
      (sl := slowIR slow f (v# 3)) (ρ := ρ) (x := x) rfl (fun _ _ => slowIR_evalM m slow f _ _)
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    unfold atRest
    rw [← h2]
    rfl)

/-! ## The inputs -/

/-- The words of a range of `|x|`. -/
private theorem range_word {x : Binary32} {a b : ℕ} (ha : 2 ^ 23 ≤ a) (hb : a + b < 2 ^ 31)
    (h : ((F32.wordOf x &&& 0x7fffffff#32) - BitVec.ofNat 32 a).toNat < b) :
    a ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < a + b := by
  have e : a % 2 ^ 32 = a := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, F32.ax_toNat, BitVec.toNat_ofNat, e] at h
  have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  omega

private theorem abs_ge_of {x : Binary32} (hx : F32.Fin32 x) {a : ℕ} (ha : 2 ^ 23 ≤ a)
    (h : a ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : F32.wordAbs32 a ≤ |F32.val x| := by
  rw [F32.abs_val_word hx (by omega)]
  rcases Nat.lt_or_ge a (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (F32.wordAbs32_lt h').le
  · rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 = a by omega]

private theorem abs_le_of_word {x : Binary32} (hx : F32.Fin32 x) {a : ℕ}
    (h0 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ a) : |F32.val x| ≤ F32.wordAbs32 a := by
  rw [F32.abs_val_word hx h0]
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) a with h' | h'
  · exact (F32.wordAbs32_lt h').le
  · rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 = a by omega]

/-- Where the test holds: `|x| ≤ 1 - 2^-24`, and `x ≠ 0`. -/
theorem atTest_spec {x : Binary32} (h : atTest x = true) :
    F32.Fin32 x ∧ |F32.val x| ≤ 1 - 1 / 2 ^ 24 ∧ F32.val x ≠ 0 := by
  unfold atTest at h
  rw [decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := range_word (a := 0x3d000000) (b := 0x02800000) (by norm_num) (by norm_num) h
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  refine ⟨hx, ?_, (F32.val_word_sign x hx).2.2.1 (by omega)⟩
  refine (abs_le_of_word hx (a := 0x3f7fffff) (by omega) (by omega)).trans (le_of_eq ?_)
  unfold F32.wordAbs32; norm_num

/-- There `|artanh x| ≥ |x| ≥ 2^-5`. -/
theorem atTest_ge {x : Binary32} (h : atTest x = true) : 1 / 2 ^ 5 ≤ |Real.artanh (F32.val x)| := by
  obtain ⟨hx, h1, -⟩ := atTest_spec h
  unfold atTest at h
  rw [decide_eq_true_eq] at h
  obtain ⟨h2, -⟩ := range_word (a := 0x3d000000) (b := 0x02800000) (by norm_num) (by norm_num) h
  have h5 : 1 / 2 ^ 5 ≤ |F32.val x| := by
    refine (le_of_eq ?_).trans (abs_ge_of hx (by norm_num) h2)
    unfold F32.wordAbs32; norm_num
  have h3 := le_artanh (abs_nonneg (F32.val x)) (by linarith only [h1])
  refine h5.trans (h3.trans ?_)
  rcases abs_cases (F32.val x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · exact le_abs_self _
  · rw [artanh_odd]; exact neg_le_abs _

/-- The sum or difference `y = 1 ± x ≥ 2^-24`, rounded. -/
private theorem near_one {r y : ℝ} (hy : 1 / 2 ^ 24 ≤ y) (h : |r - y| ≤ 2 * u * |y| + 2 * η) :
    |r - y| ≤ 1 / 2 ^ 51 * y := by
  refine h.trans ?_
  rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hy), u_val]
  linarith only [η_le, hy, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 52 * (1 / 2 ^ 24) by norm_num]

/-- **The argument**: `log v` within `2^-48` of `2·artanh x`. -/
theorem atArg_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h : |F32.val x| ≤ 1 - 1 / 2 ^ 24) :
    Fin64 (atArg m x) ∧ 1 / 2 ^ 27 ≤ val (atArg m x) ∧ val (atArg m x) ≤ 2 ^ 27 ∧
      |Real.log (val (atArg m x)) - 2 * Real.artanh (F32.val x)| ≤ 1 / 2 ^ 48 := by
  obtain ⟨x1, x2⟩ := abs_le.1 h
  obtain ⟨fX, vX⟩ := extM_spec m hx
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  have v1' : val (f64w wOne64) = 1 := by rw [v1]; norm_num
  have aX : |val (extM m x)| ≤ 1 := by
    rw [vX]; linarith only [h, show (0 : ℝ) < 1 / 2 ^ 24 by norm_num]
  have a1 : |val (f64w wOne64)| ≤ 1 := by rw [v1', abs_one]
  have b1023 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  obtain ⟨fp, ep, -⟩ := rm_add m f1 fX a1 aX (by norm_num)
  obtain ⟨fq, eq⟩ := subM_err m f1 fX (by
    have := abs_sub (val (f64w wOne64)) (val (extM m x))
    refine this.trans (le_trans ?_ b1023); linarith only [a1, aX])
  rw [v1', vX] at ep eq
  have p1 : (1 : ℝ) / 2 ^ 24 ≤ 1 + F32.val x := by linarith only [x1]
  have q1 : (1 : ℝ) / 2 ^ 24 ≤ 1 - F32.val x := by linarith only [x2]
  have ep' := near_one p1 ep
  have eq' := near_one q1 eq
  set p := val (add64M m (f64w wOne64) (extM m x))
  set q := val (sub64M m (f64w wOne64) (extM m x))
  obtain ⟨p2, p3⟩ := abs_le.1 ep'
  obtain ⟨q2, q3⟩ := abs_le.1 eq'
  have k : (0 : ℝ) < 1 / 2 ^ 51 := by norm_num
  have p4 : 1 / 2 ^ 25 ≤ p := by linarith only [p2, p1]
  have q4 : 1 / 2 ^ 25 ≤ q := by linarith only [q2, q1]
  have p5 : p ≤ 2 := by linarith only [p3, x2]
  have q5 : q ≤ 2 := by linarith only [q3, x1]
  have pp : 0 < p := lt_of_lt_of_le (by norm_num) p4
  have qp : 0 < q := lt_of_lt_of_le (by norm_num) q4
  have d1 : p / q ≤ 2 ^ 26 := by
    rw [div_le_iff₀ qp]; linarith only [p5, q4]
  have d2 : 1 / 2 ^ 26 ≤ p / q := by
    rw [le_div_iff₀ qp]; linarith only [q5, p4]
  have dp : 0 < p / q := div_pos pp qp
  obtain ⟨fv, ev⟩ := divM_err m fp fq qp.ne' (by
    rw [abs_of_pos dp]
    refine d1.trans ?_
    have : (2 : ℝ) ^ (26 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this)
  have ev' : |val (atArg m x) - p / q| ≤ 1 / 2 ^ 51 * (p / q) := by
    refine ev.trans ?_
    rw [abs_of_pos dp, u_val]
    linarith only [η_le, d2, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 52 * (1 / 2 ^ 26) by norm_num]
  obtain ⟨w1, w2⟩ := abs_le.1 ev'
  refine ⟨fv, by linarith only [w1, d2], by linarith only [w2, d1], ?_⟩
  have l1 := log_near dp (by norm_num) ev'
  have l2 := log_near (lt_of_lt_of_le (by norm_num) p1) (by norm_num) ep'
  have l3 := log_near (lt_of_lt_of_le (by norm_num) q1) (by norm_num) eq'
  rw [Real.log_div pp.ne' qp.ne'] at l1
  rw [artanh_eq_logs (by linarith only [x1]) (by linarith only [x2])]
  rw [abs_le] at l1 l2 l3 ⊢
  constructor <;> linarith only [l1.1, l1.2, l2.1, l2.2, l3.1, l3.2,
    show 3 * (2 * ((1 : ℝ) / 2 ^ 51)) ≤ 1 / 2 ^ 48 by norm_num]

/-! ## The program's results -/

/-- What the arm of the small arguments of `atanhf` needs: `2^-12 ≤ |x| ≤ 1/16`, and Taylor's polynomial. -/
theorem at_small {x : Binary32} (hx : F32.Fin32 x)
    (h2 : ((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x03800000#32).toNat) :
    1 / 2 ^ 12 ≤ |F32.val x| ∧ |F32.val x| ≤ 1 / 16 ∧
      |F32.val x + F32.val x ^ 3 * (((1 / 3 : ℚ) : ℝ) + ((1 / 5 : ℚ) : ℝ) * F32.val x ^ 2 +
        ((1 / 7 : ℚ) : ℝ) * F32.val x ^ 4 + ((1 / 9 : ℚ) : ℝ) * F32.val x ^ 6) -
          Real.artanh (F32.val x)| ≤ |F32.val x| * (((1 / 2 ^ 44 : ℚ) : ℝ) * (3 / 4)) ∧
      |((1 / 3 : ℚ) : ℝ) + ((1 / 5 : ℚ) : ℝ) * F32.val x ^ 2 + ((1 / 7 : ℚ) : ℝ) * F32.val x ^ 4 +
        ((1 / 9 : ℚ) : ℝ) * F32.val x ^ 6| ≤ 1 := by
  obtain ⟨k1, k2⟩ := range_word (a := 0x39800000) (b := 0x03800000) (by norm_num) (by norm_num) h2
  have lx : 1 / 2 ^ 12 ≤ |F32.val x| := by
    have := abs_ge_of hx (by norm_num) k1
    refine le_trans (le_of_eq ?_) this
    unfold F32.wordAbs32; norm_num
  have ux : |F32.val x| ≤ 1 / 2 ^ 5 := by
    have := abs_le_of_word hx (a := 0x3d000000) (by omega) (by omega)
    refine this.trans (le_of_eq ?_)
    unfold F32.wordAbs32; norm_num
  have ux' : |F32.val x| ≤ 1 / 16 := ux.trans (by norm_num)
  have x2 : F32.val x ^ 2 ≤ 1 / 2 ^ 10 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) ux 2).trans (by norm_num)
  have x20 : 0 ≤ F32.val x ^ 2 := sq_nonneg _
  have x4 : F32.val x ^ 4 ≤ 1 := by
    rw [show F32.val x ^ 4 = (F32.val x ^ 2) ^ 2 by ring]
    exact pow_le_one₀ x20 (by linarith only [x2])
  have x6 : F32.val x ^ 6 ≤ 1 := by
    rw [show F32.val x ^ 6 = (F32.val x ^ 2) ^ 3 by ring]
    exact pow_le_one₀ x20 (by linarith only [x2])
  have x40 : 0 ≤ F32.val x ^ 4 := by positivity
  have x60 : 0 ≤ F32.val x ^ 6 := by positivity
  have x10 : F32.val x ^ 10 ≤ 1 / 2 ^ 50 := by
    rw [show F32.val x ^ 10 = (F32.val x ^ 2) ^ 5 by ring]
    exact (pow_le_pow_left₀ x20 x2 5).trans (by norm_num)
  refine ⟨lx, ux', ?_, ?_⟩
  · have t := artanh_taylor ux'
    push_cast
    refine t.trans ?_
    rw [← mul_assoc, mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith only [x10, show 2 * ((1 : ℝ) / 2 ^ 50) ≤ 1 / 2 ^ 44 * (3 / 4) by norm_num]
  · push_cast
    rw [abs_le]; constructor <;> linarith only [x2, x20, x4, x6, x40, x60]

/-- **The rounding of `artanh x`**, where `f x` is. -/
theorem atShell_isRound (m : Mode) {W : Words} (h : OK (1 / 2) W) {f : Binary32 → Binary32}
    {x : Binary32} (hx : F32.Fin32 x) (hf : F32.IsRound m (Real.artanh (F32.val x)) (f x)) :
    F32.IsRound m (Real.artanh (F32.val x)) (lkShell m W atTest (atArg m) f (atRest m f) x) := by
  cases ht : atTest x with
  | true =>
    obtain ⟨-, h1, -⟩ := atTest_spec ht
    obtain ⟨fv, v1, v2, hv⟩ := atArg_spec m hx h1
    have a1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 ^ 27 := by
      rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
    have a2 : (2 : ℝ) ^ 27 < 2 ^ (129 : ℤ) := by norm_num
    refine lkShell_isRound m h ht fv (a1.trans v1) (v2.trans_lt a2) ?_ hf
    rw [abs_le] at hv ⊢
    constructor <;> linarith only [hv.1, hv.2, show (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 ^ 43 by norm_num]
  | false =>
    rw [lkShell_rest m W _ f _ ht]
    unfold atRest
    split_ifs with h2
    · obtain ⟨lx, ux, hF, hP⟩ := at_small hx h2
      exact oddArm_isRound m (q1 := 1 / 3) (q2 := 1 / 5) (q3 := 1 / 7) (q4 := 1 / 9)
        (e := 1 / 2 ^ 44) (F := Real.artanh) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by norm_num) (by norm_num) hx lx ux hF hP hf
    · exact hf

/-- On the zeros and for `|x| ≥ 1`, infinities and NaN the program is `f`. -/
theorem atShell_else (m : Mode) (W : Words) (f : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ |F32.val x| < 1 ∧ F32.val x ≠ 0)) :
    lkShell m W atTest (atArg m) f (atRest m f) x = f x := by
  have ht : atTest x = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨a, b, c⟩ := atTest_spec ht
    exact h ⟨a, b.trans_lt (by norm_num), c⟩
  rw [lkShell_rest m W _ f _ ht]
  unfold atRest
  refine ite_eq_right fun h2 => h ?_
  obtain ⟨k1, k2⟩ := range_word (a := 0x39800000) (b := 0x03800000) (by norm_num) (by norm_num) h2
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  refine ⟨hx, ?_, (F32.val_word_sign x hx).2.2.1 (by omega)⟩
  refine (abs_le_of_word hx (a := 0x3d000000) (by omega) (by omega)).trans_lt ?_
  unfold F32.wordAbs32; norm_num

end Mathri.Asinh.Tab
