/-
`hypot` to nearest on pairs of all magnitudes, without the slow program for nearly all of them (`wideF`): with
`h >= l` the words of `|x|`, `|y|`,

* `h` more than 27 exponents above `l`: `h` (`Mathri.Hypot.F64.isFar`);
* else, `|x|` or `|y|` in `[2^-962, 2^1022)`: the kernel of `mathri_hypot_cr` (`Mathri.Hypot.F64.nLo`) on both scaled
  by `2^-600`, `1` or `2^600`, and its result scaled back, all exact;
* else, and where that kernel does not decide the rounding: the slow program.

It is correctly rounded (`wideF_ok`). `Ok` is what each case keeps: the value of the slow program, or the rounded norm;
`cr_of_ok`, `p_of_ok` are the promises that follow. `n_range`, `q_range` are the range of the kernels without a scale.
-/
module

public import Mathri.Hypot.F64.Far
public import Mathri.Hypot.F64.Gate
public import Mathri.Hypot.F64.P0.Quick
public import Mathri.Hypot.F64.AnyMode.Fn
import Mathri.Hypot.F64.CR.FastNSpec
import Mathri.Hypot.F64.AnyMode.Spec
import Mathri.Hypot.F64.AnyMode.Root
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Class
import Mathri.F64.ModeRoot
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Hypot.F64.Wide

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rsqrt.F64 (fRange)
open Mathri.Hypot.F64.AnyMode (anHi anLo anK anKi)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-! ## What the cases keep -/

/-- The value of the slow program, or the rounded norm of finite `x`, `y`. -/
def Ok (x y z : Binary64) : Prop :=
  z = hypotCR false x y ∨ Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ norm (val x) (val y) < ovf64 ∧
    Fin64 z ∧ val z = Model.roundAt fmt (norm (val x) (val y))

/-- The value of the slow program, or one within `2^p` ulp of the norm of finite `x`, `y`. -/
def OkP (p : ℤ) (x y z : Binary64) : Prop :=
  z = hypotCR false x y ∨ Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧
    Fin64 z ∧ |val z - norm (val x) (val y)| ≤ 2 ^ p * ulp (norm (val x) (val y))

theorem Ok.p {p : ℤ} (hp : 0 ≤ p) {x y z : Binary64} (h : Ok x y z) : OkP p x y z :=
  h.imp id fun ⟨fx, fy, n0, _, fz, e⟩ => ⟨fx, fy, n0, F64.close_of_rn ⟨fz, e⟩ hp⟩

private theorem ninf {x : Binary64} (h : IsInf64 x) : ¬ Fin64 x := by
  rcases h with h | h <;> subst h <;> decide

private theorem ends {g : Binary64 → Binary64 → Binary64}
    (h : ∀ x y, g x y = hypotCR false x y ∨ Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y)) : HypotSpecEnds64 g := by
  obtain ⟨-, -, h1, h2, h3⟩ := hypotCR_spec false
  refine ⟨fun x y c => ?_, fun x y c c' => ?_, fun x y fx fy hx hy => ?_⟩
  · rcases h x y with e | ⟨fx, fy, -⟩
    · rw [e]; exact h1 x y c
    · exact (c.elim (fun c => ninf c fx) fun c => ninf c fy).elim
  · rcases h x y with e | ⟨fx, fy, -⟩
    · rw [e]; exact h2 x y c c'
    · exact (c.elim (fun c => F64.nan_not_fin c fx) fun c => F64.nan_not_fin c fy).elim
  · rcases h x y with e | ⟨-, -, p⟩
    · rw [e]; exact h3 x y fx fy hx hy
    · rw [hx, hy] at p
      simp [norm] at p

theorem cr_of_ok {g : Binary64 → Binary64 → Binary64} (h : ∀ x y, Ok x y (g x y)) : HypotSpec64CR g := by
  obtain ⟨h1, h2, -⟩ := hypotCR_spec false
  refine ⟨fun x y fx fy hv => ?_, fun x y fx fy hv => ?_,
    ends fun x y => (h x y).imp id fun ⟨fx, fy, p, _⟩ => ⟨fx, fy, p⟩⟩
  · rcases h x y with e | ⟨-, -, -, -, f, r⟩
    · rw [e]; exact h1 x y fx fy hv
    · exact ⟨f, r⟩
  · rcases h x y with e | ⟨-, -, -, o, -⟩
    · rw [e]; exact h2 x y fx fy hv
    · exact absurd hv (not_le.2 o)

theorem p_of_ok {g : Binary64 → Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (h : ∀ x y, OkP p x y (g x y)) :
    HypotSpec64 g p := by
  refine ⟨fun x y fx fy => ?_, ends fun x y => (h x y).imp id fun ⟨fx, fy, p, _⟩ => ⟨fx, fy, p⟩⟩
  rcases h x y with e | ⟨-, -, -, f, r⟩
  · rw [e]; exact (hypotCR_p false hp).1 x y fx fy
  · exact .inl ⟨f, r⟩

/-! ## The range of the kernels -/

private theorem range_of {r : Binary64} (fr : Fin64 r) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val r)
    (h2 : val r < 2 ^ (1000 : ℤ)) : fRange r := by
  obtain ⟨w, -, -⟩ := pos_word fr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1)
  have e := val_eq_wordVal fr w
  have c1 : wordVal (123 * 2 ^ 52) = 2 ^ (-900 : ℤ) := by norm_num [wordVal, wordAbs]
  have c2 : wordVal (2023 * 2 ^ 52) = 2 ^ (1000 : ℤ) := by norm_num [wordVal, wordAbs]
  have a : 123 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits r := by
    by_contra c
    have := wordVal_lt (not_le.1 c)
    rw [c1, ← e] at this
    exact absurd h1 (not_le.2 this)
  have b : ExecFloat.Binary.toNatBits r < 2023 * 2 ^ 52 := by
    by_contra c
    have := wordVal_le (not_lt.1 c)
    rw [c2, ← e] at this
    exact absurd h2 (not_lt.2 this)
  have t : (bits64 r).toNat = ExecFloat.Binary.toNatBits r := by
    unfold bits64; exact Nat.mod_eq_of_lt (toNatBits_lt64 r)
  unfold fRange
  generalize bits64 r = u at t ⊢
  rw [BitVec.toNat_sub, t, show (0x07b0000000000000#64).toNat = 123 * 2 ^ 52 from rfl,
    show (0x76c0000000000000#64).toNat = 1900 * 2 ^ 52 from rfl]
  omega

private theorem gz (n : ℤ) (h1 : -1000 ≤ n) (h2 : n ≤ 1000) : OnGrid ((2 : ℝ) ^ n) := by
  simpa using onGrid_of_int 1 n (by norm_num) (by omega)

private theorem p988 : (2 : ℝ) ^ (988 : ℤ) ≤ 2 ^ (1023 : ℤ) ∧ 2 * (2 : ℝ) ^ (988 : ℤ) ≤ 2 ^ (989 : ℤ) ∧
    (2 : ℝ) ^ (989 : ℤ) ≤ 2 ^ (1023 : ℤ) ∧ (2 : ℝ) ^ (989 : ℤ) < 2 ^ (1000 : ℤ) := by
  refine ⟨zpow_le_zpow_right₀ (by norm_num) (by norm_num), le_of_eq ?_,
    zpow_le_zpow_right₀ (by norm_num) (by norm_num), zpow_lt_zpow_right₀ (by norm_num) (by norm_num)⟩
  rw [show (989 : ℤ) = 1 + 988 by norm_num, zpow_add₀ (by norm_num), zpow_one]

private theorem sq_range {z : Binary64} (h : |val z| ≤ 2 ^ (494 : ℤ)) :
    0 ≤ val z * val z ∧ val z * val z ≤ 2 ^ (988 : ℤ) := by
  refine ⟨mul_self_nonneg _, ?_⟩
  have := mul_le_mul h h (abs_nonneg _) (two_zpow_pos _).le
  rwa [abs_mul_abs_self, ← zpow_add₀ (by norm_num)] at this

private theorem square {z : Binary64} (fz : Fin64 z) (h : |val z| ≤ 2 ^ (494 : ℤ)) :
    Fin64 (z * z) ∧ val (z * z) = Model.roundAt fmt (val z * val z) ∧ 0 ≤ val (z * z) ∧
      val (z * z) ≤ 2 ^ (988 : ℤ) := by
  obtain ⟨a, b⟩ := sq_range h
  obtain ⟨f, v⟩ := mulM_spec .nearest fz fz (by rw [abs_of_nonneg a]; exact b.trans p988.1)
  have v : val (z * z) = Model.roundAt fmt (val z * val z) := v
  exact ⟨f, v, by rw [v]; exact rn_ge onGrid_zero a, by rw [v]; exact rn_le (gz 988 (by norm_num) (by norm_num)) b⟩

/-- A sum in the range, rounded. -/
private theorem sum_range {r : Binary64} {v : ℝ} (fr : Fin64 r) (e : val r = Model.roundAt fmt v)
    (h1 : (2 : ℝ) ^ (-800 : ℤ) ≤ v) (h2 : v ≤ 2 ^ (989 : ℤ)) : fRange r := by
  refine range_of fr ?_ ?_
  · rw [e]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (rn_ge (gz (-800) (by norm_num) (by norm_num)) h1)
  · rw [e]; exact (rn_le (gz 989 (by norm_num) (by norm_num)) h2).trans_lt p988.2.2.2

/-- **`x² + y²` is in the range of the kernels.** -/
theorem n_range {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ (494 : ℤ))
    (hy : |val y| ≤ 2 ^ (494 : ℤ)) (h : (2 : ℝ) ^ (-400 : ℤ) ≤ |val x| ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val y|) :
    fRange (nR x y) := by
  obtain ⟨f1, v1, a1, b1⟩ := square fx hx
  obtain ⟨f2, v2, a2, b2⟩ := square fy hy
  have low : ∀ {z : Binary64}, (2 : ℝ) ^ (-400 : ℤ) ≤ |val z| → val (z * z) = Model.roundAt fmt (val z * val z) →
      (2 : ℝ) ^ (-800 : ℤ) ≤ val (z * z) := fun {z} h v => by
    have := mul_le_mul h h (two_zpow_pos _).le (abs_nonneg _)
    rw [abs_mul_abs_self, ← zpow_add₀ (by norm_num)] at this
    rw [v]; exact rn_ge (gz (-800) (by norm_num) (by norm_num)) this
  have lo : (2 : ℝ) ^ (-800 : ℤ) ≤ val (x * x) + val (y * y) := by
    rcases h with h | h
    · exact (low h v1).trans (le_add_of_nonneg_right a2)
    · exact (low h v2).trans (le_add_of_nonneg_left a1)
  have hi : val (x * x) + val (y * y) ≤ 2 ^ (989 : ℤ) := by linarith only [b1, b2, p988.2.1]
  obtain ⟨f, v⟩ := addM_spec .nearest f1 f2 (by
    rw [abs_of_nonneg (add_nonneg a1 a2)]; exact hi.trans p988.2.2.1)
  exact sum_range f v lo hi

/-- The same for the sum of `p0`. -/
theorem q_range {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ (494 : ℤ))
    (hy : |val y| ≤ 2 ^ (494 : ℤ)) (h : (2 : ℝ) ^ (-400 : ℤ) ≤ |val x| ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val y|) :
    fRange (qR x y) := by
  obtain ⟨a1, b1⟩ := sq_range hx
  obtain ⟨f2, v2, a2, b2⟩ := square fy hy
  have sq8 : ∀ {z : Binary64}, (2 : ℝ) ^ (-400 : ℤ) ≤ |val z| → (2 : ℝ) ^ (-800 : ℤ) ≤ val z * val z := fun {z} h => by
    have := mul_le_mul h h (two_zpow_pos _).le (abs_nonneg _)
    rwa [abs_mul_abs_self, ← zpow_add₀ (by norm_num)] at this
  have lo : (2 : ℝ) ^ (-800 : ℤ) ≤ val x * val x + val (y * y) := by
    rcases h with h | h
    · exact (sq8 h).trans (le_add_of_nonneg_right a2)
    · rw [v2]
      exact (rn_ge (gz (-800) (by norm_num) (by norm_num)) (sq8 h)).trans (le_add_of_nonneg_left a1)
  have hi : val x * val x + val (y * y) ≤ 2 ^ (989 : ℤ) := by linarith only [b1, b2, p988.2.1]
  obtain ⟨f, v⟩ := fmaM_val .nearest fx fx f2 (by
    rw [abs_of_nonneg (add_nonneg a1 a2)]; exact hi.trans p988.2.2.1)
  exact sum_range f v lo hi

/-! ## The function -/

/-- The kernel of `mathri_hypot_cr`, and the slow program where it does not decide. -/
def nK (x y : Binary64) : Binary64 :=
  if bits64 (nLo x y) = bits64 (nHi x y) then nLo x y else hypotCR false x y

theorem nK_ok {x y : Binary64} (h : fRange (nR x y)) : Ok x y (nK x y) := by
  unfold nK
  split_ifs with he
  · obtain ⟨fx, fy, fl, n0, n1, e⟩ := n_rn h he
    refine .inr ⟨fx, fy, n0, n1.trans_lt ?_, fl, e⟩
    rw [ovf64_def]; norm_num
  · exact .inl rfl

/-- The scaled arguments. -/
noncomputable def sA (x y : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (anHi x y).toNat * anK (anHi x y)
noncomputable def sB (x y : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (anLo x y).toNat * anK (anHi x y)

/-- The pairs that are not far apart. -/
noncomputable def nearF (x y : Binary64) : Binary64 :=
  if (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then
    if fRange (nR (sA x y) (sB x y)) ∧ bits64 (nLo (sA x y) (sB x y)) = bits64 (nHi (sA x y) (sB x y)) then
      nLo (sA x y) (sB x y) * anKi (anHi x y)
    else hypotCR false x y
  else hypotCR false x y

/-- Every pair. -/
noncomputable def wideF (x y : Binary64) : Binary64 :=
  if isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y)) then
    ExecFloat.Binary.ofNatBits (hiW (wAbs x) (wAbs y)).toNat
  else nearF x y

theorem anHi_eq (x y : Binary64) : anHi x y = hiW (wAbs x) (wAbs y) := rfl
theorem anLo_eq (x y : Binary64) : anLo x y = loW (wAbs x) (wAbs y) := rfl

private theorem not_far' {x y : Binary64}
    (h : (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat)
    (hf : ¬ isFar (anLo x y) (anHi x y)) : ¬ (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat := by
  obtain ⟨h1, h2, h3, -⟩ := AnyMode.words h
  intro g
  apply hf
  unfold isFar
  have top : ∀ t : BitVec 64, (0x7fffffffffffffff#64).toNat < t.toNat ↔ t.msb = true := fun t => by
    rw [BitVec.msb_eq_decide, decide_eq_true_eq]; exact Nat.lt_iff_add_one_le
  rw [BitVec.toNat_sub, show (0x01bfffffffffffff#64).toNat = 28 * 2 ^ 52 - 1 from rfl] at g
  rw [top, BitVec.msb_and, Bool.and_eq_true, ← top, ← top, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add,
    show (0x01b0000000000000#64).toNat = 27 * 2 ^ 52 from rfl,
    show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
  omega

theorem nearF_ok {x y : Binary64} (hf : ¬ isFar (anLo x y) (anHi x y)) : Ok x y (nearF x y) := by
  unfold nearF
  split_ifs with h he
  · right
    obtain ⟨fx, fy, N0, N1, n, fA, fB, fki, vki, a1, a2, a3, a4, eN, s1, s2⟩ :=
      AnyMode.near_args .nearest x y h (not_far' h hf)
    change Fin64 (sA x y) at fA
    change Fin64 (sB x y) at fB
    change 1 / 2 ^ 400 ≤ val (sA x y) at a1
    change val (sA x y) ≤ 2 ^ 500 at a2
    change Real.sqrt (val (sA x y) ^ 2 + val (sB x y) ^ 2) = _ at eN
    obtain ⟨-, -, fl, n0, -, e⟩ := n_rn he.1 he.2
    change 0 < Real.sqrt (val (sA x y) ^ 2 + val (sB x y) ^ 2) at n0
    change _ = Model.roundAt fmt (Real.sqrt (val (sA x y) ^ 2 + val (sB x y) ^ 2)) at e
    rw [eN] at n0 e
    have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ |norm (val x) (val y) * 2 ^ n| := by
      rw [abs_of_pos n0]
      refine le_trans ?_ s1
      rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg, one_div]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have rel := relM .nearest (z := norm (val x) (val y) * 2 ^ n) (.inr low)
    have rel : |val (nLo (sA x y) (sB x y)) - norm (val x) (val y) * 2 ^ n| ≤
        1 / 2 ^ 40 * (norm (val x) (val y) * 2 ^ n) := by
      rw [e]
      refine rel.trans ?_
      rw [abs_of_pos n0]
      exact mul_le_mul_of_nonneg_right (by norm_num) n0.le
    obtain ⟨fz, vz⟩ := AnyMode.unscale (m := .nearest) fl fki vki N0 N1 s1 rel
    have Np : 0 < norm (val x) (val y) := (two_zpow_pos _).trans_le N0
    refine ⟨fx, fy, Np, N1.trans_lt ?_, fz, ?_⟩
    · rw [ovf64_def]; norm_num
    refine vz.trans ?_
    rw [e, roundAt_mul_two_zpow n (by
      rw [abs_of_pos Np]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans N0) low,
      mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  · exact .inl rfl
  · exact .inl rfl

theorem wideF_ok (x y : Binary64) : Ok x y (wideF x y) := by
  unfold wideF
  split_ifs with h
  · obtain ⟨fx, fy, X, hX, -, fX, X0, X1, -, hr, -⟩ := far_spec h
    rw [← hX]
    rcases good_fin fX hr.symm with ⟨-, -, o⟩ | ⟨e, -⟩
    · exact .inr ⟨fx, fy, X0.trans_le X1, o, fX, hr.symm⟩
    · exact absurd fX (by rw [e]; decide)
  · exact nearF_ok h

end Mathri.Hypot.F64.Wide
