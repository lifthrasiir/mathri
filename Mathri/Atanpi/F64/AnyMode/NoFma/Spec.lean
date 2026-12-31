/-
The programs of `Mathri.Atanpi.F64.AnyMode.NoFma.Fn` in the directed modes: `anpF`, `ansF` and `ancF`
are faithful, `anpCR`, `ansCR` and `ancCR` are NaN or the function rounded in the mode, and the `_pN`
programs with the faithful ones outside round-to-nearest keep their promises.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Gap
import Mathri.F64.ModeDD
public import Mathri.Atanpi.F64.AnyMode.NoFma.Fn
import Mathri.Atanpi.F64.AnyMode.NoFma.Small
public import Mathri.Atanpi.Spec
public import Mathri.Atanpi.Spec64
public import Mathri.Atanpi.F64.AnyMode.Cell
public import Mathri.Atan.Spec
public import Mathri.Promise.Alt64
import Mathri.Atan.F64.SpecWord
import Mathri.Atanpi.F64.AnyMode.Spec
import Mathri.Atanpi.F64.AnyMode.ArcSpec
import Mathri.Atan.F64.AnyMode.Spec
import Mathri.Atan.F64.AnyMode.ArcSpec
import Mathri.Atan.F64.AnyMode.KernelSpec
public import Mathri.Atan.F64.AnyMode.NoFma.Spec
import Mathri.Atan.F64.AnyMode.NoFma.ArcSpec
import Mathri.F64.Special
import Mathri.F64.Exact
import Mathri.F64.ModeOut
import Mathri.F64.ModeEnds
import Mathri.F64.Word
import Mathri.F64.Interval
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.EndsS
import Mathri.F64.Sign
import Mathri.F64.Directed
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.Real.Atan
import Mathri.Real.ArcsinTaylor

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)
open _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem atp_word {n : ℕ} (hn : n < 0x7ff0000000000000) :
    Fin64 (d64 n) ∧ val (d64 n) = wordVal n := by
  have f : Fin64 (d64 n) := fin_of_word hn
  have e : ExecFloat.Binary.toNatBits (d64 n) = n := bits_lt64 n (by omega)
  refine ⟨f, ?_⟩
  rw [val_eq_wordVal f (by rw [e]; omega), e]

private theorem atp_mask (x : Binary64) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  sp64_absW x

/-- The sign of `x`, as a real. -/
private noncomputable def atpS (x : Binary64) : ℝ :=
  if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1

private theorem atpS_cases (x : Binary64) : atpS x = 1 ∨ atpS x = -1 := by
  unfold atpS; split_ifs <;> simp

/-- A finite `x` is its sign times the value of the word of `|x|`. -/
private theorem atp_split {x : Binary64} (hx : Fin64 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 ∧
      0 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) ∧
      val x = atpS x * val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
  have hw := toNatBits_lt64 x
  have hf := (fin_iff_word64 x).1 hx
  have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  obtain ⟨f, v⟩ := atp_word h1
  have v0 : 0 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
    have e0 : wordVal 0 = 0 := by unfold wordVal; norm_num
    rw [v]
    exact e0 ▸ wordVal_le (Nat.zero_le _)
  refine ⟨h1, v0, ?_⟩
  unfold atpS
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left h, one_mul, Nat.mod_eq_of_lt h]
    exact congrArg val (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  · rw [ite_eq_right h]
    have n := (neg_word (w := ExecFloat.Binary.toNatBits x) (by omega) hw).2
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at n
    rw [n hx, neg_one_mul, show ExecFloat.Binary.toNatBits x % 2 ^ 63 =
      ExecFloat.Binary.toNatBits x - 2 ^ 63 by omega]

private theorem atp_R {s X : ℝ} (hs : s = 1 ∨ s = -1) :
    atanpiR (s * X) = s * (arctan X / π) := by
  unfold atanpiR
  rcases hs with h | h <;> rw [h]
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, arctan_neg, neg_div]

private theorem ats_mask (x : Binary64) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  sp64_absW x

/-- `|x|` is at least the value of a lower bound of the word of `|x|`. -/
private theorem ats_low {x : Binary64} (hx : Fin64 x) {n : ℕ}
    (lo : n ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) : wordVal n ≤ |val x| := by
  have hw := toNatBits_lt64 x
  have hf := (fin_iff_word64 x).1 hx
  have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have f : Fin64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := fin_of_word h1
  have b := bits_lt64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) (by omega)
  have v := val_eq_wordVal f (by rw [b]; omega)
  rw [b] at v
  refine (wordVal_le lo).trans (le_of_eq ?_)
  rw [← v]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have e : d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) = x := by
      rw [Nat.mod_eq_of_lt h]; exact ExecFloat.Binary.ofNatBits_toNatBits x
    have p : 0 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
      rw [v]
      have z : wordVal 0 = 0 := by unfold wordVal; norm_num
      exact z ▸ wordVal_le (Nat.zero_le _)
    rw [e] at p ⊢
    exact (abs_of_nonneg p).symm
  · have n' := (neg_word (w := ExecFloat.Binary.toNatBits x) (by omega) hw).2
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at n'
    have e : ExecFloat.Binary.toNatBits x % 2 ^ 63 =
        ExecFloat.Binary.toNatBits x - 2 ^ 63 := by omega
    have p : 0 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
      rw [v]
      have z : wordVal 0 = 0 := by unfold wordVal; norm_num
      exact z ▸ wordVal_le (Nat.zero_le _)
    rw [n' hx, abs_neg]
    have k : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x - 2 ^ 63) : Binary64) =
        d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by rw [e]
    rw [k, abs_of_nonneg p]

/-- `arcsin` next to the identity. -/
private theorem ats_near (X : ℝ) (X0 : 0 < X) (Xs : X ≤ 1 / 2 ^ 500) :
    |arcsin X - X| ≤ X / 2 ^ 120 := by
  have X1 : X ≤ 1 / 4096 := Xs.trans (by norm_num)
  obtain ⟨a, b⟩ := Mathri.Real.arcsin_taylor3 X0 X1
  have sq : X ^ 2 ≤ 1 / 2 ^ 121 := (pow_le_pow_left₀ X0.le Xs 2).trans (by norm_num)
  have c3 : X ^ 3 ≤ X / 2 ^ 121 := by
    have := mul_le_mul_of_nonneg_left sq X0.le
    linarith only [this]
  have c5 : X ^ 5 ≤ X ^ 3 :=
    pow_le_pow_of_le_one X0.le (X1.trans (by norm_num)) (by norm_num)
  have p3 : 0 ≤ X ^ 3 := pow_nonneg X0.le 3
  rw [abs_of_nonneg (by linarith only [a, p3])]
  linarith only [b, c3, c5, p3]

private theorem ats_le (X : ℝ) : arcsin X ≤ π := by
  have a := arcsin_le_pi_div_two X
  linarith only [a, pi_pos]

/-! ## The far arm -/

private theorem atp_far {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (big : 0x43c0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    IsRound m (atanpiR (val x)) (atpFar m x) ∧ |atanpiR (val x)| ≤ 1 := by
  obtain ⟨h1, v0, vx⟩ := atp_split hx
  set X := val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) with hX
  have X61 : (2 : ℝ) ^ 61 ≤ X := by
    rw [hX, (atp_word h1).2]
    refine le_trans (le_of_eq ?_) (wordVal_le big)
    unfold wordVal wordAbs; norm_num
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) X61
  have hw := toNatBits_lt64 x
  have sm := sp64_sign_mask _ hw
  have words : ∃ a b : Binary64, atpFar m x = ExecFloat.Binary.add a b m ∧ Fin64 a ∧ Fin64 b ∧
      val a = atpS x * (1 / 2) ∧ val b = -atpS x * (1 / 2 ^ 1074) := by
    refine ⟨_, _, rfl, ?_⟩
    unfold bits64 atpS wIvHalf
    rw [sm]
    split_ifs
    · rw [BitVec.xor_zero, BitVec.xor_zero]
      have a := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
      have b := of_decodes (w := 0x8000000000000001) (q := -1 / 2 ^ 1074) (by decide +kernel)
      refine ⟨a.1, b.1, ?_, ?_⟩
      · refine a.2.trans ?_; push_cast; ring
      · refine b.2.trans ?_; push_cast; ring
    · rw [show (0x3fe0000000000000#64 ^^^ 0x8000000000000000#64) = 0xbfe0000000000000#64 by decide,
        show (0x8000000000000001#64 ^^^ 0x8000000000000000#64) = 1#64 by decide]
      have a := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
      have b := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
      refine ⟨a.1, b.1, ?_, ?_⟩
      · refine a.2.trans ?_; push_cast; ring
      · refine b.2.trans ?_; push_cast; ring
  obtain ⟨a, b, e, fa, fb, va, vb⟩ := words
  set s := atpS x with hs
  have ss := atpS_cases x
  rw [← hs] at ss
  have as1 : |s| = 1 := by rcases ss with h | h <;> rw [h] <;> norm_num
  set δ := arctan X⁻¹ / π with hδ
  have inv : arctan X = π / 2 - arctan X⁻¹ := by
    rw [arctan_inv_of_pos X0]; ring
  have R : atanpiR (val x) = val a + -s * δ := by
    rw [vx, atp_R ss, va, inv, hδ]
    field_simp
    ring
  have i0 : 0 < X⁻¹ := inv_pos.2 X0
  have d0 : 0 < δ := div_pos (by
    have := arctan_strictMono i0
    rwa [arctan_zero] at this) pi_pos
  have d1 : δ ≤ 1 / 2 ^ 61 := by
    have a1 := Mathri.Real.abs_arctan_le X⁻¹
    rw [abs_of_pos i0] at a1
    have a2 : X⁻¹ ≤ 1 / 2 ^ 61 := by
      rw [one_div]; exact inv_anti₀ (by positivity) X61
    have a3 : arctan X⁻¹ ≤ 1 / 2 ^ 61 := (le_abs_self _).trans (a1.trans a2)
    rw [hδ, div_le_iff₀ pi_pos]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ π by linarith only [pi_gt_three])
      (show (0 : ℝ) ≤ 1 / 2 ^ 61 by positivity)
    linarith only [a3, this]
  have d2 : δ ≤ 1 / 2 ^ 60 := d1.trans (by norm_num)
  have ha : val a = ((if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (2 ^ 53 : ℤ)
      else -2 ^ 53 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
    rw [va, hs]; unfold atpS; split_ifs <;> norm_num
  have h0 : 1 / 2 ≤ |val a| := by rw [va, abs_mul, as1]; norm_num
  have h2 : |val a| ≤ 1 := by rw [va, abs_mul, as1]; norm_num
  have τ : -s = 1 ∨ -s = -1 := by rcases ss with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [e, R]
    exact iv_far hm fa fb ha h0 h2 τ vb d0 d2
  · rw [R]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, as1, one_mul, abs_of_pos d0, va, abs_mul, as1]
    have : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
    rw [one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [d2, this]

/-- `arctan` next to the identity. -/
private theorem atp_near (X : ℝ) (X0 : 0 < X) (Xs : X ≤ 1 / 2 ^ 500) :
    |arctan X - X| ≤ X / 2 ^ 120 := by
  have a1 := Mathri.Real.abs_arctan_le X
  rw [abs_of_pos X0] at a1
  have a2 := (le_abs_self _).trans a1
  have low := Mathri.Real.div_one_add_sq_le_arctan X0.le
  have p : (0 : ℝ) < 1 + X ^ 2 := by positivity
  have cube : X - X / (1 + X ^ 2) ≤ X ^ 3 := by
    have e : X - X / (1 + X ^ 2) = X ^ 3 / (1 + X ^ 2) := by
      rw [eq_div_iff p.ne', sub_mul, div_mul_cancel₀ _ p.ne']; ring
    rw [e]
    exact div_le_self (pow_nonneg X0.le 3) (le_add_of_nonneg_right (sq_nonneg X))
  have sq : X ^ 2 ≤ 1 / 2 ^ 120 := (pow_le_pow_left₀ X0.le Xs 2).trans (by norm_num)
  have c2 : X ^ 3 ≤ X / 2 ^ 120 := by
    have := mul_le_mul_of_nonneg_left sq X0.le
    linarith only [this]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 a2)]
  linarith only [low, cube, c2]

private theorem atp_le (X : ℝ) : arctan X ≤ π := by
  have a := arctan_lt_pi_div_two X
  linarith only [a, pi_pos]

/-- **Next to a large grid point**: `add(h0, τ·2^-1074)` is `h0 + τ·δ` rounded in the mode, for
`h0 = k·2^-54` with `1/2 ≤ |h0| ≤ 1`, `τ = ±1` and `0 < δ ≤ 3·2^-56`. -/
private theorem anc_far {m : Mode} (hm : IvDir m) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    {τ δ : ℝ} {k : ℤ} (ha : val a = k * 2 ^ (-54 : ℤ)) (h0 : 1 / 2 ≤ |val a|)
    (h1 : |val a| ≤ 1) (hτ : τ = 1 ∨ τ = -1) (hb : val b = τ * (1 / 2 ^ 1074)) (d0 : 0 < δ)
    (d1 : δ ≤ 3 / 2 ^ 56) :
    IsRound m (val a + τ * δ) (ExecFloat.Binary.add a b m) := by
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (le_of_eq (zpow_one (2 : ℝ)).symm) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have at1 : |τ| = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have eta : (1 : ℝ) / 2 ^ 1074 ≤ 3 / 2 ^ 56 := by norm_num
  have sm : ∀ t : ℝ, 0 < t → t ≤ 3 / 2 ^ 56 → ∀ g, OnGrid g → 1 / 4 ≤ |g| →
      |g - val a| ≤ t → g = val a := by
    intro t _ t1 g gg g4 gd
    obtain ⟨n, hn⟩ := exists_int_of_le gg (-2) (by
      rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]; exact g4)
    rw [show (-2 : ℤ) - 52 = -54 by norm_num] at hn
    have e : g - val a = ((n - k : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by rw [hn, ha]; push_cast; ring
    have p : (0 : ℝ) < 2 ^ (-54 : ℤ) := two_zpow_pos _
    by_contra c
    have nk : n - k ≠ 0 := fun h => c (by
      rw [h, Int.cast_zero, zero_mul, sub_eq_zero] at e; exact e)
    have one : (1 : ℝ) ≤ |((n - k : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs nk
    have := mul_le_mul_of_nonneg_right one p.le
    rw [one_mul] at this
    rw [e, abs_mul, abs_of_pos p] at gd
    have q : (3 : ℝ) / 2 ^ 56 < 2 ^ (-54 : ℤ) := by norm_num
    exact absurd (this.trans (gd.trans t1)) (not_le.2 q)
  have r : |val a + val b| ≤ 2 ^ (1023 : ℤ) := by
    refine (abs_add_le _ _).trans (le_trans ?_ big)
    rw [hb, abs_mul, at1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 1074)]
    have : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by norm_num
    linarith only [h1, this]
  obtain ⟨f, v⟩ := addM_spec m fa fb r
  have same : Model.roundAt fmt (val a + val b) m = Model.roundAt fmt (val a + τ * δ) m := by
    refine iv_round_eq hm fun g gg lo hi => ?_
    rw [hb] at lo hi
    have e0 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
    have near : |g - val a| ≤ 3 / 2 ^ 56 ∧ g ≠ val a := by
      rcases hτ with h | h
      · rw [h, one_mul, one_mul] at lo hi
        have l :=
          (lt_min (lt_add_of_pos_right (val a) e0) (lt_add_of_pos_right (val a) d0)).trans_le
          lo
        have u := hi.trans (max_le (add_le_add le_rfl eta) (add_le_add le_rfl d1))
        refine ⟨?_, l.ne'⟩
        rw [abs_of_pos (sub_pos.2 l)]; linarith only [u]
      · rw [h, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at lo hi
        have u := hi.trans_lt (max_lt (sub_lt_self (val a) e0) (sub_lt_self (val a) d0))
        have l := (le_min (sub_le_sub_left eta (val a)) (sub_le_sub_left d1 (val a))).trans lo
        refine ⟨?_, u.ne⟩
        rw [abs_of_neg (sub_neg.2 u)]; linarith only [l]
    have g4 : 1 / 4 ≤ |g| := by
      have t := abs_sub_abs_le_abs_sub (val a) g
      rw [abs_sub_comm] at t
      have q : (1 : ℝ) / 2 ^ 60 ≤ 1 / 4 := by norm_num
      linarith only [t, near.1, h0, q]
    exact near.2 (sm _ (by positivity) le_rfl g gg g4 near.1)
  rw [same] at v
  refine iv_isRound f v fun z => ?_
  have e := roundAtM_err m (val a + τ * δ)
  rw [z, zero_sub, abs_neg] at e
  have low : 1 / 4 ≤ |val a + τ * δ| := by
    have t := abs_sub_abs_le_abs_sub (val a) (-(τ * δ))
    rw [abs_neg, sub_neg_eq_add, abs_mul, at1, one_mul, abs_of_pos d0] at t
    have q : (1 : ℝ) / 2 ^ 60 ≤ 1 / 4 := by norm_num
    linarith only [t, h0, d1, q]
  have u1 : 2 * u ≤ 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have eta2 : 2 * η ≤ 1 / 2 ^ 100 := by unfold η; norm_num
  have up : |val a + τ * δ| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, at1, one_mul, abs_of_pos d0]
    have q : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    linarith only [h1, d1, q]
  have m1 := mul_le_mul u1 up (abs_nonneg _) (by positivity)
  have s : (1 : ℝ) / 2 ^ 52 * 2 + 1 / 2 ^ 100 < 1 / 4 := by norm_num
  exact absurd (low.trans (e.trans (add_le_add m1 eta2))) (not_le.2 s)

/-- A double-double of `v` as `ivMulN` gives it passes the shell's test. -/
theorem anp_dd {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (e : |val h + val l - v| ≤ 122 / 2 ^ 69 * |v|) (el : |val l| ≤ |v| / 2 ^ 12)
    (v0 : 1 / 2 ^ 900 ≤ |v|) (v1 : |v| ≤ 2) :
    NearDD (ExecFloat.Binary.ofNatBits wIvE) h l v (5 / 2 ^ 64) (122 / 2 ^ 69) := by
  obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wIvE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wIvE : Binary64) = 5 / 2 ^ 64 := by
    have := of_decodes (w := wIvE) (q := 5 / 2 ^ 64) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h1 : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by
    rw [zpow_neg, one_div, ← zpow_natCast, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ≤ 2 ^ (900 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (1 : ℤ) ≤ 900 by omega)
    rwa [zpow_one] at this
  exact ⟨fh, fl, fE, vE, by norm_num, by norm_num, by norm_num, e,
    el.trans (by linarith only [abs_nonneg v]), h1.le.trans v0, v1.trans h2⟩

/-- The word of `|x|` is below that of `1` just for `|x| < 1`. -/
private theorem ar_hi_iff {x : Binary64} (hx : Fin64 x) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat ↔ |val x| < 1 := by
  constructor
  · intro h; exact (ar_hi_cond h).2
  · intro h
    rw [word64_abs_toNat, show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
    by_contra hc
    have := (le_abs_of_word hx (T := 1023) (by norm_num) (by omega)).1
    rw [show ((1023 : ℕ) : ℤ) - 1023 = 0 by norm_num, zpow_zero] at this
    exact absurd h (not_lt.2 this)

/-- A value on the grid is itself rounded in any directed mode. -/
private theorem isRound_exact {m : Mode} (_ : IvDir m) {v : ℝ} {y : Binary64} (f : Fin64 y)
    (e : val y = v) (g : OnGrid v ∧ |v| ≤ 2) (v0 : v ≠ 0) : IsRound m v y := by
  unfold IsRound
  have r : Model.roundAt fmt v m = v := roundAtM_of_onGrid m g.1
  have big : (8 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  rw [r, ite_eq_left (g.2.trans (le_trans (by norm_num) big))]
  exact ⟨f, e, fun h => absurd h v0⟩

/-- `±1/4` is `atanpi ±1`. -/
private theorem anp_quarter {x : Binary64} (hx : Fin64 x)
    (c : (bits64 x &&& 0x7fffffffffffffff#64).toNat = wOne64) :
    Fin64 (anpQuarter x) ∧ val (anpQuarter x) = atanpiR (val x) ∧
      (OnGrid (atanpiR (val x)) ∧ |atanpiR (val x)| ≤ 2) ∧ atanpiR (val x) ≠ 0 := by
  have w : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by rw [← atp_mask]; exact c
  obtain ⟨h1, v0, vx⟩ := atp_split hx
  have X1 : val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) = 1 := by
    rw [(atp_word h1).2, w]; unfold wordVal wordAbs wOne64; norm_num
  rw [X1, mul_one] at vx
  have sm := sp64_sign_mask _ (toNatBits_lt64 x)
  have key : Fin64 (anpQuarter x) ∧ val (anpQuarter x) = atpS x * (1 / 4) := by
    unfold anpQuarter bits64 atpS
    rw [sm]
    split_ifs
    · rw [BitVec.xor_zero]
      have a := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
      exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
    · rw [show (0x3fd0000000000000#64 ^^^ 0x8000000000000000#64) = 0xbfd0000000000000#64 by decide]
      have a := of_decodes (w := 0xbfd0000000000000) (q := -1 / 4) (by decide +kernel)
      exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  have v : atanpiR (val x) = atpS x * (1 / 4) := by
    have R := atp_R (s := atpS x) (X := 1) (atpS_cases x)
    rw [mul_one] at R
    rw [vx, R, arctan_one]
    field_simp
  have g : OnGrid (atpS x * (1 / 4)) ∧ |atpS x * (1 / 4)| ≤ 2 := by
    rcases atpS_cases x with s | s <;> rw [s] <;> refine ⟨?_, by norm_num⟩
    · have := onGrid_of_int 1 (-2) (by norm_num) (by norm_num)
      rw [show (1 : ℝ) * (1 / 4) = ((1 : ℤ) : ℝ) * 2 ^ (-2 : ℤ) by norm_num]; exact this
    · have := onGrid_of_int (-1) (-2) (by norm_num) (by norm_num)
      rw [show (-1 : ℝ) * (1 / 4) = ((-1 : ℤ) : ℝ) * 2 ^ (-2 : ℤ) by norm_num]; exact this
  refine ⟨key.1, by rw [key.2, v], by rw [v]; exact g, ?_⟩
  rw [v]; rcases atpS_cases x with s | s <;> rw [s] <;> norm_num

/-- `x³ k` rounded step by step, for `2^-300 ≤ |x| < 2^-27`. -/
private theorem anp_cube (m : Mode) {x w : Binary64} (hx : Fin64 x) (fw : Fin64 w) {k : ℝ}
    (lo : 1 / 2 ^ 300 ≤ |val x|) (hi : |val x| < 1 / 2 ^ 27) (C : |val w| ≤ 2 / 5)
    (c6 : |val w - k| ≤ 1 / 2 ^ 54) :
    let c := ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.mul x x m) x m) w m
    Fin64 c ∧ |val c - val x * val x * val x * k| ≤ |val x| / 2 ^ 102 := by
  intro c
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  set X := val x with hX
  set A := |X| with hA
  have A0 : 0 ≤ A := abs_nonneg _
  have A1 : A ≤ 1 := hi.le.trans (by norm_num)
  have AA : |X * X| ≤ 1 / 2 ^ 54 := by
    rw [abs_mul, ← hA]
    exact (mul_le_mul hi.le hi.le A0 (by positivity)).trans (by norm_num)
  obtain ⟨f1, e1⟩ := mulM_err m hx hx (by
    rw [← hX]; exact AA.trans (le_trans (by norm_num) big))
  have e1' := am_weaken e1
  rw [← hX] at e1'
  unfold c
  generalize ExecFloat.Binary.mul x x m = p1 at f1 e1' ⊢
  have b1 : |val p1| ≤ 1 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (val p1) (X * X)
    have q : (1 : ℝ) / 2 ^ 54 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 54 := by norm_num
    linarith only [this, e1', AA, q]
  have r2 : |val p1 * X| ≤ A / 2 ^ 53 := by
    rw [abs_mul, ← hA]
    exact (mul_le_mul_of_nonneg_right b1 A0).trans (le_of_eq (by ring))
  obtain ⟨f2, e2⟩ := mulM_err m f1 hx (by
    rw [← hX]
    refine r2.trans (le_trans ?_ big)
    rw [div_le_iff₀ (by positivity)]
    exact A1.trans (by norm_num))
  have e2' := am_weaken e2
  rw [← hX] at e2'
  generalize ExecFloat.Binary.mul p1 x m = p2 at f2 e2' ⊢
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ A / 2 ^ 500 := by
    have h := div_le_div_of_nonneg_right lo (show (0 : ℝ) ≤ 2 ^ 500 by positivity)
    exact le_trans (by norm_num) h
  have b2 : |val p2| ≤ A / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (val p2) (val p1 * X)
    linarith only [this, e2', r2, tiny, A0]
  have r3 : |val p2 * val w| ≤ A / 2 ^ 53 := by
    rw [abs_mul]
    exact (mul_le_mul b2 C (abs_nonneg _) (by positivity)).trans (by linarith only [A0])
  obtain ⟨f3, e3⟩ := mulM_err m f2 fw (by
    refine r3.trans (le_trans ?_ big)
    rw [div_le_iff₀ (by positivity)]
    exact A1.trans (by norm_num))
  have e3' := am_weaken e3
  generalize ExecFloat.Binary.mul p2 w m = p3 at f3 e3' ⊢
  have E1 : |val p1 - X * X| ≤ 1 / 2 ^ 105 := by
    have q : (1 : ℝ) / 2 ^ 54 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 105 := by norm_num
    linarith only [e1', AA, q]
  have E2 : |val p2 - X * X * X| ≤ A / 2 ^ 103 := by
    have a1 : |(val p1 - X * X) * X| ≤ A / 2 ^ 105 := by
      rw [abs_mul, ← hA]
      exact (mul_le_mul_of_nonneg_right E1 A0).trans (le_of_eq (by ring))
    have t := abs_sub_le (val p2) (val p1 * X) (X * X * X)
    rw [show val p1 * X - X * X * X = (val p1 - X * X) * X by ring] at t
    linarith only [t, a1, e2', r2, tiny, A0]
  refine ⟨f3, ?_⟩
  have a1 : |(val p2 - X * X * X) * val w| ≤ A / 2 ^ 104 := by
    rw [abs_mul]
    exact (mul_le_mul E2 C (abs_nonneg _) (by positivity)).trans (by linarith only [A0])
  have cube : |X * X * X| ≤ A / 2 ^ 54 := by
    rw [abs_mul, ← hA]
    exact (mul_le_mul_of_nonneg_right AA A0).trans (le_of_eq (by ring))
  have a2 : |X * X * X * (val w - k)| ≤ A / 2 ^ 108 := by
    rw [abs_mul]
    exact (mul_le_mul cube c6 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have t := abs_add_le (val p3 - val p2 * val w) ((val p2 - X * X * X) * val w + X * X * X * (val w - k))
  have t2 := abs_add_le ((val p2 - X * X * X) * val w) (X * X * X * (val w - k))
  rw [show val p3 - val p2 * val w + ((val p2 - X * X * X) * val w + X * X * X * (val w - k)) =
      val p3 - X * X * X * k by ring] at t
  linarith only [t, t2, a1, a2, e3', r3, tiny, A0]

/-- **A small arc**: `(x, c)` with `c` close to `x³ k`, or `0` below `2^-300`, for a function `f`
next to `x + x³ k`. -/
private theorem anp_small (m : Mode) {x : Binary64} (hx : Fin64 x) (lo : 1 / 2 ^ 890 ≤ |val x|)
    (hi : |val x| < 1 / 2 ^ 27) (xl : (bits64 x &&& 0x7fffffffffffffff#64).toNat <
      (0x3e40000000000000#64).toNat) {w : Nat} {k f : ℝ} (fw : Fin64 (d64 w))
    (C : |val (d64 w)| ≤ 2 / 5) (c6 : |val (d64 w) - k| ≤ 1 / 2 ^ 54) (ak : |k| ≤ 1 / 3)
    (near : |f - (val x + val x * val x * val x * k)| ≤ |val x| / 2 ^ 107) :
    Fin64 x ∧ Fin64 (anpCube m w x) ∧ |val x + val (anpCube m w x) - f| ≤ 11 / 2 ^ 66 * |f| ∧
      |val (anpCube m w x)| ≤ |f| / 2 ^ 14 ∧ 1 / 2 ^ 892 ≤ |f| := by
  set X := val x with hX
  set A := |X| with hA
  have A0 : 0 ≤ A := abs_nonneg _
  have AA : |X * X| ≤ 1 / 2 ^ 54 := by
    rw [abs_mul, ← hA]
    exact (mul_le_mul hi.le hi.le A0 (by positivity)).trans (by norm_num)
  have cube : |X * X * X * k| ≤ A / 2 ^ 55 := by
    rw [abs_mul, abs_mul, ← hA]
    have h1 := mul_le_mul_of_nonneg_right AA A0
    refine (mul_le_mul h1 ak (abs_nonneg _) (by positivity)).trans ?_
    linarith only [A0]
  have low : A / 2 ≤ |f| := by
    have t1 := abs_sub_abs_le_abs_sub (X + X * X * X * k) f
    rw [abs_sub_comm] at t1
    have t2 := abs_sub_abs_le_abs_sub X (-(X * X * X * k))
    rw [abs_neg, sub_neg_eq_add, ← hA] at t2
    linarith only [t1, t2, near, cube, A0]
  have big : 1 / 2 ^ 892 ≤ |f| := by
    refine le_trans (le_trans ?_ (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2))) low
    norm_num
  have err : |val (anpCube m w x) - X * X * X * k| ≤ A / 2 ^ 70 ∧ Fin64 (anpCube m w x) := by
    have word : (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x3e40000000000000 := xl
    have sub : ((bits64 x &&& 0x7fffffffffffffff#64) - 0x2d30000000000000#64).toNat <
        (0x1110000000000000#64).toNat ↔
          0x2d30000000000000 ≤ (bits64 x &&& 0x7fffffffffffffff#64).toNat := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega
    by_cases h : 0x2d30000000000000 ≤ (bits64 x &&& 0x7fffffffffffffff#64).toNat
    · have l300 : 1 / 2 ^ 300 ≤ A := by
        rw [word64_abs_toNat] at h
        have := (le_abs_of_word hx (T := 723) (by norm_num) (by omega)).1
        rw [show ((723 : ℕ) : ℤ) - 1023 = -300 by norm_num] at this
        refine le_trans (le_of_eq ?_) this
        norm_num
      have e : anpCube m w x = ExecFloat.Binary.mul (ExecFloat.Binary.mul
          (ExecFloat.Binary.mul x x m) x m) (d64 w) m := by
        unfold anpCube
        dsimp only
        rw [ite_eq_left (sub.2 h)]
      obtain ⟨g, er⟩ := anp_cube m hx fw l300 hi C c6
      rw [e]
      exact ⟨er.trans (div_le_div_of_nonneg_left A0 (by norm_num) (by norm_num)), g⟩
    · have s300 : A ≤ 1 / 2 ^ 300 := by
        rw [word64_abs_toNat] at h
        have := abs_lt_of_word hx (T := 723) (by norm_num) (by omega)
        rw [show ((723 : ℕ) : ℤ) - 1023 = -300 by norm_num] at this
        refine this.le.trans (le_of_eq ?_)
        norm_num
      obtain ⟨fz, vz⟩ : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
        have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
        exact ⟨this.1, this.2.trans (by norm_num)⟩
      have b1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      have step : ∀ (a b : Binary64), Fin64 a → Fin64 b → val a = 0 →
          Fin64 (ExecFloat.Binary.mul a b m) ∧ val (ExecFloat.Binary.mul a b m) = 0 := by
        intro a b fa fb va
        have z : val a * val b = 0 := by rw [va, zero_mul]
        have := mulM_exact m fa fb (by rw [z, abs_zero]; exact le_trans zero_le_one b1)
          (by rw [z]; exact onGrid_zero)
        rw [z] at this
        exact this
      have e : anpCube m w x = ExecFloat.Binary.mul (ExecFloat.Binary.mul
          (ExecFloat.Binary.mul (d64 wZero64) (d64 wZero64) m) (d64 wZero64) m) (d64 w) m := by
        unfold anpCube
        dsimp only
        rw [ite_eq_right (mt sub.1 h)]
      obtain ⟨f1, v1⟩ := step _ _ fz fz vz
      obtain ⟨f2, v2⟩ := step _ _ f1 fz v1
      obtain ⟨f3, v3⟩ := step _ _ f2 fw v2
      rw [e, v3, zero_sub, abs_neg]
      refine ⟨?_, f3⟩
      have q : |X * X * X * k| ≤ A / 2 ^ 70 := by
        rw [abs_mul, abs_mul, abs_mul, ← hA]
        have h1 : A * A ≤ 1 / 2 ^ 70 :=
          (mul_le_mul s300 s300 A0 (by positivity)).trans (by norm_num)
        refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 A0) ak (abs_nonneg _)
          (by positivity)).trans ?_
        linarith only [A0]
      exact q
  obtain ⟨er, fc⟩ := err
  refine ⟨hx, fc, ?_, ?_, big⟩
  · have t := abs_add_le (val (anpCube m w x) - X * X * X * k) (X + X * X * X * k - f)
    rw [abs_sub_comm (X + X * X * X * k),
      show val (anpCube m w x) - X * X * X * k + (X + X * X * X * k - f) =
        X + val (anpCube m w x) - f by ring] at t
    linarith only [t, er, near, low, A0]
  · have t := abs_sub_abs_le_abs_sub (val (anpCube m w x)) (X * X * X * k)
    linarith only [t, er, cube, low, A0]

private theorem anp_third : Fin64 (d64 wIvNThird) ∧ |val (d64 wIvNThird)| ≤ 2 / 5 ∧
    |val (d64 wIvNThird) - -1 / 3| ≤ 1 / 2 ^ 54 := by
  have a := of_decodes (w := wIvNThird) (q := -6004799503160661 / 2 ^ 54) (by decide +kernel)
  have v : val (d64 wIvNThird) = -6004799503160661 / 2 ^ 54 := a.2.trans (by push_cast; ring)
  refine ⟨a.1, ?_, ?_⟩ <;> rw [v, abs_le] <;> norm_num

private theorem anp_sixth : Fin64 (d64 wIvSixth) ∧ |val (d64 wIvSixth)| ≤ 2 / 5 ∧
    |val (d64 wIvSixth) - 1 / 6| ≤ 1 / 2 ^ 54 := by
  have a := of_decodes (w := wIvSixth) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  have v : val (d64 wIvSixth) = 6004799503160661 / 2 ^ 55 := a.2.trans (by push_cast; ring)
  refine ⟨a.1, ?_, ?_⟩ <;> rw [v, abs_le] <;> norm_num

/-- `arctan x` next to `x - x³/3`. -/
private theorem anp_atan_near {t : ℝ} (h : |t| < 1 / 2 ^ 27) :
    |arctan t - (t + t * t * t * (-1 / 3))| ≤ |t| / 2 ^ 107 := by
  have h1 : |t| < 1 := h.trans (by norm_num)
  have s := Mathri.Real.atan_series7 h1
  have A0 := abs_nonneg t
  have q : t ^ 2 ≤ 1 / 2 ^ 54 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ A0 h.le 2).trans (by norm_num)
  have q0 := sq_nonneg t
  have q4 : (t ^ 2) ^ 2 ≤ 1 / 2 ^ 108 := (pow_le_pow_left₀ q0 q 2).trans (by norm_num)
  have big : |t| * (t ^ 2) ^ 4 / (1 - t ^ 2) ≤ |t| / 2 ^ 110 := by
    have d : (1 : ℝ) / 2 ≤ 1 - t ^ 2 := le_trans (by norm_num) (sub_le_sub_left q 1)
    have p : (t ^ 2) ^ 4 ≤ 1 / 2 ^ 216 := (pow_le_pow_left₀ q0 q 4).trans (by norm_num)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) d)]
    have a := mul_le_mul_of_nonneg_left p A0
    have b := mul_le_mul_of_nonneg_left d (show 0 ≤ |t| / 2 ^ 110 by positivity)
    linarith only [a, b, A0]
  have m5 : |t ^ 5 / 5 - t ^ 7 / 7| ≤ |t| / 2 ^ 108 := by
    have e : t ^ 5 / 5 - t ^ 7 / 7 = t * ((t ^ 2) ^ 2 * (1 / 5 - t ^ 2 / 7)) := by ring
    have c : |1 / 5 - t ^ 2 / 7| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [q, q0]
    rw [e, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (t ^ 2))]
    have := mul_le_mul q4 c (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left this A0).trans (le_of_eq (by ring))
  have tri := abs_add_le (arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7)) (t ^ 5 / 5 - t ^ 7 / 7)
  rw [show arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7) + (t ^ 5 / 5 - t ^ 7 / 7) =
      arctan t - (t + t * t * t * (-1 / 3)) by ring] at tri
  linarith only [tri, s, big, m5, A0]

/-- `arcsin x` next to `x + x³/6`. -/
private theorem anp_asin_near {t : ℝ} (h : |t| < 1 / 2 ^ 27) :
    |arcsin t - (t + t * t * t * (1 / 6))| ≤ |t| / 2 ^ 107 := by
  have key : ∀ t : ℝ, 0 < t → t < 1 / 2 ^ 27 →
      |arcsin t - (t + t * t * t * (1 / 6))| ≤ t / 2 ^ 107 := by
    intro t t0 t1
    obtain ⟨a, b⟩ := Mathri.Real.arcsin_taylor3 t0 (t1.le.trans (by norm_num))
    have p4 : t ^ 4 ≤ 1 / 2 ^ 108 := (pow_le_pow_left₀ t0.le t1.le 4).trans (by norm_num)
    have p5 : t ^ 5 ≤ t / 2 ^ 108 := by
      have := mul_le_mul_of_nonneg_left p4 t0.le
      linarith only [this]
    have e : t * t * t * (1 / 6) = t ^ 3 / 6 := by ring
    rw [e, abs_of_nonneg (by linarith only [a])]
    linarith only [b, p5, t0]
  rcases lt_trichotomy t 0 with n | rfl | p
  · rw [abs_of_neg n] at h ⊢
    have := key (-t) (neg_pos.2 n) h
    rwa [arcsin_neg, show -arcsin t - (-t + -t * -t * -t * (1 / 6)) =
      -(arcsin t - (t + t * t * t * (1 / 6))) by ring, abs_neg] at this
  · simp
  · rw [abs_of_pos p] at h ⊢
    exact key t p h

/-- `(h, l)` of `arctan x` from `2^-890` on. -/
private theorem anp_arc (m : Mode) {x : Binary64} (hx : Fin64 x)
    (lo : wAnTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (anpArc m x).1 ∧ Fin64 (anpArc m x).2 ∧
      |val (anpArc m x).1 + val (anpArc m x).2 - arctan (val x)| ≤
        11 / 2 ^ 66 * |arctan (val x)| ∧
      |val (anpArc m x).2| ≤ |arctan (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 892 ≤ |arctan (val x)| := by
  have l890 : 1 / 2 ^ 890 ≤ |val x| := by
    refine le_trans (le_of_eq ?_) (ats_low hx lo)
    unfold wAnTiny wordVal wordAbs; norm_num
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · have small := (am_lo_cond hx).1 h
    have e : anpArc m x = (x, anpCube m wIvNThird x) := by unfold anpArc; exact ite_eq_left h
    rw [e]
    obtain ⟨fw, C, c6⟩ := anp_third
    exact anp_small m hx l890 small h fw C c6 (by norm_num [abs_le]) (anp_atan_near small)
  · have big := (am_lo_cond hx).2 h
    have e : anpArc m x = anfHL m x := by unfold anpArc; exact ite_eq_right h
    rw [e]
    obtain ⟨f1, f2, er, el⟩ := anfHL_spec m hx big
    have low : 1 / 2 ^ 892 ≤ |arctan (val x)| := by
      have mono : |arctan (1 / 2 ^ 27)| ≤ |arctan (val x)| := by
        have p : (0 : ℝ) < arctan (1 / 2 ^ 27) := by
          have := arctan_strictMono (show (0 : ℝ) < 1 / 2 ^ 27 by positivity)
          rwa [arctan_zero] at this
        have a : |arctan (val x)| = arctan |val x| := by
          rcases le_total 0 (val x) with s | s
          · rw [abs_of_nonneg s, abs_of_nonneg (arctan_nonneg.2 s)]
          · have : arctan (val x) ≤ 0 := by
              have := arctan_strictMono.monotone s
              rwa [arctan_zero] at this
            rw [abs_of_nonpos s, abs_of_nonpos this, arctan_neg]
        rw [abs_of_pos p, a]
        exact arctan_strictMono.monotone big
      have m2 := Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 2 ^ 27) (by positivity)
      have m3 : (1 : ℝ) / 2 ^ 892 ≤ 1 / 2 ^ 27 / (1 + (1 / 2 ^ 27) ^ 2) := by norm_num
      exact (m3.trans m2).trans ((le_abs_self _).trans mono)
    have A0 := abs_nonneg (arctan (val x))
    exact ⟨f1, f2, er.trans (mul_le_mul_of_nonneg_right (by norm_num) A0),
      el.trans (div_le_div_of_nonneg_left A0 (by norm_num) (by norm_num)), low⟩

/-- The double-double of `atanpi x`, ready for the endings. -/
theorem anp_mid (m : Mode) {x : Binary64} (hx : Fin64 x)
    (lo : wAnTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (_ : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wIvBig) :
    Fin64 (anpHL m x).1 ∧ Fin64 (anpHL m x).2 ∧
      |val (anpHL m x).1 + val (anpHL m x).2 - atanpiR (val x)| ≤
        122 / 2 ^ 69 * |atanpiR (val x)| ∧
      |val (anpHL m x).2| ≤ |atanpiR (val x)| / 2 ^ 12 ∧
      1 / 2 ^ 900 ≤ |atanpiR (val x)| ∧ |atanpiR (val x)| ≤ 2 := by
  obtain ⟨f1, f2, e, el, l⟩ := anp_arc m hx lo
  have hiR : |arctan (val x)| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith only [neg_pi_div_two_lt_arctan (val x), arctan_lt_pi_div_two (val x),
      pi_lt_four, pi_pos]
  obtain ⟨p1, p2, e', el', l', h'⟩ := ivMulN_spec m f1 f2 e el l hiR
  exact ⟨p1, p2, e', el', le_trans (by norm_num) l', h'⟩

/-- `(h, l)` of `arcsin x` for `2^-890 ≤ |x| < 1`. -/
private theorem ans_arc (m : Mode) {x : Binary64} (hx : Fin64 x)
    (lo : wAnTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (h1 : |val x| < 1) :
    Fin64 (ansArc m x).1 ∧ Fin64 (ansArc m x).2 ∧
      |val (ansArc m x).1 + val (ansArc m x).2 - arcsin (val x)| ≤
        11 / 2 ^ 66 * |arcsin (val x)| ∧
      |val (ansArc m x).2| ≤ |arcsin (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 892 ≤ |arcsin (val x)| := by
  have l890 : 1 / 2 ^ 890 ≤ |val x| := by
    refine le_trans (le_of_eq ?_) (ats_low hx lo)
    unfold wAnTiny wordVal wordAbs; norm_num
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · have small := (am_lo_cond hx).1 h
    have e : ansArc m x = (x, anpCube m wIvSixth x) := by unfold ansArc; exact ite_eq_left h
    rw [e]
    obtain ⟨fw, C, c6⟩ := anp_sixth
    exact anp_small m hx l890 small h fw C c6 (by norm_num [abs_le]) (anp_asin_near small)
  · have big := (am_lo_cond hx).2 h
    have e : ansArc m x = anfAsinHL m x := by unfold ansArc; exact ite_eq_right h
    rw [e]
    obtain ⟨f1, f2, er, el, l⟩ := anfAsinHL_spec m hx big h1
    exact ⟨f1, f2, er, el, le_trans (by norm_num) l⟩

/-- The double-double of `asinpi x` from `2^-890` to `1`. -/
theorem ans_mid (m : Mode) {x : Binary64} (hx : Fin64 x)
    (lo : wAnTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (h1 : |val x| < 1) :
    Fin64 (ansHL m x).1 ∧ Fin64 (ansHL m x).2 ∧
      |val (ansHL m x).1 + val (ansHL m x).2 - asinpiR (val x)| ≤
        122 / 2 ^ 69 * |asinpiR (val x)| ∧
      |val (ansHL m x).2| ≤ |asinpiR (val x)| / 2 ^ 12 ∧
      1 / 2 ^ 900 ≤ |asinpiR (val x)| ∧ |asinpiR (val x)| ≤ 2 := by
  obtain ⟨f1, f2, e, el, l⟩ := ans_arc m hx lo h1
  have hiR : |arcsin (val x)| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith only [neg_pi_div_two_le_arcsin (val x), arcsin_le_pi_div_two (val x),
      pi_lt_four]
  obtain ⟨p1, p2, e', el', l', h'⟩ := ivMulN_spec m f1 f2 e el l hiR
  exact ⟨p1, p2, e', el', le_trans (by norm_num) l', h'⟩

/-- `asinpi ±1 = ±1/2`. -/
private theorem ans_end {x : Binary64} (hx : Fin64 x) (h1 : |val x| = 1) :
    Fin64 (ansEnd x) ∧ val (ansEnd x) = asinpiR (val x) := by
  have sm := sp64_sign_mask _ (toNatBits_lt64 x)
  have s := val_word_sign x hx
  have e : val x = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1 := by
    split_ifs with h
    · rw [abs_of_nonneg (s.1 h)] at h1; exact h1
    · rw [abs_of_nonpos (s.2.1 (by omega))] at h1; linarith only [h1]
  have v : asinpiR (val x) = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 / 2 else -1 / 2 := by
    unfold asinpiR
    rw [e]
    split_ifs
    · rw [arcsin_one]; field_simp
    · rw [arcsin_neg_one]; field_simp
  rw [v]
  unfold ansEnd bits64 wIvHalf
  rw [sm]
  split_ifs
  · rw [BitVec.xor_zero]
    have a := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  · rw [show (0x3fe0000000000000#64 ^^^ 0x8000000000000000#64) = 0xbfe0000000000000#64 by decide]
    have a := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩

/-- **`ansF` is faithful** for `|x| ≤ 1`, and keeps a zero. -/
theorem ansF_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) (h1 : |val x| ≤ 1) :
    Fin64 (ansF m x) ∧ |val (ansF m x) - asinpiR (val x)| ≤ F64.ulp (asinpiR (val x)) ∧
      (val x = 0 → ansF m x = x) := by
  have word := (ar_hi_iff hx)
  unfold ansF
  split_ifs with a b c
  · exact atp_tinyF (G := arcsin) arcsin_neg ats_near ats_le hx (by rw [ats_mask] at a; exact a.trans (by decide))
  · have hlt := word.1 b
    rw [ats_mask] at a
    obtain ⟨p1, p2, e, el, lo, hi⟩ := ans_mid m hx (not_lt.1 a) hlt
    obtain ⟨f, er⟩ := iv_fix hm p1 p2 e el lo hi
    refine ⟨f, er, fun z => ?_⟩
    exfalso
    unfold asinpiR at lo
    rw [z, arcsin_zero, zero_div, abs_zero] at lo
    exact absurd lo (not_le.2 (by positivity))
  · have he : |val x| = 1 := le_antisymm h1 (not_lt.1 (mt word.2 b))
    obtain ⟨f, v⟩ := ans_end hx he
    refine ⟨f, ?_, fun z => ?_⟩
    · rw [v, sub_self, abs_zero]
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
    · rw [z, abs_zero] at he; norm_num at he
  · have he : |val x| = 1 := le_antisymm h1 (not_lt.1 (mt word.2 b))
    refine absurd ?_ c
    rw [word64_abs_toNat, show (0x3ff0000000000001#64).toNat = 1023 * 2 ^ 52 + 1 from rfl]
    by_contra hc
    have w := (word_cmp hx (c := 1023 * 2 ^ 52) (by norm_num)).2.2 (by omega)
    have ew : wordAbs (1023 * 2 ^ 52) = 1 := by unfold wordAbs; norm_num
    rw [ew, he] at w
    exact lt_irrefl _ w

/-- **`ansCR` is NaN or `asinpi x` rounded in the mode**, for `2^-1019 ≤ |x| < 1`. -/
theorem ansCR_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1)
    (lo : 0x0040000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    ansCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (asinpiR (val x)) (ansCR m x) := by
  unfold ansCR
  rw [ats_mask]
  split_ifs with a
  · exact .inr (atp_tinyCR hm (G := arcsin) arcsin_neg ats_near ats_le hx (a.trans (by decide)) lo)
  · obtain ⟨p1, p2, e, el, l, h⟩ := ans_mid m hx (not_lt.1 a) h1
    exact zivDDN_spec m (anp_dd p1 p2 e el l h)

/-! ## The two programs -/

private theorem anp_linear {y : ℝ} (hy : 0 ≤ y) (hs : y < 1 / 2 ^ 27) :
    |y - arctan y| ≤ arctan y / 2 ^ 55 := by
  have h := anp_atan_near (t := y) (by rwa [abs_of_nonneg hy])
  rw [abs_of_nonneg hy] at h
  have h2 : y ^ 2 ≤ 1 / 2 ^ 54 :=
    (pow_le_pow_left₀ hy hs.le 2).trans (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 hy
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2, h3, pow_nonneg hy 3, hy]

/-- **`anpF` is faithful** on the finite inputs, and keeps a zero. -/
theorem anpF_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) :
    Fin64 (anpF m x) ∧ |val (anpF m x) - atanpiR (val x)| ≤ F64.ulp (atanpiR (val x)) ∧
      (val x = 0 → anpF m x = x) := by
  unfold anpF
  rw [atp_mask]
  by_cases a : ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x3e40000000000000#64).toNat
  · rw [ite_eq_left a]
    have hs := (am_lo_cond hx).1 (by unfold alt64Cond; rw [word64_abs_toNat]; exact a)
    obtain ⟨f, e⟩ := iv_small arctan_neg hm hx hs.le (anp_linear (abs_nonneg _) hs)
    exact ⟨f, e, fun h => (iv_small_zero m hx h).1⟩
  rw [ite_eq_right a]
  have lo : wAnTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    le_trans (by decide) (not_lt.1 a)
  have nz : val x ≠ 0 := fun h => a (by rw [sp64_zero hx h]; decide)
  split_ifs with b c
  · obtain ⟨g, v, -⟩ := anp_quarter hx (by rw [atp_mask]; exact c)
    refine ⟨g, ?_, fun z => absurd z nz⟩
    rw [v, sub_self, abs_zero]
    exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · obtain ⟨p1, p2, e, el, lo, hi⟩ := anp_mid m hx lo b
    obtain ⟨f, er⟩ := iv_fix hm p1 p2 e el lo hi
    exact ⟨f, er, fun z => absurd z nz⟩
  · obtain ⟨r, r1⟩ := atp_far hm hx (not_lt.1 b)
    obtain ⟨f, er⟩ := atp_faith r (r1.trans (by norm_num))
    exact ⟨f, er, fun z => absurd z nz⟩

/-- **`anpCR` is NaN or `atanpi x` rounded in the mode**, from `2^-1019` on. -/
theorem anpCR_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (lo : 0x0040000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    anpCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (atanpiR (val x)) (anpCR m x) := by
  unfold anpCR
  rw [atp_mask]
  split_ifs with a b c
  · exact .inr (atp_tinyCR hm (G := arctan) arctan_neg atp_near atp_le hx (a.trans (by decide)) lo)
  · obtain ⟨g, v, og, v0⟩ := anp_quarter hx (by rw [atp_mask]; exact c)
    refine .inr (isRound_exact hm g v og v0)
  · obtain ⟨p1, p2, e, el, l, h⟩ := anp_mid m hx (not_lt.1 a) b
    exact zivDDN_spec m (anp_dd p1 p2 e el l h)
  · exact .inr (atp_far hm hx (not_lt.1 b)).1

/-- The double-double of `acospi x`. -/
theorem anc_mid (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    Fin64 (ancHL m x).1 ∧ Fin64 (ancHL m x).2 ∧
      |val (ancHL m x).1 + val (ancHL m x).2 - acospiR (val x)| ≤
        122 / 2 ^ 69 * |acospiR (val x)| ∧
      |val (ancHL m x).2| ≤ |acospiR (val x)| / 2 ^ 12 ∧
      1 / 2 ^ 900 ≤ |acospiR (val x)| ∧ |acospiR (val x)| ≤ 2 := by
  obtain ⟨f1, f2, e, el, l⟩ := anfAcosHL_spec m hx h1
  have hiR : |arccos (val x)| ≤ 4 := by
    rw [abs_of_nonneg (arccos_nonneg _)]
    exact (arccos_le_pi _).trans pi_lt_four.le
  obtain ⟨p1, p2, e', el', l', h'⟩ := ivMulN_spec m f1 f2 e el (le_trans (by norm_num) l) hiR
  exact ⟨p1, p2, e', el', le_trans (by norm_num) l', h'⟩

/-- **The value next to `1/2`**, for `|x| < 2^-53`. -/
private theorem anc_near {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (a : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ca0000000000000#64).toNat) :
    IsRound m (acospiR (val x)) (ancNear m x) ∧
      |val (ancNear m x) - acospiR (val x)| ≤ F64.ulp (acospiR (val x)) := by
  have a' := a
  rw [word64_abs_toNat, show (0x3ca0000000000000#64).toNat = 970 * 2 ^ 52 from rfl] at a'
  have small : |val x| < 1 / 2 ^ 53 :=
    (abs_lt_of_word hx (T := 970) (by norm_num) (by omega)).trans_le (le_of_eq (by norm_num))
  obtain ⟨fh, vh⟩ : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
    have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by push_cast; ring)⟩
  obtain ⟨y, ey, fy, ys, yx⟩ : ∃ y : Binary64, ancNear m x = ExecFloat.Binary.sub (d64 0x3fe0000000000000) y m ∧
      Fin64 y ∧ |val y| < 1 / 2 ^ 54 ∧ (val x = 0 ∧ val y = 0 ∨ 0 < val x ∧ 0 < val y ∨
        val x < 0 ∧ val y < 0) := by
    by_cases c : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c90000000000000#64).toNat
    · have c' := c
      rw [word64_abs_toNat, show (0x3c90000000000000#64).toNat = 969 * 2 ^ 52 from rfl] at c'
      have s54 : |val x| < 1 / 2 ^ 54 :=
        (abs_lt_of_word hx (T := 969) (by norm_num) (by omega)).trans_le (le_of_eq (by norm_num))
      refine ⟨x, ?_, hx, s54, ?_⟩
      · unfold ancNear; rw [ite_eq_left c]
      · rcases lt_trichotomy (val x) 0 with n | z | p
        · exact .inr (.inr ⟨n, n⟩)
        · exact .inl ⟨z, z⟩
        · exact .inr (.inl ⟨p, p⟩)
    · have b54 : 1 / 2 ^ 54 ≤ |val x| := by
        rw [word64_abs_toNat, show (0x3c90000000000000#64).toNat = 969 * 2 ^ 52 from rfl] at c
        refine le_trans (le_of_eq ?_) (ats_low (n := 969 * 2 ^ 52) hx (by omega))
        unfold wordVal wordAbs; norm_num
      obtain ⟨fq, vq⟩ : Fin64 (d64 0x3fd0000000000000) ∧ val (d64 0x3fd0000000000000) = 1 / 4 := by
        have := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
        exact ⟨this.1, this.2.trans (by push_cast; ring)⟩
      have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
        le_trans (le_of_eq (zpow_one (2 : ℝ)).symm) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      have ax : |val x * val (d64 0x3fd0000000000000)| = |val x| / 4 := by
        rw [vq, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)]; ring
      have grid : OnGrid (val x * val (d64 0x3fd0000000000000)) := by
        have s1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val x| :=
          (zpow_le_zpow_right₀ (by norm_num) (show (-1000 : ℤ) ≤ -54 by norm_num)).trans
            (le_trans (le_of_eq (by norm_num)) b54)
        have s2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val x / 2| := by
          rw [abs_div, abs_two]
          refine le_trans ?_ (div_le_div_of_nonneg_right b54 (by norm_num))
          exact (zpow_le_zpow_right₀ (by norm_num) (show (-1000 : ℤ) ≤ -55 by norm_num)).trans
            (le_of_eq (by norm_num))
        have g := onGrid_half (onGrid_half (onGrid_val hx) s1) s2
        rw [show val x * val (d64 0x3fd0000000000000) = val x / 2 / 2 by rw [vq]; ring]
        exact g
      have r : |val x * val (d64 0x3fd0000000000000)| ≤ 2 ^ (1023 : ℤ) := by
        rw [ax]; refine le_trans ?_ big
        have q : (1 : ℝ) / 2 ^ 53 / 4 ≤ 2 := by norm_num
        exact (div_le_div_of_nonneg_right small.le (by norm_num)).trans q
      obtain ⟨fp, vp⟩ := mulM_exact m hx fq r grid
      refine ⟨_, ?_, fp, ?_, ?_⟩
      · unfold ancNear; rw [ite_eq_right c]
      · rw [vp, ax]
        have q : (1 : ℝ) / 2 ^ 53 / 4 < 1 / 2 ^ 54 := by norm_num
        exact (div_lt_div_of_pos_right small (by norm_num)).trans q
      · rw [vp, vq]
        rcases lt_trichotomy (val x) 0 with n | z | p
        · exact .inr (.inr ⟨n, mul_neg_of_neg_of_pos n (by norm_num)⟩)
        · rw [z, abs_zero] at b54
          exact absurd b54 (not_le.2 (by positivity))
        · exact .inr (.inl ⟨p, mul_pos p (by norm_num)⟩)
  rw [ey]
  have dle : |val (d64 0x3fe0000000000000) - val y| ≤ 2 ^ (1023 : ℤ) := by
    have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    refine le_trans ?_ big
    have q : (1 : ℝ) / 2 + 1 / 2 ^ 54 ≤ 1 := by norm_num
    have q' := abs_lt.1 ys
    have p : (0 : ℝ) ≤ 1 / 2 - 1 / 2 ^ 54 := by norm_num
    rw [vh, abs_le]
    constructor <;> linarith only [q, q'.1, q'.2, p]
  obtain ⟨fs, vs⟩ := subM_spec m fh fy dle
  rw [vh] at vs
  have P := pi_pos
  have V : acospiR (val x) = 1 / 2 - arcsin (val x) / π := by
    unfold acospiR
    rw [arccos_eq_pi_div_two_sub_arcsin]
    have := pi_pos.ne'
    field_simp
  have δb : ∀ t : ℝ, 0 < t → t < 1 / 2 ^ 53 → 0 < arcsin t / π ∧ arcsin t / π < 1 / 2 ^ 54 := by
    intro t t0 t1
    refine ⟨div_pos (arcsin_pos.2 t0) pi_pos, ?_⟩
    obtain ⟨-, b⟩ := Mathri.Real.arcsin_taylor3 t0 (t1.le.trans (by norm_num))
    have p3 : t ^ 3 ≤ 1 / 2 ^ 159 := (pow_le_pow_left₀ t0.le t1.le 3).trans (by norm_num)
    have p5 : t ^ 5 ≤ 1 / 2 ^ 265 := (pow_le_pow_left₀ t0.le t1.le 5).trans (by norm_num)
    have q : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 159 / 6 + 1 / 2 ^ 265 / 10 < 1 / 2 ^ 54 * 3 := by norm_num
    rw [div_lt_iff₀ pi_pos]
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ π by linarith only [pi_gt_three])
      (show (0 : ℝ) ≤ 1 / 2 ^ 54 by positivity)
    linarith only [b, p3, p5, t1, q, this]
  have Y := abs_lt.1 ys
  rcases yx with ⟨x0, y0⟩ | ⟨xp, yp⟩ | ⟨xn, yn⟩
  · have v : acospiR (val x) = 1 / 2 := by rw [V, x0, arcsin_zero, zero_div, sub_zero]
    have gr : OnGrid (1 / 2 : ℝ) := by rw [← vh]; exact onGrid_val fh
    rw [y0, sub_zero, roundAtM_of_onGrid m gr] at vs
    refine ⟨?_, ?_⟩
    · rw [v]
      exact iv_isRound fs (by rw [roundAtM_of_onGrid m gr]; exact vs)
        (by rw [roundAtM_of_onGrid m gr]; norm_num)
    · rw [v, vs, sub_self, abs_zero]
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · obtain ⟨d0, d1⟩ := δb (val x) xp (lt_of_le_of_lt (le_abs_self _) small)
    have k0 : ((9007199254740991 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) = 1 / 2 - 1 / 2 ^ 54 := by norm_num
    have k1 : (((9007199254740991 : ℤ) : ℝ) + 1) * 2 ^ (-54 : ℤ) = 1 / 2 := by norm_num
    have h : (1 : ℝ) / 4 ≤ 1 / 2 - 1 / 2 ^ 54 := by norm_num
    refine gap_isRound hm fs vs 9007199254740991 (-54) (by norm_num) (v := acospiR (val x))
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [k0, V]; linarith only [d1]
    · rw [k1, V]; linarith only [d0]
    · rw [k0]; linarith only [Y.2]
    · rw [k1]; linarith only [yp]
    · rw [V]; linarith only [d1, h]
    · rw [V]; linarith only [d0]
  · have t0 : 0 < -val x := neg_pos.2 xn
    obtain ⟨d0, d1⟩ := δb (-val x) t0 (lt_of_le_of_lt (neg_le_abs _) small)
    rw [arcsin_neg, neg_div] at d0 d1
    have k0 : ((4503599627370496 : ℤ) : ℝ) * 2 ^ (-53 : ℤ) = 1 / 2 := by norm_num
    have k1 : (((4503599627370496 : ℤ) : ℝ) + 1) * 2 ^ (-53 : ℤ) = 1 / 2 + 1 / 2 ^ 53 := by norm_num
    have h : (1 : ℝ) / 2 ^ 54 < 1 / 2 ^ 53 := by norm_num
    have h2 : (1 : ℝ) / 2 + 1 / 2 ^ 54 ≤ 2 := by norm_num
    refine gap_isRound hm fs vs 4503599627370496 (-53) (by norm_num) (v := acospiR (val x))
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [k0, V]; linarith only [d0]
    · rw [k1, V]; linarith only [d1, h]
    · rw [k0]; linarith only [yn]
    · rw [k1]; linarith only [Y.1, h]
    · rw [V]; linarith only [d0]
    · rw [V]; linarith only [d1, h2]
/-- **`ancF` is faithful** for `|x| < 1`. -/
theorem ancF_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    Fin64 (ancF m x) ∧ |val (ancF m x) - acospiR (val x)| ≤ F64.ulp (acospiR (val x)) := by
  have hi : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat :=
    (ar_hi_iff hx).2 h1
  by_cases n : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ca0000000000000#64).toNat
  · have e : ancF m x = ancNear m x := by unfold ancF; exact ite_eq_left n
    rw [e]
    have f : Fin64 (ancNear m x) := (atp_faith (anc_near hm hx n).1 (by
      unfold acospiR
      rw [abs_of_nonneg (div_nonneg (arccos_nonneg _) pi_pos.le), div_le_iff₀ pi_pos]
      linarith only [arccos_le_pi (val x), pi_pos])).1
    exact ⟨f, (anc_near hm hx n).2⟩
  have e : ancF m x = fixDD m (ancHL m x).1 (ancHL m x).2 := by
    unfold ancF; rw [ite_eq_right n]; exact ite_eq_left hi
  rw [e]
  obtain ⟨p1, p2, e, el, lo, hi⟩ := anc_mid m hx h1
  exact iv_fix hm p1 p2 e el lo hi

/-- **`ancCR` is NaN or `acospi x` rounded in the mode**, for `|x| < 1`. -/
theorem ancCR_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    ancCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (acospiR (val x)) (ancCR m x) := by
  unfold ancCR
  split_ifs with a
  swap
  · obtain ⟨p1, p2, e, el, l, h⟩ := anc_mid m hx h1
    exact zivDDN_spec m (anp_dd p1 p2 e el l h)
  exact .inr (anc_near hm hx a).1


/-! ## The programs of `_pN` in the directed modes -/

/-- A program of `atanpi` within `2^p` ulp, `p ≥ 0`, with `anpF` in the directed modes on the
finite inputs. -/
theorem atanpi_alt_nf_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AtanpiSpec64 f.run p)
    (name : String) (m : Mode) (hm : m.InC) :
    AtanpiSpec64 (f.runAlt64 (anpFn name) wAnfInf m) p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have key : ∀ x, f.runAlt64 (anpFn name) wAnfInf m x = f.run x ∨
      (Fin64 x ∧ IvDir m ∧ f.runAlt64 (anpFn name) wAnfInf m x = anpF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨anf_inf_cond.1 h.2, hm.resolve_left h.1, anpFn_runM ..⟩
    · exact .inl rfl
  have out : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 (anpFn name) wAnfInf m x = f.run x :=
    fun x hn => (key x).resolve_right fun h => hn h.1
  refine ⟨fun x hx => ?_, ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨g1, g2, -⟩ := anpF_spec hd hx
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans g2
  · rw [out x fun h => sp64_nan_not_fin hx h]
    exact h2 x hx
  · rw [out _ (by unfold Fin64; decide +kernel)]; exact h3
  · rw [out _ (by unfold Fin64; decide +kernel)]; exact h4
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h5 x hx h0
    · exact (anpF_spec hd hx).2.2 h0

/-- Beyond `1` the word is beyond that of `1`. -/
private theorem anp_beyond {x : Binary64} (_hx : Fin64 x) (h1 : ¬ |val x| ≤ 1) :
    ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat ∧
      ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat ∧
      ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny := by
  have a : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat := by
    intro c
    apply h1
    rw [word64_abs_toNat] at c
    exact (sp64_dom (x := x) (by unfold wOne64; exact c)).2
  refine ⟨fun c => a (c.trans (by decide)), a, fun c => a (c.trans (by decide))⟩

/-- A program of `asinpi` within `2^p` ulp, `p ≥ 0`, with `ansF` in the directed modes on the
finite inputs. -/
theorem asinpi_alt_nf_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AsinpiSpec64 f.run p)
    (name : String) (m : Mode) (hm : m.InC) :
    AsinpiSpec64 (f.runAlt64 (ansFn name) wAnfInf m) p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have key : ∀ x, f.runAlt64 (ansFn name) wAnfInf m x = f.run x ∨
      (Fin64 x ∧ IvDir m ∧ f.runAlt64 (ansFn name) wAnfInf m x = ansF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨anf_inf_cond.1 h.2, hm.resolve_left h.1, ansFn_runM ..⟩
    · exact .inl rfl
  have one : ∀ x : Binary64, Fin64 x → |val x| = 1 → val (f.runAlt64 (ansFn name) wAnfInf m x) =
      val (f.run x) → f.run x = ansEnd x → f.runAlt64 (ansFn name) wAnfInf m x = f.run x := by
    intro x fx he _ hf
    rcases key x with h | ⟨-, -, h⟩
    · exact h
    rw [h, hf]
    have word := ar_hi_iff fx
    have b : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat :=
      fun c => absurd (word.1 c) (by rw [he]; exact lt_irrefl _)
    have c : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat := by
      rw [word64_abs_toNat, show (0x3ff0000000000001#64).toNat = 1023 * 2 ^ 52 + 1 from rfl]
      by_contra hc
      have w := (word_cmp fx (c := 1023 * 2 ^ 52) (by norm_num)).2.2 (by omega)
      have ew : wordAbs (1023 * 2 ^ 52) = 1 := by unfold wordAbs; norm_num
      rw [ew, he] at w
      exact lt_irrefl _ w
    have a : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < wAnTiny :=
      fun d => b (d.trans (by decide))
    unfold ansF
    rw [ite_eq_right a, ite_eq_right b, ite_eq_left c]
  have special : ∀ (w w' : ℕ), Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) →
      |val (ExecFloat.Binary.ofNatBits w : Binary64)| = 1 →
      f.run (ExecFloat.Binary.ofNatBits w) = ExecFloat.Binary.ofNatBits w' →
      ansEnd (ExecFloat.Binary.ofNatBits w) = ExecFloat.Binary.ofNatBits w' →
      f.runAlt64 (ansFn name) wAnfInf m (ExecFloat.Binary.ofNatBits w) =
        ExecFloat.Binary.ofNatBits w' := by
    intro w w' fx he hf' hend
    rcases key (ExecFloat.Binary.ofNatBits w) with h | ⟨-, -, h⟩
    · rw [h, hf']
    rw [h]
    have word := ar_hi_iff fx
    have b : ¬ (bits64 (ExecFloat.Binary.ofNatBits w : Binary64) &&& 0x7fffffffffffffff#64).toNat <
        (0x3ff0000000000000#64).toNat := fun c => absurd (word.1 c) (by rw [he]; exact lt_irrefl _)
    have c : (bits64 (ExecFloat.Binary.ofNatBits w : Binary64) &&& 0x7fffffffffffffff#64).toNat <
        (0x3ff0000000000001#64).toNat := by
      rw [word64_abs_toNat, show (0x3ff0000000000001#64).toNat = 1023 * 2 ^ 52 + 1 from rfl]
      by_contra hc
      have q := (word_cmp fx (c := 1023 * 2 ^ 52) (by norm_num)).2.2 (by omega)
      have ew : wordAbs (1023 * 2 ^ 52) = 1 := by unfold wordAbs; norm_num
      rw [ew, he] at q
      exact lt_irrefl _ q
    have a : ¬ (bits64 (ExecFloat.Binary.ofNatBits w : Binary64) &&& 0x7fffffffffffffff#64).toNat <
        wAnTiny := fun d => b (d.trans (by decide))
    unfold ansF
    rw [ite_eq_right a, ite_eq_right b, ite_eq_left c, hend]
  have q1 : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have q2 : Fin64 (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) = -1 := by
    have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  refine ⟨fun x hx hx1 => ?_, ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hx1
    · obtain ⟨g1, g2, -⟩ := ansF_spec hd hx hx1
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans g2
  · rcases key x with h | ⟨fx, -, h⟩ <;> rw [h]
    · exact h2 x hx
    · obtain ⟨b1, b2, b3⟩ := anp_beyond fx (fun c => hx ⟨fx, c⟩)
      have e : ansF m x = d64 wNaN64 := by
        unfold ansF; rw [ite_eq_right b3, ite_eq_right b1, ite_eq_right b2]
      rw [e]; exact sp64_isNaN_nan
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h3 x hx h0
    · exact (ansF_spec hd hx (by rw [h0, abs_zero]; norm_num)).2.2 h0
  · refine special _ _ q1.1 (by rw [q1.2, abs_one]) h4 ?_
    unfold ansEnd wIvHalf bits64
    decide +kernel
  · refine special _ _ q2.1 (by rw [q2.2, abs_neg, abs_one]) h5 ?_
    unfold ansEnd wIvHalf bits64
    decide +kernel

/-- A program of `acospi` within `2^p` ulp, `p ≥ 0`, with `ancF` in the directed modes on the
finite inputs. -/
theorem acospi_alt_nf_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AcospiSpec64 f.run p)
    (name : String) (m : Mode) (hm : m.InC) :
    AcospiSpec64 (f.runAlt64 (ancFn name) wAnfInf m) p := by
  obtain ⟨h1, h2⟩ := hf
  have key : ∀ x, f.runAlt64 (ancFn name) wAnfInf m x = f.run x ∨
      (Fin64 x ∧ IvDir m ∧ f.runAlt64 (ancFn name) wAnfInf m x = ancF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨anf_inf_cond.1 h.2, hm.resolve_left h.1, ancFn_runM ..⟩
    · exact .inl rfl
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, hd, h⟩ <;> rw [h]
    · exact h1 x hx hx1
    · rcases hx1.lt_or_eq with hlt | he
      · obtain ⟨g1, g2⟩ := ancF_spec hd hx hlt
        refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
        exact (abs_nonneg _).trans g2
      have word := ar_hi_iff hx
      have b : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000000#64).toNat :=
        fun c => absurd (word.1 c) (by rw [he]; exact lt_irrefl _)
      have c : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ff0000000000001#64).toNat := by
        rw [word64_abs_toNat, show (0x3ff0000000000001#64).toNat = 1023 * 2 ^ 52 + 1 from rfl]
        by_contra hc
        have q := (word_cmp hx (c := 1023 * 2 ^ 52) (by norm_num)).2.2 (by omega)
        have ew : wordAbs (1023 * 2 ^ 52) = 1 := by unfold wordAbs; norm_num
        rw [ew, he] at q
        exact lt_irrefl _ q
      have e : ancF m x = if (bits64 x).toNat < (0x8000000000000000#64).toNat then d64 wZero64
          else d64 wOne64 := by
        have n : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ca0000000000000#64).toNat :=
          fun q => b (q.trans (by decide))
        unfold ancF; rw [ite_eq_right n, ite_eq_right b, ite_eq_left c]
      have s := val_word_sign x hx
      have pos : (bits64 x).toNat < (0x8000000000000000#64).toNat ↔
          ExecFloat.Binary.toNatBits x < 2 ^ 63 := by rw [sp64_bits]; rfl
      obtain ⟨fy, ey⟩ : Fin64 (ancF m x) ∧ val (ancF m x) = acospiR (val x) := by
        rw [e]
        split_ifs with q
        · have v1 : val x = 1 := by
            rw [abs_of_nonneg (s.1 (pos.1 q))] at he; exact he
          obtain ⟨fz, vz⟩ : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
            have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
            exact ⟨this.1, this.2.trans (by norm_num)⟩
          refine ⟨fz, ?_⟩
          rw [vz, v1]; unfold acospiR; rw [arccos_one, zero_div]
        · have v1 : val x = -1 := by
            rw [abs_of_nonpos (s.2.1 (by have := mt pos.2 q; omega))] at he
            linarith only [he]
          obtain ⟨fz, vz⟩ := wOne64_spec
          refine ⟨fz, ?_⟩
          rw [vz, v1]; unfold acospiR; rw [arccos_neg_one, div_self pi_pos.ne']
      refine ⟨fy, ?_⟩
      rw [ey, sub_self, abs_zero]
      exact mul_nonneg (zpow_nonneg two_pos.le _)
        ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _))
  · rcases key x with h | ⟨fx, -, h⟩ <;> rw [h]
    · exact h2 x hx
    · obtain ⟨b1, b2, -⟩ := anp_beyond fx (fun c => hx ⟨fx, c⟩)
      have n : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3ca0000000000000#64).toNat :=
        fun q => b1 (q.trans (by decide))
      have e : ancF m x = d64 wNaN64 := by
        unfold ancF; rw [ite_eq_right n, ite_eq_right b1, ite_eq_right b2]
      rw [e]; exact sp64_isNaN_nan

end Mathri.Atanpi.F64.AnyMode
