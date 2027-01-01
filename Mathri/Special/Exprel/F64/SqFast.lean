/-
`mathri_sqrt1pm1_p2` in scalar code, `x/(√(1 + x) + 1)` in front of the older programs of round-to-nearest (`sqrt1pm1Fn64`) and
of the directed modes (`AnyMode.sqFn`): one test of the word of `|x|` for the quotient, one for `|x| < 2^-60`, where
the result is `x/2`, and the older program for the rest (`gF_spec`). The quotient runs on `2^-60 ≤ |x| < 2^110` in
round-to-nearest, and up to 8 in the directed modes (`SqDir.dirK_spec`). On lanes of mixed magnitudes the
three cases cost more than the older programs, which the SPMD versions keep.
-/
module

public import Mathri.Special.Exprel.F64.SqDir
public import Mathri.Special.Exprel.F64.AnyMode.NoFma
import Mathri.Special.Exprel.F64.AnyMode.NoFma.Series
import Mathri.Special.Logistic.F64.Ulp
import Mathri.Special.Exprel.F64.Spec
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.Exprel.F64.SqFast

open Mathri.IR Mathri.F64 Mathri.Special.Exprel Mathri.Special.Logistic FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Exprel.F64.SqDir (dirK)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The quotient while `|x|` is in `[2^-60, …)`, `n` the length of the range in words, and `x/2` below it; `z` is the
result of the older program. -/
noncomputable def gF (n : BitVec 64) (m : Mode) (x z : Binary64) : Binary64 :=
  if ((bits64 x &&& 0x7fffffffffffffff#64) - 0x3c30000000000000#64).toNat < n.toNat then
    if x < f64w 0xbff0000000000000 then z else dirK m x
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c30000000000000#64).toNat then
    ExecFloat.Binary.mul x (f64w 0x3fe0000000000000) m
  else z

/-- Half of a tiny `x`, in any mode. -/
private theorem half_near (m : Mode) {x : Binary64} (fx : Fin64 x) (h : |val x| < 1 / 2 ^ 60) :
    Fin64 (ExecFloat.Binary.mul x (f64w 0x3fe0000000000000) m) ∧
      |val (ExecFloat.Binary.mul x (f64w 0x3fe0000000000000) m) - sqrt1pm1 (val x)| ≤
        4 * ulp (sqrt1pm1 (val x)) := by
  obtain ⟨c1, c2⟩ := half_spec
  have e : |val x * val (f64w 0x3fe0000000000000)| ≤ 1 := by
    rw [c2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    linarith only [h, this]
  obtain ⟨f, v⟩ := mulM_spec m fx c1 (e.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  have near := sqrt1pm1_near h
  rw [c2] at v
  set w := sqrt1pm1 (val x)
  have uw := ulp_ge' w
  have w0 := abs_nonneg w
  -- the rounding of the half
  have r : |Model.roundAt fmt (val x * (1 / 2)) m - val x * (1 / 2)| ≤ 2 * ulp w := by
    obtain ⟨c, hc, huc, -, -⟩ := ulp_spec w
    have mn : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp w := by rw [huc]; exact zpow_le_zpow_right₀ (by norm_num) hc
    obtain ⟨n, k, hx, hn, hk⟩ := onGrid_val fx
    rcases lt_or_eq_of_le hk with hk | hk
    · rw [hx, show (n : ℝ) * 2 ^ k * (1 / 2) = n * 2 ^ (k - 1) by rw [zpow_sub₀ (by norm_num), zpow_one]; ring,
        roundAtM_of_onGrid m (onGrid_of_int n (k - 1) hn (by omega)), sub_self, abs_zero]
      exact mul_nonneg (by norm_num) ((two_zpow_pos _).le.trans mn)
    · have a : |val x * (1 / 2)| ≤ 2 ^ (-1022 : ℤ) := by
        rw [hx, ← hk, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hn' : |(n : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hn.le
        have := mul_le_mul_of_nonneg_right hn' (two_zpow_pos (-1074)).le
        rw [show (-1022 : ℤ) = 52 + -1074 by norm_num, zpow_add₀ (by norm_num)]
        rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
        generalize (2 : ℝ) ^ (-1074 : ℤ) = q at this ⊢
        linarith only [this]
      have er := roundAtM_err m (val x * (1 / 2))
      have b : 2 * u * |val x * (1 / 2)| ≤ 2 ^ (-1074 : ℤ) := by
        rw [show (2 : ℝ) * u = 2 ^ (-52 : ℤ) by unfold u; norm_num, show (-1074 : ℤ) = -52 + -1022 by norm_num,
          zpow_add₀ (by norm_num)]
        exact mul_le_mul_of_nonneg_left a (two_zpow_pos _).le
      have b' : 2 * η = (2 : ℝ) ^ (-1074 : ℤ) := by
        unfold η; rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
      have er' := er.trans (add_le_add b b'.le)
      generalize (2 : ℝ) ^ (-1074 : ℤ) = q at er' mn
      linarith only [er', mn]
  rw [v]
  have t := abs_sub_le (Model.roundAt fmt (val x * (1 / 2)) m) (val x * (1 / 2)) w
  linarith only [t, r, near, uw, w0]

/-- **The promise is kept** where `z` keeps it and the quotient does. -/
theorem gF_spec {n : BitVec 64} {m : Mode} {f : Binary64 → Binary64}
    (hK : ∀ x : Binary64, Fin64 x → -1 ≤ val x → 1 / 2 ^ 60 ≤ |val x| →
      ((bits64 x &&& 0x7fffffffffffffff#64) - 0x3c30000000000000#64).toNat < n.toNat →
      Fin64 (dirK m x) ∧ |val (dirK m x) - sqrt1pm1 (val x)| ≤ 4 * ulp (sqrt1pm1 (val x)))
    (hn : n.toNat ≤ (0x0aa0000000000000#64).toNat) (hf : Spec64 SqDom sqrt1pm1 SqEnds64 f 2) :
    Spec64 SqDom sqrt1pm1 SqEnds64 (fun x => gF n m x (f x)) 2 := by
  have lo : (0x3c30000000000000#64 : BitVec 64).toNat = 963 * 2 ^ 52 := rfl
  have key : ∀ x : Binary64, gF n m x (f x) = f x ∨ (Fin64 x ∧ val x = 0 ∧ gF n m x (f x) = x) ∨
      (Fin64 x ∧ -1 ≤ val x ∧ val x ≠ 0 ∧ Fin64 (gF n m x (f x)) ∧
        |val (gF n m x (f x)) - sqrt1pm1 (val x)| ≤ 4 * ulp (sqrt1pm1 (val x))) := by
    intro x
    have hw : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      word64_abs_toNat x
    have fin : (bits64 x &&& 0x7fffffffffffffff#64).toNat < 2047 * 2 ^ 52 → Fin64 x := fun h => by
      unfold Fin64; rw [fin_iff_word64]; have := toNatBits_lt64 x; omega
    unfold gF
    by_cases h1 : ((bits64 x &&& 0x7fffffffffffffff#64) - 0x3c30000000000000#64).toNat < n.toNat
    · rw [ite_eq_left h1]
      by_cases h2 : x < f64w 0xbff0000000000000
      · rw [ite_eq_left h2]; exact .inl rfl
      rw [ite_eq_right h2]
      have h1' := h1
      rw [BitVec.toNat_sub, lo] at h1'
      rw [show (0x0aa0000000000000#64 : BitVec 64).toNat = 170 * 2 ^ 52 from rfl] at hn
      obtain ⟨r1, r2⟩ : 963 * 2 ^ 52 ≤ (bits64 x &&& 0x7fffffffffffffff#64).toNat ∧
          (bits64 x &&& 0x7fffffffffffffff#64).toNat < 2047 * 2 ^ 52 := by omega
      have fx := fin r2
      obtain ⟨f1, v1⟩ := AnyMode.cW 0xbff0000000000000 (-1) (by decide +kernel)
      rw [lt_iff fx f1, v1] at h2
      push_cast at h2
      have a := (le_abs_of_word fx (T := 963) (by norm_num) (by omega)).1
      have a' : 1 / 2 ^ 60 ≤ |val x| := by
        refine le_trans (le_of_eq ?_) a
        rw [show ((963 : ℕ) : ℤ) - 1023 = -60 by norm_num, zpow_neg, one_div]; norm_num
      obtain ⟨g1, g2⟩ := hK x fx (not_lt.1 h2) a' h1
      refine .inr (.inr ⟨fx, not_lt.1 h2, fun h => ?_, g1, g2⟩)
      rw [h, abs_zero] at a'; norm_num at a'
    rw [ite_eq_right h1]
    by_cases h3 : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c30000000000000#64).toNat
    swap
    · rw [ite_eq_right h3]; exact .inl rfl
    rw [ite_eq_left h3]
    rw [lo] at h3
    have fx := fin (by omega)
    right
    by_cases h0 : val x = 0
    · left
      refine ⟨fx, h0, ?_⟩
      have z := word_zero fx h0
      have := toNatBits_lt64 x
      have c : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by omega
      rcases c with c | c <;> rw [← ExecFloat.Binary.ofNatBits_toNatBits x, c] <;> cases m <;> decide +kernel
    · right
      have a := abs_lt_of_word fx (T := 963) (by norm_num) (by omega)
      have a' : |val x| < 1 / 2 ^ 60 := by
        refine lt_of_lt_of_le a (le_of_eq ?_)
        rw [show ((963 : ℕ) : ℤ) - 1023 = -60 by norm_num, zpow_neg, one_div]; norm_num
      obtain ⟨g1, g2⟩ := half_near m fx a'
      have b : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
      exact ⟨fx, by linarith only [(abs_lt.1 a').1, b], h0, g1, g2⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hf
  have nf : ∀ {x : Binary64}, ¬ Fin64 x → gF n m x (f x) = f x := fun {x} h =>
    (key x).resolve_right (fun c => c.elim (fun c => h c.1) fun c => h c.1)
  have nfi : ¬ Fin64 inf64 := by unfold Fin64; decide +kernel
  have nfn : ¬ Fin64 ninf64 := by unfold Fin64; decide +kernel
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_⟩
  · rcases key x with e | ⟨-, z, e⟩ | ⟨-, -, -, g1, g2⟩
    · simp only [e]; exact h0 x hx hd
    · simp only [e]; rw [← h3 x hx z]; rw [h3 x hx z]; have := h0 x hx hd; rwa [h3 x hx z] at this
    · exact ⟨g1, by rw [AnyMode.four]; exact g2⟩
  · simp only; rw [nf (nan_not_fin hx)]; exact h1 x hx
  · simp only
    rcases key x with e | ⟨-, z, -⟩ | ⟨-, g, -⟩
    · rw [e]; exact h2 x hx h
    · rw [z] at h; norm_num at h
    · exact absurd h (not_lt.2 g)
  · simp only
    rcases key x with e | ⟨-, -, e⟩ | ⟨-, -, g, -⟩
    · rw [e]; exact h3 x hx h
    · exact e
    · exact absurd h g
  · simp only; rw [nf nfi]; exact h4
  · simp only; rw [nf nfn]; exact h5

/-! ## The programs -/

/-- `gF` in front of `e`, on `[x]`. -/
def gIR (n : BitVec 64) (e : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3c30000000000000#64))
      (.word n)) true)
    (.ite (.expect (.lt64 (v# 0) (.f64 0xbff0000000000000)) false) e
      (.note (.rem "sqrt(1 + x) - 1 = x/(sqrt(1 + x) + 1).") <|
        .div64 (v# 0) (.add64 (.sqrt64 (.add64 (.f64 0x3ff0000000000000) (v# 0))) (.f64 0x3ff0000000000000))))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3c30000000000000#64))
      (.note (.rem "|x| < 2^-60.") <| .mul64 (v# 0) (.f64 0x3fe0000000000000)) e)

theorem gIR_evalM (n : BitVec 64) (m : Mode) (e : Exp [.f64] .f64) (pool : Nat → Binary32) (x : Binary64) :
    (gIR n e).evalM m pool (.cons x .nil) = gF n m x (e.evalM m pool (.cons x .nil)) := by
  simp only [gIR, Exp.evalM, Env.get, gF, decide_eq_true_eq]
  rfl

/-- The program of round-to-nearest. -/
def fn (name : String) : Fn1D := ⟨name, gIR 0x0aa0000000000000#64 Inst.sqrt1pm1_p2.fn.body⟩

/-- `mathri_sqrt1pm1_p2`, scalar. -/
def p2 : Certified64 SqDom sqrt1pm1 SqEnds64 where
  fn := fn "mathri_sqrt1pm1_p2_scalar"
  p := 2
  theorem_ := "Mathri.Special.Exprel.F64.SqFast.p2"
  sound := by
    have e : (fn "mathri_sqrt1pm1_p2_scalar").run =
        fun x => gF 0x0aa0000000000000#64 .nearest x (Inst.sqrt1pm1_p2.fn.run x) := by
      funext x
      rw [← Fn1D.runM_nearest, ← Fn1D.runM_nearest]
      exact gIR_evalM _ .nearest _ _ x
    rw [e]
    refine gF_spec (fun x fx h1 h0 hw => ?_) le_rfl Inst.sqrt1pm1_p2.sound
    have k : dirK .nearest x = sqK x := rfl
    have hi : val x ≤ 2 ^ 200 := by
      have hw' : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
        word64_abs_toNat x
      rw [BitVec.toNat_sub, show (0x3c30000000000000#64 : BitVec 64).toNat = 963 * 2 ^ 52 from rfl,
        show (0x0aa0000000000000#64 : BitVec 64).toNat = 170 * 2 ^ 52 from rfl] at hw
      have := abs_lt_of_word fx (T := 1133) (by norm_num) (by omega)
      refine (le_abs_self _).trans (this.le.trans ?_)
      rw [show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [k]
    obtain ⟨f, h⟩ := sq_ker fx h1 (le_trans (by norm_num) h0) hi
    refine ⟨f, h.trans ?_⟩
    have := ulp_ge' (sqrt1pm1 (val x))
    linarith only [this]

/-- The program of the directed modes. -/
def anyFn : Fn1D := ⟨"mathri_sqrt1pm1_p2_scalar_any", gIR 0x03f0000000000000#64 (AnyMode.sqFn "mathri_sqrt1pm1_p2_any").body⟩

/-- What the scalar `mathri_sqrt1pm1_p2` runs outside round-to-nearest. -/
def alt : AltMode64 where
  F := sqrt1pm164
  onRun g := fun | .cr => False | .p n => Spec64 SqDom sqrt1pm1 SqEnds64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofSqrt1pm1 p2
  alt := anyFn
  bound := wEvery64
  anyMode m hm := by
    have every : ∀ x : Binary64, alt64Cond wEvery64 x := fun x => by
      unfold alt64Cond
      rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
      omega
    change Spec64 SqDom sqrt1pm1 SqEnds64 (p2.fn.runAlt64 anyFn wEvery64 m) 2
    by_cases hn : m = .nearest
    · have e : p2.fn.runAlt64 anyFn wEvery64 m = p2.fn.run := by
        funext x; unfold Fn1D.runAlt64; exact ite_eq_right (fun c => c.1 hn)
      rw [e]; exact p2.sound
    have old : Spec64 SqDom sqrt1pm1 SqEnds64 ((AnyMode.sqFn "mathri_sqrt1pm1_p2_any").runM m) 2 := by
      have h : Spec64 SqDom sqrt1pm1 SqEnds64 (Inst.sqrt1pm1_p2.fn.runAlt64
        (AnyMode.sqFn "mathri_sqrt1pm1_p2_any") wEvery64 m) 2 := AnyMode.p2.anyMode m hm
      have e : Inst.sqrt1pm1_p2.fn.runAlt64 (AnyMode.sqFn "mathri_sqrt1pm1_p2_any") wEvery64 m =
          (AnyMode.sqFn "mathri_sqrt1pm1_p2_any").runM m := by
        funext x; unfold Fn1D.runAlt64; exact ite_eq_left ⟨hn, every x⟩
      rwa [e] at h
    have e : p2.fn.runAlt64 anyFn wEvery64 m =
        fun x => gF 0x03f0000000000000#64 m x ((AnyMode.sqFn "mathri_sqrt1pm1_p2_any").runM m x) := by
      funext x; unfold Fn1D.runAlt64
      rw [ite_eq_left ⟨hn, every x⟩]; exact gIR_evalM _ m _ _ x
    rw [e]
    refine gF_spec (fun x fx h1 h0 hw => ?_) (by decide) old
    refine SqDir.dirK_spec (hm.resolve_left hn) fx h1 ?_ h0
    have hw' : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      word64_abs_toNat x
    rw [BitVec.toNat_sub, show (0x3c30000000000000#64 : BitVec 64).toNat = 963 * 2 ^ 52 from rfl,
      show (0x03f0000000000000#64 : BitVec 64).toNat = 63 * 2 ^ 52 from rfl] at hw
    have := abs_lt_of_word fx (T := 1026) (by norm_num) (by omega)
    refine lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le this (le_of_eq ?_))
    norm_num
  theorem_ := "Mathri.Special.Exprel.F64.SqFast.alt"

end Mathri.Special.Exprel.F64.SqFast
