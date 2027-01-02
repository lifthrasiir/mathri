/-
`log1pexp` with a front (`sp64FrontFn`): `log(1 + e^x)` composed for `2^-54 ≤ |x| < 32`, one branch.
Outside, by selects on the word: `RN(log 2)` below `2^-54`, `x` from `32` up (`+∞` included), `+0`
from `-746` down (`-∞` included, and the underflow flag for a finite `x`); the program without the
front (`spRestFn`), called cold, for `-746 < x ≤ -32` and NaN. Each is within `2^2` ulp in
round-to-nearest (`spFront_spec`).
-/
module

public import Mathri.Special.Logistic.F64.Fn
import Mathri.Special.Logistic.Real
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.EFT
import Mathri.Real.Exp2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of `2^-54`, `32`, `-32`, `-746`, `+∞`, `-∞` and `RN(log 2)`. -/
def wF54 : Nat := 0x3c90000000000000
def wF32 : Nat := 0x4040000000000000
def wFm32 : Nat := 0xc040000000000000
def wFm746 : Nat := 0xc087500000000000
def wFinf : Nat := 0x7ff0000000000000
def wFninf : Nat := 0xfff0000000000000
def wFlog2 : Nat := 0x3fe62e42fefa39ef

/-- The model: `E`, `L` under the gate, `S` the program without the front. -/
def spFront (S E L : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if (ax - BitVec.ofNat 64 wF54).toNat < (BitVec.ofNat 64 (wF32 - wF54)).toNat then L (E x)
  else if (ux - BitVec.ofNat 64 wFm32).toNat < (BitVec.ofNat 64 (wFm746 - wFm32)).toNat then S x
  else if (BitVec.ofNat 64 wFinf).toNat < ax.toNat then S x
  else if ax.toNat < (BitVec.ofNat 64 wF54).toNat then f64w wFlog2
  else if ux.toNat < (0x8000000000000000#64).toNat then x
  else f64w 0

/-- The results outside the gate that need no kernel, in the context `[ax, ux, x]`. -/
def spTrivIR : Exp [.bv 64, .bv 64, .f64] .f64 :=
  .flag .underflow
    (.ite (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 wFm746)))
      (.word (BitVec.ofNat 64 (wFninf - wFm746)))) (.f64 1) (.f64 0))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wF54))) (.f64 wFlog2)
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (v# 2) (.f64 0)))

/-- `log1pexp` without the front, its `e^x` and `log(1 + x)` under the names of the gate's. -/
def spRestFn (E L : Fn1D) : Fn1D :=
  ⟨"log1pexp_rest", sp64NamedIR "log1pexp_exp" "log1pexp_log1p" E L⟩

/-- `spFront`, in the context `[x]`. -/
def sp64FrontIR (E L : Fn1D) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "log(1 + e^x) for 2^-54 <= |x| < 32; the other arguments have short results, but for") <|
  .note (.rem "-746 < x <= -32 and NaN.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 wF54)))
      (.word (BitVec.ofNat 64 (wF32 - wF54)))) true)
    (callF "log1pexp_log1p" L (callF "log1pexp_exp" E (v# 2)))
    (.ite (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 wFm32)))
        (.word (BitVec.ofNat 64 (wFm746 - wFm32))))
      (callF "log1pexp_rest" (spRestFn E L) (v# 2) .cold)
      (.ite (.ult (.word (BitVec.ofNat 64 wFinf)) (v# 0))
        (callF "log1pexp_rest" (spRestFn E L) (v# 2) .cold)
        spTrivIR))))

def sp64FrontFn (E L : Fn1D) (name : String) : Fn1D := ⟨name, sp64FrontIR E L⟩

theorem sp64FrontFn_run (E L : Fn1D) (name : String) :
    (sp64FrontFn E L name).run = spFront (sp64 E.run L.run) E.run L.run := by
  funext x
  unfold sp64FrontFn Fn1D.run Exp.eval
  simp only [sp64FrontIR, spTrivIR, Exp.evalP, callF_eval, spRestFn, sp64NamedFn_run, Env.get]
  unfold spFront
  simp only [decide_eq_true_eq]
  rfl

private theorem ulp_min (v : ℝ) : 1 / 2 ^ 1074 ≤ ulp v := by
  obtain ⟨c, hc, hu, -, -⟩ := ulp_spec v
  have h : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
  rw [hu]
  refine le_trans (le_of_eq ?_) h
  rw [zpow_neg, one_div, show (1074 : ℤ) = ((1074 : ℕ) : ℤ) by norm_num, zpow_natCast]

/-- `log (1 + e^x)` is within `|x|` of `log 2`. -/
private theorem near_log2 (x : ℝ) : |log1pexp x - Real.log 2| ≤ |x| := by
  have e0 := Real.exp_pos x
  have h2 : Real.log (2 * Real.exp x) = Real.log 2 + x := by
    rw [Real.log_mul (by norm_num) e0.ne', Real.log_exp]
  unfold log1pexp
  rcases le_total 0 x with h | h
  · have e1 : 1 ≤ Real.exp x := Real.one_le_exp h
    have a : Real.log 2 ≤ Real.log (1 + Real.exp x) :=
      Real.log_le_log (by norm_num) (by linarith only [e1])
    have b : Real.log (1 + Real.exp x) ≤ Real.log (2 * Real.exp x) :=
      Real.log_le_log (by positivity) (by linarith only [e1])
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith only [a])]
    linarith only [b, h2]
  · have e1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h
    have a : Real.log (1 + Real.exp x) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith only [e1])
    have b : Real.log (2 * Real.exp x) ≤ Real.log (1 + Real.exp x) :=
      Real.log_le_log (by positivity) (by linarith only [e1])
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith only [a])]
    linarith only [b, h2]

/-- Below `2^-54`, `RN(log 2)`. -/
private theorem tiny_spec {x : Binary64} (h : |val x| ≤ 1 / 2 ^ 54) :
    Fin64 (f64w wFlog2) ∧
      |val (f64w wFlog2) - log1pexp (val x)| ≤ 2 ^ (2 : ℤ) * ulp (log1pexp (val x)) := by
  obtain ⟨f, v⟩ := of_decodes (w := wFlog2) (q := 6243314768165359 / 9007199254740992)
    (by decide +kernel)
  have f' : Fin64 (f64w wFlog2) := f
  have v' : val (f64w wFlog2) = 6243314768165359 / 9007199254740992 := by
    have e : val (f64w wFlog2) = ((6243314768165359 / 9007199254740992 : ℚ) : ℝ) := v
    rw [e]; push_cast; rfl
  refine ⟨f', p2_of_rel ?_⟩
  rw [v', abs_of_pos (log1pexp_pos _)]
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have c : |(6243314768165359 / 9007199254740992 : ℝ) - Real.log 2| ≤ 1 / 2 ^ 54 := by
    obtain ⟨m1, m2⟩ := Mathri.Real.ln2_mem
    unfold Mathri.Real.ln2Lo at m1
    unfold Mathri.Real.ln2Hi at m2
    push_cast at m1 m2
    rw [abs_le]; constructor <;> linarith only [m1, m2]
  have n := near_log2 (val x)
  have t := abs_sub_le (6243314768165359 / 9007199254740992 : ℝ) (Real.log 2)
    (log1pexp (val x))
  rw [abs_sub_comm (Real.log 2)] at t
  have F : 1 / 2 ≤ log1pexp (val x) := by
    have := (abs_le.1 (n.trans h)).1
    have q : (1 : ℝ) / 2 ^ 54 ≤ 1 / 10 := by norm_num
    linarith only [this, q, l1]
  have last : (1 : ℝ) / 2 ^ 54 + 1 / 2 ^ 54 ≤ 4 / 2 ^ 53 * (1 / 2) := by norm_num
  have m := mul_le_mul_of_nonneg_left F (by positivity : (0 : ℝ) ≤ 4 / 2 ^ 53)
  linarith only [t, c, n, h, last, m]

/-- From `32` up, `x`. -/
private theorem high_spec {x : Binary64} (h : 32 ≤ val x) :
    |val x - log1pexp (val x)| ≤ 2 ^ (2 : ℤ) * ulp (log1pexp (val x)) := by
  obtain ⟨h1, h2⟩ := log1pexp_sub (val x)
  have h3 := exp_le_two_pow (x := -val x) 45 (by push_cast; linarith only [h])
  have hu := ulp_ge_pow (v := log1pexp (val x)) (E := 5) (by
    rw [abs_of_pos (log1pexp_pos _), show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
    linarith only [h, h1])
  have e : (2 : ℝ) ^ ((5 : ℤ) - 52) = 1 / 2 ^ 47 := by
    rw [show (5 : ℤ) - 52 = -((47 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [e] at hu
  have q : (1 : ℝ) / 2 ^ 45 = 2 ^ (2 : ℤ) * (1 / 2 ^ 47) := by norm_num
  have hu' := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 ^ (2 : ℤ) by positivity)
  rw [abs_of_neg (by linarith only [h1])]
  linarith only [h2, h3, q, hu']

/-- From `-746` down, `+0`. -/
private theorem low_zero {t : ℝ} (h : t ≤ -746) :
    |0 - log1pexp t| ≤ 2 ^ (2 : ℤ) * ulp (log1pexp t) := by
  have l2 := Real.log_two_lt_d9
  have h3 : Real.exp t ≤ 1 / 2 ^ 1074 := by
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 ^ 1074 by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [l2, h]
  have h1 := log1pexp_lt_exp t
  have hu := ulp_min (log1pexp t)
  rw [zero_sub, abs_neg, abs_of_pos (log1pexp_pos _)]
  have u0 : 0 ≤ ulp (log1pexp t) := le_trans (by positivity) hu
  have m : ulp (log1pexp t) ≤ 2 ^ (2 : ℤ) * ulp (log1pexp t) :=
    le_mul_of_one_le_left u0 (by norm_num)
  linarith only [h1, h3, hu, m]

theorem spFront_spec {E L : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0)
    (hL : Mathri.Log1p.Log1pSpec64 L 0) :
    Spec64 DomAll log1pexp Log1pexpEnds64 (spFront (sp64 E L) E L) 2 := by
  have S := sp64_spec hE hL
  have c54 : (BitVec.ofNat 64 wF54).toNat = wF54 := by decide
  have cg : (BitVec.ofNat 64 (wF32 - wF54)).toNat = wF32 - wF54 := by decide
  have cm : (BitVec.ofNat 64 wFm32).toNat = wFm32 := by decide
  have cs : (BitVec.ofNat 64 (wFm746 - wFm32)).toNat = wFm746 - wFm32 := by decide
  have ci : (BitVec.ofNat 64 wFinf).toNat = wFinf := by decide
  have a32 : wordAbs wF32 = 32 := by unfold wordAbs wF32; norm_num
  have a54 : wordAbs wF54 = 1 / 2 ^ 54 := by unfold wordAbs wF54; norm_num
  have a746 : wordAbs 0x4087500000000000 = 746 := by unfold wordAbs; norm_num
  -- the branches, by the word
  have key : ∀ x : Binary64, spFront (sp64 E L) E L x = sp64 E L x ∨
      (Fin64 x ∧ |val x| < 32 ∧ spFront (sp64 E L) E L x = L (E x)) ∨
      (Fin64 x ∧ |val x| ≤ 1 / 2 ^ 54 ∧ spFront (sp64 E L) E L x = f64w wFlog2) ∨
      ((Fin64 x ∧ 32 ≤ val x ∨ x = inf64) ∧ spFront (sp64 E L) E L x = x) ∨
      ((Fin64 x ∧ val x ≤ -746 ∨ x = ninf64) ∧ spFront (sp64 E L) E L x = f64w 0) := by
    intro x
    have hw := toNatBits_lt64 x
    have ux : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := word64_toNat x
    have ax : (bits64 x &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x
    unfold spFront
    simp only [BitVec.toNat_sub (x := bits64 x &&& 0x7fffffffffffffff#64),
      BitVec.toNat_sub (x := bits64 x), c54, cg, cm, cs, ci, ux, ax,
      show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    unfold wF54 wF32 wFm32 wFm746 wFinf
    split_ifs with g s n t p
    · have b : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wF32 := by unfold wF32; omega
      have fx : Fin64 x := F64.fin_of_magword (b.trans (by decide))
      have v := (word_cmp fx (c := wF32) (by decide)).1 b
      rw [a32] at v
      exact Or.inr (Or.inl ⟨fx, v, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · have b : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wF54 := by unfold wF54; omega
      have fx : Fin64 x := F64.fin_of_magword (b.trans (by decide))
      have v := (word_cmp fx (c := wF54) (by decide)).1 b
      rw [a54] at v
      exact Or.inr (Or.inr (Or.inl ⟨fx, v.le, rfl⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, rfl⟩)))
      have e : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
        Nat.mod_eq_of_lt p
      rcases (show ExecFloat.Binary.toNatBits x ≤ 0x7ff0000000000000 by omega).eq_or_lt with h | h
      · exact Or.inr (by
          have := congrArg (fun w => (ExecFloat.Binary.ofNatBits w : Binary64)) h
          rwa [ExecFloat.Binary.ofNatBits_toNatBits] at this)
      · have fx : Fin64 x := F64.fin_of_magword (by rw [e]; exact h)
        have v0 := (val_word_sign x fx).1 p
        have c := word_cmp fx (c := wF32) (by decide)
        have h32 : 32 ≤ |val x| := by
          rcases (show wF32 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 by
            unfold wF32; omega).eq_or_lt with h | h
          · have := c.2.1 h.symm; rw [a32] at this; exact this.ge
          · have := c.2.2 h; rw [a32] at this; exact this.le
        rw [abs_of_nonneg v0] at h32
        exact Or.inl ⟨fx, h32⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, rfl⟩)))
      have lo : wFm746 ≤ ExecFloat.Binary.toNatBits x := by unfold wFm746; omega
      have hi : ExecFloat.Binary.toNatBits x ≤ wFninf := by unfold wFninf; omega
      rcases hi.eq_or_lt with h | h
      · exact Or.inr (by
          have := congrArg (fun w => (ExecFloat.Binary.ofNatBits w : Binary64)) h
          rwa [ExecFloat.Binary.ofNatBits_toNatBits] at this)
      · unfold wFm746 at lo
        unfold wFninf at h
        have fx : Fin64 x := F64.fin_of_magword (by omega)
        have v0 := (val_word_sign x fx).2.1 (by omega)
        have c := word_cmp fx (c := 0x4087500000000000) (by decide)
        have h746 : 746 ≤ |val x| := by
          rcases (show 0x4087500000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 by
            omega).eq_or_lt with h | h
          · have := c.2.1 h.symm; rw [a746] at this; exact this.ge
          · have := c.2.2 h; rw [a746] at this; exact this.le
        rw [abs_of_nonpos v0] at h746
        exact Or.inl ⟨fx, by linarith only [h746]⟩
  have ni : ¬ Fin64 (inf64 : Binary64) := by unfold Fin64 inf64; decide +kernel
  have nn : ¬ Fin64 (ninf64 : Binary64) := by unfold Fin64 ninf64; decide +kernel
  obtain ⟨S1, S2, S3, S4⟩ := S
  refine ⟨fun x hx _ => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases key x with h | ⟨-, h32, h⟩ | ⟨-, h54, h⟩ | ⟨hh, h⟩ | ⟨hh, h⟩
    · rw [h]; exact S1 x hx trivial
    · rw [h]
      obtain ⟨a, b⟩ := abs_lt.1 h32
      exact spQ_ulp hE hL hx (by linarith only [a]) (by linarith only [b])
    · rw [h]; exact tiny_spec h54
    · rw [h]
      rcases hh with ⟨-, h32⟩ | e
      · exact ⟨hx, high_spec h32⟩
      · exact absurd (e ▸ hx) ni
    · rw [h]
      obtain ⟨zf, zv⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      have zv' : val (f64w 0) = 0 := by
        have e : val (f64w 0) = ((0 : ℚ) : ℝ) := zv
        rw [e, Rat.cast_zero]
      refine ⟨zf, ?_⟩
      rcases hh with ⟨-, h746⟩ | e
      · rw [zv']; exact low_zero h746
      · exact absurd (e ▸ hx) nn
  · have nf : ¬ Fin64 x := fun h => nan_not_fin hx h
    rcases key x with h | ⟨f, -⟩ | ⟨f, -⟩ | ⟨hh, h⟩ | ⟨hh, h⟩
    · rw [h]; exact S2 x hx
    · exact absurd f nf
    · exact absurd f nf
    · rcases hh with ⟨f, -⟩ | e
      · exact absurd f nf
      · exact absurd (e ▸ hx) (by unfold inf64; decide +kernel)
    · rcases hh with ⟨f, -⟩ | e
      · exact absurd f nf
      · exact absurd (e ▸ hx) (by unfold ninf64; decide +kernel)
  · rcases key inf64 with h | ⟨f, -⟩ | ⟨f, -⟩ | ⟨-, h⟩ | ⟨hh, -⟩
    · rw [h]; exact S3
    · exact absurd f ni
    · exact absurd f ni
    · exact h
    · rcases hh with ⟨f, -⟩ | e
      · exact absurd f ni
      · exact absurd e (by unfold inf64 ninf64; decide +kernel)
  · rcases key ninf64 with h | ⟨f, -⟩ | ⟨f, -⟩ | ⟨hh, -⟩ | ⟨-, h⟩
    · rw [h]; exact S4
    · exact absurd f nn
    · exact absurd f nn
    · rcases hh with ⟨f, -⟩ | e
      · exact absurd f nn
      · exact absurd e (by unfold inf64 ninf64; decide +kernel)
    · rw [h]; unfold zero64; rfl

end Mathri.Special.Logistic
