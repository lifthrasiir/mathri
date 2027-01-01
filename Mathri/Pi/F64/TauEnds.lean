/-
The binary64 `tanpi` with FMA below `2^-60` and from `2^53` on without a branch between the two, for the shell of
`Mathri.Pi.F64.RowShell`: `π·a` for `a = x`, or a zero with the sign of `x`, which is `tan(πx)` at an even integer.

* `tauEndsP0Fn`: one product by `RN(π)`, faithful.
* `tauEndsCRFn`: the products by a little less and a little more than `π` (`Mathri.Pi.tauEnd`), correctly rounded where
  they round alike.

The other arguments (and, for the second, those below `2^-901` and the undecided ones) take the program `slow`.
-/
module

public import Mathri.Pi.F64.TauEnd
public import Mathri.Pi.F64.Fn
public import Mathri.Pi.Spec
import all Mathri.Pi.F64.AnyMode.Spec
import all Mathri.Pi.F64.AnyMode.NoFma.Spec
import Mathri.Pi.F64.Spec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- The distance of the word `ax` from `lo` below `2^-60`, from the word of `2^53` elsewhere: below `tauEndsSpan`, where
`|x|` is in `[lo, 2^-60)`, or finite and at least `2^53`. One comparison, and no branch. -/
def tauEndsIn {Γ : List Ty} (lo : BitVec 64) (ax : Exp Γ .u64) : Exp Γ .u64 :=
  .isub ax (.ite (.ult ax (.word 0x3c30000000000000#64)) (.word lo) (.word 0x4340000000000000#64))

/-- The words from `2^53` to the infinities. -/
def tauEndsSpan : BitVec 64 := 0x3cb0000000000000#64

/-- `tauEndArg`, on `[ax, ux, x]`. -/
def tauEndArgIR : Exp [.u64, .u64, .f64] .f64 :=
  .ofBits64 (.ite (.ult (v# 0) (.word 0x3c30000000000000#64)) (v# 1) (.and (v# 1) (.word 0x8000000000000000#64)))

/-- The faithful ends. -/
def tauEndsP0Fn (slow : Fn1D) (sname name : String) : Fn1D := ⟨name,
  .note (.rem "Below 2^-60 tanpi(x) is pi*x to the required accuracy; from 2^53 on x is an even integer: a zero with") <|
  .note (.rem "its sign. The rest is left to the general program.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "a" tauEndArgIR <|
  .let_ "y" (.mul64 (v# 0) (.f64 wPI)) <|
  .ite (.expect (.ult (tauEndsIn 0#64 (v# 2)) (.word tauEndsSpan)) true) (.flag .underflow (v# 0) (v# 0))
    (.call (ps := [.f64]) (params := ["x"]) sname .cold slow.body (.tcons (v# 4) .tnil))⟩

/-- The correctly rounded ends. -/
def tauEndsCRFn (slow : Fn1D) (sname name : String) : Fn1D := ⟨name,
  .note (.rem "Below 2^-60 tan(pi*x) rounds as pi*x: lb and ub are the products by a little less and a little more") <|
  .note (.rem "than pi, each rounded once. From 2^53 on x is an even integer: a zero with its sign. The rest, and the") <|
  .note (.rem "products that differ, are left to the general program.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "a" tauEndArgIR <|
  .let_ "lb" (.fma64 (v# 0) (.f64 wAnPIh) (.mul64 (v# 0) (.f64 wTauLo))) <|
  .let_ "ub" (.fma64 (v# 1) (.f64 wAnPIh) (.mul64 (v# 1) (.f64 wTauHi))) <|
  .ite (.expect (.ult (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (tauEndsIn wTauScaled (v# 3))
      (.word 0xffffffffffffffff#64)) (.word tauEndsSpan)) true)
    (v# 1) (.call (ps := [.f64]) (params := ["x"]) sname .cold slow.body (.tcons (v# 5) .tnil))⟩

/-! ## The values -/

/-- The value of `tauEndsIn`. -/
private def tauEndsB (lo : BitVec 64) (x : Binary64) : BitVec 64 :=
  piAx x - (if (piAx x).toNat < (0x3c30000000000000#64).toNat then lo else 0x4340000000000000#64)

private theorem tauEndsB_iff (lo : BitVec 64) (hlo : lo.toNat ≤ (0x3c30000000000000#64).toNat) (x : Binary64) :
    (tauEndsB lo x).toNat < tauEndsSpan.toNat ↔
      (¬ alt64Cond lo x ∧ alt64Cond wAnPiTiny x) ∨ (¬ alt64Cond wPiNfAll x ∧ Fin64 x) := by
  have hw := toNatBits_lt64 x
  have hax : (piAx x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat _
  have hf : Fin64 x ↔ (piAx x).toNat < (0x7ff0000000000000#64).toNat := by
    refine (fin_iff_word64 x).trans ?_
    rw [hax, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]; omega
  have c1 : ∀ b : BitVec 64, alt64Cond b x ↔ (piAx x).toNat < b.toNat := fun b => Iff.rfl
  unfold tauEndsB
  rw [hf, c1, c1, c1, not_lt, not_lt, show wAnPiTiny = 0x3c30000000000000#64 from rfl,
    show wPiNfAll = 0x4340000000000000#64 from rfl]
  have l1 := lo.isLt
  have l2 : (piAx x).toNat < 2 ^ 63 := by rw [hax]; omega
  rw [show (0x3c30000000000000#64).toNat = 0x3c30000000000000 from rfl] at hlo ⊢
  rw [show (0x4340000000000000#64).toNat = 0x4340000000000000 from rfl,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl,
    show tauEndsSpan.toNat = 0x3cb0000000000000 from rfl, BitVec.toNat_sub]
  by_cases h : (piAx x).toNat < 0x3c30000000000000
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h, show (0x4340000000000000#64).toNat = 0x4340000000000000 from rfl]; omega

private theorem tauEndsIn_eval {Γ : List Ty} (lo : BitVec 64) (e : Exp Γ .u64) (ρ : Env Γ) (x : Binary64)
    (he : e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = piAx x) :
    (tauEndsIn lo e).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = tauEndsB lo x := by
  simp only [tauEndsIn, Exp.evalP, he, decide_eq_true_eq, tauEndsB]

private theorem tauEndArgIR_eval (x : Binary64) :
    tauEndArgIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (piAx x) (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) = tauEndArg x := by
  simp only [tauEndArgIR, Exp.evalP, Env.get, tauEndArg, decide_eq_true_eq]
  rfl

/-- The context of both: the words of `x`, then the argument of the products. -/
private theorem tauEnds_let (t1 : String) (t2 : String) (t3 : String) (body : Exp [.f64, .u64, .u64, .f64] .f64)
    (x : Binary64) :
    (Exp.let_ t1 (.bits64 (v# 0)) <| .let_ t2 (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
      .let_ t3 tauEndArgIR body).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
    body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (tauEndArg x) (.cons (piAx x)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) := by
  rw [← tauEndArgIR_eval x]
  rfl

private theorem tauEndsP0_run (slow : Fn1D) (sname name : String) (x : Binary64) :
    (tauEndsP0Fn slow sname name).run x =
      if (tauEndsB 0#64 x).toNat < tauEndsSpan.toNat then tauEndArg x * ExecFloat.Binary.ofNatBits wPI else slow.run x := by
  unfold Fn1D.run Exp.eval tauEndsP0Fn
  rw [Exp.evalP, Exp.evalP]
  refine (tauEnds_let _ _ _ _ x).trans ?_
  simp only [Exp.evalP, Env.get]
  rw [tauEndsIn_eval 0#64 (v# 2) _ x rfl]
  simp only [decide_eq_true_eq]
  rfl

private theorem tauEndsCR_run (slow : Fn1D) (sname name : String) (x : Binary64) :
    (tauEndsCRFn slow sname name).run x =
      if (if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd .nearest wTauLo (tauEndArg x))) =
            BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd .nearest wTauHi (tauEndArg x)))
          then tauEndsB wTauScaled x else 0xffffffffffffffff#64).toNat < tauEndsSpan.toNat then
        tauProd .nearest wTauLo (tauEndArg x) else slow.run x := by
  unfold Fn1D.run Exp.eval tauEndsCRFn
  rw [Exp.evalP, Exp.evalP, Exp.evalP]
  refine (tauEnds_let _ _ _ _ x).trans ?_
  simp only [Exp.evalP, Env.get]
  rw [tauEndsIn_eval wTauScaled (v# 3) _ x rfl]
  simp only [decide_eq_true_eq]
  rfl

private theorem tauEndArg_tiny {x : Binary64} (h : alt64Cond wAnPiTiny x) : tauEndArg x = x := by
  unfold tauEndArg
  rw [ite_eq_left h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]

/-- At an even integer from `2^53` on, a zero with the sign of `x` is what the promise asks. -/
private theorem tauEnds_even {p : Option ℤ} {f : Binary64 → Binary64} {x : Binary64} (hx : Fin64 x)
    (h : ¬ alt64Cond wPiNfAll x) (hf : ExecFloat.Binary.toNatBits (f x) = zeroOf64 x) :
    ((∀ n : ℤ, 2 * val x ≠ n) → Acc64 p (f x) (Real.tan (Real.pi * val x))) ∧
      (∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (f x) =
        (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
      (∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (f x) =
        0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) := by
  obtain ⟨j, hj⟩ := pnf_even hx h
  refine ⟨fun h => absurd (show 2 * val x = ((4 * j : ℤ) : ℝ) by rw [hj]; push_cast; ring) (h _),
    fun n hn => ?_, fun n hn => absurd hn (pnf_not_half hj n)⟩
  have en : n = 2 * j := by
    have : (n : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast; exact hn.symm.trans hj
    exact_mod_cast this
  rw [hf, en, Int.natAbs_mul]
  unfold zeroOf64
  have := toNatBits_lt64 x
  rw [show Int.natAbs 2 = 2 from rfl]
  omega

private theorem tauEndArg_even {x : Binary64} (h : ¬ alt64Cond wPiNfAll x) :
    tauEndArg x = ExecFloat.Binary.ofNatBits (zeroOf64 x) := by
  have h1 : ¬ alt64Cond wAnPiTiny x := fun c => h (lt_trans c (show wAnPiTiny.toNat < wPiNfAll.toNat by decide +kernel))
  unfold tauEndArg
  rw [ite_eq_right h1, pnf_zeroW]

private theorem tauTiny_not_half {x : Binary64} (hs : |val x| < 1 / 2 ^ 60) (n : ℤ) : val x ≠ n + 1 / 2 := by
  intro hn
  have h1 : |((2 * n + 1 : ℤ) : ℝ)| < 1 := by
    have e : ((2 * n + 1 : ℤ) : ℝ) = 2 * val x := by rw [hn]; push_cast; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hs]
  have : |2 * n + 1| < 1 := by exact_mod_cast h1
  have := Int.abs_lt_one_iff.1 this
  omega

/-- **The faithful ends keep the promise of `slow`.** -/
theorem tauEndsP0Fn_spec {slow : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hs : PiSpec64 .tan slow.run (some p))
    (sname name : String) : PiSpec64 .tan (tauEndsP0Fn slow sname name).run (some p) := by
  have big : ∀ x : Binary64, Fin64 x → ¬ alt64Cond wPiNfAll x →
      ExecFloat.Binary.toNatBits (tauEndArg x * ExecFloat.Binary.ofNatBits wPI) = zeroOf64 x := by
    intro x hx h
    rw [tauEndArg_even h]
    have hw := toNatBits_lt64 x
    unfold zeroOf64
    rcases (show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 ∨ ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega) with c | c <;>
      rw [c] <;> decide +kernel
  have key : ∀ x, (tauEndsP0Fn slow sname name).run x = slow.run x ∨
      (Fin64 x ∧ ¬ alt64Cond wPiNfAll x ∧ ExecFloat.Binary.toNatBits ((tauEndsP0Fn slow sname name).run x) = zeroOf64 x) ∨
      (Fin64 x ∧ |val x| < 1 / 2 ^ 60 ∧ (tauEndsP0Fn slow sname name).run x = ppTiny .tan x) := by
    intro x
    rw [tauEndsP0_run]
    split_ifs with h
    swap
    · exact .inl rfl
    right
    rw [tauEndsB_iff _ (by decide)] at h
    rcases h with ⟨-, h⟩ | ⟨h, hx⟩
    · have hx : Fin64 x := by
        unfold alt64Cond at h
        rw [word64_abs_toNat, show wAnPiTiny.toNat = 963 * 2 ^ 52 from rfl] at h
        have hw := toNatBits_lt64 x
        exact (fin_iff_word64 x).2 (by omega)
      exact .inr ⟨hx, (piTiny_cond hx).1 h, by rw [tauEndArg_tiny h]; rfl⟩
    · exact .inl ⟨hx, h, big x hx h⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;>
    rcases key x with h | ⟨fx, big', h⟩ | ⟨fx, hs, h⟩
  · rw [h]; exact h1 x hx hn
  · exact (tauEnds_even fx big' h).1 hn
  · obtain ⟨f, e⟩ := tiny_mulpi hx hs (rel110_100 (tiny_tan hs))
    rw [h]
    exact ⟨f, e.trans (le_mul_of_one_le_left ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _))
      (one_le_zpow₀ (by norm_num) hp))⟩
  · rw [h]; exact h2 x hx n hn
  · exact (tauEnds_even (p := some p) fx big' h).2.1 n hn
  · obtain ⟨n0, x0⟩ := pi_int_zero hs hn
    have hw := toNatBits_lt64 x
    rw [h]
    refine (tiny_zero_word hx x0).trans ?_
    rw [n0, Int.natAbs_zero, add_zero]
    omega
  · rw [h]; exact h3 x hx n hn
  · exact (tauEnds_even (p := some p) fx big' h).2.2 n hn
  · exact absurd hn (tauTiny_not_half hs n)
  · rw [h]; exact h4 x hx
  · exact absurd fx hx
  · exact absurd fx hx

/-- **The correctly rounded ends keep the promise of `slow`.** -/
theorem tauEndsCRFn_spec {slow : Fn1D} (hs : PiSpec64 .tan slow.run none) (sname name : String) :
    PiSpec64 .tan (tauEndsCRFn slow sname name).run none := by
  have key : ∀ x, (tauEndsCRFn slow sname name).run x = slow.run x ∨
      (Fin64 x ∧ ¬ alt64Cond wPiNfAll x ∧ ExecFloat.Binary.toNatBits ((tauEndsCRFn slow sname name).run x) = zeroOf64 x) ∨
      (Fin64 x ∧ |val x| < 1 / 2 ^ 60 ∧ 1 / 2 ^ 901 ≤ |val x| ∧
        Acc64 none ((tauEndsCRFn slow sname name).run x) (Real.tan (Real.pi * val x))) := by
    intro x
    rw [tauEndsCR_run]
    by_cases heq : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd .nearest wTauLo (tauEndArg x))) =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd .nearest wTauHi (tauEndArg x)))
    swap
    · rw [ite_eq_right heq, ite_eq_right (by decide)]; exact .inl rfl
    rw [ite_eq_left heq]
    split_ifs with h
    swap
    · exact .inl rfl
    right
    rw [tauEndsB_iff _ (by decide)] at h
    have hend : tauEnd .nearest (tauEndArg x) = tauProd .nearest wTauLo (tauEndArg x) := by
      unfold tauEnd; exact ite_eq_left heq
    rw [← hend]
    rcases h with ⟨h2, h⟩ | ⟨h, hx⟩
    · have hx : Fin64 x := by
        unfold alt64Cond at h
        rw [word64_abs_toNat, show wAnPiTiny.toNat = 963 * 2 ^ 52 from rfl] at h
        have hw := toNatBits_lt64 x
        exact (fin_iff_word64 x).2 (by omega)
      have hlo := (pi_lt_word hx (b := wTauScaled) (T := 122) (by norm_num) (by norm_num) rfl).2 h2
      rw [show ((122 : ℕ) : ℤ) - 1023 = -((901 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div] at hlo
      have hhi := (piTiny_cond hx).1 h
      refine .inr ⟨hx, hhi, hlo, ?_⟩
      rw [tauEndArg_tiny h]
      have e0 : tauEnd .nearest x = tauProd .nearest wTauLo x := by rw [tauEndArg_tiny h] at hend; exact hend
      obtain ⟨f, v⟩ := tauEnd_val (m := .nearest) hx hlo hhi (by rw [tauEndArg_tiny h] at heq; exact heq)
      rw [e0]
      exact ⟨f, v⟩
    · refine .inl ⟨hx, h, ?_⟩
      rw [tauEndArg_even h]
      have hw := toNatBits_lt64 x
      obtain ⟨z0, z1⟩ := tauEnd_zero .nearest
      unfold zeroOf64
      rcases (show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 ∨ ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega) with c | c
      · rw [c, Nat.zero_mul, z0]; exact toNatBits_ofNatBits64 0 (by norm_num)
      · rw [c, Nat.one_mul, z1]; exact toNatBits_ofNatBits64 (2 ^ 63) (by norm_num)
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;>
    rcases key x with h | ⟨fx, big', h⟩ | ⟨fx, hs, hlo, h⟩
  · rw [h]; exact h1 x hx hn
  · exact (tauEnds_even fx big' h).1 hn
  · exact h
  · rw [h]; exact h2 x hx n hn
  · exact (tauEnds_even (p := none) fx big' h).2.1 n hn
  · obtain ⟨-, x0⟩ := pi_int_zero hs hn
    rw [x0, abs_zero] at hlo
    exact absurd hlo (not_le.2 (by positivity))
  · rw [h]; exact h3 x hx n hn
  · exact (tauEnds_even (p := none) fx big' h).2.2 n hn
  · exact absurd hn (tauTiny_not_half hs n)
  · rw [h]; exact h4 x hx
  · exact absurd fx hx
  · exact absurd fx hx

end Mathri.Pi
