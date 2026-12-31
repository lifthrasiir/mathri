/-
The binary64 programs of `erf⁻¹`, `erfc⁻¹` and `Φ⁻¹` on the table (`Mathri.Special.Erfinv.F64.Row.Fn`): the table on
the normal arguments of the domain, elsewhere (the subnormals, zeros, ends and NaN) the programs of every rounding
mode (`Mathri.Special.Erfinv.F64.AnyMode.Prog`), out of line. Each keeps its promise as those do
(`erfP_spec`, `erfcP_spec`).
-/
module

public import Mathri.Special.Erfinv.F64.Row.Spec
public import Mathri.Special.Erfinv.F64.Row.Data
public import Mathri.Special.Erfinv.F64.AnyMode.Prog
public import Mathri.Special.Erfinv.F64.AnyMode.Spec
public import Mathri.Special.Erfcinv.Spec
import Mathri.Special.Erfinv.F64.Row.Cert
import Mathri.Special.Erfinv.F64.Tail
import Mathri.F64.Class
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Erfinv.F64.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.Erfinv.F64.AnyMode (anyInv anyCinv wHalfPi wTiny inv_run inv_spec cinv_spec)
open Mathri.Special.Erfcinv (ErfcinvSpec64)

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `erf⁻¹`: `x·√π/2` below `2^-27`, out of line from `1` on. -/
def erfP (nf : Bool) : Exp [.f64] .f64 :=
  .let_ "a" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "2^-27 <= |x| < 1; u = 1 - |x| is exact from 1/2 on, and not used below.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word wTiny)) (.word 0x01b0000000000000#64)) true)
    (kerIR nf Data.T Data.H (.sub64 (.f64 wOne64) (.ofBits64 (v# 0))) (v# 1)) <|
  .ite (.ult (v# 0) (.word wTiny)) (.mul64 (v# 1) (.f64 wHalfPi))
    (.call (ps := [.f64]) (params := ["x"]) "erfinv_rest" .cold anyInv.body (.tcons (v# 1) .tnil))

/-- The smaller of `x` and `2 - x`. -/
def sideIR (nm : String) {Γ : List Ty} (body : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: Γ) .f64 :=
  .let_ (nm ++ "2") (.sub64 (.f64 0x4000000000000000) (v# 0)) <|
  .let_ "u" (.ite (.ult (.bits64 (v# 1)) (.word 0x3ff0000000000000#64)) (v# 1) (v# 0)) body

/-- `erfc⁻¹`. -/
def erfcP (nf : Bool) : Exp [.f64] .f64 :=
  .note (.rem "2^-1022 <= x < 2; u = min(x, 2 - x), z = 1 - x.") <|
  .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word 0x0010000000000000#64)) (.word 0x3ff0000000000000#64)) true)
    (sideIR "x" (kerIR nf Data.T Data.H (v# 0) (.sub64 (.f64 wOne64) (v# 2))))
    (.call (ps := [.f64]) (params := ["x"]) "erfcinv_rest" .cold anyCinv.body (.tcons (v# 0) .tnil))

/-! ## The table on its data -/

theorem rows : Rows Data.T Data.H := Cert.rows

/-- `z = +0`: the kernel gives `+0`. -/
theorem ker_zero (nf : Bool) {x : Binary64} (h : isTail x = false) : kerF nf Data.T Data.H x (d64 0) = d64 0 := by
  unfold kerF
  rw [h]
  simp only [Bool.false_eq_true, ite_false]
  cases nf <;> apply Configured.Family.toModel_injective <;> decide +kernel

/-! ## The domains -/

/-- A word in `[a, a + n)`, both ends normal and positive. -/
theorem dom_val {x : Binary64} {a n : ℕ} (ha : 2 ^ 52 ≤ a) (hn : a + n ≤ 0x7ff0000000000000)
    (h : (bits64 x - BitVec.ofNat 64 a).toNat < n) :
    Fin64 x ∧ wordAbs a ≤ val x ∧ val x < wordAbs (a + n) := by
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, show (bits64 x).toNat = ExecFloat.Binary.toNatBits x from sp64_bits x, BitVec.toNat_ofNat] at h
  have h1 : a ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < a + n := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt (by omega)
  have hp : |val x| = val x := abs_of_nonneg ((val_word_sign x hf).1 (by omega))
  have l := word_ge hf ha (by omega)
  have r := (word_cmp hf (c := a + n) (by omega)).1 (by omega)
  rw [hp] at l r
  exact ⟨hf, l, r⟩

/-- The table's part of `erf⁻¹`. -/
def erfDom (x : Binary64) : Prop := (absW x - wTiny).toNat < 0x01b0000000000000
instance (x : Binary64) : Decidable (erfDom x) := by unfold erfDom; infer_instance

theorem erfDom_val {x : Binary64} (h : erfDom x) : Fin64 x ∧ 1 / 2 ^ 27 ≤ |val x| ∧ |val x| < 1 := by
  unfold erfDom at h
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, sp64_absW, show wTiny.toNat = 0x3e40000000000000 from rfl] at h
  have h1 : 0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have l := word_ge hf (c := 0x3e40000000000000) (by norm_num) (by omega)
  have r := (word_cmp hf (c := 0x3ff0000000000000) (by norm_num)).1 h1.2
  rw [show wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 by unfold wordAbs; norm_num] at l
  rw [show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num] at r
  exact ⟨hf, l, r⟩

/-- That of `erfc⁻¹` (`n = 0x3ff0…`) and of `Φ⁻¹` (`n = 0x3fe0…`). -/
def posDom (n : ℕ) (x : Binary64) : Prop := (bits64 x - 0x0010000000000000#64).toNat < n
instance (n : ℕ) (x : Binary64) : Decidable (posDom n x) := by unfold posDom; infer_instance

theorem posDom_val {n : ℕ} (hn : n ≤ 0x7fe0000000000000) {x : Binary64} (h : posDom n x) :
    Fin64 x ∧ 2 ^ (-1022 : ℤ) ≤ val x ∧ val x < wordAbs (2 ^ 52 + n) := by
  obtain ⟨a, b, c⟩ := dom_val (a := 2 ^ 52) le_rfl (by omega) h
  rw [show wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) by unfold wordAbs; norm_num] at b
  exact ⟨a, b, c⟩

/-! ## The programs on them -/

/-- The call of a program of one argument. -/
theorem rest_eval (f : Fn1D) (nm : String) (x : Binary64) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ)
    (h : a.evalP pool ρ = x) :
    (Exp.call (ps := [.f64]) (params := ["x"]) nm .cold f.body (.tcons a .tnil) : Exp Γ .f64).evalP pool ρ = f.run x := by
  rw [← h]; rfl

private theorem erfP_eval (nf : Bool) (x : Binary64) : (erfP nf).evalP pool (.cons x .nil) =
    if erfDom x then erfR nf Data.T Data.H x
    else if (absW x).toNat < 0x3e40000000000000 then x * f64w wHalfPi else anyInv.run x := by
  have hr := rest_eval anyInv "erfinv_rest" x (v# 1 : Exp [.u64, .f64] .f64) (.cons (absW x) (.cons x .nil)) rfl
  have hk := kerIR_eval nf Data.T Data.H (.sub64 (.f64 wOne64) (.ofBits64 (v# 0)) : Exp [.u64, .f64] .f64) (v# 1)
    (.cons (absW x) (.cons x .nil))
  unfold erfP erfDom
  generalize (Exp.call (ps := [.f64]) (params := ["x"]) "erfinv_rest" .cold anyInv.body (.tcons (v# 1) .tnil) :
    Exp [.u64, .f64] .f64) = R at *
  generalize kerIR nf Data.T Data.H (.sub64 (.f64 wOne64) (.ofBits64 (v# 0)) : Exp [.u64, .f64] .f64) (v# 1) = K at *
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  change (if (absW x - wTiny).toNat < 0x01b0000000000000 then K.evalP pool (.cons (absW x) (.cons x .nil))
    else if (absW x).toNat < 0x3e40000000000000 then x * f64w wHalfPi
      else R.evalP pool (.cons (absW x) (.cons x .nil))) = _
  rw [hr, hk]; rfl

theorem erfP_run (nf : Bool) (nm : String) (x : Binary64) : (⟨nm, erfP nf⟩ : Fn1D).run x =
    if erfDom x then erfR nf Data.T Data.H x else anyInv.run x := by
  refine (erfP_eval nf x).trans ?_
  split_ifs with h1 h2
  · rfl
  · rw [sp64_absW] at h2
    rw [← Fn1D.runM_nearest, inv_run, ite_eq_left (by omega), ite_eq_left h2]
    rfl
  · rfl

theorem erfcP_run (nf : Bool) (nm : String) (x : Binary64) : (⟨nm, erfcP nf⟩ : Fn1D).run x =
    if posDom 0x3ff0000000000000 x then erfcR nf Data.T Data.H x else anyCinv.run x := by
  change (erfcP nf).evalP pool (.cons x .nil) = _
  have hr := rest_eval anyCinv "erfcinv_rest" x (v# 0 : Exp [.f64] .f64) (.cons x .nil) rfl
  have hk := kerIR_eval nf Data.T Data.H (v# 0 : Exp [.f64, .f64, .f64] .f64) (.sub64 (.f64 wOne64) (v# 2))
    (.cons (side x) (.cons (f64w 0x4000000000000000 - x) (.cons x .nil)))
  unfold erfcP sideIR posDom
  generalize (Exp.call (ps := [.f64]) (params := ["x"]) "erfcinv_rest" .cold anyCinv.body (.tcons (v# 0) .tnil) :
    Exp [.f64] .f64) = R at *
  generalize kerIR nf Data.T Data.H (v# 0 : Exp [.f64, .f64, .f64] .f64) (.sub64 (.f64 wOne64) (v# 2)) = K at *
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  change (if (bits64 x - 0x0010000000000000#64).toNat < 0x3ff0000000000000 then
    K.evalP pool (.cons (side x) (.cons (f64w 0x4000000000000000 - x) (.cons x .nil)))
      else R.evalP pool (.cons x .nil)) = _
  rw [hr, hk]; rfl

/-- `3.25·u` relatively is within 4 ulp. -/
theorem close_row {z y : ℝ} (h : |z - y| ≤ 13 / 4 * u * |y|) : |z - y| ≤ 2 ^ (2 : ℤ) * ulp y :=
  close_tail (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (abs_nonneg _)))

theorem erfP_spec (nf : Bool) (nm : String) : ErfinvSpec64 (⟨nm, erfP nf⟩ : Fn1D).run 2 := by
  have h := inv_spec .nearest
  rw [show anyInv.runM .nearest = anyInv.run from funext fun x => Fn1D.runM_nearest _ x] at h
  obtain ⟨hc, h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hd : ∀ x, ¬ erfDom x → (⟨nm, erfP nf⟩ : Fn1D).run x = anyInv.run x := fun x k => by
    rw [erfP_run, ite_eq_right k]
  have lo : (0 : ℝ) < 1 / 2 ^ 27 := by positivity
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_,
    fun x hx => ?_⟩
  · by_cases k : erfDom x
    · rw [erfP_run, ite_eq_left k]
      obtain ⟨f, e⟩ := erfR_spec rows nf fx (le_trans (by norm_num) (erfDom_val k).2.1) hx
      exact ⟨f, close_row e⟩
    · rw [hd x k]; exact hc x fx hx
  · rw [hd x fun k => by have := (erfDom_val k).2.1; rw [hx, abs_zero] at this; linarith only [this, lo]]
    exact h0 x fx hx
  · rw [hd x fun k => by have := (erfDom_val k).2.2; rw [hx, abs_one] at this; exact lt_irrefl _ this]
    exact h1 x fx hx
  · rw [hd x fun k => by have := (erfDom_val k).2.2; rw [hx, abs_neg, abs_one] at this; exact lt_irrefl _ this]
    exact h2 x fx hx
  · rw [hd x fun k => lt_asymm (erfDom_val k).2.2 hx]; exact h3 x fx hx
  · rw [hd _ fun k => absurd (erfDom_val k).1 (by decide)]; exact h4
  · rw [hd _ fun k => absurd (erfDom_val k).1 (by decide)]; exact h5
  · rw [hd x fun k => nan_not_fin hx (erfDom_val k).1]; exact h6 x hx

theorem erfcP_spec (nf : Bool) (nm : String) : ErfcinvSpec64 (⟨nm, erfcP nf⟩ : Fn1D).run 2 := by
  have h := cinv_spec .nearest
  rw [show anyCinv.runM .nearest = anyCinv.run from funext fun x => Fn1D.runM_nearest _ x] at h
  obtain ⟨hc, h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hv : ∀ {x}, posDom 0x3ff0000000000000 x → Fin64 x ∧ 2 ^ (-1022 : ℤ) ≤ val x ∧ val x < 2 := fun k => by
    have := posDom_val (by norm_num) k
    rwa [show wordAbs (2 ^ 52 + 0x3ff0000000000000) = 2 by unfold wordAbs; norm_num] at this
  have hd : ∀ x, ¬ posDom 0x3ff0000000000000 x → (⟨nm, erfcP nf⟩ : Fn1D).run x = anyCinv.run x := fun x k => by
    rw [erfcP_run, ite_eq_right k]
  have lo := two_zpow_pos (-1022)
  refine ⟨fun x fx hx hx2 => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_,
    fun x hx => ?_⟩
  · by_cases k : posDom 0x3ff0000000000000 x
    · rw [erfcP_run, ite_eq_left k]
      obtain ⟨f, e⟩ := erfcR_spec rows nf fx (hv k).2.1 hx2
      exact ⟨f, close_row e⟩
    · rw [hd x k]; exact hc x fx hx hx2
  · by_cases k : posDom 0x3ff0000000000000 x
    · rw [erfcP_run, ite_eq_left k, eq_one fx hx]
      unfold erfcR
      rw [show f64w wOne64 - f64w wOne64 = d64 0 by apply Configured.Family.toModel_injective; decide +kernel]
      exact ker_zero nf (by decide +kernel)
    · rw [hd x k]; exact h0 x fx hx
  · rw [hd x fun k => by have := (hv k).2.1; rw [hx] at this; exact absurd lo (not_lt.2 this)]
    exact h1 x fx hx
  · rw [hd x fun k => by have := (hv k).2.2; rw [hx] at this; exact lt_irrefl _ this]
    exact h2 x fx hx
  · rw [hd x fun k => by
      obtain ⟨-, a, b⟩ := hv k
      rcases hx with hx | hx
      · exact lt_asymm hx (lo.trans_le a)
      · exact lt_asymm hx b]
    exact h3 x fx hx
  · rw [hd _ fun k => absurd (hv k).1 (by decide)]; exact h4
  · rw [hd _ fun k => absurd (hv k).1 (by decide)]; exact h5
  · rw [hd x fun k => nan_not_fin hx (hv k).1]; exact h6 x hx

end Mathri.Special.Erfinv.F64.Row
