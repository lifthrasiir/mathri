/-
The binary64 `tgamma` in front of a slower program `g` of the same promise (docs/tgamma.md), to
nearest: on `-1.59 < x < 2.4` away from the poles the quick kernel (`Mathri.Tgamma.F64.Quick`), and
`g` elsewhere and where the test of `_cr` or `_in` fails.

* `tgQCrFn`, `tgQCr_spec`: `RN(Γ(x))` for a `g` that is;
* `tgQInFn`, `tgQIn_spec`: a strict enclosure;
* `tgQP0Fn`, `tgQP0_spec`: within an ulp, no axiom of its own.
-/
module

public import Mathri.Tgamma.F64.QuickIR
public import Mathri.Tgamma.Spec
public import Mathri.Lgamma.F64.QuickEnd
import Mathri.F64.TwoSum
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- The end of `_cr`: `e = |q|·E_i` and the test. -/
def tgQCrEnd (T : List (BitVec 64)) (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ .f64) :
    Exp TgQCtx .f64 :=
  .note (.rem "\nRounding test: q + (o - e) and q + (o + e) are the same binary64.") <|
  .let_ "e" (.mul64 (absD (v# 1)) (rowIR T (v# 5) 13)) <|
    qCrIR .zero (.succ .zero) (.succ (.succ .zero)) (slow _ (v# 15))

/-- The end of `_in`: the neighbour test with the word of the row. -/
def tgQInEnd (T : List (BitVec 64))
    (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])) :
    Exp TgQCtx (.tup [.f64, .f64]) :=
  .note (.rem "\nThe ends: w is half the unit of q's binade less the error, from the word K of the cell.") <|
  .let_ "K" (.table "" T (.iadd (v# 5) (.word (BitVec.ofNat 32 14)))) <|
    nbrABxIR .zero (.succ (.succ .zero)) (.succ .zero) (slow _ (v# 17))

/-- `_cr` in front of `g`, the cold function `cold`. -/
def tgQCrFn (nf : Bool) (T : List (BitVec 64)) (g : Fn1D) (wide cold name : String) : Fn1D :=
  ⟨name, tgQShellIR nf T (tgQCrEnd T fun _ y => g.cold cold y) fun _ y => wideIR g wide y⟩

/-- `_in` in front of `g`. -/
def tgQInFn (nf : Bool) (T : List (BitVec 64)) (g : Fn1DI) (wide cold name : String) : Fn1DI :=
  ⟨name, tgQShellIR nf T (tgQInEnd T fun _ y => g.cold cold y) fun _ y => wideInIR g wide y⟩

/-- `_p0` in front of `g`, the function `wide`. -/
def tgQP0Fn (nf : Bool) (T : List (BitVec 64)) (g : Fn1D) (wide name : String) : Fn1D :=
  ⟨name, tgQShellIR nf T (.add64 (v# 1) (v# 0)) fun _ y => wideIR g wide y⟩

/-! ## Their values -/

/-- The error bound of `_cr`'s test. -/
def tgQE (nf : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.abs (tgQK nf T x).1 * fw (tgQW T 13 x)

theorem tgQCr_run (nf : Bool) (T : List (BitVec 64)) (g : Fn1D) (wide cold name : String)
    (x : Binary64) : (tgQCrFn nf T g wide cold name).run x =
      if tgQDom x ∧ qTest (tgQK nf T x).1 (tgQK nf T x).2 (tgQE nf T x) then
        (tgQK nf T x).1 + ((tgQK nf T x).2 - tgQE nf T x) else g.run x := by
  have h := tgQShellIR_eval nf T (tgQCrEnd T fun _ y => g.cold cold y)
    (fun _ y => wideIR g wide y) (fun w => ExecFloat.Binary.ofNatBits w) x
    (if qTest (tgQK nf T x).1 (tgQK nf T x).2 (tgQE nf T x) then
      (tgQK nf T x).1 + ((tgQK nf T x).2 - tgQE nf T x) else g.run x) (g.run x)
    (fun Γ y ρ hy => by rw [wideIR_eval, hy])
    (fun ρ h0 h1 h4 h13 => by
      have hE : (Exp.mul64 (absD (v# 1)) (rowIR T (v# 5) 13)).evalP
          (fun w => ExecFloat.Binary.ofNatBits w) ρ = tgQE nf T x := by
        rw [ev_mul, absD_eval, ev_var, h1,
          rowIR_eval T _ (tgQR x) 13 (L := 16) (by norm_num) _ ρ (by rw [ev_var]; exact h4)]
        rfl
      unfold tgQCrEnd
      rw [ev_note, ev_let, hE, qCrIR_eval (z := g.run x) _ _ _ _ _ _ (fun a => by
        rw [Fn1D.cold_eval, ev_var]
        simp only [getS]
        rw [h13])]
      simp only [getS, get0, h0, h1])
  refine (show (tgQCrFn nf T g wide cold name).run x = _ from h).trans ?_
  by_cases hd : tgQDom x
  · simp only [hd, true_and, ite_true]
  · simp only [hd, false_and, ite_false]

theorem tgQIn_run (nf : Bool) (T : List (BitVec 64)) (g : Fn1DI) (wide cold name : String)
    (x : Binary64) : (tgQInFn nf T g wide cold name).run x =
      if tgQDom x then nbrSelS (nbrAB (BitVec.ofNat 64 (tgQW T 14 x)) (tgQK nf T x).1
        (tgQK nf T x).1 (tgQK nf T x).2) (g.run x) else g.run x := by
  set p := nbrSelS (nbrAB (BitVec.ofNat 64 (tgQW T 14 x)) (tgQK nf T x).1
        (tgQK nf T x).1 (tgQK nf T x).2) (g.run x) with hp
  have h := tgQShellIR_eval nf T (tgQInEnd T fun _ y => g.cold cold y)
    (fun _ y => wideInIR g wide y) (fun w => ExecFloat.Binary.ofNatBits w) x
    ((p.1, p.2, ()) : Ty.denote (.tup [.f64, .f64])) ((g.run x).1, (g.run x).2, ())
    (fun Γ y ρ hy => by rw [wideInIR_eval, hy])
    (fun ρ h0 h1 h4 h13 => by
      have hK : (Exp.table "" T (.iadd (v# 5) (.word (BitVec.ofNat 32 14)))).evalP
          (fun w => ExecFloat.Binary.ofNatBits w) ρ = BitVec.ofNat 64 (tgQW T 14 x) := by
        unfold tgQW
        rw [ev_table, ev_iadd, ev_var, ev_word, h4, row16_getD T (tgQR x) (by norm_num : 14 < 16),
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      unfold tgQInEnd
      rw [ev_note, ev_let, hK, nbrABxIR_eval (z := g.run x) _ _ _ _ (fun a b c => by
        rw [Fn1DI.cold_eval, ev_var]
        simp only [getS]
        rw [h13])]
      simp only [getS, get0, h0, h1]
      rfl)
  have h' : (tgQInFn nf T g wide cold name).run x =
      ((if tgQDom x then ((p.1, p.2, ()) : Ty.denote (.tup [.f64, .f64]))
          else ((g.run x).1, (g.run x).2, ())).1,
        (if tgQDom x then ((p.1, p.2, ()) : Ty.denote (.tup [.f64, .f64]))
          else ((g.run x).1, (g.run x).2, ())).2.1) := by
    rw [← h]; rfl
  rw [h']
  split_ifs <;> rfl

theorem tgQP0_run (nf : Bool) (T : List (BitVec 64)) (g : Fn1D) (cold name : String)
    (x : Binary64) : (tgQP0Fn nf T g cold name).run x =
      if tgQDom x then (tgQK nf T x).1 + (tgQK nf T x).2 else g.run x :=
  tgQShellIR_eval nf T (.add64 (v# 1) (v# 0)) (fun _ y => wideIR g cold y)
    (fun w => ExecFloat.Binary.ofNatBits w) x _ (g.run x)
    (fun Γ y ρ hy => by rw [wideIR_eval, hy])
    (fun ρ h0 h1 _ _ => by rw [ev_add, ev_var, ev_var, h0, h1])

/-! ## Their promises -/

private theorem p63 : (2 : ℝ) ^ 63 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- **`_cr`.** -/
theorem tgQCr_spec (nf : Bool) {T : List (BitVec 64)} (hT : TgQuickOK T) {g : Fn1D}
    (hg : TgammaSpec64CR g.run) (wide cold name : String) :
    TgammaSpec64CR (tgQCrFn nf T g wide cold name).run := by
  refine ⟨fun x fx reg => ?_, tg_ends_of hg.2 fun x hx => ?_⟩
  · rw [tgQCr_run]
    split_ifs with h
    swap
    · exact hg.1 x fx reg
    obtain ⟨hd, ht⟩ := h
    obtain ⟨-, -, fq, fo, ql, qu, lam, ε, l0, l1, ho, hd, fE, ε0, hE, hE5, -⟩ := tgQK_spec nf hT hd
    unfold tgQE at ht ⊢
    set q := (tgQK nf T x).1
    set o := (tgQK nf T x).2
    set E := fw (tgQW T 13 x)
    have Q0 := abs_nonneg (val q)
    have E0 : 0 ≤ val E := by
      have : (0 : ℝ) < 1 / 2 ^ 91 := by positivity
      have h2 : (0 : ℝ) ≤ 11 / 10 * lam / 2 ^ 53 := by positivity
      linarith only [this, h2, hE, ε0]
    have va : val (ExecFloat.Binary.abs q) = |val q| := val_abs fq
    have pr : |val (ExecFloat.Binary.abs q) * val E| = |val q| * val E := by
      rw [va, abs_of_nonneg (mul_nonneg Q0 E0)]
    have mE : |val q| * val E ≤ |val q| * (1 / 2 ^ 50) := mul_le_mul_of_nonneg_left hE5 Q0
    obtain ⟨fe, -, ee⟩ := op_mul (abs_fin fq) fE (by
      rw [pr]
      have : |val q| * (1 / 2 ^ 50) ≤ |val q| * 1 := mul_le_mul_of_nonneg_left (by norm_num) Q0
      have h2 : (2 : ℝ) ^ 63 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [mE, this, qu, h2])
    rw [pr, va] at ee
    obtain ⟨ee1, ee2⟩ := abs_le.1 ee
    have mE' : 1 / 2 ^ 53 * (|val q| * val E) ≤ |val q| * (1 / 2 ^ 103) := by
      have := mul_le_mul_of_nonneg_left mE (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
      linarith only [this]
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 5 * (1 / 2 ^ 120) := by
      rw [div_mul_div_comm, one_mul, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have t' : (1 : ℝ) / 2 ^ 1000 ≤ |val q| * (1 / 2 ^ 120) :=
      t.trans (mul_le_mul_of_nonneg_right ql (by positivity))
    have hol : |val o| ≤ |val q| := ho.trans (by
      have := mul_le_mul_of_nonneg_right (l1.trans (show (1 : ℝ) / 100 ≤ 1 by norm_num)) Q0
      linarith only [this])
    have eu : val (ExecFloat.Binary.abs q * E) ≤ |val q| * (1 / 2 ^ 49) := by
      linarith only [ee2, mE, mE', t', mul_nonneg Q0 (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity),
        mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 103 + 1 / 2 ^ 120 ≤ 1 / 2 ^ 49 by
          norm_num) Q0]
    refine quick_rn (d := ε * |val q|) fq fo fe (qu.trans p63) ((hol.trans qu).trans p63)
      ((eu.trans (by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 49 ≤ 1 by norm_num) Q0
        linarith only [this])).trans (qu.trans p63)) hd ?_ ht
    have m := mul_le_mul_of_nonneg_left hE Q0
    have ho' := div_le_div_of_nonneg_right ho (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    have eu' := div_le_div_of_nonneg_right eu (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    have ll : 0 ≤ |val q| * lam / 2 ^ 53 := by positivity
    have n : |val q| * (1 / 2 ^ 49) / 2 ^ 53 + |val q| * (1 / 2 ^ 120) + |val q| * (1 / 2 ^ 103) +
        |val q| * (1 / 2 ^ 120) ≤ |val q| * (1 / 2 ^ 91) := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 49 / 2 ^ 53 + 1 / 2 ^ 120 +
        1 / 2 ^ 103 + 1 / 2 ^ 120 ≤ 1 / 2 ^ 91 by norm_num) Q0
      linarith only [this]
    rw [add_div]
    linarith only [ee1, m, ho', eu', ll, n, t', mE']
  · rw [tgQCr_run, ite_eq_right]
    exact fun c => hx ⟨(tgQK_spec nf hT c.1).1, (tgQK_spec nf hT c.1).2.1⟩

/-- No `fail` of its own. -/
theorem tgQCr_nofail (nf : Bool) (T : List (BitVec 64)) {g : Fn1D} (hg : g.body.hasFail = false)
    (wide cold name : String) : (tgQCrFn nf T g wide cold name).body.hasFail = false := by
  have hc : ∀ (Γ : List Ty) (y : Exp Γ .f64), y.hasFail = false →
      (g.cold cold y).hasFail = false := fun Γ y hy => by
    simp [Fn1D.cold, Exp.hasFail, hg, hy]
  refine tgQShellIR_nofail nf T _ _ ?_ fun Γ y hy => by
    simp [wideIR, Exp.hasFail, hg, hy]
  unfold tgQCrEnd
  simp only [Exp.hasFail, absD_nofail, rowIR_nofail, Bool.or_self, Bool.false_or]
  exact qCrIR_nofail _ _ _ _ (hc _ _ rfl)

/-- **`_in`.** -/
theorem tgQIn_spec (nf : Bool) {T : List (BitVec 64)} (hT : TgQuickOK T) {g : Fn1DI}
    (hg : TgammaSpec64In g.run) (wide cold name : String) :
    TgammaSpec64In (tgQInFn nf T g wide cold name).run := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hg
  have off : ∀ x, ¬(Fin64 x ∧ Reg (val x)) → (tgQInFn nf T g wide cold name).run x = g.run x :=
    fun x hx => by
      rw [tgQIn_run, ite_eq_right]
      exact fun c => hx ⟨(tgQK_spec nf hT c).1, (tgQK_spec nf hT c).2.1⟩
  have inf : ∀ x : Binary64, ¬Fin64 x → (tgQInFn nf T g wide cold name).run x = g.run x :=
    fun x hx => off x fun c => hx c.1
  have z : ∀ x : Binary64, val x = 0 → (tgQInFn nf T g wide cold name).run x = g.run x :=
    fun x hx => off x fun c => c.2 0 (by rw [hx]; simp)
  refine ⟨fun x fx reg => ?_, ?_, ?_, ?_, fun x hx => ?_, ?_, fun x fx n hn hv => ?_⟩
  · rw [tgQIn_run]
    split_ifs with hd
    swap
    · exact h1 x fx reg
    refine nbrSelS_enclX (fun h => ?_) (h1 x fx reg)
    obtain ⟨-, -, fq, fo, ql, qu, lam, ε, l0, l1, ho, hd, -, -, -, -, k1, k2, hK⟩ :=
      tgQK_spec nf hT hd
    have ql' : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 5 := by
      rw [show (1 : ℝ) / 2 ^ 5 = 2 ^ (-5 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have qu' : (2 : ℝ) ^ 63 ≤ 2 ^ (1001 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have Q0 := abs_nonneg (val (tgQK nf T x).1)
    refine nbr_ab (D := tgQW T 14 x - 53 * 2 ^ 52) (κ := lam) (ε := ε) ?_ (by omega) (by omega) fq fq
      fo (ql'.trans ql) (by linarith only [Q0]) (qu.trans qu') (l1.trans (by norm_num)) ho hd ?_ h
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · refine mul_le_mul_of_nonneg_right (le_trans ?_ hK) Q0
      have : (0 : ℝ) ≤ lam / 2 ^ 53 := by positivity
      have n : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 91 := by norm_num
      linarith only [this, n]
  · rw [z _ (by
      have := (of_decodes (w := 0) (q := 0) (by decide +kernel)).2
      rw [this]; simp)]
    exact h2
  · rw [z _ (by
      have := (of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)).2
      rw [this]; simp)]
    exact h3
  · rw [inf _ (by decide +kernel)]; exact h4
  · rw [inf x (sp64_nan_not_fin hx)]
    exact h5 x hx
  · rw [inf _ (by decide +kernel)]; exact h6
  · rw [off x fun c => c.2 n hv]; exact h7 x fx n hn hv

/-- **`_p0`.** -/
theorem tgQP0_spec (nf : Bool) {T : List (BitVec 64)} (hT : TgQuickOK T) {g : Fn1D}
    (hg : TgammaSpec64 g.run 0) (cold name : String) :
    TgammaSpec64 (tgQP0Fn nf T g cold name).run 0 := by
  refine ⟨fun x fx reg => ?_, tg_ends_of hg.2 fun x hx => ?_⟩
  · rw [tgQP0_run]
    split_ifs with hd
    swap
    · exact hg.1 x fx reg
    obtain ⟨-, -, fq, fo, ql, qu, lam, ε, l0, l1, ho, hd, -, ε0, hE, hE5, k1, k2, hK⟩ :=
      tgQK_spec nf hT hd
    set q := (tgQK nf T x).1
    set o := (tgQK nf T x).2
    set Y := Real.Gamma (val x)
    have Q0 := abs_nonneg (val q)
    have hε : ε ≤ 1 / 2 ^ 56 := by
      refine le_trans ?_ (hK.trans (?_ : _ ≤ (1 : ℝ) / 2 ^ 56))
      · have : (0 : ℝ) ≤ 11 / 10 * lam / 2 ^ 53 := by positivity
        linarith only [this, show (0 : ℝ) < 1 / 2 ^ 91 by positivity]
      · have : ((tgQW T 14 x - 53 * 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 51 := by
          exact_mod_cast (by omega : tgQW T 14 x - 53 * 2 ^ 52 ≤ 2 ^ 51)
        rw [div_le_iff₀ (by positivity)]
        exact this.trans (by norm_num)
    have hol : |val o| ≤ 1 / 100 * |val q| := ho.trans (mul_le_mul_of_nonneg_right l1 Q0)
    refine quick_faithful fq fo (qu.trans p63)
      (le_trans (by linarith only [hol, Q0]) (qu.trans p63)) (hd.trans ?_)
    have h1 := abs_sub_abs_le_abs_sub (val q) Y
    have h2 : |val q - Y| ≤ ε * |val q| + |val o| := by
      have := abs_sub_le (val q) (val q + val o) Y
      rw [show val q - (val q + val o) = -val o by ring, abs_neg] at this
      linarith only [this, hd]
    have h3 := mul_le_mul_of_nonneg_right hε Q0
    have h4 : |val q| ≤ 2 * |Y| := by
      have : 1 / 2 ^ 56 * |val q| ≤ 1 / 100 * |val q| :=
        mul_le_mul_of_nonneg_right (by norm_num) Q0
      linarith only [h1, h2, h3, this, hol, Q0]
    linarith only [h3, h4, abs_nonneg Y]
  · rw [tgQP0_run, ite_eq_right]
    exact fun c => hx ⟨(tgQK_spec nf hT c).1, (tgQK_spec nf hT c).2.1⟩

end Mathri.Tgamma
