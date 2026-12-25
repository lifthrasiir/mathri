/-
The program of the binary64 `erfcx` (`Mathri.Special.Erfcx.ecFn`) is within 8 ulp of `erfcx x`, on any
`exp` and `erfc` within an ulp, and overflows where `erfcx x ≥ 2^1024`.
-/
module

public import Mathri.Special.Erfcx.Spec
public import Mathri.Special.Erfcx.F64.Fn
public import Mathri.Exp.Spec
public import Mathri.Erfc.Spec
public import Mathri.Special.Erfcx.F64.Nonneg
import Mathri.Special.Erfcx.F64.Kernel
import Mathri.Special.Erfcx.F64.Asym
import Mathri.Special.Erfcx.F64.Range
import Mathri.Special.Erfcx.F64.Rel
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

private theorem wa {w : ℕ} {q : ℝ} (h : wordAbs w = q) (hw : 2 ^ 52 ≤ w) {x : Binary64}
    (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < w → |val x| < q) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < w → q ≤ |val x|) :=
  ⟨fun hl => h ▸ (word_cmp hx hw).1 hl, fun hg => h ▸ word_ge hx hw hg⟩

/-- A word below `c` bounds `|x|` by the binary64 just below `c`. -/
private theorem word_le_pred {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 < c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : |val x| ≤ wordAbs (c - 1) := by
  obtain ⟨h1, h2, -⟩ := word_cmp hx (c := c - 1) (by omega)
  rcases lt_or_eq_of_le (show ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ c - 1 by omega) with h' | h'
  · exact (h1 h').le
  · exact (h2 h').le

private theorem one_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

private theorem close1 {F : ℝ} (h : |1 - F| ≤ 1 / 2 ^ 53) : |1 - F| ≤ 2 ^ (3 : ℤ) * ulp F := by
  have h1 := (abs_le.1 h).2
  have h2 : 1 / 2 ≤ F := by norm_num at h1; linarith only [h1]
  refine close3 (by linarith only [h2]) (h.trans ?_)
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
  exact le_trans (by norm_num) this

/-- **Every finite input.** -/
theorem ecF_fin {E C : Binary64 → Binary64} (hE : Exp.ExpSpec64 E 0) (hC : Erfc.ErfcSpec64 C 0)
    {x : Binary64} (hx : Fin64 x) :
    (erfcx (val x) < 2 ^ 1024 → Fin64 (ecF E C x) ∧
      |val (ecF E C x) - erfcx (val x)| ≤ 2 ^ (3 : ℤ) * ulp (erfcx (val x))) ∧
    (2 ^ 1024 ≤ erfcx (val x) → ecF E C x = inf64) := by
  have hlt := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hA
  have hAn : (bits64 x &&& 0x7fffffffffffffff#64).toNat = A := word64_abs_toNat x
  have hsg := val_word_sign x hx
  -- a value within 8 ulp settles both parts, when the result is in range
  have fin : ∀ {y : Binary64}, Fin64 y ∧ |val y - erfcx (val x)| ≤ 2 ^ (3 : ℤ) * ulp (erfcx (val x)) →
      erfcx (val x) < 2 ^ 1024 →
      (erfcx (val x) < 2 ^ 1024 → Fin64 y ∧
        |val y - erfcx (val x)| ≤ 2 ^ (3 : ℤ) * ulp (erfcx (val x))) ∧
      (2 ^ 1024 ≤ erfcx (val x) → y = inf64) :=
    fun h hl => ⟨fun _ => h, fun hg => absurd hl (not_lt.2 hg)⟩
  have small : ∀ {y : ℝ}, -7 ≤ y → erfcx y < 2 ^ 1024 := by
    intro y hy
    rcases le_total 0 y with h | h
    · exact (erfcx_le_one h).trans_lt (by norm_num)
    · refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (lt_add_of_pos_right _ (mul_pos (by positivity)
        (erfcx_pos y)))) (erfcx_under64 (x := y) (by norm_num; linarith only [hy])
          (by linarith only [h]) |>.trans ?_)
      · exact le_rfl
      · rw [posMax_eq, show (2 : ℝ) ^ (971 : ℤ) = 2 ^ 971 by norm_cast]; norm_num
  unfold ecF
  dsimp only
  rw [hAn, sp64_bits, ite_eq_left (by omega : A < 0x7ff0000000000000)]
  obtain ⟨a1, a1'⟩ := wa (w := w54) (q := 1 / 2 ^ 54) (by unfold wordAbs w54; norm_num)
    (by unfold w54; norm_num) hx
  obtain ⟨a2, a2'⟩ := wa (w := w716) (q := 7 / 16) (by unfold wordAbs w716; norm_num)
    (by unfold w716; norm_num) hx
  obtain ⟨a3, a3'⟩ := wa (w := w26) (q := 26) (by unfold wordAbs w26; norm_num)
    (by unfold w26; norm_num) hx
  obtain ⟨a4, a4'⟩ := wa (w := w230) (q := 2 ^ 30) (by unfold wordAbs w230; norm_num)
    (by unfold w230; norm_num) hx
  obtain ⟨-, a5'⟩ := wa (w := wOver64) (q := 7495322764862415 / 2 ^ 48)
    (by unfold wordAbs wOver64; norm_num) (by unfold wOver64; norm_num) hx
  by_cases h1 : A < w54
  · rw [ite_eq_left h1]
    have hb := (a1 h1).le
    obtain ⟨f, v⟩ := one_spec
    refine fin ⟨f, by rw [v]; exact close1 (erfcx_near0_64 hb)⟩ (small ?_)
    have := (abs_le.1 hb).1; norm_num at this; linarith only [this]
  rw [ite_eq_right h1]
  by_cases h2 : A < w716
  · rw [ite_eq_left h2]
    have hb := (a2 h2).le
    obtain ⟨f, e⟩ := smallM_spec hE hC hx hb
    exact fin ⟨f, close3 (erfcx_pos _) e⟩ (small (by linarith only [(abs_le.1 hb).1]))
  rw [ite_eq_right h2]
  have h716 := a2' h2
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x8000000000000000
  · rw [ite_eq_left hs]
    have hx0 : 0 ≤ val x := hsg.1 hs
    have hr := small (y := val x) (by linarith only [hx0])
    rw [abs_of_nonneg hx0] at a3 a3' a4 a4'
    by_cases h3 : A < w26
    · rw [ite_eq_left h3]
      obtain ⟨f, e⟩ := mainM_spec hE hC hx h716 (by norm_num; linarith only [hx0]) (a3 h3).le
      exact fin ⟨f, close3 (erfcx_pos _) e⟩ hr
    rw [ite_eq_right h3]
    by_cases h4 : A < w230
    · rw [ite_eq_left h4]
      obtain ⟨f, e⟩ := asym64_spec hx (a3' h3) (a4 h4).le
      exact fin ⟨f, close3 (erfcx_pos _) e⟩ hr
    · rw [ite_eq_right h4]
      exact fin (far64_spec hx (a4' h4)) hr
  · rw [ite_eq_right hs]
    have hx0 : val x ≤ 0 := hsg.2.1 (by omega)
    rw [abs_of_nonpos hx0] at a5'
    by_cases h5 : A < wOver64
    · rw [ite_eq_left h5]
      have hb := word_le_pred hx (c := wOver64) (by unfold wOver64; norm_num) h5
      rw [show wordAbs (wOver64 - 1) = 7495322764862414 / 2 ^ 48 by unfold wordAbs wOver64; norm_num,
        abs_of_nonpos hx0] at hb
      have hlo : -(7495322764862414 / 2 ^ 48) ≤ val x := by linarith only [hb]
      have hhi : val x ≤ 26 := by linarith only [hx0]
      obtain ⟨f, e⟩ := mainM_spec hE hC hx h716 hlo hhi
      refine fin ⟨f, close3 (erfcx_pos _) e⟩ ?_
      have h6 := erfcx_under64 hlo hhi
      rw [posMax_eq, show (2 : ℝ) ^ (971 : ℤ) = 2 ^ 971 by norm_cast] at h6
      have h7 : (9007199254740991 * 2 ^ 971 : ℝ) < 2 ^ 1024 := by norm_num
      have h8 := mul_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 47) (erfcx_pos (val x))
      linarith only [h6, h7, h8]
    · rw [ite_eq_right h5]
      have := erfcx_over64 (x := val x) (by linarith only [a5' h5])
      exact ⟨fun hl => absurd this (not_le.2 hl), fun _ => rfl⟩

/-! ## The ends -/

theorem ecF_ends (E C : Binary64 → Binary64) : ErfcxEnds64 (ecF E C) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold ecF
    dsimp only
    rw [word64_abs_toNat,
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
    decide
  · unfold ecF inf64
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
    rfl
  · unfold ecF ninf64
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
    rfl
  · have hz := sp64_zero hx h0
    unfold ecF
    dsimp only
    rw [word64_abs_toNat, hz, ite_eq_left (by norm_num), ite_eq_left (by unfold w54; norm_num)]
    rfl

/-- **The program keeps its promise.** -/
theorem ecFn_spec {E C : Fn1D} (hE : Exp.ExpSpec64 E.run 0) (hC : Erfc.ErfcSpec64 C.run 0)
    (name : String) : ErfcxSpec64 (ecFn E C name).run 3 := by
  have e : (ecFn E C name).run = ecF E.run C.run := funext fun x => ecFn_run E C name x
  rw [e]
  exact ⟨fun x hx => (ecF_fin hE hC hx).1, fun x hx => (ecF_fin hE hC hx).2, ecF_ends _ _⟩

/-- On `0 ≤ t ≤ 2^600` the program is within `2^-50·erfcx t`. -/
theorem ecFn_rel {E C : Fn1D} (hE : Exp.ExpSpec64 E.run 0) (hC : Erfc.ErfcSpec64 C.run 0)
    (name : String) : RelX (ecFn E C name).run := by
  have e : (ecFn E C name).run = ecF E.run C.run := funext fun x => ecFn_run E C name x
  rw [e]; exact ecF_rel hE hC

end Mathri.Special.Erfcx
