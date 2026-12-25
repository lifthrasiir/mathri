/-
The binary64 `erfcx` program on `0 ≤ t ≤ 2^600`, with a relative error, for the programs that call it.
-/
module

public import Mathri.Special.Erfcx.F64.Fn
public import Mathri.Exp.Spec
public import Mathri.Erfc.Spec
import Mathri.Special.Erfcx.F64.Kernel
import Mathri.Special.Erfcx.F64.Asym
import Mathri.Special.Erfcx.F64.Range
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics

/-- An `erfcx` within `2^-50·erfcx t` on `0 ≤ t ≤ 2^600`. -/
def RelX (X : Binary64 → Binary64) : Prop :=
  ∀ t : Binary64, Fin64 t → 0 ≤ val t → val t ≤ 2 ^ 600 →
    Fin64 (X t) ∧ |val (X t) - erfcx (val t)| ≤ 1 / 2 ^ 50 * erfcx (val t)

private theorem wa {w : ℕ} {q : ℝ} (h : wordAbs w = q) (hw : 2 ^ 52 ≤ w) {x : Binary64}
    (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < w → |val x| < q) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < w → q ≤ |val x|) :=
  ⟨fun hl => h ▸ (word_cmp hx hw).1 hl, fun hg => h ▸ word_ge hx hw hg⟩

set_option exponentiation.threshold 2000 in
theorem ecF_rel {E C : Binary64 → Binary64} (hE : Exp.ExpSpec64 E 0) (hC : Erfc.ErfcSpec64 C 0) :
    RelX (ecF E C) := by
  intro x hx hx0 hmax
  have hlt := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  have hsg := val_word_sign x hx
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hA
  have hAn : (bits64 x &&& 0x7fffffffffffffff#64).toNat = A := word64_abs_toNat x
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
  by_cases h1 : A < w54
  · rw [ite_eq_left h1]
    have hb := erfcx_near0_64 (a1 h1).le
    obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
    have v' : val (f64w wOne) = 1 := by unfold f64w; rw [v]; push_cast; ring
    refine ⟨f, ?_⟩
    rw [v']
    have h2 := (abs_le.1 hb).2
    have h3 : 1 / 2 ≤ erfcx (val x) := by norm_num at h2; linarith only [h2]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
    exact hb.trans (le_trans (by norm_num) this)
  rw [ite_eq_right h1]
  by_cases h2 : A < w716
  · rw [ite_eq_left h2]; exact smallM_spec hE hC hx (a2 h2).le
  rw [ite_eq_right h2]
  have h716 := a2' h2
  have hs : ExecFloat.Binary.toNatBits x < 0x8000000000000000 := by
    by_contra hn
    have := hsg.2.1 (by omega)
    rw [le_antisymm this hx0, abs_zero] at h716
    norm_num at h716
  rw [ite_eq_left hs]
  rw [abs_of_nonneg hx0] at a3 a3' a4 a4'
  by_cases h3 : A < w26
  · rw [ite_eq_left h3]
    exact mainM_spec hE hC hx h716 (by norm_num; linarith only [hx0]) (a3 h3).le
  rw [ite_eq_right h3]
  by_cases h4 : A < w230
  · rw [ite_eq_left h4]; exact asym64_spec hx (a3' h3) (a4 h4).le
  · rw [ite_eq_right h4]; exact far64_rel hx (a4' h4) hmax

end Mathri.Special.Erfcx
