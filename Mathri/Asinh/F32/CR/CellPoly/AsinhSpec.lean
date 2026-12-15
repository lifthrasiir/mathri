/-
The CellPoly `asinhf` rounds `arsinh` in every mode (`cpAsinhFn_spec`), under the axiom
`Mathri.TMD.asinhf_cell` and the checks of `CPOK`:

* `0 < |x| < 2^-12`: `x·(1 - 2^-27)` (`cpTiny_asinh`);
* `2^-12 ≤ |x|`, finite: the kernel path (`cp_main`, `cpKerAs_spec`);
* `±∞`, NaN: `x + x`; `±0`: the tiny path keeps `x`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Spec
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F64.Mode
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

/-- `x + x` is a NaN on a NaN. -/
theorem cp_add_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) (m : Mode) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.add x x m) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_add]
  exact Model.isNaN_add_of_isNaN (Or.inl hx) _

/-- **asinh**, every finite `x ≠ 0`. -/
theorem cpAsinhF_isRound {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAs W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AsinhfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hx0 : F32.val x ≠ 0) : F32.IsRound m (Real.arsinh (F32.val x)) (cpAsinhF m W E x) := by
  obtain ⟨af, av, ab⟩ := cp_absW hx
  have hfin := F32.fin_ax hx
  have hlo : (BitVec.ofNat 32 wCPLo).toNat = 0x39800000 := rfl
  have hc := cp_cmpW hx (c := 0x39800000) (by norm_num)
  rw [cp_w12, ← F32.ax_toNat] at hc
  unfold cpAsinhF
  dsimp only
  by_cases hs : (F32.wordOf x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPLo).toNat
  · rw [ite_eq_left hs]
    exact cpTiny_asinh m hx hx0 (hc.1 (by rw [← hlo]; exact hs))
  · rw [ite_eq_right hs, ite_eq_left hfin]
    have h12 : 1 / 2 ^ 12 ≤ |F32.val x| := hc.2 (by rw [← hlo]; exact not_lt.1 hs)
    have hT := hax _ af (by rw [av]; exact h12)
    rw [ab, ← F32.ax_toNat, av] at hT
    have hmax : |F32.val x| < 2 ^ 128 := by
      have h1 := F32.abs_val_le_max hx
      have h2 : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [h1, h2]
    have key := cp_main m h.excOK h.evalOK (h.run m) h.cover (F32.wordOf x)
      (F32.wordOf x &&& 0x7fffffff#32) (cp_arsinh_le hmax) hT (fun _ => by
        have := cpKerAs_spec m (cpWordsOK_spec h.words) h.poly af (by rw [av]; exact h12)
        rwa [av] at this)
    rw [cp_odd Real.arsinh_neg _ (cp_negW hx hx0)] at key
    exact key

/-- `±∞`. -/
theorem cpAsinhF_inf (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    cpAsinhF m W E inf32 = inf32 ∧ cpAsinhF m W E ninf32 = ninf32 := by
  constructor <;>
  · unfold cpAsinhF
    simp +decide only [F32.inf32, F32.ninf32, ite_false]
    cases m <;> decide

/-- NaN. -/
theorem cpAsinhF_nan (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (cpAsinhF m W E x) = true := by
  have hn := F32.nan_ax hx
  unfold cpAsinhF
  dsimp only
  have h1 : ¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPLo).toNat := by
    have : (BitVec.ofNat 32 wCPLo).toNat = 0x39800000 := rfl
    have : (0x7f800001#32).toNat = 0x7f800001 := rfl
    omega
  have h2 : ¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by
    have : (0x7f800000#32).toNat = 0x7f800000 := rfl
    have : (0x7f800001#32).toNat = 0x7f800001 := rfl
    omega
  rw [ite_eq_right h1, ite_eq_right h2]
  exact cp_add_nan hx m

/-- `±0`. -/
theorem cpAsinhF_zero (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x = 0) : cpAsinhF m W E x = x := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (F32.val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold cpAsinhF
    simp +decide only [ite_true]
    cases m <;> float_decide [extM, rndM, mul64M, f64w, wTinyAs]

/-- **`asinhf` in every mode.** -/
theorem cpAsinhFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAs W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AsinhfCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : AsinhSpec32RM m ((cpAsinhFn W E H name).runM m) := by
  rw [show (cpAsinhFn W E H name).runM m = cpAsinhF m W E from funext (cpAsinhFn_runM m W hok name)]
  obtain ⟨i1, i2⟩ := cpAsinhF_inf m W E
  exact ⟨fun x hx hx0 => cpAsinhF_isRound h hax m hx hx0, i1, i2,
    fun x hx => cpAsinhF_nan m W E hx, fun x hx h0 => cpAsinhF_zero m W E hx h0⟩

end Mathri.Asinh
