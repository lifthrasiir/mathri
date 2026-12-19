/-
The CellPoly `atanhf` with FMA (`Mathri.Asinh.cpLogFM`) rounds `artanh` in every mode (`cpAtanhFFn_spec`), under the axiom
`Mathri.TMD.atanhf_cell` and the checks of `CPOK`:

* `0 < |x| < 2^-12`: `x·(1 + 2^-26)` (`cpTiny_atanh`);
* `2^-12 ≤ |x| < 1`: the kernel path (`cp_main`, `cpKerAtF_spec`);
* `±1`: `x / +0 = ±∞`; `|x| > 1`, `±∞`, NaN: the quiet NaN; `±0`: the tiny path keeps `x`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Spec
public import Mathri.Asinh.F32.CR.CellPoly.FmaKerSpec
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

private theorem w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num

private theorem w1m : F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by
  unfold F32.wordAbs32; norm_num

/-- **atanh**, every finite `x ≠ 0` with `|x| < 1`. -/
theorem cpAtanhFF_isRound {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAtF W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AtanhfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hx1 : |F32.val x| < 1) (hx0 : F32.val x ≠ 0) :
    F32.IsRound m (Real.artanh (F32.val x)) (cpAtanhFF m W E x) := by
  obtain ⟨af, av, ab⟩ := cp_absW hx
  have hlo : (BitVec.ofNat 32 wCPLo).toNat = 0x39800000 := rfl
  have hc := cp_cmpW hx (c := 0x39800000) (by norm_num)
  rw [cp_w12, ← F32.ax_toNat] at hc
  have hc1 := cp_cmpW hx (c := 0x3f800000) (by norm_num)
  rw [w1, ← F32.ax_toNat] at hc1
  have hone : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat := by
    by_contra hn
    have := hc1.2 (not_lt.1 hn)
    linarith only [this, hx1]
  unfold cpAtanhFF
  dsimp only
  by_cases hs : (F32.wordOf x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPLo).toNat
  · rw [ite_eq_left hs]
    exact cpTiny_atanh m hx hx0 (hc.1 (by rw [← hlo]; exact hs))
  · rw [ite_eq_right hs, ite_eq_left hone]
    have h12 : 1 / 2 ^ 12 ≤ |F32.val x| := hc.2 (by rw [← hlo]; exact not_lt.1 hs)
    have hT := hax _ af (by rw [av]; exact h12) (by rw [av]; exact hx1)
    rw [ab, ← F32.ax_toNat, av] at hT
    have hle : |F32.val x| ≤ 1 - 1 / 2 ^ 24 := by
      have hm := F32.word_cmp32 hx (c := 0x3f7fffff) (by norm_num)
      rw [w1m, ← F32.ax_toNat] at hm
      have : (0x3f800000#32).toNat = 0x3f800000 := rfl
      rcases Nat.lt_or_ge (F32.wordOf x &&& 0x7fffffff#32).toNat 0x3f7fffff with h' | h'
      · exact (hm.1 h').le
      · exact (hm.2.1 (by omega)).le
    have key := cp_main m h.excOK h.evalOK (h.run m) h.cover (F32.wordOf x)
      (F32.wordOf x &&& 0x7fffffff#32) (cp_artanh_le (abs_nonneg _) hle) hT (fun _ => by
        have := cpKerAtF_spec m (cpWordsOK_spec h.words) h.poly af (by rw [av]; exact h12)
          (by rw [av]; exact hx1)
        rwa [av] at this)
    rw [cp_odd artanh_odd _ (cp_negW hx hx0)] at key
    exact key

/-- The poles. -/
theorem cpAtanhFF_poles (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    cpAtanhFF m W E (ExecFloat.Binary.ofNatBits 0x3f800000) = inf32 ∧
      cpAtanhFF m W E (ExecFloat.Binary.ofNatBits 0xbf800000) = ninf32 := by
  constructor <;>
  · unfold cpAtanhFF
    simp +decide only [F32.inf32, F32.ninf32, ite_false, ite_true]
    cases m <;> decide

/-- Above `1` in magnitude (the words past `0x3f800000`): the quiet NaN. -/
private theorem cpAtanhFF_big (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hb : 0x3f800000 < (F32.wordOf x &&& 0x7fffffff#32).toNat) :
    ExecFloat.Binary.isNaN (cpAtanhFF m W E x) = true := by
  unfold cpAtanhFF
  dsimp only
  have e1 : (BitVec.ofNat 32 wCPLo).toNat = 0x39800000 := rfl
  have e2 : (0x3f800000#32).toNat = 0x3f800000 := rfl
  have hb' : 0x3f800000 < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat :=
    hb
  have h3 : (F32.wordOf x &&& 0x7fffffff#32) ≠ 0x3f800000#32 := by
    intro he; rw [he] at hb; exact absurd hb (by decide)
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3]
  decide

/-- `±0`. -/
theorem cpAtanhFF_zero (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x = 0) : cpAtanhFF m W E x = x := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (F32.val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold cpAtanhFF
    simp +decide only [ite_true]
    cases m <;> float_decide [extM, rndM, mul64M, f64w, wTinyAt]

/-- The ends of `atanhf`. -/
theorem cpAtanhFF_ends (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    AtanhEnds32 (cpAtanhFF m W E) := by
  obtain ⟨p1, p2⟩ := cpAtanhFF_poles m W E
  refine ⟨p1, p2, fun x hx => ?_, fun x hx => ?_, fun x hx h0 => cpAtanhFF_zero m W E hx h0⟩
  · -- off `[-1, 1]`: the word of `|x|` is past `0x3f800000`
    apply cpAtanhFF_big
    by_contra hb
    push Not at hb
    apply hx
    rw [F32.ax_toNat] at hb
    have hf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    refine ⟨hf, ?_⟩
    have hm := F32.word_cmp32 hf (c := 0x3f800000) (by norm_num)
    rw [w1] at hm
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with h' | h'
    · exact (hm.1 h').le
    · exact (hm.2.1 (by omega)).le
  · apply cpAtanhFF_big
    have hn := F32.nan_ax hx
    have : (0x7f800001#32).toNat = 0x7f800001 := rfl
    omega

/-- **`atanhf` in every mode.** -/
theorem cpAtanhFFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAtF W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AtanhfCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : AtanhSpec32RM m ((cpAtanhFFn W E H name).runM m) := by
  rw [show (cpAtanhFFn W E H name).runM m = cpAtanhFF m W E from funext (cpAtanhFFn_runM m W hok name)]
  exact ⟨fun x hx hx1 hx0 => cpAtanhFF_isRound h hax m hx hx1 hx0, cpAtanhFF_ends m W E⟩

end Mathri.Asinh
