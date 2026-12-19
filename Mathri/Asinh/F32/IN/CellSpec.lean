/-
`asinhf_in`, `atanhf_in` and `acoshf_in` on the CellPoly kernels keep their promises in every
rounding mode (`cpAsInFn_spec`, `cpAtInFn_spec`, `cpAcInFn_spec`), under the axioms of the `_cr`
programs (`Mathri.TMD.asinhf_cell`, `atanhf_cell`, `acoshf_cell`) and the checks of `CPOK`:

* `2^-12 ≤ |x|` (`acosh`: `1 < x`), finite: the kernel path (`cp_main_in`);
* `|x| < 2^-12`: the integer tiny paths (`Mathri.F32.tinyBelow_enclX`, `tinyAbove_enclX`);
* `acosh 1 = 0` exactly; the ends past the domains as the promises say.
-/
module

public import Mathri.Asinh.F32.IN.CellMain
public import Mathri.Asinh.F32.CR.CellPoly.Spec
public import Mathri.Asinh.Spec
public import Mathri.F32.InTiny
import Mathri.Real.HypTiny
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F32.InShellSpec

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 endsW endsW_eq word32_toNat tinyBelowF tinyAboveF tinyBelow_enclX
  tinyAbove_enclX word_and_abs)

set_option exponentiation.threshold 2000

private theorem iw1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
private theorem iw1m : F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by
  unfold F32.wordAbs32; norm_num
private theorem iw1p : F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by
  unfold F32.wordAbs32; norm_num

/-- The tiny paths at `±0`: `[x, x]`. -/
private theorem tiny_zero {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 = x ∧
    (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 = x ∧
    (tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 = x ∧
    (tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 = x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
  unfold tinyBelowF tinyAboveF
  rw [word_and_abs _ hw, hz]
  simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
    ExecFloat.Binary.ofNatBits_toNatBits, and_self]

private theorem wlo : (BitVec.ofNat 32 wCPLo).toNat = 0x39800000 := rfl

/-! ## `asinhf_in` -/

theorem cpAsInF_enclX {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAs W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AsinhfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (cpAsInF m W E x).1 (cpAsInF m W E x).2.1 (Real.arsinh (F32.val x)) := by
  obtain ⟨af, av, ab⟩ := cp_absW hx
  have hfin := F32.fin_ax hx
  have hc := cp_cmpW hx (c := 0x39800000) (by norm_num)
  rw [cp_w12, ← F32.ax_toNat] at hc
  unfold cpAsInF
  dsimp only
  by_cases hs : (F32.wordOf x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPLo).toNat
  · rw [ite_eq_left hs]
    exact tinyBelow_enclX Real.arsinh_neg (fun t h0 h1 => Mathri.Real.arsinh_tiny h0 h1) hx
      (lt_of_lt_of_eq (hc.1 (by rw [← wlo]; exact hs)) (by norm_num))
  · rw [ite_eq_right hs, ite_eq_left hfin]
    have h12 : 1 / 2 ^ 12 ≤ |F32.val x| := hc.2 (by rw [← wlo]; exact not_lt.1 hs)
    have hx0 : F32.val x ≠ 0 := by
      intro e; rw [e, abs_zero] at h12; norm_num at h12
    have hT := hax _ af (by rw [av]; exact h12)
    rw [ab, ← F32.ax_toNat, av] at hT
    have hmax : |F32.val x| < 2 ^ 128 := by
      have h1 := F32.abs_val_le_max hx
      have h2 : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [h1, h2]
    have key := cp_main_in m h.excOK h.evalOK (h.run m) h.cover (F32.wordOf x)
      (F32.wordOf x &&& 0x7fffffff#32) (arsinh_ge149 h12) (cp_arsinh_le hmax) hT (fun _ => by
        have := cpKerAs_spec m (cpWordsOK_spec h.words) h.poly af (by rw [av]; exact h12)
        rwa [av] at this)
    rw [cp_odd Real.arsinh_neg _ (cp_negW hx hx0)] at key
    exact key

/-- **`asinhf_in` in every mode.** -/
theorem cpAsInFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAs W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AsinhfCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : AsinhSpec32In ((cpAsInFn W E H name).runM m) := by
  have hrun := cpAsInFn_runM m W hok name
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hrun]; exact cpAsInF_enclX h hax m hx
  · rw [hrun]; unfold cpAsInF; simp +decide only [F32.inf32, ite_false]
  · rw [hrun]; unfold cpAsInF; simp +decide only [F32.ninf32, ite_false]
  · have hn := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl, F32.ax_toNat] at hn
    rw [hrun]; unfold cpAsInF; dsimp only
    have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
    rw [e, wlo, show (0x7f800000#32).toNat = 0x7f800000 from rfl, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact ⟨hx, hx⟩
  · have hz := tiny_zero hx h0
    have hs : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (BitVec.ofNat 32 wCPLo).toNat := by
      have hw := F32.bits32_lt x
      have hz' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
        by_contra c; exact (F32.val_word_sign x hx).2.2.1 c h0
      rw [word_and_abs _ hw, hz', wlo]; decide
    rw [hrun]; unfold cpAsInF; dsimp only
    rw [ite_eq_left hs, hz.1, hz.2.1]

/-! ## `atanhf_in` -/

theorem cpAtInF_enclX {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAt W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AtanhfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hx1 : |F32.val x| < 1) :
    F32.EnclX (cpAtInF m W E x).1 (cpAtInF m W E x).2.1 (Real.artanh (F32.val x)) := by
  obtain ⟨af, av, ab⟩ := cp_absW hx
  have hc := cp_cmpW hx (c := 0x39800000) (by norm_num)
  rw [cp_w12, ← F32.ax_toNat] at hc
  have hc1 := cp_cmpW hx (c := 0x3f800000) (by norm_num)
  rw [iw1, ← F32.ax_toNat] at hc1
  have hone : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat := by
    by_contra hn
    have := hc1.2 (not_lt.1 hn)
    linarith only [this, hx1]
  unfold cpAtInF
  dsimp only
  by_cases hs : (F32.wordOf x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPLo).toNat
  · rw [ite_eq_left hs]
    exact tinyAbove_enclX artanh_odd (fun t h0 h1 => Mathri.Real.artanh_tiny h0 h1) hx
      (lt_of_lt_of_eq (hc.1 (by rw [← wlo]; exact hs)) (by norm_num))
  · rw [ite_eq_right hs, ite_eq_left hone]
    have h12 : 1 / 2 ^ 12 ≤ |F32.val x| := hc.2 (by rw [← wlo]; exact not_lt.1 hs)
    have hx0 : F32.val x ≠ 0 := by
      intro e; rw [e, abs_zero] at h12; norm_num at h12
    have hT := hax _ af (by rw [av]; exact h12) (by rw [av]; exact hx1)
    rw [ab, ← F32.ax_toNat, av] at hT
    have hle : |F32.val x| ≤ 1 - 1 / 2 ^ 24 := by
      have hm := F32.word_cmp32 hx (c := 0x3f7fffff) (by norm_num)
      rw [iw1m, ← F32.ax_toNat] at hm
      have : (0x3f800000#32).toNat = 0x3f800000 := rfl
      rcases Nat.lt_or_ge (F32.wordOf x &&& 0x7fffffff#32).toNat 0x3f7fffff with h' | h'
      · exact (hm.1 h').le
      · exact (hm.2.1 (by omega)).le
    have key := cp_main_in m h.excOK h.evalOK (h.run m) h.cover (F32.wordOf x)
      (F32.wordOf x &&& 0x7fffffff#32) (artanh_ge149 h12 hx1) (cp_artanh_le (abs_nonneg _) hle) hT
      (fun _ => by
        have := cpKerAt_spec m (cpWordsOK_spec h.words) h.poly af (by rw [av]; exact h12)
          (by rw [av]; exact hx1)
        rwa [av] at this)
    rw [cp_odd artanh_odd _ (cp_negW hx hx0)] at key
    exact key

/-- Above `1` in magnitude (the words past `0x3f800000`): `[NaN, NaN]`. -/
private theorem cpAtInF_big (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hb : 0x3f800000 < (F32.wordOf x &&& 0x7fffffff#32).toNat) :
    ExecFloat.Binary.isNaN (cpAtInF m W E x).1 = true ∧
      ExecFloat.Binary.isNaN (cpAtInF m W E x).2.1 = true := by
  unfold cpAtInF
  dsimp only
  have e2 : (0x3f800000#32).toNat = 0x3f800000 := rfl
  have hb' : 0x3f800000 < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat :=
    hb
  have h3 : (F32.wordOf x &&& 0x7fffffff#32) ≠ 0x3f800000#32 := by
    intro he; rw [he] at hb; exact absurd hb (by decide)
  rw [ite_eq_right (by rw [wlo]; omega), ite_eq_right (by omega), ite_eq_right h3]
  decide

/-- **`atanhf_in` in every mode.** -/
theorem cpAtInFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAt W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AtanhfCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : AtanhSpec32In ((cpAtInFn W E H name).runM m) := by
  have hrun := cpAtInFn_runM m W hok name
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hrun]; exact cpAtInF_enclX h hax m hx h1
  · rw [hrun]; unfold cpAtInF; simp +decide only [ite_false, ite_true, endsW]
  · rw [hrun]; unfold cpAtInF; simp +decide only [ite_false, ite_true, endsW]
  · rw [hrun]
    apply cpAtInF_big
    by_cases hn : ExecFloat.Binary.isNaN x = true
    · have := F32.nan_ax hn
      have : (0x7f800001#32).toNat = 0x7f800001 := rfl
      omega
    by_contra hb
    push Not at hb
    apply hx
    rw [F32.ax_toNat] at hb
    have hf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    refine ⟨hf, ?_⟩
    have hm := F32.word_cmp32 hf (c := 0x3f800000) (by norm_num)
    rw [iw1] at hm
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with h' | h'
    · exact (hm.1 h').le
    · exact (hm.2.1 (by omega)).le
  · have hz := tiny_zero hx h0
    have hs : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (BitVec.ofNat 32 wCPLo).toNat := by
      have hw := F32.bits32_lt x
      have hz' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
        by_contra c; exact (F32.val_word_sign x hx).2.2.1 c h0
      rw [word_and_abs _ hw, hz', wlo]; decide
    rw [hrun]; unfold cpAtInF; dsimp only
    rw [ite_eq_left hs, hz.2.2.1, hz.2.2.2]

/-! ## `acoshf_in` -/

private theorem ac_W (u : BitVec 32) :
    (u - 0x3f800001#32).toNat < (0x3fffffff#32).toNat ↔
      0x3f800001 ≤ u.toNat ∧ u.toNat < 0x7f800000 := by
  rw [BitVec.toNat_sub]
  have := u.isLt
  have e1 : (0x3f800001#32).toNat = 0x3f800001 := rfl
  have e2 : (0x3fffffff#32).toNat = 0x3fffffff := rfl
  rw [e1, e2]
  omega

theorem cpAcInF_enclX {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAc W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AcoshfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hx1 : 1 ≤ F32.val x) :
    F32.EnclX (cpAcInF m W E x).1 (cpAcInF m W E x).2.1 (Real.arcosh (F32.val x)) := by
  have hw := F32.bits32_lt x
  have hwx := F32.wordOf_toNat x
  have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := (F32.val_word_sign x hx).2.1 (by omega); linarith only [this, hx1]
  have hfin := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  have hge : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc
    have := (cp_cmpW hx (c := 0x3f800000) (by norm_num)).1 (by omega)
    rw [iw1, abs_of_nonneg (by linarith only [hx1])] at this
    linarith only [this, hx1]
  have hmod : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt hpos
  rw [hmod] at hfin hge
  unfold cpAcInF
  dsimp only
  by_cases hd : 0x3f800001 ≤ ExecFloat.Binary.toNatBits x
  · have hc := (ac_W (F32.wordOf x)).2 ⟨by rw [hwx]; exact hd, by rw [hwx]; exact hfin⟩
    rw [ite_eq_left hc]
    have hv1 : 1 + 1 / 2 ^ 23 ≤ F32.val x := by
      have := (cp_cmpW hx (c := 0x3f800001) (by norm_num)).2 (by omega)
      rwa [iw1p, abs_of_nonneg (by linarith only [hx1])] at this
    have ex : (ExecFloat.Binary.ofNatBits (F32.wordOf x).toNat : Binary32) = x := by
      rw [hwx, ExecFloat.Binary.ofNatBits_toNatBits]
    have hT := hax x hx (by linarith only [hv1])
    rw [← hwx] at hT
    have hmax : F32.val x < 2 ^ 128 := by
      have h1 := F32.abs_val_le_max hx
      have h2 : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [(abs_le.1 h1).2, h2]
    have key := cp_main_in m h.excOK h.evalOK (h.run m) h.cover (F32.wordOf x) (F32.wordOf x)
      (arcosh_ge149 hv1) (cp_arcosh_le hx1 hmax) hT (fun _ => by
        have := cpKerAc_spec m (cpWordsOK_spec h.words) h.poly (ax := F32.wordOf x)
          (by rw [ex]; exact hx) (by rw [ex]; exact hv1)
        rwa [ex] at this)
    simp only [lt_self_iff_false, ↓reduceIte] at key
    exact key
  · have hc : ¬ (F32.wordOf x - 0x3f800001#32).toNat < (0x3fffffff#32).toNat := by
      rw [ac_W, hwx]; omega
    have he : F32.wordOf x = 0x3f800000#32 := by
      apply BitVec.eq_of_toNat_eq; rw [hwx]; show _ = 0x3f800000; omega
    rw [ite_eq_right hc, ite_eq_left he]
    have hx' : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    have hv : F32.val x = 1 := by
      rw [hx']; exact (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2.trans
        (by norm_num)
    rw [hv, Real.arcosh_zero]
    obtain ⟨z0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    have := F32.enclX_self z0
    rw [v0, Rat.cast_zero] at this
    exact this

/-- **`acoshf_in` in every mode.** -/
theorem cpAcInFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK cpKerAc W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.AcoshfCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : AcoshSpec32In ((cpAcInFn W E H name).runM m) := by
  have hrun := cpAcInFn_runM m W hok name
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · rw [hrun]; exact cpAcInF_enclX h hax m hx h1
  · rw [hrun]; unfold cpAcInF; simp +decide only [F32.inf32, ite_false, ite_true, endsW]
  · have hw := F32.bits32_lt x
    have hwx := F32.wordOf_toNat x
    rw [hrun]
    unfold cpAcInF
    dsimp only
    have hc : ¬ (F32.wordOf x - 0x3f800001#32).toNat < (0x3fffffff#32).toNat := by
      rw [ac_W, hwx]
      rintro ⟨h1, h2⟩
      have hf : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
      have := (cp_cmpW hf (c := 0x3f800001) (by norm_num)).2 (by omega)
      rw [iw1p] at this
      have hp : 0 ≤ F32.val x := (F32.val_word_sign x hf).1 (by omega)
      rw [abs_of_nonneg hp] at this
      exact hx ⟨hf, by linarith only [this]⟩
    have h1 : F32.wordOf x ≠ 0x3f800000#32 := by
      intro he
      have hx' : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
        have := congrArg BitVec.toNat he
        rw [hwx] at this
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, this]; rfl
      obtain ⟨f, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      exact hx ⟨hx' ▸ f, by rw [hx', v]; norm_num⟩
    have h2 : F32.wordOf x ≠ 0x7f800000#32 := by
      intro he
      apply hi
      have := congrArg BitVec.toNat he
      rw [hwx] at this
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, this]; rfl
    rw [ite_eq_right hc, ite_eq_right h1, ite_eq_right h2]
    decide

end Mathri.Asinh
