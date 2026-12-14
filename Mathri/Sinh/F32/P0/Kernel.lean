/-
The kernels of the binary32 `sinh` and `cosh` in any rounding mode `m` on any `exp` kernel `EK` and
any odd polynomial `P` (`sinhKerGM`, `coshKerGM`): `Mathri.Sinh.sinhKerM` and
`Mathri.Sinh.coshKerM` with `EK` in place of `Mathri.Exp.efKerM m` and `P` in place of
`Mathri.Sinh.shPolyM m`, so that the programs with and without FMA share one proof. For an `EK`
within `2^-45·e^x` (`Mathri.Exp.EfKerOK`) and a `P` within `2^-51·sinh a` on `[2^-149, 1/8]`
(`ShPolyOK`), `(E⁺ + E⁻)·0.5` is within `2^-44·cosh a` of `cosh a` (`coshKerGM_spec`) and `sinh`'s
kernel within `2^-41·sinh a` (`sinhKerGM_spec`), both below `2^128·(1 - 2^-21)`: the proof of
`Mathri.Sinh.F32.AnyMode.Kernel`, whose private steps are copied here.
-/
module

public import Mathri.Sinh.F32.AnyMode.Kernel
public import Mathri.Exp.F32.P0.Spec
import Mathri.Atan.F32.Arc
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat wordOf)
open Mathri.Atan (ofNatBits_abs32)
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

section
variable (m : Mode)

/-- `sinh a` in the mode `m`, on `ax`, from the `exp` kernel `EK` and the polynomial `P`. -/
def sinhKerGM (EK : Binary32 → Binary64) (P : Binary64 → Binary64) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x3e000000#32).toNat then P (extM m (w32 ax))
  else mul64M m (sub64M m (EK (w32 ax)) (EK (w32 (ax ||| 0x80000000#32)))) (f64w wHalf)

/-- `cosh a` in the mode `m`, on `ax`, from the `exp` kernel `EK`. -/
def coshKerGM (EK : Binary32 → Binary64) (ax : BitVec 32) : Binary64 :=
  mul64M m (add64M m (EK (w32 ax)) (EK (w32 (ax ||| 0x80000000#32)))) (f64w wHalf)

end

/-- An odd polynomial within `2^-51·sinh a` of `sinh a` on `[2^-149, 1/8]`, finite. -/
def ShPolyOK (P : Binary64 → Binary64) : Prop :=
  ∀ a : Binary64, Fin64 a → (2 : ℝ) ^ (-149 : ℤ) ≤ val a → val a ≤ 1 / 8 →
    Fin64 (P a) ∧ |val (P a) - Real.sinh (val a)| ≤ 1 / 2 ^ 51 * Real.sinh (val a)

/-- Below the threshold, `|x| / log 2 < 129`. -/
private theorem thr_div_log2 {a : ℝ} (hr : a ≤ 11719932 / 131072) : a / Real.log 2 < 129 := by
  obtain ⟨l1, -⟩ := Mathri.Real.ln2_mem
  have hL : (Mathri.Real.ln2Lo : ℝ) = 235865763225513294137944142764154484399 / 2 ^ 128 := by
    unfold Mathri.Real.ln2Lo; push_cast; ring
  rw [hL] at l1
  have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [l1]
  rw [div_lt_iff₀ hL0]; linarith only [hr, l1]

/-- `E⁺` and `E⁻`, within `2^-45` of `e^a` and `e^-a`. -/
private theorem shEG_spec {EK : Binary32 → Binary64} (hE : EfKerOK EK)
    {x : Binary32} (hx : F32.Fin32 x) (hr : |F32.val x| ≤ 11719932 / 131072) :
    (Fin64 (EK (w32 (wordOf x &&& 0x7fffffff#32))) ∧
      |val (EK (w32 (wordOf x &&& 0x7fffffff#32))) - Real.exp (|F32.val x|)| ≤
        1 / 2 ^ 45 * Real.exp (|F32.val x|)) ∧
    (Fin64 (EK (w32 ((wordOf x &&& 0x7fffffff#32) ||| 0x80000000#32))) ∧
      |val (EK (w32 ((wordOf x &&& 0x7fffffff#32) ||| 0x80000000#32))) - Real.exp (-|F32.val x|)| ≤
        1 / 2 ^ 45 * Real.exp (-|F32.val x|)) := by
  have hL0 : (0 : ℝ) < Real.log 2 := Mathri.Real.log2_pos
  have ha0 := abs_nonneg (F32.val x)
  have hq := thr_div_log2 hr
  have hq0 : 0 ≤ |F32.val x| / Real.log 2 := div_nonneg ha0 hL0.le
  have hfa := F32.abs_fin hx
  have hva := F32.val_abs hx
  constructor
  · rw [w32, ofNatBits_abs32]
    have := hE _ hfa (by rw [hva]; linarith only [hq0]) (by rw [hva]; exact hq)
    rwa [hva] at this
  · rw [w32_negAbs]
    have hfn := F32.neg_fin hfa
    have hvn : F32.val (-(ExecFloat.Binary.abs x)) = -|F32.val x| := by
      rw [F32.val_neg hfa, hva]
    have := hE _ hfn (by rw [hvn, neg_div]; linarith only [hq])
      (by rw [hvn, neg_div]; linarith only [hq0])
    rwa [hvn] at this

/-- `s·0.5` is exact in every mode for `2^-100 ≤ |s| ≤ 2^200`. -/
private theorem half_exactM (m : Mode) {s : Binary64} (hs : Fin64 s) (h1 : 1 / 2 ^ 100 ≤ |val s|)
    (h2 : |val s| ≤ 2 ^ 200) :
    Fin64 (mul64M m s (f64w wHalf)) ∧ val (mul64M m s (f64w wHalf)) = val s / 2 := by
  obtain ⟨hf, hv⟩ := half_spec
  have h1' : (2 : ℝ) ^ (-100 : ℤ) ≤ |val s| := by
    have : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
    rw [this]; exact h1
  have hb : |val s * val (f64w wHalf)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (2 : ℝ) ^ (200 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h2, this]
  obtain ⟨f, e⟩ := mulM_exact m hs hf hb (by rw [hv]; exact onGrid_half (onGrid_val hs) h1')
  exact ⟨f, by rw [e, hv]; ring⟩

/-- `cosh` in any mode: `(E⁺ + E⁻)/2` with one rounding. -/
private theorem cosh_errM {P N s A B E : ℝ} (hE : E ≤ 1 / 2 ^ 199) (hA : 1 ≤ A)
    (hB : 0 < B) (eP : |P - A| ≤ 1 / 2 ^ 45 * A) (eN : |N - B| ≤ 1 / 2 ^ 45 * B)
    (es : |s - (P + N)| ≤ 1 / 4503599627370496 * |P + N| + E) :
    |s / 2 - (A + B) / 2| ≤ 1 / 2 ^ 44 * ((A + B) / 2) ∧ s ≤ (1 + 1 / 2 ^ 44) * (A + B) ∧
      1 / 2 ≤ s := by
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  obtain ⟨n1, n2⟩ := abs_le.1 eN
  have hPN : 0 ≤ P + N := by linarith only [p1, n1, hA, hB]
  rw [abs_of_nonneg hPN] at es
  obtain ⟨s1, s2⟩ := abs_le.1 es
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [p1, p2, n1, n2, s1, s2, hE, hA, hB]
  · linarith only [p1, p2, n1, n2, s1, s2, hE, hA, hB]
  · linarith only [p1, p2, n1, n2, s1, s2, hE, hA, hB]

/-- `sinh` in any mode: `(E⁺ - E⁻)/2` with one rounding, where `E⁺ + E⁻ ≤ 8.2·(E⁺ - E⁻)`. -/
private theorem sinh_errM {P N s A B E : ℝ} (hE : E ≤ 1 / 2 ^ 199) (hAB : 1 / 4 ≤ A - B)
    (hc : A + B ≤ 41 / 5 * (A - B)) (eP : |P - A| ≤ 1 / 2 ^ 45 * A)
    (eN : |N - B| ≤ 1 / 2 ^ 45 * B)
    (es : |s - (P - N)| ≤ 1 / 4503599627370496 * |P - N| + E) :
    |s / 2 - (A - B) / 2| ≤ 1 / 2 ^ 41 * ((A - B) / 2) ∧
      s ≤ (1 + 1 / 2 ^ 41) * ((A - B) / 2) * 2 ∧ 1 / 8 ≤ s := by
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  obtain ⟨n1, n2⟩ := abs_le.1 eN
  have hPN : 0 ≤ P - N := by linarith only [p1, p2, n1, n2, hAB, hc]
  rw [abs_of_nonneg hPN] at es
  obtain ⟨s1, s2⟩ := abs_le.1 es
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [p1, p2, n1, n2, s1, s2, hE, hAB, hc]
  · linarith only [p1, p2, n1, n2, s1, s2, hE, hAB, hc]
  · linarith only [p1, p2, n1, n2, s1, s2, hE, hAB, hc]

/-- **`cosh`'s kernel in any mode**, below the overflow threshold. -/
theorem coshKerGM_spec (m : Mode) {EK : Binary32 → Binary64} (hE : EfKerOK EK)
    {x : Binary32} (hx : F32.Fin32 x) (hr : |F32.val x| ≤ 11719932 / 131072) :
    Fin64 (coshKerGM m EK (wordOf x &&& 0x7fffffff#32)) ∧
      |val (coshKerGM m EK (wordOf x &&& 0x7fffffff#32)) - Real.cosh (F32.val x)| ≤
        1 / 2 ^ 44 * Real.cosh (F32.val x) ∧
      val (coshKerGM m EK (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  obtain ⟨⟨fP, eP⟩, ⟨fN, eN⟩⟩ := shEG_spec hE hx hr
  set ax := wordOf x &&& 0x7fffffff#32
  set a := |F32.val x| with ha
  have hc : Real.cosh (F32.val x) = (Real.exp a + Real.exp (-a)) / 2 := by
    rw [← Real.cosh_abs, Real.cosh_eq]
  have hA : 1 ≤ Real.exp a := Real.one_le_exp (abs_nonneg _)
  have hB := Real.exp_pos (-a)
  have hB1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [abs_nonneg (F32.val x)])
  have hAhi := Mathri.Real.exp_ovf_lo hr
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  obtain ⟨n1, n2⟩ := abs_le.1 eN
  have hbig : |val (EK (w32 ax)) + val (EK (w32 (ax ||| 0x80000000#32)))| ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (131 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_le]; constructor <;> linarith only [this, p1, p2, n1, n2, hA, hB, hB1, hAhi]
  obtain ⟨fs, es⟩ := addM_err m fP fN hbig
  rw [two_u_eq] at es
  obtain ⟨e1, e2, e3⟩ := cosh_errM two_η_le hA hB eP eN es
  obtain ⟨fh, vh⟩ := half_exactM m fs (by
    rw [abs_of_pos (by linarith only [e3])]
    linarith only [e3]) (by
    rw [abs_of_pos (by linarith only [e3])]
    linarith only [e2, hAhi, hB1])
  unfold coshKerGM
  refine ⟨fh, ?_, ?_⟩
  · rw [vh, hc]; exact e1
  · rw [vh]; linarith only [e2, hAhi, hB1]

/-- `sinh`'s kernel in any mode from `1/8` up, below the overflow threshold. -/
private theorem sinhBigGM_spec (m : Mode) {EK : Binary32 → Binary64} (hE : EfKerOK EK)
    {x : Binary32} (hx : F32.Fin32 x)
    (hr : |F32.val x| ≤ 11719932 / 131072) (h8 : 1 / 8 ≤ |F32.val x|) :
    Fin64 (mul64M m (sub64M m (EK (w32 (wordOf x &&& 0x7fffffff#32)))
        (EK (w32 ((wordOf x &&& 0x7fffffff#32) ||| 0x80000000#32)))) (f64w wHalf)) ∧
      |val (mul64M m (sub64M m (EK (w32 (wordOf x &&& 0x7fffffff#32)))
        (EK (w32 ((wordOf x &&& 0x7fffffff#32) ||| 0x80000000#32)))) (f64w wHalf)) -
          Real.sinh (|F32.val x|)| ≤ 1 / 2 ^ 41 * Real.sinh (|F32.val x|) ∧
      val (mul64M m (sub64M m (EK (w32 (wordOf x &&& 0x7fffffff#32)))
        (EK (w32 ((wordOf x &&& 0x7fffffff#32) ||| 0x80000000#32)))) (f64w wHalf)) ≤
        2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  obtain ⟨⟨fP, eP⟩, ⟨fN, eN⟩⟩ := shEG_spec hE hx hr
  set ax := wordOf x &&& 0x7fffffff#32
  set a := |F32.val x| with ha
  have hs : Real.sinh a = (Real.exp a - Real.exp (-a)) / 2 := Real.sinh_eq a
  have hA : 1 ≤ Real.exp a := Real.one_le_exp (abs_nonneg _)
  have hB := Real.exp_pos (-a)
  have hB1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [abs_nonneg (F32.val x)])
  have hAhi := Mathri.Real.exp_ovf_lo hr
  have hcoth := Mathri.Real.cosh_le_coth8 h8
  have hAB : 1 / 4 ≤ Real.exp a - Real.exp (-a) := by
    have := Real.self_le_sinh_iff.2 (abs_nonneg (F32.val x))
    rw [hs] at this; linarith only [this, h8]
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  obtain ⟨n1, n2⟩ := abs_le.1 eN
  have hbig : |val (EK (w32 ax)) - val (EK (w32 (ax ||| 0x80000000#32)))| ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ^ (131 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [abs_le]; constructor <;> linarith only [this, p1, p2, n1, n2, hA, hB, hB1, hAhi]
  obtain ⟨fs, es⟩ := subM_err m fP fN hbig
  rw [two_u_eq] at es
  obtain ⟨e1, e2, e3⟩ := sinh_errM two_η_le hAB hcoth eP eN es
  obtain ⟨fh, vh⟩ := half_exactM m fs (by
    rw [abs_of_pos (by linarith only [e3])]
    linarith only [e3]) (by
    rw [abs_of_pos (by linarith only [e3])]
    linarith only [e2, hAhi, hB])
  refine ⟨fh, ?_, ?_⟩
  · rw [vh, hs]; exact e1
  · rw [vh]; linarith only [e2, hAhi, hB]

/-- **`sinh`'s kernel in any mode**, on a nonzero `x` below the overflow threshold. -/
theorem sinhKerGM_spec (m : Mode) {EK : Binary32 → Binary64} {P : Binary64 → Binary64}
    (hE : EfKerOK EK) (hP : ShPolyOK P) {x : Binary32} (hx : F32.Fin32 x)
    (hr : |F32.val x| ≤ 11719932 / 131072) (h0 : F32.val x ≠ 0) :
    Fin64 (sinhKerGM m EK P (wordOf x &&& 0x7fffffff#32)) ∧
      |val (sinhKerGM m EK P (wordOf x &&& 0x7fffffff#32)) - Real.sinh (|F32.val x|)| ≤
        1 / 2 ^ 41 * Real.sinh (|F32.val x|) ∧
      val (sinhKerGM m EK P (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  have h8 : F32.wordAbs32 0x3e000000 = 1 / 8 := by unfold F32.wordAbs32; norm_num
  have hc := F32.word_cmp32 hx (c := 0x3e000000) (by norm_num)
  rw [h8, ← ax_toNat] at hc
  have hs0 : 0 ≤ Real.sinh (|F32.val x|) := Real.sinh_nonneg_iff.2 (abs_nonneg _)
  unfold sinhKerGM
  split_ifs with hb
  · have hlt := hc.1 hb
    have hfa := F32.abs_fin hx
    obtain ⟨fa, va⟩ := extM_spec m hfa
    have hw : w32 (wordOf x &&& 0x7fffffff#32) = ExecFloat.Binary.abs x := by
      rw [w32, ofNatBits_abs32]
    rw [hw]
    rw [F32.val_abs hx] at va
    obtain ⟨f, e⟩ := hP _ fa (by rw [va]; exact f32_min hx h0) (by rw [va]; exact hlt.le)
    rw [va] at e
    have h3 := sinh_le_three (by linarith only [hlt])
    refine ⟨f, e.trans (by linarith only [hs0]), ?_⟩
    have := (abs_le.1 e).2
    linarith only [this, h3, hs0]
  · have h8' : 1 / 8 ≤ |F32.val x| := by
      have : ¬ (wordOf x &&& 0x7fffffff#32).toNat < 0x3e000000 := hb
      rcases Nat.lt_or_ge 0x3e000000 (wordOf x &&& 0x7fffffff#32).toNat with h | h
      · exact (hc.2.2 h).le
      · exact (hc.2.1 (by omega)).ge
    exact sinhBigGM_spec m hE hx hr h8'

end Mathri.Sinh
