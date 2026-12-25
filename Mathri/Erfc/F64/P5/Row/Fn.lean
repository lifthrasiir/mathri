/-
The binary64 `erfc` within `2^5` ulp with FMA (docs/erfc.md): the cells of `mathri_erfcf_cr` on a binary64
argument (`Mathri.Erf.est64Fn`), within `2^-49` of `erfc x`, relative, by the certificates of the binary32
function; another program within `2^5` ulp takes the other inputs. No axiom.
-/
module

public import Mathri.Erfc.F32.CR.Estrin.Spec
public import Mathri.Erf.F64.EstFn
public import Mathri.Erfc.Spec
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Numerics

/-- **The kernel** in a cell: relative accuracy `2^-49`. -/
theorem est64Erfc_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1} (h : EstErfcOK T near g)
    {x : Binary64} (hi : (mag64I 5 125 x).toNat < 221) :
    Fin64 x ∧ Fin64 (est64Ker ⟨5, 125, 221, T⟩ x) ∧
      |val (est64Ker ⟨5, 125, 221, T⟩ x) - erfc (val x)| ≤ 1 / 2 ^ 49 * |erfc (val x)| := by
  obtain ⟨hx, -, -, hd, hrf, hrv⟩ := magic_red64 (k := 5) (J := 125) (N := 221) (Or.inr rfl)
    (by norm_num) (by norm_num) hi
  set i := (mag64I 5 125 x).toNat with hid
  have hib : (mag64I 5 125 x).setWidth 32 = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hc : (((i : ℤ) - (125 : ℕ) : ℤ) : ℝ) / 2 ^ 5 = (estC i : ℝ) := by
    unfold estC; push_cast; norm_num
  rw [hc] at hd hrv
  have hd' : |val (x - mag64T 5 x)| ≤ ((1 / 64 : ℚ) : ℝ) := by
    rw [hrv]; push_cast; exact hd.trans (by norm_num)
  refine ⟨hx, ?_⟩
  unfold est64Ker
  dsimp only
  rw [hib]
  obtain ⟨C, hS⟩ := h.cells i hi
  obtain ⟨hS1, hS2⟩ := Bool.and_eq_true_iff.1 hS
  obtain ⟨yf, a, b, -, hb, hy⟩ := cellOK_spec hS1 hS2 hrf hd'
  have e : (estC i : ℝ) + val (x - mag64T 5 x) = val x := by rw [hrv]; ring
  have hl : (erfcLow (estC i) a b : ℝ) ≤ erfc (val x) := by
    have h1 := ((Enclosure.converges_erf (estC i + b)).contains 90).2
    have h2 : erf (val x) ≤ erf ((estC i + b : ℚ) : ℝ) :=
      strictMono_erf.monotone (by push_cast; rw [← e]; linarith only [hb])
    unfold erfcLow erfc; push_cast; linarith only [h1, h2]
  rw [e] at hy
  refine ⟨yf, ?_⟩
  have hB : (erfcB : ℝ) = 1 / 2 ^ 49 := by unfold erfcB; push_cast; ring
  rw [hB] at hy
  have h3 := mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 49)
  have h4 : ((1 : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) * erf (val x) = erfc (val x) := by
    unfold erfc; push_cast; ring
  rw [h4] at hy
  exact hy.trans h3

/-- **The program** keeps `2^5` ulp, given another that does. -/
theorem est64ErfcFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g₀ : Fn1} (h : EstErfcOK T near g₀)
    {g : Fn1D} (hg : ErfcSpec64 g.run 5) (slow name : String) :
    ErfcSpec64 (est64Fn ⟨5, 125, 221, T⟩ g slow name).run 5 := by
  rw [show (est64Fn ⟨5, 125, 221, T⟩ g slow name).run = est64F ⟨5, 125, 221, T⟩ g.run from
    funext (est64Fn_run _ (by norm_num) g slow name)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have cs : ∀ x : Binary64, est64F ⟨5, 125, 221, T⟩ g.run x = g.run x ∨ (Fin64 x ∧ 1 / 2 ^ 149 ≤ |val x| ∧
      Fin64 (est64F ⟨5, 125, 221, T⟩ g.run x) ∧
      |val (est64F ⟨5, 125, 221, T⟩ g.run x) - erfc (val x)| ≤ 2 ^ ((5 : ℕ) : ℤ) * ulp (erfc (val x))) := by
    intro x
    unfold est64F
    split_ifs with hi ht
    · exact .inl rfl
    · obtain ⟨hx, yf, ye⟩ := est64Erfc_spec h hi
      exact .inr ⟨hx, est64_ge hx ht, yf, to_ulp64 (p := 5) (by norm_num) (by norm_num) ye⟩
    · exact .inl rfl
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → est64F ⟨5, 125, 221, T⟩ g.run x = g.run x := by
    intro x hx
    rcases cs x with e | ⟨e1, e2, -⟩
    · exact e
    · exact absurd ⟨e1, fun e => by rw [e, abs_zero] at e2; norm_num at e2⟩ hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases cs x with e | ⟨-, -, yf, ye⟩
    · rw [e]; exact g1 x hx
    · exact ⟨yf, ye⟩
  · rw [off x fun h => nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

end Mathri.Erfc
