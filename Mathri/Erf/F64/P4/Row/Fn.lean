/-
The binary64 `erf` within `2^4` ulp with FMA (docs/erf.md): the cells of `mathri_erff_cr` on a binary64
argument (`Mathri.Erf.est64Fn`), within `2^-50` of `erf x`, relative, by the certificates of the binary32
function; another program within `2^4` ulp takes the other inputs. No axiom.
-/
module

public import Mathri.Erf.F32.CR.Estrin.Spec
public import Mathri.Erf.F64.EstFn
public import Mathri.Erf.Spec
import Mathri.F64.Class
import all Mathri.Erf.F32.CR.Estrin.Spec
@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Numerics

/-- **The kernel** in a cell: relative accuracy `2^-50`. -/
theorem est64Erf_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1} (h : EstErfOK T near g)
    {x : Binary64} (hi : (mag64I 4 62 x).toNat < 125) (h0 : Fin64 x → 1 / 2 ^ 149 ≤ |val x|) :
    Fin64 x ∧ Fin64 (est64Ker ⟨4, 62, 125, T⟩ x) ∧
      |val (est64Ker ⟨4, 62, 125, T⟩ x) - erf (val x)| ≤ 1 / 2 ^ 50 * |erf (val x)| := by
  obtain ⟨hx, -, -, hd, hrf, hrv⟩ := magic_red64 (k := 4) (J := 62) (N := 125) (Or.inl rfl)
    (by norm_num) (by norm_num) hi
  set i := (mag64I 4 62 x).toNat with hid
  have hib : (mag64I 4 62 x).setWidth 32 = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hc : (((i : ℤ) - (62 : ℕ) : ℤ) : ℝ) / 2 ^ 4 = (estC i : ℝ) := by
    unfold estC; push_cast; norm_num
  rw [hc] at hd hrv
  have hd' : |val (x - mag64T 4 x)| ≤ ((1 / 32 : ℚ) : ℝ) := by
    rw [hrv]; push_cast; exact hd.trans (by norm_num)
  refine ⟨hx, ?_⟩
  unfold est64Ker
  dsimp only
  rw [hib]
  have hB : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
  rw [← hB]
  by_cases h62 : i = 62
  · obtain ⟨w1, w3, w5, w7, N, n, m, hr, hok⟩ := h.zero
    have hz : (estC i : ℝ) = 0 := by rw [h62]; unfold estC; norm_num
    rw [hz, sub_zero] at hrv
    rw [h62, show BitVec.ofNat 32 62 = 62#32 from rfl, hr, ← hrv]
    exact row0_spec hok hrf (by rw [hrv]; exact h0 hx) (by push_cast at hd'; exact hd')
  · obtain ⟨C, hS⟩ := h.cells i hi h62
    obtain ⟨hS1, hS2⟩ := Bool.and_eq_true_iff.1 hS
    obtain ⟨yf, a, b, ha, hb, hy⟩ := cellOK_spec hS1 hS2 hrf hd'
    have e : (estC i : ℝ) + val (x - mag64T 4 x) = val x := by rw [hrv]; ring
    have hl := erfLow_le (c := estC i) ha hb
    rw [e] at hy hl
    refine ⟨yf, ?_⟩
    push_cast at hy
    rw [zero_add, one_mul] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left hl erfB_pos.le)

/-- **The program** keeps `2^4` ulp, given another that does. -/
theorem est64ErfFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g₀ : Fn1} (h : EstErfOK T near g₀)
    {g : Fn1D} (hg : ErfSpec64 g.run 4) (slow name : String) :
    ErfSpec64 (est64Fn ⟨4, 62, 125, T⟩ g slow name).run 4 := by
  rw [show (est64Fn ⟨4, 62, 125, T⟩ g slow name).run = est64F ⟨4, 62, 125, T⟩ g.run from
    funext (est64Fn_run _ (by norm_num) g slow name)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have cs : ∀ x : Binary64, est64F ⟨4, 62, 125, T⟩ g.run x = g.run x ∨ (Fin64 x ∧ 1 / 2 ^ 149 ≤ |val x| ∧
      Fin64 (est64F ⟨4, 62, 125, T⟩ g.run x) ∧
      |val (est64F ⟨4, 62, 125, T⟩ g.run x) - erf (val x)| ≤ 2 ^ ((4 : ℕ) : ℤ) * ulp (erf (val x))) := by
    intro x
    unfold est64F
    split_ifs with hi ht
    · exact .inl rfl
    · obtain ⟨hx, yf, ye⟩ := est64Erf_spec h hi (fun hx => est64_ge hx ht)
      exact .inr ⟨hx, est64_ge hx ht, yf, to_ulp64 (p := 4) (by norm_num) (by norm_num) ye⟩
    · exact .inl rfl
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → est64F ⟨4, 62, 125, T⟩ g.run x = g.run x := by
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

end Mathri.Erf
