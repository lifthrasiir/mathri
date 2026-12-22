/-
The words of `compoundnf_in` (`Mathri.Pow.InN`) from a binary64 value, with `c = RN32(·)` and `w`
its word:

* `cmTailW e`, for `e` the exact result: `w` for `c < e`, `w - 1` for `e < c`, `w + 2^31` for
  `e = c` (`cmTailW_spec`, by the neighbours of `c`);
* `cmCellW z`, for `z` in one cell of the 25-bit grid with the result (`CellOf`): `w - 1` for
  `z < c`, else `w` (`cmCellW_spec`, from `Mathri.F32.tail2FM`);
* `cmZivIn e s`, Ziv's test of `compoundnf_cr` for intervals, on `E` within `2^-37·R` of `R`:
  from `2^128 - 2^103` up `[max, +∞]`; `w` where `c < E·(1 - 2^-36)`, `w - 1` where
  `E·(1 + 2^-36) < c`, otherwise the slow path's word `s` (`cmZivIn_spec`).
-/
module

public import Mathri.Compoundn.F32.CR.Core
public import Mathri.Pow.F32.IN.Ends
public import Mathri.Pow.F32.IN.Fn
public import Mathri.Cbrt.F32.CellOf
public import Mathri.F32.EndsSel
import Mathri.Rootn.F32.CR.Tail
import Mathri.Rootn.F32.CR.Grid
import Mathri.Rootn.F32.IN.TailSpec
import Mathri.Pow.F32.IN.Mag
import Mathri.F64.Cvt
import Mathri.F64.Mode
import Mathri.F32.EndsX
import Mathri.F32.CellIn
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Rootn (onGrid_wordVal wordVal_lt_succ word_or_sign pmul valW)

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- The word of the exact `e`. -/
def cmTailW (e : Binary64) : BitVec 32 :=
  let c := rndF e
  if decide (extF c < e) then wordOf c
  else if decide (e < extF c) then wordOf c - 1#32
  else wordOf c ||| 0x80000000#32

/-- The word of a value in the cell of `z`. -/
def cmCellW (z : Binary64) : BitVec 32 :=
  let c := rndF z
  if decide (z < extF c) then wordOf c - 1#32 else wordOf c

/-- Ziv's test for intervals on `E`, else the slow path's word `s`. -/
def cmZivIn (e : Binary64) (s : BitVec 32) : BitVec 32 :=
  if decide (e < f64w wOvf) then
    let c := rndF e
    if decide (extF c < e * f64w wClo) then wordOf c
    else if decide (e * f64w wChi < extF c) then wordOf c - 1#32
    else s
  else 0x7f800000#32

/-! ## The proofs -/

private theorem wOvf_spec : Fin64 (f64w wOvf) ∧ val (f64w wOvf) = 2 ^ 128 - 2 ^ 103 := by
  refine ⟨by decide, ?_⟩
  rw [show f64w wOvf = (ExecFloat.Binary.ofNatBits 0x47effffff0000000 : Binary64) from rfl,
    val_of_word _ (by decide) (by decide)]
  have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x47effffff0000000 : Binary64) =
    0x47effffff0000000 := by decide
  rw [this]; norm_num

/-- `RN32(e)` of a positive `e` below the overflow threshold: finite, its word, and nearest. -/
private theorem rn_word {e : Binary64} (hef : Fin64 e) (he0 : 0 < val e)
    (hvO : val e < 2 ^ 128 - 2 ^ 103) :
    F32.Fin32 (rndF e) ∧ ExecFloat.Binary.toNatBits (rndF e) < 0x7f800000 ∧
      F32.val (rndF e) = F32.wordVal (ExecFloat.Binary.toNatBits (rndF e)) ∧
      (wordOf (rndF e)).toNat = ExecFloat.Binary.toNatBits (rndF e) ∧
      (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits (rndF e)) : Binary32) = rndF e ∧
      ∀ w : ℕ, |F32.val (rndF e) - val e| ≤ |F32.wordVal w - val e| := by
  obtain ⟨cf, cv⟩ := rnd_spec_ovf hef he0.le (by norm_num at hvO ⊢; linarith only [hvO])
  have hb31 := rnd_bits_pos hef he0
  have hfw := (F32.fin_iff_word _).1 cf
  refine ⟨cf, by omega, F32.val_eq_wordVal cf hb31, ?_, ExecFloat.Binary.ofNatBits_toNatBits _,
    fun w => ?_⟩
  · rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  · have := Mathri.F32.round_nearest (onGrid_wordVal w) (val e); rwa [← cv] at this

/-- `c < e`, `c` nearest: `e` below the next word. -/
private theorem next_above {g e : ℝ} {k : ℕ} (hg : g = F32.wordVal k) (hgv : g < e)
    (hn : |g - e| ≤ |F32.wordVal (k + 1) - e|) : e < F32.wordVal (k + 1) := by
  have hy := wordVal_lt_succ k
  rw [← hg] at hy
  rw [abs_of_neg (by linarith only [hgv])] at hn
  by_contra h
  rw [not_lt] at h
  rw [abs_of_nonpos (by linarith only [h])] at hn
  linarith only [hn, hy]

/-- `e < c`, `c` nearest: `e` above the previous word. -/
private theorem prev_below {g e : ℝ} {k : ℕ} (hk : 1 ≤ k) (hg : g = F32.wordVal k) (hvg : e < g)
    (hn : |g - e| ≤ |F32.wordVal (k - 1) - e|) : F32.wordVal (k - 1) < e := by
  have hy : F32.wordVal (k - 1) < F32.wordVal k := F32.wordVal_lt (by omega)
  rw [← hg] at hy
  rw [abs_of_pos (by linarith only [hvg])] at hn
  by_contra h
  rw [not_lt] at h
  rw [abs_of_nonneg (by linarith only [h])] at hn
  linarith only [hn, hy]

/-- **The word of the exact `e`**, positive below `2^128 - 2^103`. -/
theorem cmTailW_spec {e : Binary64} (hef : Fin64 e) (he0 : 0 < val e)
    (hvO : val e < 2 ^ 128 - 2 ^ 103) : InN (cmTailW e).toNat (val e) := by
  obtain ⟨cf, hk, hgk, hwk, hcw, hRN⟩ := rn_word hef he0 hvO
  obtain ⟨xf, xv⟩ := ext_spec cf
  set c := rndF e with hcd
  set k := ExecFloat.Binary.toNatBits c with hkd
  unfold cmTailW
  dsimp only
  by_cases hA : extF c < e
  · rw [ite_eq_left (decide_eq_true hA), hwk]
    rw [lt_iff xf hef, xv] at hA
    refine ⟨k, k + 1, by omega, .inl ⟨rfl, .inl rfl⟩, enclX_step hk (by rw [hcw]; exact hA) ?_⟩
    by_cases hk1 : k + 1 = 0x7f800000
    · exact .inl hk1
    right
    rw [valW (by omega)]
    exact next_above hgk hA (hRN (k + 1))
  rw [ite_eq_right (by simpa using hA)]
  rw [lt_iff xf hef, xv, not_lt] at hA
  have hg0 : 0 < F32.val c := lt_of_lt_of_le he0 hA
  have hk1 := (F32.word_pos cf hg0).1
  by_cases hB : e < extF c
  · rw [ite_eq_left (decide_eq_true hB)]
    rw [lt_iff hef xf, xv] at hB
    have hsub : (wordOf c - 1#32).toNat = k - 1 := by
      rw [BitVec.toNat_sub, hwk]; simp only [BitVec.toNat_ofNat]; omega
    rw [hsub]
    have e1 : k - 1 + 1 = k := by omega
    have h1 : F32.val (ExecFloat.Binary.ofNatBits (k - 1) : Binary32) < val e := by
      rw [valW (by omega)]; exact prev_below hk1 hgk hB (hRN (k - 1))
    have h2 : val e < F32.val (ExecFloat.Binary.ofNatBits (k - 1 + 1) : Binary32) := by
      rw [e1, hcw]; exact hB
    have := enclX_step (L := k - 1) (by omega) h1 (.inr h2)
    rw [e1] at this
    exact ⟨k - 1, k, by omega, .inl ⟨by omega, .inl rfl⟩, this⟩
  · rw [ite_eq_right (by simpa using hB)]
    rw [lt_iff hef xf, xv, not_lt] at hB
    have he : val e = F32.val c := le_antisymm hA hB
    have hor : (wordOf c ||| 0x80000000#32).toNat = k + 2 ^ 31 := by
      have := word_or_sign (c := k) (by omega)
      rwa [show BitVec.ofNat 32 k = wordOf c from rfl] at this
    rw [hor, he]
    refine ⟨k, k, by omega, .inr ⟨rfl, rfl⟩, ?_⟩
    rw [hcw]
    exact F32.enclX_self cf

/-- **The word of a value `T` in the cell of `z`**, `2^-149 ≤ T`. -/
theorem cmCellW_spec {T : ℝ} {z : Binary64} (h : Mathri.Cbrt.F32.CellOf T z)
    (hT : 2 ^ (-149 : ℤ) ≤ T) : InN (cmCellW z).toNat T := by
  have hT0 : 0 < T := lt_of_lt_of_le (zpow_pos (by norm_num) _) hT
  have hE := h.enclX2 .nearest (by rw [abs_of_pos hT0]; exact hT)
  obtain ⟨fz, hz0, hzs, hmax, -⟩ := h
  have hzp : 0 < val z := by
    rcases lt_or_gt_of_ne hz0 with hn | hp
    · exact absurd (hzs.1 hn) (not_lt.2 hT0.le)
    · exact hp
  obtain ⟨cf, cv⟩ := Mathri.F32.rndM_roundAt .nearest fz (by rw [← F32.maxR]; exact hmax)
  have hr : F64.rndM .nearest z = rndF z := rfl
  have hx : F64.extM .nearest (rndF z) = extF (rndF z) := rfl
  rw [hr] at cf cv
  set c := rndF z with hcd
  have hb31 : ExecFloat.Binary.toNatBits c < 2 ^ 31 := rnd_bits_pos fz hzp
  have hfw := (F32.fin_iff_word _).1 cf
  have hk : ExecFloat.Binary.toNatBits c ≤ 0x7f7fffff := by omega
  set k := ExecFloat.Binary.toNatBits c with hkd
  have hwk : (wordOf c).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsh : wordOf c >>> 31 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hwk, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    exact Nat.div_eq_of_lt hb31
  have hd : (0#32 - wordOf c >>> 31) ||| 1#32 = 1#32 := by rw [hsh]; decide
  unfold Mathri.F32.tail2FM at hE
  simp only [hr, hx] at hE
  rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) = wordOf c from rfl, hd] at hE
  unfold cmCellW
  dsimp only
  rw [← hcd]
  by_cases ht : z < extF c
  · simp only [decide_eq_true ht, ite_true] at hE ⊢
    obtain ⟨xf, xv⟩ := ext_spec cf
    have hc0 : 0 < F32.val c := by rw [lt_iff fz xf, xv] at ht; linarith only [ht, hzp]
    have hk1 := (F32.word_pos cf hc0).1
    have hsub : (wordOf c - 1#32).toNat = k - 1 := by
      rw [BitVec.toNat_sub, hwk]; simp only [BitVec.toNat_ofNat]; omega
    rw [hsub, hwk] at hE
    rw [hsub]
    refine ⟨k - 1, k, by omega, .inl ⟨by omega, .inl rfl⟩, hE⟩
  · simp only [decide_eq_false ht, Bool.false_eq_true, ite_false] at hE ⊢
    have hadd : (wordOf c + 1#32).toNat = k + 1 := by
      rw [BitVec.toNat_add, hwk]; simp only [BitVec.toNat_ofNat]; omega
    rw [hadd, hwk] at hE
    rw [hwk]
    exact ⟨k, k + 1, hk, .inl ⟨rfl, .inl rfl⟩, hE⟩

set_option maxHeartbeats 800000 in
/-- **Ziv's test for intervals**: with `E` within `2^-37·R` of `R ∈ [2^-160, 2^130]`, the word
encloses `R` given that the slow path's does. -/
theorem cmZivIn_spec {e : Binary64} (hef : Fin64 e) {R : ℝ} (hR0 : 1 / 2 ^ 160 ≤ R)
    (hR1 : R ≤ 2 ^ 130) (he : |val e - R| ≤ 1 / 2 ^ 36 / 2 * R) {s : BitVec 32}
    (hs : InN s.toNat R) : InN (cmZivIn e s).toNat R := by
  obtain ⟨fL, vL⟩ := wClo_spec
  obtain ⟨fH, vH⟩ := wChi_spec
  obtain ⟨fO, vO⟩ := wOvf_spec
  have he' := abs_le.1 he
  have hR0' : 0 < R := lt_of_lt_of_le (by norm_num) hR0
  have hv0 : R * (1 - 1 / 2 ^ 37) ≤ val e := by linarith only [he'.1]
  have hv1 : val e ≤ R * (1 + 1 / 2 ^ 37) := by linarith only [he'.2]
  have he0 : 0 < val e := lt_of_lt_of_le (by nlinarith only [hR0']) hv0
  have he1 : val e ≤ 2 ^ 131 := by nlinarith only [hv1, hR1]
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  have hu : u = 1 / 2 ^ 53 := by norm_num
  unfold cmZivIn
  by_cases ho : e < f64w wOvf
  swap
  · simp only [decide_eq_false ho, Bool.false_eq_true, ite_false]
    have h : 2 ^ 128 - 2 ^ 103 ≤ val e := by rw [lt_iff hef fO, vO] at ho; exact not_lt.1 ho
    exact in_inf (by linarith only [h, hv1])
  simp only [decide_eq_true ho, ite_true]
  have hvO : val e < 2 ^ 128 - 2 ^ 103 := by rw [lt_iff hef fO, vO] at ho; exact ho
  obtain ⟨cf, hk, hgk, hwk, hcw, hRN⟩ := rn_word hef he0 hvO
  obtain ⟨xf, xv⟩ := ext_spec cf
  set c := rndF e with hcd
  set k := ExecFloat.Binary.toNatBits c with hkd
  obtain ⟨mL, lL, uL⟩ := pmul hef fL vL (by norm_num) (by norm_num) he0.le he1
  obtain ⟨mH, lH, uH⟩ := pmul hef fH vH (by norm_num) (by norm_num) he0.le he1
  rw [hu] at lL uL lH uH
  by_cases hA : extF c < e * f64w wClo
  · -- `c` below `R`: `[c, c + 1]`
    simp only [decide_eq_true hA, ite_true]
    rw [lt_iff xf mL, xv] at hA
    rw [hwk]
    have hgv : F32.val c < val e := by linarith only [hA, uL, hv0, hR0, hη]
    refine ⟨k, k + 1, by omega, .inl ⟨rfl, .inl rfl⟩, enclX_step hk ?_ ?_⟩
    · rw [hcw]; linarith only [hA, uL, hv1, hη, hR0]
    · by_cases hk1 : k + 1 = 0x7f800000
      · exact .inl hk1
      right
      rw [valW (by omega)]
      have hyv := next_above hgk hgv (hRN (k + 1))
      have hn := hRN (k + 1)
      rw [abs_of_neg (by linarith only [hgv]), abs_of_pos (by linarith only [hyv])] at hn
      linarith only [hn, hA, uL, hv0, hη, hR0]
  simp only [decide_eq_false hA, Bool.false_eq_true, ite_false]
  rw [lt_iff xf mL, xv, not_lt] at hA
  have hg0 : 0 < F32.val c := lt_of_lt_of_le (by linarith only [lL, hv0, hη, hR0]) hA
  have hk1 := (F32.word_pos cf hg0).1
  by_cases hB : e * f64w wChi < extF c
  · -- `c` above `R`: `[c - 1, c]`
    simp only [decide_eq_true hB, ite_true]
    rw [lt_iff mH xf, xv] at hB
    have hsub : (wordOf c - 1#32).toNat = k - 1 := by
      rw [BitVec.toNat_sub, hwk]; simp only [BitVec.toNat_ofNat]; omega
    rw [hsub]
    have hvg : val e < F32.val c := by linarith only [hB, lH, hv0, hR0, hη]
    have e1 : k - 1 + 1 = k := by omega
    have h1 : F32.val (ExecFloat.Binary.ofNatBits (k - 1) : Binary32) < R := by
      rw [valW (by omega)]
      have hyv := prev_below hk1 hgk hvg (hRN (k - 1))
      have hn := hRN (k - 1)
      rw [abs_of_pos (by linarith only [hvg]), abs_of_neg (by linarith only [hyv])] at hn
      linarith only [hn, hB, lH, hv1, hη, hR0]
    have h2 : R < F32.val (ExecFloat.Binary.ofNatBits (k - 1 + 1) : Binary32) := by
      rw [e1, hcw]; linarith only [hB, lH, hv0, hη, hR0]
    have := enclX_step (L := k - 1) (by omega) h1 (.inr h2)
    rw [e1] at this
    exact ⟨k - 1, k, by omega, .inl ⟨by omega, .inl rfl⟩, this⟩
  · simp only [decide_eq_false hB, Bool.false_eq_true, ite_false]
    exact hs

end Mathri.Compoundn
