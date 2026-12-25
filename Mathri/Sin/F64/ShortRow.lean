/-
The rows of the shared `sin`/`cos` table, as the fast `pN` kernels of `Mathri.Sin.F64.Short` read them,
and the sizes of `sin a`, `ρ` against `sin(a + ρ)`, `a = Kπ/128`.

`shRowsOK` checks what `D1Tab.ok` does not say: the low part of a cosine is at most `2^-54`, and a row
has `sin a = 0`, `cos a = ±1` exactly or `|sin a| ≥ 0.02454`, and the same with `sin` and `cos` exchanged.
-/
module

public import Mathri.Sin.F64.FnIR
public import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.Table
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- One pair is `0`, the other `±1`, or both are large enough. -/
def shPairOK (a al b bl : ℚ) : Bool :=
  (decide (a = 0) && decide (al = 0) && decide (|b| = 1) && decide (bl = 0)) ||
    decide (2454 / 100000 ≤ |a|)

/-- The rows from `4·n` numbers. -/
def shRowsOK : List ℚ → Bool
  | s :: sl :: c :: cl :: rest =>
    decide (|sl| ≤ 1 / 2 ^ 54) && decide (|cl| ≤ 1 / 2 ^ 54) && decide (|cl| ≤ 1 / 2 ^ 52 * |c|) && shPairOK s sl c cl &&
      shPairOK c cl s sl && shRowsOK rest
  | _ => true

theorem shRowsOK_spec : ∀ {l : List ℚ}, shRowsOK l = true → ∀ i, 4 * i + 3 < l.length →
    |l.getD (4 * i + 1) 0| ≤ 1 / 2 ^ 54 ∧ |l.getD (4 * i + 3) 0| ≤ 1 / 2 ^ 54 ∧
      |l.getD (4 * i + 3) 0| ≤ 1 / 2 ^ 52 * |l.getD (4 * i + 2) 0| ∧
      shPairOK (l.getD (4 * i) 0) (l.getD (4 * i + 1) 0) (l.getD (4 * i + 2) 0) (l.getD (4 * i + 3) 0) = true ∧
      shPairOK (l.getD (4 * i + 2) 0) (l.getD (4 * i + 3) 0) (l.getD (4 * i) 0) (l.getD (4 * i + 1) 0) = true
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | [_, _], _, i, hi => by simp at hi
  | [_, _, _], _, i, hi => by simp at hi
  | s :: sl :: c :: cl :: rest, h, i, hi => by
    simp only [shRowsOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨h1, h2, h2', h3, h4, h5⟩ := h
    cases i with
    | zero => exact ⟨h1, h2, h2', h3, h4⟩
    | succ i =>
      have hl : 4 * i + 3 < rest.length := by simp at hi; omega
      have := shRowsOK_spec h5 i hl
      simpa [show 4 * (i + 1) = 4 * i + 1 + 1 + 1 + 1 by ring, List.getD_cons_succ] using this

/-- A pair, on the reals: `0` against an exact `±1`, or large. -/
def ShPair (a al b bl : ℝ) : Prop := (a = 0 ∧ al = 0 ∧ |b| = 1 ∧ bl = 0) ∨ 2454 / 100000 ≤ |a|

theorem shPairOK_spec {a al b bl : ℚ} (h : shPairOK a al b bl = true) : ShPair a al b bl := by
  simp only [shPairOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨h1, h2, h3, h4⟩ | h
  · left; refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  · right; have : ((2454 / 100000 : ℚ) : ℝ) ≤ ((|a| : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this; exact this

/-- The word `c` of the row `i mod 256`. -/
def shWord (ws : List (BitVec 64)) (i : BitVec 32) (c : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + c).toNat % ws.length) 0).toNat

/-- The facts of a row for `S = sin a`, `C = cos a`. -/
structure ShRow (sh sl ch cl : Binary64) (S C : ℝ) : Prop where
  f0 : Fin64 sh
  f1 : Fin64 sl
  f2 : Fin64 ch
  f3 : Fin64 cl
  bS : |S| ≤ 1
  bC : |C| ≤ 1
  bs : |val sh| ≤ 1
  bc : |val ch| ≤ 1
  bsl : |val sl| ≤ 1 / 2 ^ 54
  bcl : |val cl| ≤ 1 / 2 ^ 54
  rsl : |val sl| ≤ 1 / 2 ^ 52 * |val sh|
  rcl : |val cl| ≤ 1 / 2 ^ 52 * |val ch|
  tS : |val sh + val sl - S| ≤ 1 / 2 ^ 60 * |S|
  tC : |val ch + val cl - C| ≤ 1 / 2 ^ 60 * |C|
  pS : ShPair (val sh) (val sl) (val ch) (val cl)
  pC : ShPair (val ch) (val cl) (val sh) (val sl)

/-- `cos(Kπ/128)` is `0` or at least `1/64`. -/
theorem sh_cos_zero (K : ℤ) : Real.cos (K * Real.pi / 128) = 0 ∨ 1 / 64 ≤ |Real.cos (K * Real.pi / 128)| := by
  obtain ⟨m, h, -⟩ := sin_ge_dist (K * Real.pi / 128 + Real.pi / 2)
  rw [Real.sin_add_pi_div_two] at h
  have e : K * Real.pi / 128 + Real.pi / 2 - m * Real.pi = ((K + 64 - 128 * m : ℤ) : ℝ) * (Real.pi / 128) := by
    push_cast; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 128)] at h
  by_cases h0 : K + 64 - 128 * m = 0
  · left
    have : K * Real.pi / 128 = m * Real.pi - Real.pi / 2 := by
      rw [h0, Int.cast_zero, zero_mul] at e; linarith only [e]
    rw [this, Real.cos_sub_pi_div_two, Real.sin_int_mul_pi]
  · right
    have h1 : (1 : ℝ) ≤ |((K + 64 - 128 * m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    refine le_trans ?_ h
    have hp := Real.pi_pos
    rw [show 2 / Real.pi * (|((K + 64 - 128 * m : ℤ) : ℝ)| * (Real.pi / 128)) =
      |((K + 64 - 128 * m : ℤ) : ℝ)| / 64 by field_simp; ring]
    linarith only [h1]

/-- What the kernels ask of the table. -/
structure ShTab (T : D1Tab) : Prop where
  ok : T.ok = true
  cr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true
  rows : shRowsOK T.qs = true

theorem sh_row {T : D1Tab} (hT : ShTab T) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) :
    ShRow (shWord T.ws i 0#32) (shWord T.ws i 1#32) (shWord T.ws i 2#32) (shWord T.ws i 3#32)
      (Real.sin (K * Real.pi / 128)) (Real.cos (K * Real.pi / 128)) := by
  obtain ⟨hok, hcr, hr⟩ := hT
  have hlen : T.ws.length = 1024 ∧ T.qs.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact ⟨hok.1, hok.2.1⟩
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, -, -⟩, ⟨hCH, -, -, -⟩⟩ := d1Tab_spec hok hj
  have hK : (K % 256).toNat = i.toNat % 256 := by omega
  obtain ⟨hsK, hcK⟩ := sincos_mod256 K
  rw [hK] at hsK hcK
  obtain ⟨uS, uC⟩ := D1Tab.entriesCR hok hcr hj
  obtain ⟨-, v0⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 0) (by omega)
  obtain ⟨-, v1⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 1) (by omega)
  obtain ⟨-, v2⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 2) (by omega)
  obtain ⟨-, v3⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 3) (by omega)
  rw [← hsK] at uS; rw [← hcK] at uC
  obtain ⟨q1, q3, q3', qs, qc⟩ := shRowsOK_spec hr (i.toNat % 256) (by rw [hlen.2]; omega)
  have e : ∀ c : BitVec 32, c.toNat < 4 → shWord T.ws i c =
      ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + c.toNat) 0).toNat := fun c hc => by
    unfold shWord
    rw [hlen.1, show c = BitVec.ofNat 32 c.toNat by simp, d1_idx4 i _ hc]
    simp
  rw [e 0#32 (by decide), e 1#32 (by decide), e 2#32 (by decide), e 3#32 (by decide)]
  change ShRow (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 0) 0).toNat)
    (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 1) 0).toNat)
    (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 2) 0).toNat)
    (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 3) 0).toNat) _ _
  have r1 : |val (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 1) 0).toNat : Binary64)| ≤
      1 / 2 ^ 54 := by
    rw [v1]; have : ((|T.qs.getD (4 * (i.toNat % 256) + 1) 0| : ℚ) : ℝ) ≤ ((1 / 2 ^ 54 : ℚ) : ℝ) := by
      exact_mod_cast q1
    push_cast at this; exact this
  have r3 : |val (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 3) 0).toNat : Binary64)| ≤
      1 / 2 ^ 54 := by
    rw [v3]; have : ((|T.qs.getD (4 * (i.toNat % 256) + 3) 0| : ℚ) : ℝ) ≤ ((1 / 2 ^ 54 : ℚ) : ℝ) := by
      exact_mod_cast q3
    push_cast at this; exact this
  have r3' : |val (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 3) 0).toNat : Binary64)| ≤
      1 / 2 ^ 52 *
        |val (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 2) 0).toNat : Binary64)| := by
    rw [v3, v2]
    have : ((|T.qs.getD (4 * (i.toNat % 256) + 3) 0| : ℚ) : ℝ) ≤
        ((1 / 2 ^ 52 * |T.qs.getD (4 * (i.toNat % 256) + 2) 0| : ℚ) : ℝ) := by exact_mod_cast q3'
    push_cast at this; exact this
  have pS := shPairOK_spec qs
  have pC := shPairOK_spec qc
  change ShPair (T.v (4 * (i.toNat % 256) + 0)) (T.v _) (T.v _) (T.v _) at pS
  change ShPair (T.v _) (T.v _) (T.v (4 * (i.toNat % 256) + 0)) (T.v _) at pC
  rw [← v0, ← v1, ← v2, ← v3] at pS pC
  change |T.v (4 * (i.toNat % 256) + 0) + T.v _ - _| ≤ _ at uS
  rw [← v0, ← v1] at uS
  rw [← v2, ← v3] at uC
  refine ⟨f0, f1, f2, f3, Real.abs_sin_le_one _, Real.abs_cos_le_one _, hSH, hCH, r1, r3, hSL, r3',
    uS.trans ?_, ?_, pS, pC⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · rcases pC with ⟨a, b, c, d⟩ | hl
    · -- `cos a = 0`
      have hC : Real.cos (K * Real.pi / 128) = 0 := by
        rw [a, b, add_zero, zero_sub, abs_neg] at uC
        rcases sh_cos_zero K with h | h
        · exact h
        · linarith only [h, uC]
      rw [a, b, hC]; norm_num
    · have h1 := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.ofNatBits
        (T.ws.getD (4 * (i.toNat % 256) + 2) 0).toNat : Binary64)) (Real.cos (K * Real.pi / 128) -
          val (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 3) 0).toNat : Binary64))
      have h2 := abs_sub (Real.cos (K * Real.pi / 128))
        (val (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256) + 3) 0).toNat : Binary64))
      rw [sub_sub_eq_add_sub] at h1
      linarith only [h1, h2, uC, r3, hl]

/-- `tC`, absolutely. -/
theorem ShRow.tCa {sh sl ch cl : Binary64} {S C : ℝ} (h : ShRow sh sl ch cl S C) :
    |val ch + val cl - C| ≤ 1 / 2 ^ 60 := by
  have := h.tC; linarith only [this, h.bC]

/-- The row of `cos`: `sin(a + π/2) = cos a`, `cos(a + π/2) = -sin a`. -/
theorem ShRow.swap {sh sl ch cl : Binary64} {S C : ℝ} (h : ShRow sh sl ch cl S C) :
    ShRow ch cl (-sh) (-sl) C (-S) := by
  have v0 := val_neg h.f0
  have v1 := val_neg h.f1
  have p : ∀ {a al b bl : ℝ}, ShPair a al b bl → ShPair a al (-b) (-bl) := fun h => by
    rcases h with ⟨h1, h2, h3, h4⟩ | h
    · left; exact ⟨h1, h2, by rwa [abs_neg], by rw [h4, neg_zero]⟩
    · right; exact h
  refine ⟨h.f2, h.f3, neg_fin h.f0, neg_fin h.f1, h.bC, by rw [abs_neg]; exact h.bS, h.bc, ?_, h.bcl, ?_,
    h.rcl, ?_, h.tC, ?_, ?_, ?_⟩
  · rw [v0, abs_neg]; exact h.bs
  · rw [v1, abs_neg]; exact h.bsl
  · rw [v0, v1, abs_neg, abs_neg]; exact h.rsl
  · rw [v0, v1, abs_neg, show -val sh + -val sl - -S = -(val sh + val sl - S) by ring, abs_neg]; exact h.tS
  · rw [v0, v1]; exact p h.pC
  · rw [v0, v1]
    rcases h.pS with ⟨h1, h2, h3, h4⟩ | h
    · left; exact ⟨by rw [h1, neg_zero], by rw [h2, neg_zero], h3, h4⟩
    · right; rwa [abs_neg]

end Mathri.Sin
