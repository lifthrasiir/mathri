/-
The rows of the binary64 `sinpi` and `cospi` kernel: `sin(iπ/128)` as the `sin` family's table has it
and `π·cos(iπ/128)`, so that the kernel multiplies the reduced argument, exact in half-turns, by the
row alone and never forms `t·π`. The new pair is checked against the `sin` family's cosines and the
enclosure of π, by rational arithmetic in the kernel (`rowsOK`).
-/
module

public import Mathri.Sin.F64.CR.FastTable
public import Mathri.Real.PiBounds
import Mathri.Sin.F64.CR.Quick

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real FloatLib.Floats

/-- The rows `W` with the values `Q` of their second pairs, against the words and the values of the
`sin` family's table, walked together. -/
def rowsOK : List (BitVec 64) → List (BitVec 64) → List ℚ → List (ℚ × ℚ) → Bool
  | w0 :: w1 :: w2 :: w3 :: W, t0 :: t1 :: _ :: _ :: T, _ :: _ :: c :: c' :: q, (p, p') :: Q =>
    decide (w0 = t0) && decide (w1 = t1) && F64.decodes w2.toNat p && F64.decodes w3.toNat p' &&
      decide (p = 0 ∨ 1 / 256 ≤ |p|) && decide (|p| ≤ 4) && decide (|p'| ≤ 1 / 2 ^ 52) &&
      decide (|p + p' - piLo * (c + c')| ≤ 1 / 2 ^ 99) && rowsOK W T q Q
  | [], [], [], [] => true
  | _, _, _, _ => false

/-- What `rowsOK` says of row `i`. -/
theorem rowsOK_row : ∀ {W T : List (BitVec 64)} {q : List ℚ} {Q : List (ℚ × ℚ)}, rowsOK W T q Q = true →
    W.length = T.length ∧ ∀ i, 4 * i + 3 < W.length →
      W.getD (4 * i) 0 = T.getD (4 * i) 0 ∧ W.getD (4 * i + 1) 0 = T.getD (4 * i + 1) 0 ∧
      ∃ p p' : ℚ, F64.decodes (W.getD (4 * i + 2) 0).toNat p = true ∧
        F64.decodes (W.getD (4 * i + 3) 0).toNat p' = true ∧ (p = 0 ∨ 1 / 256 ≤ |p|) ∧ |p| ≤ 4 ∧
        |p'| ≤ 1 / 2 ^ 52 ∧
        |p + p' - piLo * (q.getD (4 * i + 2) 0 + q.getD (4 * i + 3) 0)| ≤ 1 / 2 ^ 99
  | [], [], [], [], _ => ⟨rfl, fun i h => by simp at h⟩
  | w0 :: w1 :: w2 :: w3 :: W, t0 :: t1 :: t2 :: t3 :: T, s :: s' :: c :: c' :: q, (p, p') :: Q, h => by
    simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hr⟩ := h
    obtain ⟨hl, ih⟩ := rowsOK_row hr
    refine ⟨by simp [hl], fun i hi => ?_⟩
    rcases i with _ | i
    · exact ⟨h0, h1, p, p', h2, h3, h4, h5, h6, h7⟩
    · have := ih i (by simp at hi; omega)
      simpa [show 4 * (i + 1) = 4 * i + 4 by ring, show 4 * i + 4 + 1 = 4 * i + 1 + 4 by ring,
        show 4 * i + 4 + 2 = 4 * i + 2 + 4 by ring, show 4 * i + 4 + 3 = 4 * i + 3 + 4 by ring]
        using this

/-- The word of row `i mod 256` in column `j`. -/
def rowW (W : List (BitVec 64)) (i j : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (W.getD (((i <<< 2) + j).toNat % W.length) 0).toNat

/-- **The rows**, as the kernel asks: `S = sin(Kπ/128)` and `P = π·cos(Kπ/128)`. -/
theorem row_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) :
    (Fin64 (rowW W i 0#32) ∧ Fin64 (rowW W i 1#32) ∧ Fin64 (rowW W i 2#32) ∧ Fin64 (rowW W i 3#32)) ∧
      SinOK (val (rowW W i 0#32)) (val (rowW W i 1#32)) (Real.sin (K * Real.pi / 128)) ∧
      |val (rowW W i 0#32) + val (rowW W i 1#32) - Real.sin (K * Real.pi / 128)| ≤
        1 / 2 ^ 100 * |Real.sin (K * Real.pi / 128)| ∧
      (val (rowW W i 2#32) = 0 ∨ 1 / 256 ≤ |val (rowW W i 2#32)|) ∧ |val (rowW W i 2#32)| ≤ 4 ∧
      |val (rowW W i 3#32)| ≤ 1 / 2 ^ 52 ∧
      |val (rowW W i 2#32) + val (rowW W i 3#32) - Real.pi * Real.cos (K * Real.pi / 128)| ≤
        1 / 2 ^ 97 := by
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  obtain ⟨hl, hrow⟩ := rowsOK_row hW
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨w0, w1, p, p', d2, d3, hp0, hp4, hp', hpc⟩ := hrow (i.toNat % 256) (by omega)
  obtain ⟨sh, sl, ch, cl, ⟨e0, e1, e2, e3⟩, ⟨f0, f1, f2, f3⟩, hS, hC, tS, tC⟩ := qk_row hok hcr hi
  have i0 := d1_idx4 i 0 (by norm_num)
  have i1 := d1_idx4 i 1 (by norm_num)
  have i2 := d1_idx4 i 2 (by norm_num)
  have i3 := d1_idx4 i 3 (by norm_num)
  simp only [add_zero] at i0 i1 i2 i3
  have r0 : rowW W i 0#32 = sh := by
    unfold rowW; rw [hl, hlen, i0, w0, ← e0, hlen]
    rw [BitVec.add_zero] at i0; rw [i0]
  have r1 : rowW W i 1#32 = sl := by unfold rowW; rw [hl, hlen, i1, w1, ← e1, hlen, i1]
  have r2 : rowW W i 2#32 = ExecFloat.Binary.ofNatBits (W.getD (4 * (i.toNat % 256) + 2) 0).toNat := by
    unfold rowW; rw [hl, hlen, i2]
  have r3 : rowW W i 3#32 = ExecFloat.Binary.ofNatBits (W.getD (4 * (i.toNat % 256) + 3) 0).toNat := by
    unfold rowW; rw [hl, hlen, i3]
  obtain ⟨g2, v2⟩ := of_decodes d2
  obtain ⟨g3, v3⟩ := of_decodes d3
  obtain ⟨-, vc⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 2) (by omega)
  obtain ⟨-, vc'⟩ := T.decodes_all hok (n := 4 * (i.toNat % 256) + 3) (by omega)
  rw [hlen, i2] at e2; rw [hlen, i3] at e3
  rw [e2] at vc; rw [e3] at vc'
  have hpc' : |(p : ℝ) + p' - piLo * (val ch + val cl)| ≤ 1 / 2 ^ 99 := by
    rw [vc, vc']; unfold D1Tab.v
    have := (Rat.cast_le (K := ℝ)).2 hpc; push_cast at this; exact this
  have a0 : (p : ℝ) = 0 ∨ 1 / 256 ≤ |(p : ℝ)| := by
    rcases hp0 with h | h
    · left; rw [h, Rat.cast_zero]
    · right; have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  have a4 : |(p : ℝ)| ≤ 4 := by have := (Rat.cast_le (K := ℝ)).2 hp4; push_cast at this; exact this
  have a' : |(p' : ℝ)| ≤ 1 / 2 ^ 52 := by
    have := (Rat.cast_le (K := ℝ)).2 hp'; push_cast at this; exact this
  rw [r0, r1, r2, r3, v2, v3]
  refine ⟨⟨f0, f1, g2, g3⟩, hS, tS, a0, a4, a', ?_⟩
  have hπ : |(piLo : ℝ) - Real.pi| ≤ 1 / 2 ^ 200 := by
    have h1 := piLo_lt
    have h2 := lt_piHi
    have h3 : (piHi : ℝ) - piLo ≤ 1 / 2 ^ 200 := by unfold piHi piLo; push_cast; norm_num
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3]
  have hch : |val ch + val cl| ≤ 2 := by
    have := abs_le_of_sub tC
    have h1 := Real.abs_cos_le_one (K * Real.pi / 128)
    linarith only [this, h1]
  have k1 := pm hπ hch
  have k2 := pm (le_of_eq (abs_of_pos Real.pi_pos)) tC
  have k3 := mul_le_mul_of_nonneg_right Real.pi_le_four (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 100)
  rw [show (p : ℝ) + p' - Real.pi * Real.cos (K * Real.pi / 128) =
    (p + p' - piLo * (val ch + val cl)) + ((piLo - Real.pi) * (val ch + val cl) +
      Real.pi * (val ch + val cl - Real.cos (K * Real.pi / 128))) by ring]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le ((piLo - Real.pi) * (val ch + val cl))
    (Real.pi * (val ch + val cl - Real.cos (K * Real.pi / 128)))
  linarith only [this, hpc', k1, k2, k3]

end Mathri.Pi
