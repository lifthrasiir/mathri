/-
The output of the binary64 `atan`, `asin`, `acos` fast path: what Ziv's test
(`Mathri.Sin.c64_ziv`) asks of a double-double `(h, l)` around `y` (`ZivIn`), from the core's
`KNear2` as it is (`fk_zin_sum`) or combined with `π/2` or `π` (`fk_zin_sub`, `fk_zin_add`); and
`a64Sel`, which returns `RN(y)` when the test passes and the accurate path's answer otherwise
(`fk_sel`), with the sign of `x` put back for the odd functions (`fk_odd_cr`).
-/
module

public import Mathri.Atan.F64.CR.FastSpecKer
public import Mathri.Atan.F64.CR.FastComb
public import Mathri.Atan.F64.SpecKer
public import Mathri.Sin.F64.CR.Fast

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What Ziv's test asks of `(h, l)` around `y`. -/
def ZivIn (k : Binary64 × Binary64) (y : ℝ) : Prop :=
  Fin64 k.1 ∧ Fin64 k.2 ∧ |val k.1 + val k.2 - y| ≤ 37 / 2 ^ 69 * |y| ∧
    |val k.2| ≤ 1 / 2 ^ 12 * |y| ∧ 1 / 2 ^ 61 ≤ |y| ∧ |y| ≤ 2048

set_option maxRecDepth 4000 in
/-- `(H, L)` itself. -/
theorem fk_zin_sum {k : Binary64 × Binary64} {T : ℝ} (h : KNear2 k T) : ZivIn k T := by
  obtain ⟨fH, fL, -, -, hL, hT0, hT1, hE⟩ := h
  have hp : (0 : ℝ) < 1 / 2 ^ 60 := by positivity
  have hT : |T| = T := abs_of_pos (lt_of_lt_of_le hp hT0)
  rw [ZivIn, hT]
  exact ⟨fH, fL, by linarith only [hE, hT0], by linarith only [hL, hT0], by linarith only [hT0],
    by linarith only [hT1]⟩

set_option maxRecDepth 4000 in
/-- `(Ch + Cl) - (H + L)`, around `C - T`. -/
theorem fk_zin_sub {k : Binary64 × Binary64} {T : ℝ} (h : KNear2 k T) {ch cl : Binary64}
    {C : ℝ} (fch : Fin64 ch) (fcl : Fin64 cl) (hch0 : 3 / 2 ≤ val ch) (hch1 : val ch ≤ 4)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hC : |val ch + val cl - C| ≤ 1 / 2 ^ 90) (hC0 : 3 / 2 ≤ C)
    (hC1 : C ≤ 4) : ZivIn (a64Comb2Sub ch cl k) (C - T) := by
  obtain ⟨fH, fL, hH0, hH1, hL, hT0, hT1, hE⟩ := h
  have hL' : |val k.2| ≤ 1 / 2 ^ 13 := by linarith only [hL, hT1]
  obtain ⟨fs, fl, hl, he⟩ := a64Comb2Sub_spec fch fcl fH fL hch0 hch1 hcl hH0 hH1 hL'
  have hY : |C - T| = C - T := abs_of_pos (by linarith only [hC0, hT1])
  rw [ZivIn, hY]
  have h1 := abs_le.1 he
  have h2 := abs_le.1 hC
  have h3 := abs_le.1 hE
  refine ⟨fs, fl, abs_le.2 ⟨?_, ?_⟩, ?_, by linarith only [hC0, hT1], by linarith only [hC1, hT0]⟩
  · linarith only [h1.1, h2.1, h3.2, hL, hT0, hT1, hC0]
  · linarith only [h1.2, h2.2, h3.1, hL, hT0, hT1, hC0]
  · linarith only [hl, hL, hT0, hT1, hC0]

set_option maxRecDepth 4000 in
/-- `(Ch + Cl) + (H + L)`, around `C + T`. -/
theorem fk_zin_add {k : Binary64 × Binary64} {T : ℝ} (h : KNear2 k T) {ch cl : Binary64}
    {C : ℝ} (fch : Fin64 ch) (fcl : Fin64 cl) (hch0 : 3 / 2 ≤ val ch) (hch1 : val ch ≤ 4)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hC : |val ch + val cl - C| ≤ 1 / 2 ^ 90) (hC0 : 3 / 2 ≤ C)
    (hC1 : C ≤ 4) : ZivIn (a64Comb2Add ch cl k) (C + T) := by
  obtain ⟨fH, fL, hH0, hH1, hL, hT0, hT1, hE⟩ := h
  have hL' : |val k.2| ≤ 1 / 2 ^ 13 := by linarith only [hL, hT1]
  obtain ⟨fs, fl, hl, he⟩ := a64Comb2Add_spec fch fcl fH fL hch0 hch1 hcl hH0 hH1 hL'
  have hY : |C + T| = C + T := abs_of_pos (by linarith only [hC0, hT0])
  rw [ZivIn, hY]
  have h1 := abs_le.1 he
  have h2 := abs_le.1 hC
  have h3 := abs_le.1 hE
  refine ⟨fs, fl, abs_le.2 ⟨?_, ?_⟩, ?_, by linarith only [hC0, hT0], by linarith only [hC1, hT1]⟩
  · linarith only [h1.1, h2.1, h3.1, hL, hT0, hT1, hC0]
  · linarith only [h1.2, h2.2, h3.2, hL, hT0, hT1, hC0]
  · linarith only [hl, hL, hT0, hT1, hC0]

/-- The word `2^-63` of Ziv's test. -/
theorem fk_E63 : Fin64 (d64 wE63A) ∧ val (d64 wE63A) = 1 / 2 ^ 63 := by
  have := of_decodes (w := wE63A) (q := 1 / 2 ^ 63) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- Equal words: equal binary64s. -/
theorem fk_xor_eq {a b : Binary64} (h : ¬ 0 < (bits64 a ^^^ bits64 b).toNat) : a = b := by
  have hx : (bits64 a ^^^ bits64 b) = 0 :=
    BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
  have h1 := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 hx)
  rw [sp64_bits, sp64_bits] at h1
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, h1]

/-- **The selection**: a property of the accurate path's answer and of every finite binary64 of
value `RN(y)` (sign-flipped for `sgn`) holds of `a64Sel`. -/
theorem fk_sel {k : Binary64 × Binary64} {y : ℝ} (hz : ZivIn k y) {acc : BitVec 64 → Binary64}
    {x : Binary64} {sgn : Bool} {P : Binary64 → Prop} (hacc : P (acc (bits64 x)))
    (hf : ∀ z : Binary64, Fin64 z → val z = Model.roundAt fmt y →
      P (if sgn then a64Sgn z x else z)) :
    P (a64Sel k acc x sgn) := by
  unfold a64Sel
  by_cases hb : 0 < (bits64 (a64Ziv k).1 ^^^ bits64 (a64Ziv k).2).toNat
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]; exact hacc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    have heq : k.1 + (k.2 - k.1 * d64 wE63A) = k.1 + (k.2 + k.1 * d64 wE63A) := fk_xor_eq hb
    obtain ⟨fh, fl, hy, hl, hlow, hy1⟩ := hz
    obtain ⟨fE, vE⟩ := fk_E63
    obtain ⟨f, v⟩ := Mathri.Sin.c64_ziv fh fl fE vE hy hl hlow hy1 (by rw [heq])
    exact hf _ f v

/-- **The odd shell**: the sign of `x` put on `RN(g(|x|))` gives `RN(g(x))`. -/
theorem fk_odd_cr {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x z : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (fz : Fin64 z)
    (hv : val z = Model.roundAt fmt (g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)))) :
    Fin64 (a64Sgn z x) ∧ val (a64Sgn z x) = Model.roundAt fmt (g (val x)) := by
  rw [sp64_sgn, sp64_val_sign hx hn]
  split_ifs
  · rw [one_mul]; exact ⟨fz, hv⟩
  · refine ⟨neg_fin fz, ?_⟩
    rw [val_neg fz, neg_one_mul, hodd, Model.roundAt_neg_nearest, hv]

end Mathri.Atan
