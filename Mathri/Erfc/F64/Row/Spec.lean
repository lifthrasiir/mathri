/-
The rows of the binary64 `erfc` with FMA (docs/erfc.md): what the checks of a table give
(`ErfcRowOK`), and what depends on the sign of `x`.
-/
module

public import Mathri.Erfc.F64.Row.Fn
public import Mathri.Erf.F64.Row.Cell
import Mathri.Erf.F64.Row.Spec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erfc erf_neg)

set_option exponentiation.threshold 2000

/-- The checks of the rows, for `x > 0` and for `x < 0`. -/
structure ErfcRowOK (T : List (BitVec 64)) : Prop where
  pos : ∀ j : ℕ, j < 33 → ∃ C F,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4)) C = true ∧
    rowOK 1 (-1) (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4))
      (rwAt T (BitVec.ofNat 32 j <<< 4) 12) C.s0 C.eP F = true
  neg : ∀ j : ℕ, j < 96 → ∃ C F,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4 + 3#32)) C = true ∧
    rowOK 1 1 (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4 + 3#32))
      (rwAt T (BitVec.ofNat 32 j <<< 4 + 3#32) 12) C.s0 C.eP F = true

/-- What depends on the sign of `x`. -/
theorem ec_sign (x : Binary64) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ rcM x = 0#64 ∧ (∀ r, rcR x r = r) ∧
        rcSg x = f64w 0xbff0000000000000) ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ rcM x = 0xffffffffffffffff#64 ∧
        (∀ r, rcR x r = r + 3#32) ∧ rcSg x = f64w 0x3ff0000000000000) := by
  have hw := toNatBits_lt64 x
  have hs := sp64_sign_mask _ hw
  have hsh : (bits64 x >>> 63).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, sp64_bits, Nat.shiftRight_eq_div_pow]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left h] at hs
    have hm : rcM x = 0#64 := by
      have : bits64 x >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by
        rw [hsh, BitVec.toNat_ofNat]; omega)
      unfold rcM; rw [this]; rfl
    refine .inl ⟨h, hm, fun r => ?_, ?_⟩
    · unfold rcR; rw [hm]; exact BitVec.add_zero r
    · unfold rcSg; change ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 _ &&& _) ^^^ _).toNat = _
      rw [hs]; rfl
  · rw [ite_eq_right h] at hs
    have hm : rcM x = 0xffffffffffffffff#64 := by
      have : bits64 x >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by
        rw [hsh, BitVec.toNat_ofNat]; omega)
      unfold rcM; rw [this]; rfl
    refine .inr ⟨not_lt.1 h, hm, fun r => ?_, ?_⟩
    · unfold rcR; rw [hm]; rfl
    · unfold rcSg; change ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 _ &&& _) ^^^ _).toNat = _
      rw [hs]; rfl

/-- A row on the reduced argument. -/
private theorem ec_row (f : Bool) {ws : List ℕ} {wc j : ℕ} {C : RowC} {F : RowF} {σ : ℚ} {w : ℕ} {a : Binary64} {v : ℝ}
    (hp : polyOK j ws C = true) (hk : rowOK 1 σ ws wc C.s0 C.eP F = true) (hσ : σ = 1 ∨ σ = -1)
    (hw : decodes w σ = true) (fa : Fin64 a) (a0 : 1 / 2 ^ 60 ≤ val a) (hd : |val a - j / 16| ≤ 1 / 32)
    (fz : Fin64 (rwZ a)) (vz : val (rwZ a) = val a - j / 16) (hv : v = 1 + σ * erf (val a)) :
    RowVal (rowKerF f ws (rwZ a) (f64w w * rwZ a)) wc v := by
  obtain ⟨fw, vw⟩ := of_decodes hw
  change val (f64w w) = _ at vw
  have hσr : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have gz : OnGrid (val (f64w w) * val (rwZ a)) := by
    rw [vw]; rcases hσr with h | h <;> rw [h]
    · rw [one_mul]; exact onGrid_val fz
    · rw [neg_one_mul]; exact onGrid_neg (onGrid_val fz)
  have fm : Fin64 (f64w w * rwZ a) := mul_fin fw fz (by
    rw [vw, abs_mul, show |(σ : ℝ)| = 1 by rcases hσr with h | h <;> rw [h] <;> norm_num, one_mul, vz]
    exact hd.trans (by norm_num))
  have hg : ∃ k : ℤ, val (rwZ a) * 2 ^ 112 = k := by
    rw [vz]; exact row_grid (onGrid_val fa) (by rw [abs_of_nonneg (le_trans (by positivity) a0)]; exact a0) j
  refine rowOK_val f hp hk hσ fz (by rw [vz]; exact hd) hg fm (by rw [mul_exact fm gz, vw]) (f := v)
    (by rw [hv, vz]; push_cast; congr 3; ring) ?_
  have h1 := FloatLib.Numerics.erf_lt_one (val a)
  have h2 := FloatLib.Numerics.erf_lt_one (-val a)
  rw [erf_neg] at h2
  rw [hv, abs_le]
  rcases hσr with h | h <;> rw [h] <;> constructor <;> linarith only [h1, h2]

/-- **The kernel's value** of `erfc x` on the range of the rows. -/
theorem erfcRow_val (f : Bool) {T : List (BitVec 64)} (h : ErfcRowOK T) {x : Binary64}
    (hr : (absW x - BitVec.ofNat 64 rcLo).toNat <
      (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat) :
    Fin64 x ∧ val x ≠ 0 ∧ RowVal (erfcRowK f T x (f64w (absW x).toNat))
      (rwAt T (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) 12) (erfc (val x)) := by
  have e0 : wordAbs rcLo = 1 / 2 ^ 60 := by unfold wordAbs rcLo; norm_num
  have eP : wordAbs 0x4000400000000000 = 65 / 32 := by unfold wordAbs; norm_num
  have eN : wordAbs 0x4017e00000000000 = 191 / 32 := by unfold wordAbs; norm_num
  have lo : 2 ^ 52 ≤ rcLo := by unfold rcLo; norm_num
  unfold erfcRowK
  rcases ec_sign x with ⟨hs, hm, hR, hS⟩ | ⟨hs, hm, hR, hS⟩ <;> rw [hR, hS] <;> rw [hm] at hr
  · obtain ⟨hx, fa, va, a0, a1⟩ := row_range (hi := 0x4000400000000000) lo (by unfold rcLo; norm_num)
      (by norm_num) (show _ < 0x4000400000000000 - rcLo from hr)
    rw [e0] at a0
    rw [eP] at a1
    have hx0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at a0; norm_num at a0
    refine ⟨hx, hx0, ?_⟩
    rw [abs_of_nonneg ((val_word_sign x hx).1 hs)] at va a0 a1
    generalize f64w (absW x).toNat = a at *
    rw [← va] at a0 a1
    obtain ⟨j, hj, hJ, hd, fz, vz⟩ := row_red fa (le_trans (by positivity) a0) (by linarith only [a1])
    rw [hJ]
    have hj33 : j < 33 := by
      have h1 := (abs_le.1 hd).1
      have : (j : ℝ) < 34 := by linarith only [h1, a1]
      have h2 : j < 34 := by exact_mod_cast this
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | h3
      · exact h3
      · rw [h3] at h1; push_cast at h1; linarith only [h1, a1]
    obtain ⟨C, F, hp, hk⟩ := h.pos j hj33
    exact ec_row f hp hk (Or.inr rfl) (by decide +kernel) fa a0 hd fz vz
      (by rw [va]; push_cast; unfold erfc; ring)
  · obtain ⟨hx, fa, va, a0, a1⟩ := row_range (hi := 0x4017e00000000000) lo (by unfold rcLo; norm_num)
      (by norm_num) (show _ < 0x4017e00000000000 - rcLo from hr)
    rw [e0] at a0
    rw [eN] at a1
    have hx0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at a0; norm_num at a0
    refine ⟨hx, hx0, ?_⟩
    rw [abs_of_nonpos ((val_word_sign x hx).2.1 hs)] at va a0 a1
    generalize f64w (absW x).toNat = a at *
    rw [← va] at a0 a1
    obtain ⟨j, hj, hJ, hd, fz, vz⟩ := row_red fa (le_trans (by positivity) a0) (by linarith only [a1])
    rw [hJ]
    have hj96 : j < 96 := by
      have h1 := (abs_le.1 hd).1
      have : (j : ℝ) < 96 := by linarith only [h1, a1]
      exact_mod_cast this
    obtain ⟨C, F, hp, hk⟩ := h.neg j hj96
    exact ec_row f hp hk (Or.inl rfl) (by decide +kernel) fa a0 hd fz vz
      (by rw [va, erf_neg]; push_cast; unfold erfc; ring)

end Mathri.Erfc
