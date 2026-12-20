/-
**The binary64 `atanpi_in` encloses `atanpi x`** (`atanpi64InFn_spec`), given an accurate path
whose ends enclose `atanpi x` from `4·2^-1074` up to `2^54`, off `±1` (`AtanpiInAccSpec`; `Gen`
proves it of the cold path under the axiom `Mathri.TMD.atanpi_in_tmd`):

* `|x| < 4·2^-1074`: `[x, x]` at `±0`, `[+0, 2^-1074]` and `[-2^-1074, -0]` above (`tiny_ends`);
* `|x| = 1`: `[±1/4, ±1/4]`;
* the main path: the fast pair on `|x|` times `1/π` meets `ZivIn62` (`Mathri.Atanpi.mulZ_ziv`), and so
  does the pair with the sign of `x` around `atanpi x` (`zivIn62_sgn`, `ap_in_sel`);
* `2^54 ≤ |x| < ∞`: `[1/2 - 2^-54, 1/2]`, negated for `x < 0` (`half_encl`).

The enclosures are strict by `atanpi_strict` from `4·2^-1074` up.
-/
module

public import Mathri.Atanpi.F64.IN.Fn
public import Mathri.Atanpi.Spec
public import Mathri.Atan.F64.CR.AccInst
import Mathri.Atanpi.F64.IN.Ends
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atan.F64.IN.Spec
import Mathri.Atan.F64.CR.FastSpecAtan
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Atan.F64.SpecWord
import Mathri.F64.EndsX
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

variable {fm : Bool}

set_option exponentiation.threshold 2000

/-- What `atanpi_in` asks of its accurate path: from `4·2^-1074` up to `2^54`, off `±1`, the ends
from `c` and `bits(c)` enclose `atanpi x`. -/
def AtanpiInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000 → |val x| ≠ 1 →
    Fin64 (acc (bits64 x)) ∧
      Encl (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).1
        (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).2
        (atanpiR (val x))

/-! ## Words -/

/-- A subnormal word's value. -/
theorem sub_abs {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52) :
    |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
  have hw := toNatBits_lt64 x
  rw [val_of_word_sub x (by omega),
    show ExecFloat.Binary.toNatBits x % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [abs_mul, abs_mul, hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity)]

/-- A subnormal word's sign. -/
theorem sub_sign {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52) :
    val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) * |val x| := by
  have hw := toNatBits_lt64 x
  rw [sub_abs h, val_of_word_sub x (by omega),
    show ExecFloat.Binary.toNatBits x % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs, ite_eq_right (by omega)]; ring
  · rw [ite_eq_right hs, ite_eq_left (by omega)]; ring

/-- From the word `4` up, `|x| ≥ 4·2^-1074`. -/
theorem abs_ge4 {x : Binary64} (hx : Fin64 x) (h4 : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    4 * 2 ^ (-1074 : ℤ) ≤ |val x| := by
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
  · rw [sub_abs hs]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (by positivity)
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
    rw [hxa]
    refine le_trans ?_ (sp64_le (le_refl (2 ^ 52)) hn)
    unfold wordAbs; norm_num

/-- The word of `c` below `4·2^-1074`. -/
theorem apTinyW_nat (x : Binary64) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 4) :
    (apTinyW (bits64 x) (absW x)).toNat = ExecFloat.Binary.toNatBits x -
      ExecFloat.Binary.toNatBits x % 2 ^ 63 + (ExecFloat.Binary.toNatBits x % 2 ^ 63 + 3) / 4 := by
  have hw := toNatBits_lt64 x
  unfold apTinyW
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_add, sp64_bits,
    sp64_absW, Nat.shiftRight_eq_div_pow]
  simp only [show (3#64).toNat = 3 from rfl]
  omega

/-! ## The finite cases -/

/-- Below `4·2^-1074`. -/
private theorem in_tiny4 {x : Binary64} (hx : Fin64 x) (h4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 4) :
    EnclX (endsSF (ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat)
        (bits64 (-(ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat : Binary64)))).1
      (endsSF (ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat)
        (bits64 (-(ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat : Binary64)))).2
      (atanpiR (val x)) := by
  have hw := toNatBits_lt64 x
  rw [apTinyW_nat x h4]
  have hs4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52 := by omega
  have hxa := sub_abs hs4
  have hsg := sub_sign hs4
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0
  · rw [hz, show ExecFloat.Binary.toNatBits x - 0 + (0 + 3) / 4 = ExecFloat.Binary.toNatBits x by omega,
      ExecFloat.Binary.ofNatBits_toNatBits]
    have hv : val x = 0 := by
      rw [hz] at hxa; simp only [Nat.cast_zero, zero_mul, abs_eq_zero] at hxa; exact hxa
    rw [endsSF_zero_val x (neg_fin hx) (by rw [val_neg hx, hv, neg_zero])]
    have e : atanpiR (val x) = val x := by rw [hv]; unfold atanpiR; rw [arctan_zero, zero_div]
    rw [e]; exact enclX_self hx
  · rw [show (ExecFloat.Binary.toNatBits x % 2 ^ 63 + 3) / 4 = 1 by omega]
    have hT : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    have ht0 : 0 < |val x| := by
      rw [hxa]; exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) hT
    have ht1 : |val x| ≤ 3 * 2 ^ (-1074 : ℤ) := by
      rw [hxa]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show _ ≤ 3 by omega)) hT.le
    obtain ⟨a0, a1⟩ := atanpi_lt_tiny ht0 ht1
    have hab : |atanpiR (val x)| < 2 ^ (-1074 : ℤ) := by rw [abs_atanpiR]; exact a1
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [show ExecFloat.Binary.toNatBits x - ExecFloat.Binary.toNatBits x % 2 ^ 63 + 1 = 1 by omega]
      have c := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
      rw [ite_eq_left hs, one_mul] at hsg
      refine tiny_ends c.1 (.inl ⟨by rw [hsg]; exact a0, ?_⟩) hab
      rw [c.2, zpow_neg]; push_cast; ring
    · rw [show ExecFloat.Binary.toNatBits x - ExecFloat.Binary.toNatBits x % 2 ^ 63 + 1 = 2 ^ 63 + 1 by omega]
      have c := of_decodes (w := 2 ^ 63 + 1) (q := -1 / 2 ^ 1074) (by decide +kernel)
      rw [ite_eq_right hs, neg_one_mul] at hsg
      have e : atanpiR (val x) = -atanpiR |val x| := by
        conv_lhs => rw [hsg]
        exact atanpiR_neg _
      refine tiny_ends c.1 (.inr ⟨by rw [e]; linarith only [a0], ?_⟩) hab
      rw [c.2, zpow_neg]; push_cast; ring

/-- At `±1`: `[±1/4, ±1/4]`. -/
private theorem in_one {x : Binary64} (hx : Fin64 x)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000) :
    EnclX (a64Sgn (d64 wQuarter64) x) (a64Sgn (d64 wQuarter64) x) (atanpiR (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hq := of_decodes (w := wQuarter64) (q := 1 / 4) (by decide +kernel)
  have hwa : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) = 1 := by
    rw [h1]; exact sp64_wa_one
  have g4 : OnGrid (1 / 4 : ℝ) := by
    have := onGrid_of_int 1 (-2) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have a1 : atanpiR 1 = 1 / 4 := by
    unfold atanpiR; rw [arctan_one]; field_simp
  obtain ⟨f, v⟩ := fk_odd_cr atanpiR_neg hx hn hq.1
    (by rw [hq.2, hwa, a1, roundAt_of_onGrid g4]; norm_num)
  have hg : OnGrid (atanpiR (val x)) := by
    have hv := sp64_val_sign hx hn
    rw [hwa, mul_one] at hv
    rw [hv]
    split_ifs
    · rw [a1]; exact g4
    · rw [atanpiR_neg, a1]
      have := onGrid_of_int (-1) (-2) (by norm_num) (by norm_num)
      convert this using 1; norm_num
  rw [roundAt_of_onGrid hg] at v
  rw [← v]; exact enclX_self f

/-- The main path. -/
private theorem in_main {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    (hacc : AtanpiInAccSpec acc) {x : Binary64} (hx : Fin64 x)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000)
    (h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x3ff0000000000000) :
    EnclX (endsSF (atanpi64InMainF fm W acc x).1 (atanpi64InMainF fm W acc x).2).1
      (endsSF (atanpi64InMainF fm W acc x).1 (atanpi64InMainF fm W acc x).2).2 (atanpiR (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
  rw [sp64_absW] at fa ta va
  have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
  have hlo : 1 / 2 ^ 27 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    rw [← sp64_wa_at]; exact sp64_le (by norm_num) (by omega)
  have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 2 ^ 54 := by
    rw [← sp64_wa_huge]; exact sp64_lt hn h2
  have hz := fk_atanF (fm := fm) (a64K2_ok hI) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
    (fun h => by
      rw [hb] at h; rw [va, ← sp64_wa_one]
      exact sp64_le hn (by unfold wOne64 at h ⊢; omega))
    (fun h => by
      rw [hb] at h
      have := sp64_le (by unfold wOne64; norm_num) (not_lt.1 h)
      rw [sp64_wa_one1] at this; rw [va]
      exact lt_of_lt_of_le (by norm_num) this)
  have hT0 : 1 / 2 ^ 59 ≤ Real.arctan (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) := by
    rw [va]; exact le_trans (by norm_num) (arc_atan_lb hlo)
  have hT1 : Real.arctan (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) ≤ 7 / 2 := by
    have := arctan_lt_pi_div_two (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)))
    linarith only [this, pi_lt_d2]
  have hz2 := zivIn62_sgn (mulZ_ziv fm hz hT0 hT1) x
  rw [va, mul_one_div, show Real.arctan (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) / π =
    atanpiR (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) from rfl,
    arc_sgn_odd atanpiR_neg hx hn] at hz2
  have hlo' : 1 / 2 ^ 27 ≤ |val x| := by rw [hxa]; exact hlo
  have hne : |val x| ≠ 1 := by
    rw [hxa, ← sp64_wa_one]
    intro e
    rcases lt_or_gt_of_ne h1 with h | h
    · exact absurd e (sp64_lt hn (by unfold wOne64; exact h)).ne
    · exact absurd e (sp64_lt (by unfold wOne64; norm_num) (by unfold wOne64; exact h)).ne'
  have hA0 : 1 / 2 ^ 55 ≤ |atanpiR (val x)| := by
    rw [abs_atanpiR]
    have := arc_atan_lb hlo'
    unfold atanpiR
    rw [le_div_iff₀ pi_pos]
    nlinarith only [this, pi_lt_d2]
  have hA1 : |atanpiR (val x)| ≤ 1100 := by
    rw [abs_atanpiR]
    unfold atanpiR
    rw [div_le_iff₀ pi_pos]
    have := arctan_lt_pi_div_two |val x|
    nlinarith only [this, pi_gt_three]
  unfold atanpi64InMainF
  rw [sp64_absW]
  refine atanpi_strict hx (ap_in_sel hz2 hA0 hA1 (hacc x hx (by omega) (by omega) hne).2) hne
    (le_trans (by norm_num) hlo')

/-- **`atanpi_in` encloses `atanpi x` on finite inputs**, strictly. -/
private theorem atanpi64InF_fin {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    (hacc : AtanpiInAccSpec acc) {x : Binary64} (hx : Fin64 x) :
    EnclX (atanpi64InF fm W acc x).1 (atanpi64InF fm W acc x).2 (atanpiR (val x)) := by
  have hfl := sp64_fin_lt hx
  have hone : absW x = 0x3ff0000000000000#64 ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by
    rw [← BitVec.toNat_inj, sp64_absW]; exact Iff.rfl
  unfold atanpi64InF
  rw [sp64_absW, sp64_bits, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  split_ifs with h2 h3 h4 h5 h6 hs
  · exact in_tiny4 hx h4
  · -- `4·2^-1074 ≤ |x| < 2^-27`: the accurate path
    have hs' := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h3
    rw [sp64_wa_at, max_eq_left (by norm_num)] at hs'
    have hne : |val x| ≠ 1 := fun e => by rw [e] at hs'; norm_num at hs'
    have h4' : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    exact atanpi_strict hx (hacc x hx h4' h2 hne).2 hne (abs_ge4 hx h4')
  · exact in_one hx (hone.1 h5)
  · exact in_main hI hacc hx h2 h3 (fun e => h5 (hone.2 e))
  · -- `2^54 ≤ x < ∞`
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have hw : 2 ^ 54 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)
    have hv := sp64_val_sign hx hn
    rw [ite_eq_left hs, one_mul] at hv
    obtain ⟨b1, b2⟩ := atanpi_big hw
    rw [← hv] at b1 b2
    refine enclX_of_ne (half_encl b1.le b2.le) (half_ne b1 b2) ?_
    rw [abs_of_pos (by linarith only [b1])]
    exact le_trans (by rw [zpow_neg]; norm_num) b1.le
  · -- `-∞ < x ≤ -2^54`
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have hw : 2 ^ 54 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)
    have hv := sp64_val_sign hx hn
    rw [ite_eq_right hs, neg_one_mul] at hv
    obtain ⟨b1, b2⟩ := atanpi_big hw
    have e : atanpiR (val x) = -atanpiR (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
      rw [hv, atanpiR_neg]
    rw [e]
    refine enclX_of_ne (half_encl_neg (by rw [neg_neg]; exact b1.le) (by rw [neg_neg]; exact b2.le))
      (ne_neg (half_ne b1 b2)) ?_
    have hpos := lt_trans (show (0 : ℝ) < 1 / 2 - 1 / 2 ^ 54 by norm_num) b1
    rw [abs_neg, abs_of_pos hpos]
    exact le_trans (by rw [zpow_neg]; norm_num) b1.le
  · exact absurd hfl (by omega)

/-- **`atanpi_in` keeps `AtanpiSpec64In`**, given its accurate path. -/
theorem atanpi64InF_spec {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    (hacc : AtanpiInAccSpec acc) : AtanpiSpec64In (atanpi64InF fm W acc) := by
  refine ⟨fun x hx => atanpi64InF_fin hI hacc hx, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold atanpi64InF; rw [sp64_absW, sp64_inf_val, sp64_sgn, sp64_inf_val]
    simp only [show 0x7ff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; rfl
  · unfold atanpi64InF; rw [sp64_absW, sp64_ninf_val, sp64_sgn, sp64_ninf_val]
    simp only [show 0xfff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; decide
  · have h := sp64_nan_word hx
    unfold atanpi64InF
    rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
  · have h := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    unfold atanpi64InF
    rw [sp64_absW, h]
    norm_num
    rw [apTinyW_nat x (by omega), h,
      show ExecFloat.Binary.toNatBits x - 0 + (0 + 3) / 4 = ExecFloat.Binary.toNatBits x by omega,
      ExecFloat.Binary.ofNatBits_toNatBits]
    exact endsSF_zero_val x (neg_fin hx) (by rw [val_neg hx, h0, neg_zero])

/-- **`atanpi_in` as a program keeps `AtanpiSpec64In`.** -/
theorem atanpi64InFn_spec {W : A64CRWords} (hI : A64CRInst W)
    {acc : (Γ : List IR.Ty) → IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hir : ArcAccIR acc accF) (hacc : AtanpiInAccSpec accF) (name : String) :
    AtanpiSpec64In (atanpi64InFn fm W acc name).run := by
  rw [show (atanpi64InFn fm W acc name).run = atanpi64InF fm W accF from
    funext (atanpi64InFn_run W hir name)]
  exact atanpi64InF_spec hI hacc

end Mathri.Atanpi
