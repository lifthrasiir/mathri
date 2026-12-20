/-
**The binary64 `asinpi_in` encloses `asinpi x`** (`asinpi64InFn_spec`), given an accurate path
whose ends enclose `asinpi x` from `4·2^-1074` up to `1` (`AsinpiInAccSpec`; `IN.AsinGen` proves
it of the cold path under the axiom `Mathri.TMD.asinpi_in_tmd`):

* `|x| < 4·2^-1074`: `[x, x]` at `±0`, `[+0, 2^-1074]` and `[-2^-1074, -0]` above (`tiny_ends`);
* the main path: `asin`'s fast pair on `|x|` times `1/π` meets `ZivIn62` (`mulZ_ziv`), and so does the
  pair with the sign of `x` (`zivIn62_sgn`, `ap_in_sel`);
* `|x| = 1`: `[±1/2, ±1/2]`.

The enclosures are strict by `asinpi_strict` from `4·2^-1074` up, off `±1`.
-/
module

public import Mathri.Atanpi.F64.IN.AsinFn
public import Mathri.Atanpi.Spec64
public import Mathri.Atanpi.F64.IN.Spec
import Mathri.Atanpi.F64.IN.Ends
import Mathri.Atanpi.F64.IN.TMD
import Mathri.Atanpi.F64.TinySpec
import Mathri.Atanpi.F64.AccSpecSin
import Mathri.Atanpi.F64.CR.AsinSpec
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atan.F64.IN.Spec
import Mathri.Atan.F64.CR.SqSpec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.EndsX
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

variable {fm : Bool}

set_option exponentiation.threshold 2000

/-- What `asinpi_in` asks of its accurate path: from `4·2^-1074` up to `1`, the ends from `c`
and `bits(c)` enclose `asinpi x`. -/
def AsinpiInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 →
    Fin64 (acc (bits64 x)) ∧
      Encl (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).1
        (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).2
        (asinpiR (val x))

/-! ## Real bounds -/

theorem asinpiR_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ asinpiR t :=
  div_nonneg (arcsin_nonneg.2 h) pi_pos.le

theorem abs_asinpiR (t : ℝ) : |asinpiR t| = asinpiR |t| := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (asinpiR_nonneg h)]
  · have e : asinpiR t = -asinpiR (-t) := by rw [asinpiR_odd, neg_neg]
    rw [abs_of_neg h, e, abs_neg, abs_of_nonneg (asinpiR_nonneg (by linarith only [h]))]

/-- Below `3·2^-1074`: `asinpi t` strictly between `0` and `2^-1074`. -/
theorem asinpi_lt_tiny {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 3 * 2 ^ (-1074 : ℤ)) :
    0 < asinpiR t ∧ asinpiR t < 2 ^ (-1074 : ℤ) := by
  have hT : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 := by rw [zpow_neg]; norm_num
  rw [hT] at h1 ⊢
  have hb := abs_le.1 (asinpi_tiny t h0 (lt_of_le_of_lt h1 (by norm_num)))
  have hp := pi_gt_d2
  set a := t / π with ha
  have ha0 : 0 < a := div_pos h0 pi_pos
  have hta : a * π = t := by rw [ha]; field_simp
  have h3 : a * 3.14 < a * π := mul_lt_mul_of_pos_left hp ha0
  unfold asinpiR
  constructor
  · linarith only [hb.1, ha0]
  · linarith only [hb.2, h3, hta, h1, ha0]

/-- From `4·2^-1074` up to `1`: `asinpi t ≥ 2^-1074`. -/
theorem asinpi_ge_tiny {t : ℝ} (h : 4 * 2 ^ (-1074 : ℤ) ≤ t) (h1 : t ≤ 1) :
    2 ^ (-1074 : ℤ) ≤ asinpiR t := by
  have hT : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 := by rw [zpow_neg]; norm_num
  rw [hT] at h ⊢
  have hp := pi_lt_d2
  have hp0 := pi_pos
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) h
  unfold asinpiR
  rw [le_div_iff₀ hp0]
  by_cases hs : t < 1 / 2 ^ 60
  · have hb := abs_le.1 (asinpi_tiny t ht0 hs)
    set a := t / π with ha
    have hta : a * π = t := by rw [ha]; field_simp
    have e : arcsin t / π * π = arcsin t := by field_simp
    have h1 : arcsin t / π ≥ a - a / 2 ^ 121 := by linarith only [hb.1]
    have h2 : (a - a / 2 ^ 121) * π ≤ arcsin t / π * π := mul_le_mul_of_nonneg_right h1 hp0.le
    have h3 : 1 / 2 ^ 1074 * π < 3.15 / 2 ^ 1074 := by linarith only [hp]
    rw [e] at h2
    nlinarith only [h2, hta, h, h3, hp0]
  · have h1 := le_arcsin_self ht0.le h1
    nlinarith only [h1, hp, not_lt.1 hs]

/-- **An enclosure of `asinpi x` is strict** from `4·2^-1074` up and below `1`. -/
theorem asinpi_strict {lo hi : Binary64} {x : Binary64} (hx : Fin64 x)
    (hE : Encl lo hi (asinpiR (val x))) (h1 : |val x| < 1) (h4 : 4 * 2 ^ (-1074 : ℤ) ≤ |val x|) :
    EnclX lo hi (asinpiR (val x)) := by
  have hp : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have h0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at h4; linarith only [h4, hp]
  refine enclX_of_ne hE ?_ (by rw [abs_asinpiR]; exact asinpi_ge_tiny h4 h1.le)
  intro z hz e
  have := Mathri.TMD.asinpi_in_tmd x hx h0 h1 z hz
  unfold asinpiR at e
  rw [e, sub_self, abs_zero] at this
  exact absurd this (not_lt.2 (by positivity))

/-! ## The finite cases -/

/-- Below `4·2^-1074`. -/
private theorem asinpi_in_tiny4 {x : Binary64} (hx : Fin64 x)
    (h4 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 4) :
    EnclX (endsSF (ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat)
        (bits64 (-(ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat : Binary64)))).1
      (endsSF (ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat)
        (bits64 (-(ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat : Binary64)))).2
      (asinpiR (val x)) := by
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
    have e : asinpiR (val x) = val x := by rw [hv]; unfold asinpiR; rw [arcsin_zero, zero_div]
    rw [e]; exact enclX_self hx
  · rw [show (ExecFloat.Binary.toNatBits x % 2 ^ 63 + 3) / 4 = 1 by omega]
    have hT : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    have ht0 : 0 < |val x| := by
      rw [hxa]; exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) hT
    have ht1 : |val x| ≤ 3 * 2 ^ (-1074 : ℤ) := by
      rw [hxa]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show _ ≤ 3 by omega)) hT.le
    obtain ⟨a0, a1⟩ := asinpi_lt_tiny ht0 ht1
    have hab : |asinpiR (val x)| < 2 ^ (-1074 : ℤ) := by rw [abs_asinpiR]; exact a1
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [show ExecFloat.Binary.toNatBits x - ExecFloat.Binary.toNatBits x % 2 ^ 63 + 1 = 1 by omega]
      have c := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
      rw [ite_eq_left hs, one_mul] at hsg
      refine tiny_ends c.1 (.inl ⟨by rw [hsg]; exact a0, ?_⟩) hab
      rw [c.2, zpow_neg]; push_cast; ring
    · rw [show ExecFloat.Binary.toNatBits x - ExecFloat.Binary.toNatBits x % 2 ^ 63 + 1 = 2 ^ 63 + 1 by omega]
      have c := of_decodes (w := 2 ^ 63 + 1) (q := -1 / 2 ^ 1074) (by decide +kernel)
      rw [ite_eq_right hs, neg_one_mul] at hsg
      have e : asinpiR (val x) = -asinpiR |val x| := by
        conv_lhs => rw [hsg]
        exact asinpiR_odd _
      refine tiny_ends c.1 (.inr ⟨by rw [e]; linarith only [a0], ?_⟩) hab
      rw [c.2, zpow_neg]; push_cast; ring

/-- At `±1`: `[±1/2, ±1/2]`. -/
private theorem asinpi_in_one {x : Binary64} (hx : Fin64 x)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000) :
    EnclX (a64Sgn (d64 wHalf64) x) (a64Sgn (d64 wHalf64) x) (asinpiR (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hwa : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) = 1 := by
    rw [h1]; exact sp64_wa_one
  have g2 : OnGrid (1 / 2 : ℝ) := by
    have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have a1 : asinpiR 1 = 1 / 2 := by
    unfold asinpiR; rw [arcsin_one]; field_simp
  obtain ⟨f, v⟩ := fk_odd_cr asinpiR_odd hx hn fk_half.1
    (by rw [fk_half.2, hwa, a1, roundAt_of_onGrid g2])
  have hg : OnGrid (asinpiR (val x)) := by
    have hv := sp64_val_sign hx hn
    rw [hwa, mul_one] at hv
    rw [hv]
    split_ifs
    · rw [a1]; exact g2
    · rw [asinpiR_odd, a1]
      have := onGrid_of_int (-1) (-1) (by norm_num) (by norm_num)
      convert this using 1; norm_num
  rw [roundAt_of_onGrid hg] at v
  rw [← v]; exact enclX_self f

/-- The main path. -/
private theorem asinpi_in_main {acc : BitVec 64 → Binary64}
    (hacc : AsinpiInAccSpec acc) {x : Binary64} (hx : Fin64 x)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64)
    (h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000) :
    EnclX (endsSF (asinpi64InMainF fm acc x).1 (asinpi64InMainF fm acc x).2).1
      (endsSF (asinpi64InMainF fm acc x).1 (asinpi64InMainF fm acc x).2).2 (asinpiR (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
  rw [sp64_absW] at fa ta va
  have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
  have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
  have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
  have hlo : 1 / 2 ^ 26 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    rw [← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)
  have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
    rw [← sp64_wa_one]; exact sp64_lt hn h1
  have hz := sqAsinCRF_ziv (fm := fm) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
    (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_lt hn h)
    (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h))
  have hsa := le_arcsin_self (le_trans (by norm_num) hlo) hhi.le
  have hT0 : 1 / 2 ^ 59 ≤ arcsin (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) := by
    rw [va]; exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 59 ≤ 1 / 2 ^ 26) (hlo.trans hsa)
  have hT1 : arcsin (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) ≤ 7 / 2 := by
    linarith only [arcsin_le_pi_div_two (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))), pi_le_four]
  have hz2 := zivIn62_sgn (mulZ_ziv fm hz hT0 hT1) x
  rw [va, mul_one_div, show arcsin (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) / π =
    asinpiR (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) from rfl,
    arc_sgn_odd asinpiR_odd hx hn] at hz2
  have hlo' : 1 / 2 ^ 26 ≤ |val x| := by rw [hxa]; exact hlo
  have hhi' : |val x| < 1 := by rw [hxa]; exact hhi
  have hA0 : 1 / 2 ^ 55 ≤ |asinpiR (val x)| := by
    rw [abs_asinpiR]
    have := le_arcsin_self (abs_nonneg (val x)) hhi'.le
    unfold asinpiR
    rw [le_div_iff₀ pi_pos]
    nlinarith only [this, pi_lt_d2, hlo']
  have hA1 : |asinpiR (val x)| ≤ 1100 := by
    rw [abs_asinpiR]
    unfold asinpiR
    rw [div_le_iff₀ pi_pos]
    have := arcsin_le_pi_div_two |val x|
    nlinarith only [this, pi_gt_three]
  unfold asinpi64InMainF
  rw [sp64_absW]
  refine asinpi_strict hx (ap_in_sel hz2 hA0 hA1 (hacc x hx (by omega) h1).2) hhi'
    (le_trans (by rw [zpow_neg]; norm_num) hlo')

/-- **`asinpi_in` encloses `asinpi x` on finite inputs of `[-1, 1]`**, strictly. -/
private theorem asinpi64InF_fin {acc : BitVec 64 → Binary64}
    (hacc : AsinpiInAccSpec acc) {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1) :
    EnclX (asinpi64InF fm acc x).1 (asinpi64InF fm acc x).2 (asinpiR (val x)) := by
  unfold asinpi64InF
  rw [sp64_absW]
  split_ifs with h1 h3 h4 h2
  · exact asinpi_in_tiny4 hx h4
  · -- `4·2^-1074 ≤ |x| < 2^-26`: the accurate path
    have hs' := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h3
    rw [sp64_wa_as, max_eq_left (by norm_num)] at hs'
    have h4' : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    exact asinpi_strict hx (hacc x hx h4' h1).2 (lt_of_le_of_lt hs' (by norm_num)) (abs_ge4 hx h4')
  · exact asinpi_in_main hacc hx h1 h3
  · exact asinpi_in_one hx (by unfold wOne64 at h1 h2; omega)
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h2)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

/-- **`asinpi_in` keeps `AsinpiSpec64In`**, given its accurate path. -/
theorem asinpi64InF_spec {acc : BitVec 64 → Binary64} (hacc : AsinpiInAccSpec acc) :
    AsinpiSpec64In (asinpi64InF fm acc) := by
  refine ⟨fun x hx hx1 => asinpi64InF_fin hacc hx hx1, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asinpi64InF; rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
    have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
  · have h := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    unfold asinpi64InF
    rw [sp64_absW, h]
    norm_num
    rw [apTinyW_nat x (by omega), h,
      show ExecFloat.Binary.toNatBits x - 0 + (0 + 3) / 4 = ExecFloat.Binary.toNatBits x by omega,
      ExecFloat.Binary.ofNatBits_toNatBits]
    exact endsSF_zero_val x (neg_fin hx) (by rw [val_neg hx, h0, neg_zero])

/-- **`asinpi_in` as a program keeps `AsinpiSpec64In`.** -/
theorem asinpi64InFn_spec {acc : (Γ : List IR.Ty) → IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hir : ArcAccIR acc accF) (hacc : AsinpiInAccSpec accF) (name : String) :
    AsinpiSpec64In (asinpi64InFn fm acc name).run := by
  rw [show (asinpi64InFn fm acc name).run = asinpi64InF fm accF from
    funext (asinpi64InFn_run hir name)]
  exact asinpi64InF_spec hacc

end Mathri.Atanpi
