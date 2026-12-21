/-
The binary64 `erf_in` keeps its promise (`ErfSpec64In`) on the kernel of `erf_p0`: on a finite
`x` its ends are a strict enclosure of `erf x`, in round-to-nearest.

* The accurate path (`acc_encl`): the cell `n` of the 54-bit grid holding `|erf x|` is decided by
  `erf_cr`'s word programs (`Mathri.Erf.ea_cell`, on the axiom `Mathri.TMD.erf_tmd`), and
  `Mathri.F64.cellIn_enclX` gives the ends of the cell.
* The fast path (`fast_encl`): `Mathri.Erf.erf_near` on `erf_cr`'s kernel bounds and Ziv bound `e`
  (`Mathri.Erf.ecrE_spec`): `y = RN(s + l)` is a nearest binary64 to `s + l`, `erf x` is nearer to
  `s + l` than `y` is, and the ends `endsSF y d` enclose it strictly (`Mathri.F64.enclX_ends`).
* From `95/16`, `erf x` lies in the cell `(1 - 2^-54, 1)` (`big_round`).
-/
module

public import Mathri.Erf.F64.IN.Fn
public import Mathri.Erf.F64.CR.Spec
public import Mathri.Erf.F64.IN.Near
public import Mathri.Erf.Spec
import Mathri.F64.EndsX
import Mathri.F64.EndsZ
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_zero)
open Mathri.Erf.F64.CR (FastData.zE FastData.Ks AccData.C AccData.D)

set_option exponentiation.threshold 2000

/-- **The ends of the cell** `n` holding `|erf x|`, with the sign of `x`. -/
theorem cell_encl {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) {n : ℕ}
    (hn : n / 2 + 1 < 0x7fd0000000000000) (h1 : g54 n < |erf (val x)|)
    (h2 : |erf (val x)| < g54 (n + 1)) :
    EnclX (cellEndsF (bits64 x &&& 0x8000000000000000#64) (ow n)).1
      (cellEndsF (bits64 x &&& 0x8000000000000000#64) (ow n)).2 (erf (val x)) := by
  rw [sign_mask]
  exact cellIn_enclX _ hn h1 h2 (erf_sign hx h0)

/-- **The accurate path** encloses `erf x` below `95/16`, on the axiom `Mathri.TMD.erf_tmd`. -/
theorem acc_encl {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    EnclX (cellEndsF (bits64 x &&& 0x8000000000000000#64) (eaNR x)).1
      (cellEndsF (bits64 x &&& 0x8000000000000000#64) (eaNR x)).2 (erf (val x)) := by
  obtain ⟨n2, n63, c1, c2⟩ := ea_cell hx h0 hb
  rw [abs_erf] at c1 c2
  rw [eaNR_eq x hb, sp64_bits]
  exact cell_encl hx h0 (by omega) c1 c2

/-- **Past `95/16`**, the ends of the cell `(1 - 2^-54, 1)` enclose `erf x`. -/
theorem big_encl {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hb : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    EnclX (cellEndsF (bits64 x &&& 0x8000000000000000#64) (BitVec.ofNat 64 nOneW)).1
      (cellEndsF (bits64 x &&& 0x8000000000000000#64) (BitVec.ofNat 64 nOneW)).2
      (erf (val x)) := by
  obtain ⟨-, -, c1, c2⟩ := big_round .nearest hx hb
  exact cell_encl hx h0 (n := nOneW) (by unfold nOneW; norm_num) c1 c2

/-- **The fast path** encloses `erf x` when its test passes. -/
theorem fast_encl {K : Mode → Binary64 → Binary64 × Binary64} (hK : KerLE K) {x : Binary64}
    (hx : Fin64 x) (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64)
    (ht : (bits64 (ecrE FastData.zE FastData.Ks .nearest x) &&& 0x7fffffffffffffff#64).toNat <
      (bits64 (add64M .nearest (sub64M .nearest (K .nearest x).1
        (add64M .nearest (K .nearest x).1 (K .nearest x).2)) (K .nearest x).2) &&&
        0x7fffffffffffffff#64).toNat) :
    EnclX (endsSF (add64M .nearest (K .nearest x).1 (K .nearest x).2)
      (bits64 (add64M .nearest (sub64M .nearest (K .nearest x).1
        (add64M .nearest (K .nearest x).1 (K .nearest x).2)) (K .nearest x).2))).1
      (endsSF (add64M .nearest (K .nearest x).1 (K .nearest x).2)
      (bits64 (add64M .nearest (sub64M .nearest (K .nearest x).1
        (add64M .nearest (K .nearest x).1 (K .nearest x).2)) (K .nearest x).2))).2
      (erf (val x)) := by
  obtain ⟨⟨fs, fl, -, hl4, hlo, hhi⟩, -, hlL, hET⟩ := hK .nearest hx h1 h2
  obtain ⟨fe, e0, he, -⟩ := ecrE_spec .nearest hx h1 h2 ((abs_nonneg _).trans hET)
  have hL0 : 0 ≤ e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| / 2 ^ 52 :=
    div_nonneg ((abs_nonneg _).trans hlL) (by positivity)
  rw [word64_abs_toNat, word64_abs_toNat] at ht
  obtain ⟨fy, hy0, hn, hv, se⟩ := erf_near fs fl fe hET hl4 hlo hhi e0
    (by linarith only [he, hL0]) ht
  exact enclX_ends (endsOK_of_near fy hy0 hn hv se)

/-- **`erf_in` encloses `erf x`** on a finite nonzero `x`, on the kernel `K` (in round-to-nearest).
-/
theorem erfInMG_encl {K : Mode → Binary64 → Binary64 × Binary64} (hK : KerLE K) {x : Binary64}
    (hx : Fin64 x) (h0 : val x ≠ 0) :
    EnclX (erfInMG (K .nearest) eaNR FastData.zE FastData.Ks x).1
      (erfInMG (K .nearest) eaNR FastData.zE FastData.Ks x).2 (erf (val x)) := by
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have hf := sp64_fin_lt hx
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 :=
    fun h => h0 ((val_word_sign x hx).2.2.2 h)
  unfold erfInMG erfInMT
  dsimp only
  rw [hax, ite_eq_left (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 by
    norm_num at hf ⊢; omega)]
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64
  · rw [ite_eq_left hb]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64
    · rw [ite_eq_left ht, ite_eq_right (fun e => hnz (by rw [← hax, e]; rfl))]
      exact acc_encl hx h0 hb
    · rw [ite_eq_right ht]
      split_ifs with hc
      · exact fast_encl hK hx ht hb hc
      · exact acc_encl hx h0 hb
  · rw [ite_eq_right hb]
    exact big_encl hx h0 hb

/-- The ends, whatever the kernel. -/
theorem erfInMG_ends (kp : Binary64 → Binary64 × Binary64) (nacc : Binary64 → BitVec 64) :
    (erfInMG kp nacc FastData.zE FastData.Ks (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
      (ExecFloat.Binary.ofNatBits 0x3ff0000000000000,
        ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) ∧
    (erfInMG kp nacc FastData.zE FastData.Ks (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
      (ExecFloat.Binary.ofNatBits 0xbff0000000000000,
        ExecFloat.Binary.ofNatBits 0xbff0000000000000)) ∧
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (erfInMG kp nacc FastData.zE FastData.Ks x).1 = true ∧
        ExecFloat.Binary.isNaN (erfInMG kp nacc FastData.zE FastData.Ks x).2 = true) ∧
    (∀ x : Binary64, Fin64 x → val x = 0 → erfInMG kp nacc FastData.zE FastData.Ks x = (x, x)) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold erfInMG erfInMT
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
    rfl
  · unfold erfInMG erfInMT
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
    rfl
  · have h := sp64_nan_word hx
    unfold erfInMG erfInMT
    dsimp only
    rw [word64_abs_toNat, ite_eq_right
        (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
    exact ⟨by decide, by decide⟩
  · have hz := sp64_zero hx h0
    have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = 0 := by rw [word64_abs_toNat, hz]
    unfold erfInMG erfInMT
    dsimp only
    rw [hax, ite_eq_left (by norm_num), ite_eq_left (by unfold wBig64; norm_num),
      ite_eq_left (by unfold wTiny64; norm_num), ite_eq_left (BitVec.eq_of_toNat_eq hax)]

/-- **`erf_in`** keeps its promise, on the kernel `K` and the program `fn` running `erfInMG` on
it, in round-to-nearest, on the axiom `Mathri.TMD.erf_tmd`. -/
theorem erfIn_spec_of {K : Mode → Binary64 → Binary64 × Binary64} (hK : KerLE K) (fn : Fn1DI)
    (hrun : ∀ x, fn.run x = erfInMG (K .nearest) eaNR FastData.zE FastData.Ks x) :
    ErfSpec64In fn.run := by
  have hends := erfInMG_ends (K .nearest) eaNR
  have e : fn.run = erfInMG (K .nearest) eaNR FastData.zE FastData.Ks := funext hrun
  rw [e]
  refine ⟨fun x hx => ?_, hends⟩
  by_cases h0 : val x = 0
  · have e0 : erf (val x) = val x := by rw [h0, erf_zero]
    rw [hends.2.2.2 x hx h0, e0]
    exact enclX_self hx
  · exact erfInMG_encl hK hx h0

end Mathri.Erf
