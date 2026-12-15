/-
**The binary64 `asin_in` encloses `asin x`** (`asin64InFn_spec`), given an accurate path whose ends
enclose `asin x` on `2^-26 ≤ |x| < 1` (`Asin64InAccSpec`, `Mathri.Atan.asinAccInF_spec` under the
axiom `Mathri.TMD.asin_in_tmd`):

* `|x| < 2^-26`, `x ≠ 0`: `RN(asin x) = x` (`Mathri.Atan.fk_rn_tiny`), so no binary64 lies between
  `x` and `asin x`, and `asin x - x` has the sign of `x` (`Mathri.Real.arcsin_tiny`): the ends
  `endsSF(x, bits(x))` (`asin_tiny_encl`); at `±0` they are `[x, x]`;
* the main path: as in `atan_in`, on `Mathri.Atan.fk_asinF`;
* `x = ±1`: `±π/2` (`pi2_encl`, `pi2_encl_neg`); off `[-1, 1]` and on NaNs, `[NaN, NaN]`.

The enclosures are strict (`Mathri.F64.EnclX`): below `2^-26` `asin x` is no binary64
(`Mathri.Atan.arcsin_ne_tiny`), so the ends `endsSF(x, bits(x))` are (`Mathri.F64.enclX_ends`); from
`2^-26` up by `Mathri.Atan.asin_strict`.
-/
module

public import Mathri.Atan.F64.IN.FnAsin
import Mathri.Atan.F64.IN.Spec
public import Mathri.Atan.F64.CR.FastSpecAsin
import Mathri.Real.ArcTiny
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.IN.Strict
import Mathri.F64.EndsX
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What `asin_in` asks of its accurate path: on `2^-26 ≤ |x| < 1`, the ends from `c` and
`bits(c)` enclose `asin x`. -/
def Asin64InAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → |val x| < 1 →
    Fin64 (acc (bits64 x)) ∧
      Encl (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).1
        (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).2
        (Real.arcsin (val x))

/-- `asin t - t` has the sign of `t` for `0 < |t| < 2^-12`. -/
private theorem arcsin_sub_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4096) : 0 < Real.arcsin t - t :=
  sub_pos.2 (Mathri.Real.arcsin_tiny h0 h1).1

/-- Below `2^-26`, off zero: the ends from `x` away from zero. -/
private theorem asin_tiny_encl {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) (h : |val x| ≤ 1 / 2 ^ 26) :
    EnclX (endsSF x (bits64 x)).1 (endsSF x (bits64 x)).2 (Real.arcsin (val x)) := by
  have hr := fk_rn_tiny (onGrid_val hx) h0 (fk_asin_small h)
  have h' := abs_le.1 h
  have hp : 0 < val x → 0 < Real.arcsin (val x) - val x := fun hp =>
    arcsin_sub_pos hp (by linarith only [h'.2])
  have hn : val x < 0 → Real.arcsin (val x) - val x < 0 := fun hn => by
    have := arcsin_sub_pos (neg_pos.2 hn) (by linarith only [h'.1])
    rw [Real.arcsin_neg] at this
    linarith only [this]
  have hne : Real.arcsin (val x) - val x ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact ne_of_lt (hn h1)
    · exact ne_of_gt (hp h1)
  have gap := gap_of_near (nearest_of_rn hr.symm) (h := Real.arcsin (val x))
    (by rw [sub_self, abs_zero]; exact abs_pos.2 hne)
  exact enclX_ends ⟨hx, h0, gap, signW_of_val hx h0 hp hn, arcsin_ne_tiny hx h0 h⟩

/-- From `2^-26` up, an enclosure of `asin x` is strict. -/
private theorem asin_strict_big {lo hi : Binary64} {x : Binary64} (hx : Fin64 x)
    (h : 1 / 2 ^ 26 ≤ |val x|) (hd : |val x| ≤ 1) (hE : Encl lo hi (Real.arcsin (val x))) :
    EnclX lo hi (Real.arcsin (val x)) :=
  asin_strict hx hE (fun e => by rw [e, abs_zero] at h; exact absurd h (by norm_num)) hd

/-- **`asin_in` encloses `asin x`**, given its accurate path. -/
private theorem asin64InF_spec {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    (hacc : Asin64InAccSpec acc) : AsinSpec64In (asin64InF fm W acc) := by
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asin64InF
    rw [sp64_absW]
    split_ifs with h1 h2 h3 h4
    · -- tiny
      have hs := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
      rw [sp64_wa_as, max_eq_left (by norm_num)] at hs
      by_cases h0 : val x = 0
      · rw [endsSF_zero_val x hx h0, h0, Real.arcsin_zero, ← h0]
        exact enclX_self hx
      · exact asin_tiny_encl hx h0 hs
    · -- main
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
          ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
      have hlo : 1 / 2 ^ 26 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)
      have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
        rw [← sp64_wa_one]; exact sp64_lt hn h1
      have hz := fk_asinF (fm := fm) (a64K2_ok hI) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
        (fun h => by
          rw [hb] at h; rw [va, ← sp64_wa_isq1]
          exact sp64_le hn (by unfold wISq2 at h ⊢; omega))
        (fun h => by
          rw [hb] at h; rw [va, ← sp64_wa_isq]
          exact sp64_le (by unfold wISq2; norm_num) (not_lt.1 h))
      rw [va] at hz
      have hz' := zivIn_sgn hz x
      rw [arc_sgn_odd Real.arcsin_neg hx hn] at hz'
      have hlo' : 1 / 2 ^ 26 ≤ |val x| := by rw [hxa]; exact hlo
      have hhi' : |val x| < 1 := by rw [hxa]; exact hhi
      have hA0 : |val x| ≤ |Real.arcsin (val x)| := by
        have e := Real.sin_arcsin (x := val x) (by linarith only [(abs_le.1 hhi'.le).1])
          (by linarith only [(abs_le.1 hhi'.le).2])
        have := Real.abs_sin_le_abs (x := Real.arcsin (val x))
        rwa [e] at this
      have hA1 : |Real.arcsin (val x)| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith only [Real.neg_pi_div_two_le_arcsin (val x),
          Real.arcsin_le_pi_div_two (val x), Real.pi_le_four]
      unfold asin64InMainF
      rw [sp64_absW]
      exact asin_strict_big hx hlo' hx1 (arc64InSel_encl hz' (le_trans (by norm_num)
        (hlo'.trans hA0)) (hA1.trans (by norm_num)) (hacc x hx hlo' hhi').2)
    · -- `1`: `[RN(π/2), succ]`
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
      obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      refine asin_strict_big hx (by rw [hxa, he, sp64_wa_one]; norm_num) hx1 ?_
      rw [sp64_bits] at h4
      rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul,
        Real.arcsin_one]
      exact pi2_encl (by linarith only) le_rfl
    · -- `-1`
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
      obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      refine asin_strict_big hx (by rw [hxa, he, sp64_wa_one]; norm_num) hx1 ?_
      rw [sp64_bits] at h4
      rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4),
        neg_one_mul, Real.arcsin_neg, Real.arcsin_one]
      refine pi2_encl_neg ?_
      rw [neg_neg]
      exact pi2_encl (by linarith only) le_rfl
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)
  · unfold asin64InF
    rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
    have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
  · have h := sp64_zero hx h0
    unfold asin64InF
    rw [sp64_absW, h]
    norm_num
    exact endsSF_zero_val x hx h0

/-- **`asin_in` as a program encloses `asin x`.** -/
theorem asin64InFn_spec {W : A64CRWords} (hI : A64CRInst W)
    {acc : (Γ : List IR.Ty) → IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hir : ArcAccIR acc accF) (hacc : Asin64InAccSpec accF) (name : String) :
    AsinSpec64In (asin64InFn fm W acc name).run := by
  rw [show (asin64InFn fm W acc name).run = asin64InF fm W accF from funext (asin64InFn_run W hir name)]
  exact asin64InF_spec hI hacc

end Mathri.Atan
