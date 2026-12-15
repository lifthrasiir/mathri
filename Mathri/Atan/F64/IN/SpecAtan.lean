/-
**The binary64 `atan_in` encloses `atan x`** (`atan64InFn_spec`), given an accurate path whose ends
enclose `atan x` on `2^-27 ≤ |x| < 2^54` (`Atan64InAccSpec`, `Mathri.Atan.atanAccInF_spec` under
the axiom `Mathri.TMD.atan_in_tmd`):

* `|x| < 2^-27`, `x ≠ 0`: `RN(atan x) = x` (`Mathri.Atan.fk_rn_tiny`), so no binary64 lies between
  `x` and `atan x`, and `atan x - x` has the sign of `-x`: the ends `endsSF(x, bits(-x))`
  (`atan_tiny_encl`); at `±0` they are `[x, x]`;
* the main path: the fast path's `(h, l)` on `|x|` meets `ZivIn` (`Mathri.Atan.fk_atanF`), and so
  does the pair with the sign of `x` around `atan x` (`zivIn_sgn`);
* `|x| ≥ 2^54`: `π/2 - 2^-54 ≤ atan |x| ≤ π/2` (`pi2_encl`, `pi2_encl_neg`).

The enclosures are strict (`Mathri.F64.EnclX`): below `2^-27` `atan x` is no binary64
(`Mathri.Atan.arctan_ne_tiny`), so the ends `endsSF(x, bits(-x))` are (`Mathri.F64.enclX_ends`),
`[+0, 2^-1074]` at `2^-1074`; from `2^-27` up by `Mathri.Atan.atan_strict`.
-/
module

public import Mathri.Atan.F64.IN.FnAtan
import Mathri.Atan.F64.IN.Spec
public import Mathri.Atan.F64.CR.FastSpecAtan
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.IN.Strict
import Mathri.F64.EndsX
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What `atan_in` asks of its accurate path: on `2^-27 ≤ |x| < 2^54`, the ends from `c` and
`bits(c)` enclose `atan x`. -/
def Atan64InAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 2 ^ 54 →
    Fin64 (acc (bits64 x)) ∧
      Encl (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).1
        (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).2
        (Real.arctan (val x))

/-- Below `2^-27`, off zero: the ends from `x` toward zero, strict. -/
private theorem atan_tiny_encl {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) (h : |val x| ≤ 1 / 2 ^ 27) :
    EnclX (endsSF x (bits64 (-x))).1 (endsSF x (bits64 (-x))).2 (Real.arctan (val x)) := by
  have hr := fk_rn_tiny (onGrid_val hx) h0 (fk_atan_small h)
  have hne : Real.arctan (val x) - val x ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with hn | hp
    · exact ne_of_gt (sub_pos.2 (Real.self_lt_arctan hn))
    · exact ne_of_lt (sub_neg.2 (Real.arctan_lt_self hp))
  have gap := gap_of_near (nearest_of_rn hr.symm) (h := Real.arctan (val x))
    (by rw [sub_self, abs_zero]; exact abs_pos.2 hne)
  have vn := val_neg hx
  refine enclX_ends ⟨hx, h0, gap, signW_of_val (neg_fin hx) (by rw [vn]; exact neg_ne_zero.2 h0)
    (fun hp => ?_) (fun hn => ?_), arctan_ne_tiny hx h0 h⟩
  · rw [vn, neg_pos] at hp; exact sub_pos.2 (Real.self_lt_arctan hp)
  · rw [vn, neg_lt_zero] at hn; exact sub_neg.2 (Real.arctan_lt_self hn)

/-- `|atan t| ≥ 2^-28` for `|t| ≥ 2^-27`. -/
private theorem abs_arctan_ge {t : ℝ} (h : 1 / 2 ^ 27 ≤ |t|) : 1 / 2 ^ 28 ≤ |Real.arctan t| := by
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    exact (arc_atan_lb h).trans (le_abs_self _)
  · rw [abs_of_neg h0] at h
    have := arc_atan_lb h
    rw [Real.arctan_neg] at this
    exact this.trans (neg_le_abs _)

/-- From `2^-27` up, an enclosure of `atan x` is strict. -/
private theorem atan_strict_big {lo hi : Binary64} {x : Binary64} (hx : Fin64 x)
    (h : 1 / 2 ^ 27 ≤ |val x|) (hE : Encl lo hi (Real.arctan (val x))) :
    EnclX lo hi (Real.arctan (val x)) := by
  have hs : (2 : ℝ) ^ (-1074 : ℤ) < 1 / 2 ^ 27 := by
    rw [show (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) by norm_num]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  refine atan_strict hx hE (fun e => ?_) (fun e => ?_)
  · rw [e, abs_zero] at h; exact absurd h (by norm_num)
  · rw [e] at h; exact absurd h (not_le.2 hs)

/-- **`atan_in` encloses `atan x`**, given its accurate path. -/
private theorem atan64InF_spec {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    (hacc : Atan64InAccSpec acc) : AtanSpec64In (atan64InF fm W acc) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfl := sp64_fin_lt hx
    unfold atan64InF
    rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    split_ifs with h2 h3 hs
    · -- tiny
      have hs' := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h3
      rw [sp64_wa_at, max_eq_left (by norm_num)] at hs'
      by_cases h0 : val x = 0
      · rw [endsSF_zero_val x (neg_fin hx) (by rw [val_neg hx, h0, neg_zero]), h0, Real.arctan_zero,
          ← h0]
        exact enclX_self hx
      · exact atan_tiny_encl hx h0 hs'
    · -- main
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
      rw [va] at hz
      have hz' := zivIn_sgn hz x
      rw [arc_sgn_odd Real.arctan_neg hx hn] at hz'
      have hlo' : 1 / 2 ^ 27 ≤ |val x| := by rw [hxa]; exact hlo
      have hhi' : |val x| < 2 ^ 54 := by rw [hxa]; exact hhi
      have hA0 := abs_arctan_ge hlo'
      have hA1 : |Real.arctan (val x)| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith only [Real.neg_pi_div_two_lt_arctan (val x),
          Real.arctan_lt_pi_div_two (val x), Real.pi_le_four]
      unfold atan64InMainF
      rw [sp64_absW]
      exact atan_strict_big hx hlo' (arc64InSel_encl hz' (le_trans (by norm_num) hA0)
        (hA1.trans (by norm_num)) (hacc x hx hlo' hhi').2)
    · -- `x ≥ 2^54`: `[RN(π/2), succ]`
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      have hw : 2 ^ 54 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)
      obtain ⟨e1, e2⟩ := sp64_atan_big hw
      obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      refine atan_strict_big hx (by rw [hxa]; exact le_trans (by norm_num) hw) ?_
      rw [sp64_bits] at hs
      rw [sp64_val_sign hx hn, ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]
      exact pi2_encl e1 e2
    · -- `x ≤ -2^54`
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      have hw : 2 ^ 54 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)
      obtain ⟨e1, e2⟩ := sp64_atan_big hw
      obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      refine atan_strict_big hx (by rw [hxa]; exact le_trans (by norm_num) hw) ?_
      rw [sp64_bits] at hs
      rw [sp64_val_sign hx hn, ite_eq_right_of_eq_false _ _ (eq_false hs)]
      refine pi2_encl_neg ?_
      rw [← Real.arctan_neg, neg_one_mul, neg_neg]
      exact pi2_encl e1 e2
  · unfold atan64InF
    rw [sp64_absW, sp64_bits, sp64_inf_val]
    norm_num; exact ⟨rfl, rfl⟩
  · unfold atan64InF
    rw [sp64_absW, sp64_bits, sp64_ninf_val]
    norm_num; exact ⟨rfl, rfl⟩
  · have h := sp64_nan_word hx
    unfold atan64InF
    rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
  · have h := sp64_zero hx h0
    unfold atan64InF
    rw [sp64_absW, h]
    norm_num
    exact endsSF_zero_val x (neg_fin hx) (by rw [val_neg hx, h0, neg_zero])

/-- **`atan_in` as a program encloses `atan x`.** -/
theorem atan64InFn_spec {W : A64CRWords} (hI : A64CRInst W)
    {acc : (Γ : List IR.Ty) → IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hir : ArcAccIR acc accF) (hacc : Atan64InAccSpec accF) (name : String) :
    AtanSpec64In (atan64InFn fm W acc name).run := by
  rw [show (atan64InFn fm W acc name).run = atan64InF fm W accF from funext (atan64InFn_run W hir name)]
  exact atan64InF_spec hI hacc

end Mathri.Atan
