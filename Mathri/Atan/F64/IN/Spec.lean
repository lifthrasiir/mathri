/-
**The binary64 `acos_in` encloses `acos x`** (`acos64InFn_spec`), given an accurate path whose ends
enclose `acos x` on `2^-55 ≤ |x| < 1` (`Acos64InAccSpec`, `Mathri.Atan.acosAccInF_spec` under the axiom
`Mathri.TMD.acos_in_tmd`):

* `|x| < 2^-55`: `acos x` lies strictly between `RN(π/2)` and its successor (`acos_tiny_encl`);
* the main path: the fast path's `(h, l)` meets `ZivIn` (`Mathri.Atan.fk_acosF`), which is what
  `Mathri.Log2.l64InFast_encl` asks; the accurate path's ends enclose by `Acos64InAccSpec`;
* `x = 1`: `[+0, +0]`; `x = -1`: `π` lies strictly between `RN(π)` and its successor;
* off `[-1, 1]` and on NaNs, `[NaN, NaN]`.

The enclosures are strict (`Mathri.F64.EnclX`): off `x = 1` by `Mathri.Atan.acos_strict`.
-/
module

public import Mathri.Atan.F64.IN.Fn
public import Mathri.Atan.F64.CR.FastSpecAcos
import Mathri.Atan.F64.CR.AccSpec
import Mathri.Log2.F64.IN.Fast
import Mathri.Atan.Spec
import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.IN.Strict
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What `acos_in` asks of its accurate path: on `2^-55 ≤ |x| < 1`, the ends from `c` and
`bits(c)` enclose `acos x`. -/
def Acos64InAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 55 ≤ |val x| → |val x| < 1 →
    Fin64 (acc (bits64 x)) ∧
      Encl (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).1
        (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).2
        (Real.arccos (val x))

/-! ## Constant ends -/

/-- A positive `c` and its successor `n` enclose every `v` between them. -/
private theorem encl_succ {c n : Binary64} (fc : Fin64 c) (c0 : 0 < val c)
    (hn : n = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)) (fn : Fin64 n) {v : ℝ}
    (h1 : val c ≤ v) (h2 : v ≤ val n) : Encl c n v := by
  obtain ⟨-, hnext⟩ := next_spec fc c0
  refine ⟨.inr ⟨fc, h1⟩, .inr ⟨fn, h2⟩, fun z fz hl hg => ?_⟩
  rcases hl with hl | ⟨-, hl⟩
  · exact ninf_not_fin (hl ▸ fc)
  rcases hg with hg | ⟨-, hg⟩
  · exact pinf_not_fin (hg ▸ fn)
  have := (hnext z fz hl).2
  rw [← hn] at this
  exact absurd hg (not_lt.2 this)

private theorem PI2hU_spec : d64 wPI2hU = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits (d64 wPI2h) + 1) ∧
    Fin64 (d64 wPI2hU) ∧ val (d64 wPI2hU) = 7074237752028441 / 2 ^ 52 := by
  have := of_decodes (w := wPI2hU) (q := 7074237752028441 / 2 ^ 52) (by decide +kernel)
  refine ⟨?_, this.1, by rw [this.2]; push_cast; ring⟩
  rw [d64, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; unfold wPI2h; norm_num)]
  rfl

private theorem PIhU_spec : d64 wPIhU = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits (d64 wPIh) + 1) ∧
    Fin64 (d64 wPIhU) ∧ val (d64 wPIhU) = 7074237752028441 / 2 ^ 51 := by
  have := of_decodes (w := wPIhU) (q := 7074237752028441 / 2 ^ 51) (by decide +kernel)
  refine ⟨?_, this.1, by rw [this.2]; push_cast; ring⟩
  rw [d64, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; unfold wPIh; norm_num)]
  rfl

/-- Below `2^-55`: `acos x` between `RN(π/2)` and its successor. -/
private theorem acos_tiny_encl {x : ℝ} (h : |x| ≤ 1 / 2 ^ 55) :
    Encl (d64 wPI2h) (d64 wPI2hU) (Real.arccos x) := by
  have h26 : |x| ≤ 1 / 2 ^ 26 := h.trans (by norm_num)
  have ht := sp64_asin_tiny h26
  have hs := sp64_asin_small h26
  have h2 := abs_sub_abs_le_abs_sub (Real.arcsin x) x
  rw [abs_sub_comm] at ht
  have hb : |Real.arcsin x| ≤ 1 / 2 ^ 55 * (1 + 1 / 2 ^ 51) := by
    linarith only [h2, ht, hs, h]
  have hb' := abs_le.1 hb
  obtain ⟨f1, -, -, -, -, h6⟩ := sp64_PI2_ok
  have h6' := abs_le.1 h6
  have vh := sp64_PI2h.2
  have vl := sp64_PI2l.2
  obtain ⟨hn, fn, vn⟩ := PI2hU_spec
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  refine encl_succ f1 (by rw [vh]; norm_num) hn fn ?_ ?_
  · rw [vl] at h6'; rw [vh] at h6' ⊢; linarith only [h6'.2, hb'.2]
  · rw [vl] at h6'; rw [vh] at h6'; rw [vn]; linarith only [h6'.1, hb'.1]

/-- At `-1`: `π` between `RN(π)` and its successor. -/
private theorem acos_m1_encl : Encl (d64 wPIh) (d64 wPIhU) Real.pi := by
  obtain ⟨f1, -, -, -, -, h6⟩ := sp64_PI_ok
  have h6' := abs_le.1 h6
  have vh := sp64_PIh.2
  have vl := sp64_PIl.2
  obtain ⟨hn, fn, vn⟩ := PIhU_spec
  refine encl_succ f1 (by rw [vh]; norm_num) hn fn ?_ ?_
  · rw [vl] at h6'; rw [vh] at h6' ⊢; linarith only [h6'.2]
  · rw [vl] at h6'; rw [vh] at h6'; rw [vn]; linarith only [h6'.1]

/-- `π/2 - 2^-54 ≤ v ≤ π/2`: `v` between `RN(π/2)` and its successor (`RN(π/2)` lies about
`6.1·10^-17 > 2^-54` below `π/2`). -/
theorem pi2_encl {v : ℝ} (h1 : Real.pi / 2 - 1 / 2 ^ 54 ≤ v) (h2 : v ≤ Real.pi / 2) :
    Encl (d64 wPI2h) (d64 wPI2hU) v := by
  obtain ⟨f1, -, -, -, -, h6⟩ := sp64_PI2_ok
  have h6' := abs_le.1 h6
  have vh := sp64_PI2h.2
  have vl := sp64_PI2l.2
  obtain ⟨hn, fn, vn⟩ := PI2hU_spec
  refine encl_succ f1 (by rw [vh]; norm_num) hn fn ?_ ?_
  · rw [vl] at h6'; rw [vh] at h6' ⊢; linarith only [h6'.2, h1]
  · rw [vl] at h6'; rw [vh] at h6'; rw [vn]; linarith only [h6'.1, h2]

/-- The negated ends: `[-succ(RN(π/2)), -RN(π/2)]` around `v` when `-v` lies in
`[RN(π/2), succ(RN(π/2))]`. -/
theorem pi2_encl_neg {v : ℝ} (h : Encl (d64 wPI2h) (d64 wPI2hU) (-v)) :
    Encl (d64 wNPI2hU) (d64 wNPI2h) v := by
  have := encl_neg_word (a := wPI2h) (b := wPI2hU) (by unfold wPI2h; norm_num)
    (by unfold wPI2hU; norm_num) h
  rwa [show wPI2hU + 2 ^ 63 = wNPI2hU by unfold wPI2hU wNPI2hU; norm_num,
    show wPI2h + 2 ^ 63 = wNPI2h by unfold wPI2h wNPI2h; norm_num] at this

/-- With the sign word `-0` as with `0`, both ends are `c`. -/
private theorem endsSF_sgn (c : Binary64) : endsSF c (BitVec.ofNat 64 (2 ^ 63)) = (c, c) := by
  have h0 : ((BitVec.ofNat 64 (2 ^ 63) &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63 =
    0#64 := by decide
  have h1' : (BitVec.ofNat 64 (2 ^ 63) >>> 63) >>> 1 = 0#64 := by decide
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 c)]
  unfold endsSF
  simp only [h0, h1', BitVec.zero_add, BitVec.add_zero, BitVec.zero_xor,
    BitVec.sub_self, BitVec.sub_zero, hw, ExecFloat.Binary.ofNatBits_toNatBits]

/-- The sign word of a zero `y` gives the ends `[c, c]`. -/
theorem endsSF_zero_val (c : Binary64) {y : Binary64} (hy : Fin64 y) (hy0 : val y = 0) :
    endsSF c (bits64 y) = (c, c) := by
  have h := sp64_zero hy hy0
  have hw := toNatBits_lt64 y
  show endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) = _
  rcases (by omega : ExecFloat.Binary.toNatBits y = 0 ∨ ExecFloat.Binary.toNatBits y = 2 ^ 63) with e | e
  · rw [e]; exact endsSF_zero c
  · rw [e]; exact endsSF_sgn c

/-! ## The main path -/

/-- `acos t ≥ 2^-27` for `t ≤ 1 - 2^-53`: `1 - θ²/2 ≤ cos θ`. -/
private theorem arccos_ge_of_le {t : ℝ} (ht : t ≤ 1 - 1 / 2 ^ 53) : 1 / 2 ^ 27 ≤ Real.arccos t := by
  by_contra h
  rw [not_le] at h
  have h0 := Real.arccos_nonneg t
  rcases lt_or_ge t (-1) with hn | hn
  · rw [Real.arccos_of_le_neg_one hn.le] at h
    linarith only [h, Real.pi_gt_three]
  · have hc := Real.one_sub_sq_div_two_le_cos (x := Real.arccos t)
    rw [Real.cos_arccos hn (by linarith only [ht])] at hc
    have hsq : Real.arccos t ^ 2 ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := by
      rw [sq]; exact mul_le_mul h.le h.le h0 (by norm_num)
    linarith only [hc, hsq, ht]

private theorem arc64InSel_pass {k : Binary64 × Binary64} {ca : Binary64}
    (ht : Mathri.Exp2.absF (k.1 + k.2) * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF (k.1 - (k.1 + k.2) + k.2)) :
    arc64InSel k ca = (k.1 + k.2, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (k.1 - (k.1 + k.2) + k.2))) :=
  ite_eq_left ht

private theorem arc64InSel_fail {k : Binary64 × Binary64} {ca : Binary64}
    (ht : ¬ Mathri.Exp2.absF (k.1 + k.2) * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF (k.1 - (k.1 + k.2) + k.2)) :
    arc64InSel k ca = Mathri.Log2.withBits ca :=
  ite_eq_right ht

/-- **The selection encloses `Y`**: from `ZivIn k Y` and an accurate path's result `ca` whose ends
enclose `Y`. -/
theorem arc64InSel_encl {k : Binary64 × Binary64} {Y : ℝ} (hz : ZivIn k Y) (hY : 1 / 2 ^ 55 ≤ |Y|)
    (hY1 : |Y| ≤ 1100) {ca : Binary64}
    (hca : Encl (endsSF ca (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ca))).1
      (endsSF ca (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ca))).2 Y) :
    Encl (endsSF (arc64InSel k ca).1 (arc64InSel k ca).2).1
      (endsSF (arc64InSel k ca).1 (arc64InSel k ca).2).2 Y := by
  obtain ⟨fh, fl, hk, hl, -, -⟩ := hz
  by_cases ht : Mathri.Exp2.absF (k.1 + k.2) * d64 Mathri.Exp2.wE62 <
      Mathri.Exp2.absF (k.1 - (k.1 + k.2) + k.2)
  · rw [arc64InSel_pass ht]
    exact Mathri.Log2.l64InFast_encl fh fl (K := 37 / 2 ^ 69) (by norm_num) hk
      (le_trans hl (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hY hY1 ht
  · rw [arc64InSel_fail ht]
    exact hca

/-- `ZivIn` holds of the pair with the sign of `x` on both words, around `±Y`. -/
theorem zivIn_sgn {k : Binary64 × Binary64} {Y : ℝ} (hz : ZivIn k Y) (x : Binary64) :
    ZivIn (arcSgnPair k x) (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then Y else -Y) := by
  obtain ⟨f1, f2, h3, h4, h5, h6⟩ := hz
  unfold arcSgnPair
  rw [sp64_sgn, sp64_sgn]
  split_ifs
  · exact ⟨f1, f2, h3, h4, h5, h6⟩
  · refine ⟨neg_fin f1, neg_fin f2, ?_, ?_, ?_, ?_⟩
    · rw [val_neg f1, val_neg f2,
        show -val k.1 + -val k.2 - -Y = -(val k.1 + val k.2 - Y) by ring, abs_neg, abs_neg]
      exact h3
    · rw [val_neg f2, abs_neg, abs_neg]; exact h4
    · rw [abs_neg]; exact h5
    · rw [abs_neg]; exact h6

/-- `g(|x|)` with the sign of `x` is `g x`, for an odd `g`. -/
theorem arc_sgn_odd {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63))
      else -g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63))) = g (val x) := by
  rw [sp64_val_sign hx hn]
  split_ifs <;> simp [hodd]

/-! ## The whole function -/

/-- Off `[-1, 1]` and on NaNs, `[NaN, NaN]`. -/
private theorem acos64InF_nan (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64)
    (hx : ¬ (Fin64 x ∧ |val x| ≤ 1)) :
    ExecFloat.Binary.isNaN (acos64InF fm W acc x).1 = true ∧
      ExecFloat.Binary.isNaN (acos64InF fm W acc x).2 = true := by
  unfold acos64InF
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩

/-- **`acos_in` encloses `acos x`**, given its accurate path. -/
private theorem acos64InF_spec {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    (hacc : Acos64InAccSpec acc) : AcosSpec64In (acos64InF fm W acc) := by
  refine ⟨fun x hx hx1 => ?_, acos64InF_nan W acc⟩
  unfold acos64InF
  rw [sp64_absW]
  split_ifs with h1 h2 h3 h4
  · -- tiny: `[RN(π/2), succ]`
    have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
    rw [sp64_wa_ac, max_self] at this
    refine acos_strict hx (acos_tiny_encl this) ⟨hx1, fun h => ?_⟩
    rw [h, abs_one] at this
    exact absurd this (by norm_num)
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hlo : 1 / 2 ^ 55 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_ac]; exact sp64_le (by norm_num) (by omega)
    have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
      rw [← sp64_wa_one]; exact sp64_lt hn h1
    have hz := fk_acosF (fm := fm) (a64K2_ok hI) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_isq1]
        exact sp64_le hn (by unfold wISq2 at h ⊢; omega))
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_isq]
        exact sp64_le (by unfold wISq2; norm_num) (not_lt.1 h))
      (!decide ((bits64 x).toNat < 2 ^ 63))
    have hYx : (if (!decide ((bits64 x).toNat < 2 ^ 63)) then
        -val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))
        else val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) = val x := by
      rw [va, sp64_val_sign hx hn, sp64_bits]
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · rw [decide_eq_true hs, ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]; rfl
      · rw [decide_eq_false hs, ite_eq_right_of_eq_false _ _ (eq_false hs), neg_one_mul]; rfl
    rw [hYx] at hz
    have hlo' : 1 / 2 ^ 55 ≤ |val x| := by rw [hxa]; exact hlo
    have hhi' : |val x| < 1 := by rw [hxa]; exact hhi
    obtain ⟨-, -, hle⟩ := arc_word_sin hx hlo' hhi'
    have hA0 := arccos_ge_of_le (le_trans (le_abs_self _) hle)
    have hA := Real.arccos_nonneg (val x)
    have hAp := Real.arccos_le_pi (val x)
    unfold acos64InMainF
    rw [sp64_absW]
    refine acos_strict hx ?_ ⟨hx1, fun h => by rw [h, abs_one] at hhi'; exact lt_irrefl _ hhi'⟩
    exact arc64InSel_encl hz (by rw [abs_of_nonneg hA]; linarith only [hA0])
      (by rw [abs_of_nonneg hA]; linarith only [hAp, Real.pi_le_four]) (hacc x hx hlo' hhi').2
  · -- `1`: `[+0, +0]`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul,
      Real.arccos_one]
    obtain ⟨f0, v0⟩ := sp64_zero64
    rw [← v0]
    exact enclX_self f0
  · -- `-1`: `[RN(π), succ]`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    have hv : val x = -1 := by
      rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4), neg_one_mul]
    refine acos_strict hx ?_ ⟨hx1, by rw [hv]; norm_num⟩
    rw [hv, Real.arccos_neg_one]
    exact acos_m1_encl
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

/-- **`acos_in` as a program encloses `acos x`.** -/
theorem acos64InFn_spec {W : A64CRWords} (hI : A64CRInst W) {acc : (Γ : List IR.Ty) → IR.Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hir : ArcAccIR acc accF) (hacc : Acos64InAccSpec accF)
    (name : String) : AcosSpec64In (acos64InFn fm W acc name).run := by
  rw [show (acos64InFn fm W acc name).run = acos64InF fm W accF from funext (acos64InFn_run W hir name)]
  exact acos64InF_spec hI hacc

end Mathri.Atan
