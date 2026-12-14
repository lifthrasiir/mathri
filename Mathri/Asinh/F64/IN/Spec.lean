/-
**The binary64 `asinh_in`, `acosh_in` and `atanh_in` keep their promises** (`asInFn_spec`,
`acInFn_spec`, `atInFn_spec`), given an accurate path that is a strict truncation (`AsInAccSpec` and
the like):

* the tiny inputs: `endsSF(x, ∓x)`, as `RN(f x) = x` and `f x - x` has the sign the word says;
* the fast path: a strict truncation of `f |x|` (`arInZ_ok`, `atInZ_ok`) with the sign of `x`, or a
  non-finite value, and then the accurate path;
* `endsSF(z, bits(z))` encloses `f x` strictly when `z` is a strict truncation (`enclX_trunc`).
-/
module

public import Mathri.Asinh.F64.IN.Fn
public import Mathri.Asinh.F64.IN.Promise
import Mathri.Asinh.F64.CR.Spec
import Mathri.Asinh.F64.CR.AcoshSpec
import Mathri.Asinh.F64.CR.AtanhSpec
import Mathri.Asinh.F64.CR.FastArg
import Mathri.Asinh.F64.CR.AcoshFastArg
import Mathri.Asinh.F64.CR.AtanhFastArg
import Mathri.Asinh.F64.CR.Tiny
import Mathri.Asinh.F64.CR.AtanhTiny
import Mathri.Asinh.F64.AcoshSpec
import Mathri.Asinh.F64.AcoshCore
import Mathri.Atan.F64.SpecWord
import Mathri.Asinh.F64.AtanhCore
import Mathri.Asinh.F64.Core
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Real.HypTiny
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Ends

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (sp64_wa_as)

set_option exponentiation.threshold 2000

/-- What `asinh_in`'s accurate path promises, on the word of `x`. -/
def AsInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → TruncOK (acc (F64.bits64 x)) (Real.arsinh (val x))

/-- What `acosh_in`'s accurate path promises. -/
def AcInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 + 1 / 2 ^ 52 ≤ val x → TruncOK (acc (F64.bits64 x)) (Real.arcosh (val x))

/-- What `atanh_in`'s accurate path promises. -/
def AtInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 1 →
    TruncOK (acc (F64.bits64 x)) (Real.artanh (val x))

/-! ## The tiny inputs and the zeros -/

/-- **The tiny inputs**: `endsSF(x, δ)` strictly encloses `f x` when `RN(f x) = x ≠ 0` and `f x - x`
has the sign of `δ`. -/
private theorem tiny_enclX {f : ℝ → ℝ} {x δ : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hrn : Model.roundAt fmt (f (val x)) = val x) (fδ : Fin64 δ) (hδ0 : val δ ≠ 0)
    (hp : 0 < val δ → 0 < f (val x) - val x) (hn : val δ < 0 → f (val x) - val x < 0) :
    EnclX (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))).1
      (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))).2 (f (val x)) := by
  have hne : f (val x) - val x ≠ 0 := by
    rcases lt_or_gt_of_ne hδ0 with h | h
    · exact (hn h).ne
    · exact (hp h).ne'
  refine enclX_ends (endsOK_of_near hx h0 (nearest_of_rn hrn.symm)
    (by rw [sub_self, abs_zero]; exact abs_pos.2 hne) (signW_of_val fδ hδ0 hp hn))

/-- **A zero**: `endsSF(x, δ) = [x, x]` for `δ = ±0`, a strict enclosure of `f 0 = 0`. -/
private theorem zero_ends {f : ℝ → ℝ} {x δ : Binary64} (hx : Fin64 x) (h0 : val x = 0)
    (hf : f 0 = 0) (fδ : Fin64 δ) (hδ : val δ = 0) :
    endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ)) = (x, x) ∧
      EnclX (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))).1
        (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))).2 (f (val x)) := by
  have hz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ) &&& 0x7fffffffffffffff#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num),
      show (0 : BitVec 64).toNat = 0 from rfl]
    exact sp64_zero fδ hδ
  have he := endsSF_zero_mag x hz
  refine ⟨he, ?_⟩
  rw [he, h0, hf]
  exact ⟨by rw [← h0]; exact encl_self hx, fun h => absurd rfl h, fun h => absurd h (lt_irrefl 0),
    fun h => absurd h (lt_irrefl 0)⟩

/-- A finite word: `finW z` gives a finite `z`. -/
private theorem fin_of_finW {z : Binary64} (h : finW z) : Fin64 z := by
  change (absW z).toNat < _ at h
  rw [sp64_absW] at h
  exact (fin_iff_word64 z).2 (by have := toNatBits_lt64 z; omega)

/-- The sign of `x` put on a strict truncation of `g |x|`, for an odd `g`. -/
private theorem trunc_sgn {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x z : Binary64} (hx : Fin64 x)
    (h : TruncOK z (g |val x|)) : TruncOK (a64Sgn z x) (g (val x)) := by
  have hs := val_word_sign x hx
  rw [sp64_sgn]
  split_ifs with hp
  · rwa [abs_of_nonneg (hs.1 hp)] at h
  · have hn := truncOK_neg h
    rwa [abs_of_nonpos (hs.2.1 (by have := toNatBits_lt64 x; omega)), hodd, neg_neg] at hn

/-! ## `asinh_in` -/

set_option maxRecDepth 8000 in
/-- The truncation `z` of `asinh x`, for `|x| ≥ 2^-26`. -/
private theorem asInZF_ok {nf : Bool} {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : AsInAccSpec acc) {x : Binary64} (hx : Fin64 x)
    (hn : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    TruncOK (asInZF nf W acc x) (Real.arsinh (val x)) := by
  have hfl := sp64_fin_lt hx
  have hn' : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn'
  rw [sp64_absW] at fa ta va
  have hlo : 1 / 2 ^ 26 ≤ |val x| := by
    rw [hxa, ← sp64_wa_as]; exact sp64_le (by norm_num) hn
  unfold asInZF
  rw [sp64_absW, wHuge_toNat]
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h1
    set a := d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)
    have hb : (F64.bits64 a).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    obtain ⟨fc, fX, hlX, hc2, hc1⟩ := asArgCR_spec false fa (by rw [va, ← hxa]; exact hlo)
      (by rw [va, ← wa_huge]; exact sp64_lt hn' h1.2)
      (fun h => by rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le hn' h.le)
      (fun h => by rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by norm_num) (by omega))
    have hL := arsinh_ge (a := val a) (by rw [va, ← hxa]; exact hlo)
    have hℓ1 := asL_le (abs_logb2_normal fX hlX) (le_trans (by norm_num) hL) hc2 hc1
    rcases arInZ_ok hI fX hlX fc (le_trans (by norm_num) hL) hℓ1 hc1 hc2 with h | h
    · exact absurd (fin_of_finW h2) h
    · rw [va, ← hxa] at h
      exact trunc_sgn Real.arsinh_neg hx h
  · exact hA x hx hlo
  · exact hA x hx hlo

set_option maxRecDepth 8000 in
/-- **`asinh_in` keeps its promise**, given its accurate path. -/
theorem asInFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : AsInAccSpec accF) (name : String) :
    AsinhSpec64In (asInFn nf W acc name).run := by
  rw [show (asInFn nf W acc name).run = asInF nf W accF from funext (asInFn_run nf W hacc name)]
  -- the tiny inputs
  have tiny : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 →
      (val x = 0 → endsSF x (F64.bits64 (-x)) = (x, x)) ∧
      EnclX (endsSF x (F64.bits64 (-x))).1 (endsSF x (F64.bits64 (-x))).2 (Real.arsinh (val x)) := by
    intro x hx ht
    have fn := neg_fin hx
    have vn := val_neg hx
    by_cases h0 : val x = 0
    · obtain ⟨e1, e2⟩ := zero_ends (f := Real.arsinh) hx h0 Real.arsinh_zero fn
        (by rw [vn, h0, neg_zero])
      exact ⟨fun _ => e1, e2⟩
    refine ⟨fun h => absurd h h0, ?_⟩
    have hle := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) ht
    rw [sp64_wa_as, max_eq_left (by norm_num)] at hle
    have hrn := asCR_tiny hx hle
    have hpos : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 ^ 26 → Real.arsinh t < t := fun t h1 h2 =>
      (Mathri.Real.arsinh_tiny h1 (by linarith only [h2])).2
    refine tiny_enclX hx h0 hrn fn (by rw [vn]; exact neg_ne_zero.2 h0) (fun h => ?_) (fun h => ?_)
    · rw [vn] at h
      have := hpos (-val x) h (by rw [← abs_of_neg (neg_pos.1 h)]; exact hle)
      rw [Real.arsinh_neg] at this; linarith only [this]
    · rw [vn] at h
      have hp := neg_neg_iff_pos.1 h
      have := hpos (val x) hp (by rw [← abs_of_pos hp]; exact hle)
      linarith only [this]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfl := sp64_fin_lt hx
    unfold asInF
    rw [sp64_absW, wTiny_toNat, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    split_ifs with ht
    · exact (tiny x hx ht).2
    · exact enclX_trunc (asInZF_ok hI hA hx (by omega))
  · unfold asInF Mathri.F64.inf64
    rw [sp64_absW, sp64_inf_val]; norm_num
  · unfold asInF Mathri.F64.ninf64
    rw [sp64_absW, sp64_ninf_val]; norm_num
  · have h := sp64_nan_word hx
    unfold asInF
    rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact ⟨hx, hx⟩
  · have h := sp64_zero hx h0
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 := by omega
    unfold asInF
    rw [sp64_absW, wTiny_toNat, ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      ite_eq_left_of_eq_true _ _ (eq_true ht)]
    exact (tiny x hx ht).1 h0

/-! ## `acosh_in` -/

set_option maxRecDepth 8000 in
/-- The truncation `z` of `acosh x`, for `x ≥ 1 + 2^-52`. -/
private theorem acInZF_ok {nf : Bool} {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : AcInAccSpec acc) {x : Binary64} (hx : Fin64 x) (hp : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (hn : 0x3ff0000000000001 ≤ ExecFloat.Binary.toNatBits x) :
    TruncOK (acInZF nf W acc x) (Real.arcosh (val x)) := by
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hp
  have hn' : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have va : val x = wordAbs (ExecFloat.Binary.toNatBits x) := by
    rw [sp64_val_sign hx hn', ite_eq_left hp, one_mul, hm]
  have hb : (F64.bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have hx1 : 1 + 1 / 2 ^ 52 ≤ val x := by
    rw [va, ← wa_one1]; exact sp64_le (by norm_num) hn
  unfold acInZF
  rw [hb, wHuge_toNat]
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at h1
    obtain ⟨fc, fX, hlX, hc2, hc1⟩ := acCRArg_spec false hx hx1
      (by rw [va, ← wa_huge]; exact sp64_lt (by omega) h1.2)
      (fun h => by rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by omega) h.le)
      (fun h => by rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by norm_num) (by omega))
    have hL := arcosh_ge hx1
    have hℓ1 := asL_le (abs_logb2_normal fX hlX) (le_trans (by norm_num) hL) hc2 hc1
    rcases arInZ_ok hI fX hlX fc (le_trans (by norm_num) hL) hℓ1 hc1 hc2 with h | h
    · exact absurd (fin_of_finW h2) h
    · exact h
  · exact hA x hx hx1
  · exact hA x hx hx1

set_option maxRecDepth 8000 in
/-- **`acosh_in` keeps its promise**, given its accurate path. -/
theorem acInFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : AcInAccSpec accF) (name : String) :
    AcoshSpec64In (acInFn nf W acc name).run := by
  rw [show (acInFn nf W acc name).run = acInF nf W accF from funext (acInFn_run nf W hacc name)]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_⟩
  · have hw := toNatBits_lt64 x
    have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (val_word_sign x hx).2.1 (by omega); linarith only [this, h1]
    have hfl := sp64_fin_lt hx
    have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
      Nat.mod_eq_of_lt hp
    rw [hm] at hfl
    have hlo : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra hc
      have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
      rw [wa_one, abs_of_nonneg (by linarith only [h1])] at this
      linarith only [this, h1]
    unfold acInF
    rw [sp64_bits, ite_eq_left (by omega)]
    by_cases h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000001
    · -- `x = 1`: `[+0, +0]`
      rw [ite_eq_left h2, ite_eq_right (by omega)]
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by omega
      have hv := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2.1 he
      rw [wa_one, abs_of_nonneg (by linarith only [h1])] at hv
      obtain ⟨f0, v0⟩ := sp64_zero64
      rw [hv, Real.arcosh_zero]
      show EnclX (d64 wZero64) (d64 wZero64) 0
      exact ⟨by rw [← v0]; exact encl_self f0, fun h => absurd rfl h, fun h => absurd h (lt_irrefl 0),
        fun h => absurd h (lt_irrefl 0)⟩
    · rw [ite_eq_right h2]
      exact enclX_trunc (acInZF_ok hI hA hx hp (by omega))
  · unfold acInF
    rw [sp64_bits, toNatBits_ofNatBits_lt _ (by norm_num)]
    norm_num
  · unfold acInF Mathri.F64.inf64
    rw [sp64_bits, sp64_inf_val]; norm_num
  · have hw := toNatBits_lt64 x
    unfold acInF
    rw [sp64_bits]
    by_cases h1 : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000
    · obtain ⟨fx, h0⟩ := acosh_pos_word h1
      have h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
        by_contra h2
        exact hx ⟨fx, acosh_one_le fx h0 (by omega)⟩
      rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h2]
      exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
    · rw [ite_eq_right h1]
      have h3 : ¬ ExecFloat.Binary.toNatBits x < 0x7ff0000000000001 := by
        intro h3
        apply hi
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, show ExecFloat.Binary.toNatBits x =
          0x7ff0000000000000 by omega]
        rfl
      rw [ite_eq_right h3]
      exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩

/-! ## `atanh_in` -/

set_option maxRecDepth 8000 in
/-- The truncation `z` of `atanh x`, for `2^-27 ≤ |x| < 1`. -/
private theorem atInZF_ok {nf : Bool} {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : AtInAccSpec acc) {x : Binary64} (hx : Fin64 x)
    (hn : 0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (hx1 : |val x| < 1) :
    TruncOK (atInZF nf W acc x) (Real.artanh (val x)) := by
  have hn' : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn'
  rw [sp64_absW] at fa ta va
  have hlo : 1 / 2 ^ 27 ≤ |val x| := by
    rw [hxa, ← atCR_wa27]; exact sp64_le (by norm_num) hn
  unfold atInZF
  rw [sp64_absW, wTiny_toNat]
  split_ifs with h1 h2 h3
  · exact hA x hx hlo hx1
  · exact hA x hx hlo hx1
  · set a := d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)
    have ha0 : 1 / 2 ^ 26 ≤ val a := by
      rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)
    have ha1 : val a ≤ 1 - 1 / 2 ^ 53 := by rw [va, ← hxa]; exact Mathri.Atan.arc_word_lt1 hx hx1 hn'
    obtain ⟨fc, fX, hlX, hc2, hc1⟩ := atCRArg_spec false fa ha0 ha1
    have hA0 : 0 ≤ val a := le_trans (by norm_num) ha0
    have hA1 : val a < 1 := by linarith only [ha1]
    have hTL : 1 / 2 ^ 26 ≤ Real.log ((1 + val a) / (1 - val a)) :=
      ha0.trans (log_atanhT_ge hA0 hA1)
    have hℓ0 : 0 ≤ Real.log ((1 + val a) / (1 - val a)) := le_trans (by norm_num) hTL
    have hℓ1 := asL_le (abs_logb2_normal fX hlX) hℓ0 hc2 hc1
    rcases atInZ_ok hI fX hlX fc (le_trans (by norm_num) hTL) hℓ1 hc1 hc2 with h | h
    · exact absurd (fin_of_finW h3) h
    · rw [← artanh_half hA0 hA1, va, ← hxa] at h
      exact trunc_sgn artanh_odd hx h
  · exact hA x hx hlo hx1

set_option maxRecDepth 8000 in
/-- **`atanh_in` keeps its promise**, given its accurate path. -/
theorem atInFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : AtInAccSpec accF) (name : String) :
    AtanhSpec64In (atInFn nf W acc name).run := by
  rw [show (atInFn nf W acc name).run = atInF nf W accF from funext (atInFn_run nf W hacc name)]
  -- the tiny inputs
  have tiny : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 →
      (val x = 0 → endsSF x (F64.bits64 x) = (x, x)) ∧
      EnclX (endsSF x (F64.bits64 x)).1 (endsSF x (F64.bits64 x)).2 (Real.artanh (val x)) := by
    intro x hx ht
    by_cases h0 : val x = 0
    · obtain ⟨e1, e2⟩ := zero_ends (f := Real.artanh) hx h0 Real.artanh_zero hx h0
      exact ⟨fun _ => e1, e2⟩
    refine ⟨fun h => absurd h h0, ?_⟩
    have hle := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) ht
    rw [atCR_wa27, max_eq_left (by norm_num)] at hle
    have hrn := atCR_tiny hx hle
    have hpos : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 ^ 27 → t < Real.artanh t := fun t h1 h2 =>
      (Mathri.Real.artanh_tiny h1 (by linarith only [h2])).1
    refine tiny_enclX hx h0 hrn hx h0 (fun h => ?_) (fun h => ?_)
    · have := hpos (val x) h (by rw [← abs_of_pos h]; exact hle)
      linarith only [this]
    · have := hpos (-val x) (neg_pos.2 h) (by rw [← abs_of_neg h]; exact hle)
      rw [artanh_odd] at this; linarith only [this]
  refine ⟨fun x hx hx1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfl := sp64_fin_lt hx
    have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
      by_contra hc
      have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num))
      rcases (not_lt.1 hc).lt_or_eq with h | h
      · have := this.2.2 h; rw [wa_one] at this; linarith only [this, hx1]
      · have := this.2.1 h.symm; rw [wa_one] at this; linarith only [this, hx1]
    unfold atInF
    rw [sp64_absW, atCRwTiny_toNat, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    split_ifs with ht
    · exact (tiny x hx ht).2
    · exact enclX_trunc (atInZF_ok hI hA hx (by omega) hx1)
  · unfold atInF; rfl
  · unfold atInF; rfl
  · unfold atInF
    rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < F64.wOne64 + 1 :=
      fun h => hx (Mathri.Atan.sp64_dom h)
    unfold F64.wOne64 at h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
  · have h := sp64_zero hx h0
    unfold atInF
    rw [sp64_absW, h, atCRwTiny_toNat]
    have := (tiny x hx (by omega)).1 h0
    norm_num
    exact this

end Mathri.Asinh
