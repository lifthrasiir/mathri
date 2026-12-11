/-
The FMA-free shells of the binary64 `asinh_cr`, `acosh_cr` and `atanh_cr`: each one's shell with
its accurate path in place of the fast path and Ziv's test, as `Mathri.Log2.l64AccOnlyFn`.

    asinh, on a = |x|:  ∞, NaN → x;  a < 2^-26 → x;  otherwise the accurate path on x's word
    acosh, on x's word: x < 1, -0, -∞, NaN → NaN;  x = 1 → +0;  1 < x < ∞ → the accurate path;
                        +∞ → x
    atanh, on a = |x|:  a < 2^-27 → x;  a < 1 → the accurate path;  a = 1 → ±∞;  otherwise NaN

The fast paths need FMA (the kernel of `log2_cr`, `lnHead`'s product, the reductions); the accurate
paths work on integers, and each covers every input its shell sends it (`AsAccSpec`: `|x| ≥ 2^-26`;
`AcCRAccSpec`: `x ≥ 1 + 2^-52`; `AtAccSpec`: `2^-27 ≤ |x| < 1`). Correctly rounded under the same
axioms (`nfAsFn_spec`, `nfAcFn_spec`, `nfAtFn_spec`), and slow: every input but the tiny and special
ones takes the accurate path.
-/
import Mathri.Asinh.F64.CR.Spec
import Mathri.Asinh.F64.CR.AcoshSpec
import Mathri.Asinh.F64.CR.AtanhSpec

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (sp64_absW sp64_abs sp64_bits sp64_le sp64_abs_le_of sp64_zero sp64_fin_lt
  sp64_wa_as sp64_wa_one sp64_inf_val sp64_ninf_val sp64_nan_word sp64_val_sign sp64_zero64
  sp64_dom sp64_isNaN_nan)

set_option exponentiation.threshold 2000

/-! ## `asinh` -/

/-- `asinh_cr` without its fast path, around the accurate path `acc` on the word of `x`. -/
def nfAsF (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (Mathri.Atan.absW x).toNat < 0x7ff0000000000000 then
    if (Mathri.Atan.absW x).toNat < wTiny.toNat then x else acc (Mathri.Atan.bits64 x)
  else x

/-- The program. -/
def nfAsIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word wTiny)) (.flag .underflow (v# 2) (v# 2)) (.let_ (v# 1) (acc _)))
    (v# 2)))

theorem nfAsIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (x : Binary64) :
    (nfAsIR acc).eval (.cons x .nil) = nfAsF accF x := by
  unfold AccIR64 at hacc
  unfold Exp.eval nfAsIR nfAsF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hacc]
  rfl

/-- The function an instance names. -/
def nfAsFn (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, nfAsIR acc⟩

set_option maxRecDepth 8000 in
theorem nfAsF_ends (acc : BitVec 64 → Binary64) : AsinhEnds64 (nfAsF acc) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold nfAsF Mathri.Exp2.inf64
    rw [sp64_absW, sp64_inf_val]; norm_num
  · unfold nfAsF Mathri.Exp2.ninf64
    rw [sp64_absW, sp64_ninf_val]; norm_num
  · have h := sp64_nan_word hx
    unfold nfAsF
    rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact hx
  · have h := sp64_zero hx h0
    unfold nfAsF
    rw [sp64_absW, h, wTiny_toNat]; norm_num

set_option maxRecDepth 8000 in
/-- **Correctly rounded**, given the accurate path. -/
theorem nfAsF_spec {acc : BitVec 64 → Binary64} (hA : AsAccSpec acc) :
    AsinhSpec64CR (nfAsF acc) := by
  refine ⟨fun x hx => ?_, nfAsF_ends acc⟩
  have hfl := sp64_fin_lt hx
  unfold nfAsF
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), wTiny_toNat]
  split_ifs with h2
  · refine ⟨hx, ?_⟩
    have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [sp64_wa_as, max_eq_left (by norm_num)] at this
    exact (asCR_tiny hx this).symm
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
    refine hA x hx ?_
    rw [hxa, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)

/-- **The program is correctly rounded**, for an accurate path program that computes `accF`. -/
theorem nfAsFn_spec {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : AsAccSpec accF) (name : String) :
    AsinhSpec64CR (nfAsFn acc name).run := by
  rw [show (nfAsFn acc name).run = nfAsF accF from funext (nfAsIR_eval hacc)]
  exact nfAsF_spec hA

/-! ## `acosh` -/

/-- `acosh_cr` without its fast path, around the accurate path `acc` on the word of `x`. -/
def nfAcF (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (Mathri.Atan.bits64 x).toNat < 0x7ff0000000000000 then
    if (Mathri.Atan.bits64 x).toNat < 0x3ff0000000000001 then
      if (Mathri.Atan.bits64 x).toNat < 0x3ff0000000000000 then d64 0x7ff8000000000000
      else d64 0
    else acc (Mathri.Atan.bits64 x)
  else if (Mathri.Atan.bits64 x).toNat < 0x7ff0000000000001 then x
  else d64 0x7ff8000000000000

/-- The program. -/
def nfAcIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x]
  .let_ (.bits64 (v# 0))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))
        (.f64 0))
      (acc _))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) (v# 1)
      (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))

theorem nfAcIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (x : Binary64) :
    (nfAcIR acc).eval (.cons x .nil) = nfAcF accF x := by
  unfold AccIR64 at hacc
  unfold Exp.eval nfAcIR nfAcF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hacc]
  rfl

/-- The function an instance names. -/
def nfAcFn (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, nfAcIR acc⟩

set_option maxRecDepth 8000 in
theorem nfAcF_ends (acc : BitVec 64 → Binary64) : AcoshEnds64 (nfAcF acc) := by
  refine ⟨?_, fun x hx hi => ?_⟩
  · unfold nfAcF Mathri.Exp2.inf64
    rw [sp64_bits, sp64_inf_val]; norm_num
  have hw := toNatBits_lt64 x
  unfold nfAcF
  rw [sp64_bits]
  by_cases h1 : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000
  · obtain ⟨fx, h0⟩ := acosh_pos_word h1
    have h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
      by_contra h2
      exact hx ⟨fx, acosh_one_le fx h0 (by omega)⟩
    rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h2]; decide
  · rw [ite_eq_right h1]
    have h3 : ¬ ExecFloat.Binary.toNatBits x < 0x7ff0000000000001 := by
      intro h3
      apply hi
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, show ExecFloat.Binary.toNatBits x =
        0x7ff0000000000000 by omega]
      rfl
    rw [ite_eq_right h3]; decide

set_option maxRecDepth 8000 in
/-- **Correctly rounded**, given the accurate path. -/
theorem nfAcF_spec {acc : BitVec 64 → Binary64} (hA : AcCRAccSpec acc) :
    AcoshSpec64CR (nfAcF acc) := by
  refine ⟨fun x hx h1 => ?_, nfAcF_ends acc⟩
  have hw := toNatBits_lt64 x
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
  unfold nfAcF
  rw [sp64_bits, ite_eq_left (by omega)]
  by_cases h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000001
  · -- `x = 1`: `+0`
    rw [ite_eq_left h2, ite_eq_right (by omega)]
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by omega
    have hv := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2.1 he
    rw [wa_one, abs_of_nonneg (by linarith only [h1])] at hv
    obtain ⟨f0, v0⟩ := sp64_zero64
    refine ⟨f0, ?_⟩
    show val (d64 Mathri.Atan.wZero64) = _
    rw [v0, hv, Real.arcosh_zero]
    exact (roundAt_of_onGrid onGrid_zero).symm
  · rw [ite_eq_right h2]
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have va : val x = wordAbs (ExecFloat.Binary.toNatBits x) := by
      rw [sp64_val_sign hx hn, ite_eq_left hp, one_mul, hm]
    refine hA x hx ?_
    rw [va, ← wa_one1]; exact sp64_le (by norm_num) (by omega)

/-- **The program is correctly rounded**, for an accurate path program that computes `accF`. -/
theorem nfAcFn_spec {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : AcCRAccSpec accF) (name : String) :
    AcoshSpec64CR (nfAcFn acc name).run := by
  rw [show (nfAcFn acc name).run = nfAcF accF from funext (nfAcIR_eval hacc)]
  exact nfAcF_spec hA

/-! ## `atanh` -/

/-- `atanh_cr` without its fast path, around the accurate path `acc` on the word of `x`. -/
def nfAtF (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (Mathri.Atan.absW x).toNat < 0x3ff0000000000000 then
    if (Mathri.Atan.absW x).toNat < atCRwTiny.toNat then x else acc (Mathri.Atan.bits64 x)
  else if (Mathri.Atan.absW x).toNat < 0x3ff0000000000001 then Mathri.Atan.a64Sgn (d64 wInfAt) x
  else d64 Mathri.Atan.wNaN64

/-- The program. -/
def nfAtIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word atCRwTiny)) (.flag .underflow (v# 2) (v# 2))
      (.let_ (v# 1) (acc _)))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.flag .divByZero (.f64 0)
        (.ofBits64 (.xor (.word 0x7ff0000000000000#64) (.and (v# 1) (.word 0x8000000000000000#64)))))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

theorem nfAtIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (x : Binary64) :
    (nfAtIR acc).eval (.cons x .nil) = nfAtF accF x := by
  unfold AccIR64 at hacc
  unfold Exp.eval nfAtIR nfAtF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hacc]
  rfl

/-- The function an instance names. -/
def nfAtFn (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, nfAtIR acc⟩

set_option maxRecDepth 8000 in
theorem nfAtF_ends (acc : BitVec 64 → Binary64) : AtanhEnds64 (nfAtF acc) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold nfAtF; rfl
  · unfold nfAtF; rfl
  · unfold nfAtF
    rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Mathri.Atan.wOne64 + 1 :=
      fun h => hx (sp64_dom h)
    unfold Mathri.Atan.wOne64 at h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · have h := sp64_zero hx h0
    unfold nfAtF; rw [sp64_absW, h, atCRwTiny_toNat]; norm_num

set_option maxRecDepth 8000 in
/-- **Correctly rounded**, given the accurate path. -/
theorem nfAtF_spec {acc : BitVec 64 → Binary64} (hA : AtAccSpec acc) :
    AtanhSpec64CR (nfAtF acc) := by
  refine ⟨fun x hx hx1 => ?_, nfAtF_ends acc⟩
  have hfl := sp64_fin_lt hx
  unfold nfAtF
  rw [sp64_absW, atCRwTiny_toNat]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      refine ⟨hx, ?_⟩
      have := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h2
      rw [atCR_wa27, max_eq_left (by norm_num)] at this
      exact (atCR_tiny hx this).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      exact hA x hx (by rw [hxa, ← atCR_wa27]; exact sp64_le (by norm_num) (by omega)) hx1
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := Mathri.Atan.wOne64) (c := ExecFloat.Binary.toNatBits x % 2 ^ 63)
      (by unfold Mathri.Atan.wOne64; norm_num) (by unfold Mathri.Atan.wOne64; omega)
    rw [sp64_wa_one, ← hv] at this
    exact absurd hx1 (not_lt.2 this)

/-- **The program is correctly rounded**, for an accurate path program that computes `accF`. -/
theorem nfAtFn_spec {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : AtAccSpec accF) (name : String) :
    AtanhSpec64CR (nfAtFn acc name).run := by
  rw [show (nfAtFn acc name).run = nfAtF accF from funext (nfAtIR_eval hacc)]
  exact nfAtF_spec hA

end Mathri.Asinh
