/-
The accurate path of the binary64 `sinpi_in` and `cospi_in`: that of `mathri_sinpi_cr` and
`mathri_cospi_cr` (`Mathri.Pi.F64.CR.Acc`, the exact reduction by `2^1258` and the integer kernel
of `sin`) with its output truncated (`Mathri.Sin.gOutZ`) instead of rounded to nearest.

The kernel is within `2^-126·|f(x)|` of `f(x)` (`ppAcc_spec`), and the strict axioms
`Mathri.TMD.sinpi_in_tmd` and `cospi_in_tmd` put every binary64 farther than `2^-124·|f(x)|`
from it: the truncation is a strict truncation of `f(x)` (`Mathri.Sin.c64z_truncOK`). As the C
function `c64_sinpi_in_accurate` or `c64_cospi_in_accurate` (`accZCallP`).
-/
module

import Mathri.IR.LinInline
public import Mathri.Pi.F64.CR.Acc
public import Mathri.Pi.F64.IN.TMD
public import Mathri.Sin.F64.IN.LinAcc
import Mathri.Pi.F64.Red

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.TMD FloatLib.Floats
  Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The word program -/

/-- The accurate path of `sinpi_in` or `cospi_in`, from the word `xb` of `x`. -/
def gAccPZ (cos : Bool) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path: split x into |x| and its sign bit sx."
    (Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let sx ⇐ Gen.emit (.shr xb 63)
  let o ⇐ Gen.noted "Exact reduction of |x|: table index, sign and magnitude of the rest."
    (gRedB ppBn ax)
  let c64 ⇐ Gen.emit (.const (if cos then 64 else 0))
  let j1 ⇐ Gen.emit (.add o.1 c64)
  let c255 ⇐ Gen.emit (.const 255)
  let j ⇐ Gen.emit (.and j1 c255)
  let k ⇐ Gen.noted "Kernel: the sine in fixed point (cospi: at index + 64, mod 256)."
    (gKer j o.2.1 o.2.2)
  let z ⇐ Gen.emit (.const 0)
  let sm ⇐ Gen.noted "Sign of the result: the kernel's, flipped for negative x (sinpi only)."
    (Gen.emit (.sel (if cos then z else sx) sx z))
  let s ⇐ Gen.emit (.xor k.2 sm)
  gOutZ k.1 s

private theorem ppRed_bounds' (e m : ℕ) : (c64RedB ppBn e m).1 < 256 ∧ (c64RedB ppBn e m).2.2 < 2 ^ 224 :=
  red_bounds_aux _ (Nat.mod_lt _ (by positivity))

/-- **The accurate path as a word program**: as `gAccP`, the word `c64BitsZ N s'`. -/
private theorem gAccPZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (cos : Bool) {xb : ℕ} {X : BitVec 64}
    (he : 844 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 1075)
    (hlo : 2 ^ 162 ≤ (ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hhi : (ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAccPZ cos xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64BitsZ (ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          ((ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2 ^^
            (!cos && decide (X.toNat / 2 ^ 63 = 1)))))) := by
  set E := X.toNat / 2 ^ 52 % 2048
  set F := X.toNat % 2 ^ 52
  have hA : ppAcc cos E (F + 2 ^ 52) = c64Ker (if cos then ((c64RedB ppBn E (F + 2 ^ 52)).1 + 64) % 256
      else (c64RedB ppBn E (F + 2 ^ 52)).1) (c64RedB ppBn E (F + 2 ^ 52)).2.1
      (c64RedB ppBn E (F + 2 ^ 52)).2.2 := rfl
  obtain ⟨hR1', hR2'⟩ := ppRed_bounds' E (F + 2 ^ 52)
  rw [hA] at hlo hhi ⊢
  obtain ⟨R, hR⟩ : ∃ R, c64RedB ppBn E (F + 2 ^ 52) = R := ⟨_, rfl⟩
  rw [hR] at hlo hhi hR1' hR2' ⊢
  unfold gAccPZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hc.mono hv)) fun ax vs2 e2 hax => ?_
  refine Spec.emit_step (w := X >>> 63) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 63)
    fun sx vs3 e3 hsx => ?_
  refine Spec.gen_step (gRedB_spec ρ₀ ppBn (xb := ax) (e := E) (mant := F) (abs_word X)
      (Nat.mod_lt _ (by positivity)) he (by omega))
    (fun vs hv => hax.mono (by ext_tac)) fun o vs4 e4 ⟨hj, hbit, hf, hf7, hfv⟩ => ?_
  simp only [hR] at hj hbit hfv
  refine Spec.emit_step (w := if cos then 64 else 0) (fun _ _ => rfl) fun c64 vs5 e5 hc64 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 R.1 + if cos then 64 else 0)
    (fun vs hv => sem_add (hj.mono (by ext_tac)) (hc64.mono hv)) fun j1 vs6 e6 hj1 => ?_
  refine Spec.emit_step (w := 255) (fun _ _ => rfl) fun c255 vs7 e7 hc255 => ?_
  refine Spec.emit_step (w := (BitVec.ofNat 64 R.1 + if cos then 64 else 0) &&& 255)
    (fun vs hv => sem_and (hj1.mono (by ext_tac)) (hc255.mono hv)) fun jw vs8 e8 hjw => ?_
  have hJ : ((BitVec.ofNat 64 R.1 + if cos then 64 else 0) &&& 255 : BitVec 64).toNat =
      if cos then (R.1 + 64) % 256 else R.1 := by
    rw [show (255 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, bv_and_mask _ _ (by norm_num),
      BitVec.toNat_add, BitVec.toNat_ofNat]
    cases cos
    · simp only [Bool.false_eq_true, ite_false, show (0 : BitVec 64).toNat = 0 from rfl]; omega
    · simp only [ite_true, show (64 : BitVec 64).toNat = 64 from rfl]; omega
  refine Spec.gen_step (gKer_spec ρ₀ (J := (BitVec.ofNat 64 R.1 + if cos then 64 else 0) &&& 255)
      (neg := R.2.1) (by rw [hJ]; split_ifs <;> omega) hf7)
    (fun vs hv => ⟨hjw.mono hv, hbit.mono (by ext_tac), hf.mono (by ext_tac),
      by rw [lval_mono hf (by ext_tac), hfv]; exact hR2'⟩)
    fun k vs9 e9 ⟨hk, hk8, hkv, hks⟩ => ?_
  rw [hJ, lval_mono hf (by ext_tac), hfv] at hkv hks
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun z vs10 e10 hz => ?_
  have hsxv : (X >>> 63) = if X.toNat / 2 ^ 63 = 1 then 1 else 0 := by
    have hlt : X.toNat / 2 ^ 63 < 2 := by have := X.isLt; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rcases (by omega : X.toNat / 2 ^ 63 = 0 ∨ X.toNat / 2 ^ 63 = 1) with h | h <;> rw [h] <;> rfl
  refine Spec.emit_step (w := if (!cos && decide (X.toNat / 2 ^ 63 = 1)) then 1 else 0)
    (fun vs hv => ?_) fun sm vs11 e11 hsm => ?_
  · cases cos
    · simp only [Ins.sem, ite_false, Bool.false_eq_true]
      rw [(hsx.mono (by ext_tac : Ext vs3 vs)).2, (hz.mono (by ext_tac : Ext vs10 vs)).2, hsxv]
      by_cases h : X.toNat / 2 ^ 63 = 1
      · simp only [h, ↓reduceIte, decide_true, Bool.not_false, Bool.true_and]; decide
      · simp only [h, ↓reduceIte, decide_false, Bool.not_false, Bool.and_false, Bool.false_eq_true]
        decide
    · simp only [Ins.sem, ite_true]
      rw [(hz.mono (by ext_tac : Ext vs10 vs)).2]
      simp
  refine Spec.emit_step
    (w := if ((c64Ker (if cos then (R.1 + 64) % 256 else R.1) R.2.1 R.2.2).2 ^^
      (!cos && decide (X.toNat / 2 ^ 63 = 1))) then 1 else 0)
    (fun vs hv => ?_) fun s vs12 e12 hs => ?_
  · rw [sem_xor (hks.mono (by ext_tac)) (hsm.mono hv)]
    generalize (c64Ker (if cos then (R.1 + 64) % 256 else R.1) R.2.1 R.2.2).2 = b
    generalize (!cos && decide (X.toNat / 2 ^ 63 = 1)) = b'
    cases b <;> cases b' <;> rfl
  exact Spec.last (gOutZ_spec ρ₀ hk8 hlo hhi)
    (fun vs hv => ⟨hk.mono (by ext_tac), by rw [lval_mono hk (by ext_tac), hkv], hs.mono hv⟩)
    fun _ _ _ h => h

/-- The accurate path on the input word `inp 0`. -/
def gAccPZX (cos : Bool) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccPZ cos x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def accZIRP (cos : Bool) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccPZX cos 0).1 (gAccPZX cos 0).2

/-! ## The truncation -/

/-- `f(|x|)` is `±f(x)`, with the same magnitude. -/
theorem pifR_abs (fn : PiFn) (X : ℝ) : |pifR fn (|X|)| = |pifR fn X| := by
  rcases abs_choice X with h | h <;> rw [h]
  cases fn <;> simp [pifR, mul_neg, Real.sin_neg, Real.cos_neg, Real.tan_neg]

/-- **The strict axioms for either sign**: for a finite `x` with `2^-60 ≤ |x| < 2^52` off the
exact points, every binary64 is farther than `pi64InB` from `|f(x)|`. -/
theorem pi_in_far (fn : PiFn) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt fn |val x|) :
    ∀ w : Binary64, Fin64 w → pi64InB fn (|val x|) < abs (val w - |pifR fn (val x)|) := by
  have ax : Pi64InTMD fn := by
    cases fn; exact sinpi_in_tmd; exact cospi_in_tmd; exact tanpi_in_tmd
  obtain ⟨y, hy, hyv⟩ : ∃ y : Binary64, Fin64 y ∧ val y = |val x| := by
    rcases abs_choice (val x) with h | h
    · exact ⟨x, hx, h.symm⟩
    · exact ⟨-x, neg_fin hx, by rw [val_neg hx, h]⟩
  have key := ax y hy (by rw [hyv]; exact hlo) (by rw [hyv]; exact hhi) (by rw [hyv]; exact hne)
  rw [hyv] at key
  have ha := pifR_abs fn (val x)
  intro w hw
  rcases le_or_gt 0 (pifR fn (|val x|)) with hp | hn
  · have := key w hw
    rw [← ha, abs_of_nonneg hp]
    exact this
  · have := key (-w) (neg_fin hw)
    rw [val_neg hw] at this
    rw [← ha, abs_of_neg hn, show val w - -pifR fn (|val x|) = -(-val w - pifR fn (|val x|)) by ring,
      abs_neg]
    exact this

/-- The bound of the axiom of `sinpi_in` and `cospi_in`. -/
private theorem pi64InB_sc (cos : Bool) (A : ℝ) :
    pi64InB (ppFnOf cos) A = |pifR (ppFnOf cos) A| / 2 ^ 124 := by
  cases cos <;> rfl

/-- `sinpi` is odd and `cospi` even. -/
private theorem ppFn_sign' (cos : Bool) {X : ℝ} (b : Bool) (hX : X = (if b then -1 else 1) * |X|) :
    pifR (ppFnOf cos) X = (if (!cos && b) then -1 else 1) * pifR (ppFnOf cos) |X| := by
  conv_lhs => rw [hX]
  cases cos <;> cases b <;> simp [ppFnOf, pifR, mul_neg, Real.sin_neg, Real.cos_neg]

/-- `|f(x)| ≥ 2^-61` off the exact points. -/
theorem pp_lower {fn : PiFn} {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hne : ¬ pifExactPt fn |val x|) :
    1 / 2 ^ 61 ≤ |Real.sin (Real.pi * |val x|)| ∧ 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * |val x|)| := by
  have hn2 : ∀ n : ℤ, 2 * |val x| ≠ n := fun n h => hne (by
    cases fn
    · exact ⟨n, h⟩
    · exact ⟨n, h⟩
    · exact ⟨2 * n, by push_cast; rw [← h]; ring⟩)
  have hga : OnGrid |val x| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact onGrid_val hx
    · rw [← val_neg hx]; exact onGrid_val (neg_fin hx)
  have hlo' : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| := by
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hlo
  exact ⟨sin_pi_lower64 hga hlo' (fun n h => hn2 (2 * n) (by rw [h]; push_cast; ring)),
    cos_pi_lower64 hga (abs_nonneg _) (fun n h => hn2 (2 * n + 1) (by rw [h]; push_cast; ring))⟩

set_option maxHeartbeats 1000000 in
/-- **The accurate path of `sinpi_in` or `cospi_in`, from the word of `x`** (axioms
`Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd`): on a finite `x` with `2^-60 ≤ |x| < 2^52` off the
exact points, the word `c64BitsZ N s'` is a strict truncation of `f(x)`. -/
private theorem pp_accZ_word (cos : Bool) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt (ppFnOf cos) |val x|) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    let A := ppAcc cos E (w % 2 ^ 52 + 2 ^ 52)
    844 ≤ E ∧ E ≤ 1075 ∧ 2 ^ 162 ≤ A.1 ∧ A.1 < 2 ^ 225 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (c64BitsZ A.1 (A.2 ^^ (!cos && decide (w / 2 ^ 63 = 1)))) :
        Binary64) (pifR (ppFnOf cos) (val x)) := by
  intro w E A
  obtain ⟨hE1, hE3, hA, hsgn⟩ := pp_word_abs hx hlo hhi
  set sx := decide (w / 2 ^ 63 = 1) with hsx
  have hsgn' : val x = (if sx then -1 else 1) * |val x| := by
    split_ifs at hsgn with hs
    · have : sx = true := by rw [hsx]; exact decide_eq_true hs
      rw [this]; simpa using hsgn
    · have : sx = false := by rw [hsx]; exact decide_eq_false hs
      rw [this]; simpa using hsgn
  have hgs := ppFn_sign' cos sx hsgn'
  set g := pifR (ppFnOf cos)
  set b := (!cos && sx) with hb
  have h1 : |(if b then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hga : |g (|val x|)| = |g (val x)| := pifR_abs _ _
  obtain ⟨hsl, hcl⟩ := pp_lower hx hlo hne
  have hl : 1 / 2 ^ 61 ≤ |g (|val x|)| := by
    cases cos
    · exact hsl
    · exact hcl
  have hacc : |c64Val A - g (|val x|)| ≤ |g (|val x|)| / 2 ^ 126 := ppAcc_spec cos (by omega) hE3 hA hl
  have hg1 : |g (|val x|)| ≤ 1 := by
    cases cos
    · exact Real.abs_sin_le_one _
    · exact Real.abs_cos_le_one _
  obtain ⟨hN1, hN2⟩ := acc_N_bounds hl hg1 hacc
  have hfar := pi_in_far (ppFnOf cos) hx hlo hhi hne
  rw [pi64InB_sc, pifR_abs] at hfar
  refine ⟨by omega, hE3, hN1, hN2, c64z_truncOK hN1 hN2 ?_ (fun w hw => ?_)⟩
  · have hv : (if A.2 ^^ b then -1 else 1) * ((A.1 : ℝ) / 2 ^ 224) = (if b then -1 else 1) * c64Val A := by
      unfold c64Val
      cases A.2 <;> cases b <;> simp [neg_div]
    rw [hv, hgs, ← mul_sub, abs_mul, h1, one_mul, abs_mul, h1, one_mul]
    exact hacc
  · exact hfar w hw

/-- **The accurate path in MathriIR**: with the word of a finite `x`, `2^-60 ≤ |x| < 2^52`, off the
exact points, on top of the context, a strict truncation of `f(x)`. -/
private theorem accZIRP_eval (cos : Bool) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ)
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt (ppFnOf cos) |val x|) :
    TruncOK ((accZIRP cos Γ).evalP pool ρ) (pifR (ppFnOf cos) (val x)) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hN1, hN2, htr⟩ := pp_accZ_word cos hx hlo hhi hne
  rw [← hX] at he he' hN1 hN2 htr
  have hS : Spec ρ (gAccPZX cos) (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64BitsZ (ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          ((ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2 ^^
            (!cos && decide (X.toNat / 2 ^ 63 = 1)))))) := by
    unfold gAccPZX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccPZ_spec ρ cos he he' hN1 hN2) (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold accZIRP
  generalize hG : gAccPZX cos 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => TruncOK r (pifR (ppFnOf cos) (val x)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (c64BitsZ_lt hN1 hN2 _)]
  exact htr

set_option compiler.extract_closed false in
/-- The accurate path as the C function `c64_sinpi_in_accurate` or `c64_cospi_in_accurate`, on
the word on top of the context. -/
def accZCallP (cos : Bool) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) (if cos then "c64_cospi_in_accurate" else "c64_sinpi_in_accurate") .cold
    (accZIRP cos [.u64]) (.tcons (v# 0) .tnil)

theorem accZCallP_top (cos : Bool) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (w : BitVec 64)
    (ρ : Env Γ) : (accZCallP cos Γ).evalP pool (.cons w ρ) = (accZCallP cos []).evalP pool (.cons w .nil) := by
  rw [accZCallP, accZCallP, call_top, call_top]

/-- **The accurate path is a strict truncation of `f(x)`** (axioms `Mathri.TMD.sinpi_in_tmd`,
`cospi_in_tmd`): with the word of a finite `x`, `2^-60 ≤ |x| < 2^52`, off the exact points, on
top of the context. -/
theorem accZCallP_eval (cos : Bool) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty}
    (ρ : Env (.u64 :: Γ)) {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52)
    (hne : ¬ pifExactPt (ppFnOf cos) |val x|) :
    TruncOK ((accZCallP cos Γ).evalP pool ρ) (pifR (ppFnOf cos) (val x)) := by
  cases ρ with
  | cons w ρ =>
      rw [word_cons_zero] at hw
      rw [accZCallP, call_top]
      exact accZIRP_eval cos pool _ ((word_cons_zero .nil w).trans hw) hx hlo hhi hne

end Mathri.Pi
