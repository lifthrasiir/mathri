/-
The accurate path of the correctly rounded binary64 `sinpi` and `cospi`: the integer reduction of
the binary64 `sin` (`Mathri.Sin.c64RedB`) by `2^1258` instead of `⌊2^1258/π⌋`, which makes it
exact, and its kernel (`Mathri.Sin.c64Ker`) at the entry `j` (`sinpi`) or `j + 64 mod 256`
(`cospi`).

For `a = m·2^(e-1075)` with `844 ≤ e ≤ 1075`, `128a·2^280 = m·2^(e-788)` is an integer multiple of
`2^56`, so `128a = K + φ` with `φ = ±f/2^224` exactly, and the kernel is within `2^-126·|f(a)|` of
`f(a) = sin(πa)` or `cos(πa)` (`c64Ker_near` at `X = πa`, `X·128/π = 128a`).

As a word program (`gAccP`), from the word of a finite `x` with `2^-60 ≤ |x| < 2^52`, it computes
the word of `RN(sinpi x)` or `RN(cospi x)` under the axioms `Mathri.TMD.sinpi_tmd` and
`cospi_tmd`; `accCallP` is the C function `c64_sinpi_accurate` or `c64_cospi_accurate`.
-/
module

import Mathri.IR.LinInline
public import Mathri.Sin.F64.CR.LinAcc
import Mathri.Pi.F64.Red
public import Mathri.Pi.F64.CR.TMD
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.TMD FloatLib.Floats
  Formats.BinaryInterchange Formats.Flocq

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The constant of the exact reduction. -/
def ppBn : ℕ := 2 ^ 1258

/-- `sinpi` (`cos = false`) or `cospi` (`cos = true`). -/
def ppFnOf (cos : Bool) : PiFn := if cos then .cos else .sin

/-- The accurate path on `a = m·2^(e-1075)`. -/
def ppAcc (cos : Bool) (e m : ℕ) : ℕ × Bool :=
  let R := c64RedB ppBn e m
  c64Ker (if cos then (R.1 + 64) % 256 else R.1) R.2.1 R.2.2

/-- The exact reduction on natural numbers: `m·2^(e-788) = K·2^280 ± f·2^56`. -/
private theorem ppRed_nat {e m : ℕ} (he : 844 ≤ e) (he' : e ≤ 1075) :
    let R := c64RedB ppBn e m
    R.1 < 256 ∧ R.2.2 ≤ 2 ^ 223 ∧ ∃ K : ℕ, K % 256 = R.1 ∧
      ((m * 2 ^ (e - 788) : ℕ) : ℤ) = K * 2 ^ 280 + (if R.2.1 then -(R.2.2 : ℤ) else R.2.2) * 2 ^ 56 := by
  intro R
  have hW : ppBn / 2 ^ (2046 - e) % 2 ^ 288 = 2 ^ (e - 788) := by
    rw [ppBn, Nat.pow_div (by omega) (by norm_num), show 1258 - (2046 - e) = e - 788 by omega]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hR : R = ((m * 2 ^ (e - 788) + 2 ^ 279) % 2 ^ 288 / 2 ^ 280,
      decide ((m * 2 ^ (e - 788) + 2 ^ 279) % 2 ^ 288 % 2 ^ 280 < 2 ^ 279),
      (if (m * 2 ^ (e - 788) + 2 ^ 279) % 2 ^ 288 % 2 ^ 280 < 2 ^ 279
        then 2 ^ 279 - (m * 2 ^ (e - 788) + 2 ^ 279) % 2 ^ 288 % 2 ^ 280
        else (m * 2 ^ (e - 788) + 2 ^ 279) % 2 ^ 288 % 2 ^ 280 - 2 ^ 279) / 2 ^ 56) := by
    simp only [R, c64RedB, hW]
  have h56 : 2 ^ 56 ∣ m * 2 ^ (e - 788) :=
    Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by omega)) m
  rw [hR]
  generalize m * 2 ^ (e - 788) = V at h56 ⊢
  have hq := Nat.div_add_mod (V + 2 ^ 279) (2 ^ 288)
  generalize (V + 2 ^ 279) % 2 ^ 288 = G at hq ⊢
  have hG : G < 2 ^ 288 := by
    have := Nat.mod_lt (V + 2 ^ 279) (show 0 < 2 ^ 288 by positivity); omega
  have hj := Nat.div_add_mod G (2 ^ 280)
  have hGm : G % 2 ^ 280 < 2 ^ 280 := Nat.mod_lt _ (by positivity)
  -- `2^56` divides `G mod 2^280`
  have hd : (G % 2 ^ 280) % 2 ^ 56 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by norm_num))]
    obtain ⟨c, hc⟩ := h56
    have : G = V + 2 ^ 279 - 2 ^ 288 * ((V + 2 ^ 279) / 2 ^ 288) := by omega
    omega
  generalize G % 2 ^ 280 = Gm at hj hGm hd ⊢
  generalize G / 2 ^ 280 = j at hj ⊢
  generalize (V + 2 ^ 279) / 2 ^ 288 = q at hq
  have hj256 : j < 256 := by omega
  refine ⟨hj256, ?_, 256 * q + j, by omega, ?_⟩
  · dsimp only
    split_ifs <;> omega
  · by_cases hc : Gm < 2 ^ 279
    · simp only [hc, decide_true, ite_true]
      push_cast
      omega
    · simp only [hc, decide_false, ite_false, Bool.false_eq_true]
      push_cast
      omega

/-- **The exact reduction**: for `a = m·2^(e-1075)`, `128a = K + φ` with `K ≡ j (mod 256)` and
`φ = ±f/2^224`, `|φ| ≤ 1/2`. -/
private theorem ppRed_exact {e m : ℕ} (he : 844 ≤ e) (he' : e ≤ 1075) :
    let R := c64RedB ppBn e m
    R.1 < 256 ∧ R.2.2 ≤ 2 ^ 223 ∧ ∃ K : ℤ, K % 256 = R.1 ∧
      (m : ℝ) * 2 ^ ((e : ℤ) - 1075) * 128 = K + (if R.2.1 then -(R.2.2 : ℝ) else R.2.2) / 2 ^ 224 ∧
      |(if R.2.1 then -(R.2.2 : ℝ) else R.2.2) / 2 ^ 224| ≤ 1 / 2 := by
  intro R
  obtain ⟨hj, hf, K, hK, hid⟩ : R.1 < 256 ∧ R.2.2 ≤ 2 ^ 223 ∧ ∃ K : ℕ, K % 256 = R.1 ∧
      ((m * 2 ^ (e - 788) : ℕ) : ℤ) = K * 2 ^ 280 + (if R.2.1 then -(R.2.2 : ℤ) else R.2.2) * 2 ^ 56 :=
    ppRed_nat he he'
  refine ⟨hj, hf, K, by exact_mod_cast hK, ?_, ?_⟩
  · have h : ((m * 2 ^ (e - 788) : ℕ) : ℝ) =
        K * 2 ^ 280 + (if R.2.1 then -(R.2.2 : ℝ) else R.2.2) * 2 ^ 56 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hid
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at this
      rw [this]
      split_ifs <;> simp
    have e1 : (2 : ℝ) ^ ((e : ℤ) - 1075) * 128 = 2 ^ (e - 788) / 2 ^ 280 := by
      rw [show (128 : ℝ) = 2 ^ (7 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        show (2 : ℝ) ^ (e - 788) = 2 ^ (((e - 788 : ℕ) : ℤ)) from (zpow_natCast 2 _).symm,
        show (2 : ℝ) ^ 280 = 2 ^ (280 : ℤ) by norm_num, ← zpow_sub₀ (by norm_num)]
      congr 1; push_cast [show 788 ≤ e by omega]; ring
    rw [mul_assoc, e1, ← mul_div_assoc]
    push_cast at h
    rw [h]
    field_simp
    push_cast
    ring
  · have : (R.2.2 : ℝ) ≤ 2 ^ 223 := by exact_mod_cast hf
    have h0 : (0 : ℝ) ≤ R.2.2 := Nat.cast_nonneg _
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 224), div_le_iff₀ (by positivity)]
    split_ifs <;> simp only [abs_neg, Nat.abs_cast] <;> linarith

/-- The value: `sin(πa)` or `cos(πa)`. -/
private theorem pifR_of (cos : Bool) (A : ℝ) :
    pifR (ppFnOf cos) A = Real.sin (Real.pi * A + if cos then Real.pi / 2 else 0) := by
  cases cos
  · simp [ppFnOf, pifR]
  · simp [ppFnOf, pifR, Real.sin_add_pi_div_two]

/-- **The accurate path**: for `a = m·2^(e-1075)` with `|f(a)| ≥ 2^-61`, the result is within
`2^-126·|f(a)|` of `f(a)`. -/
theorem ppAcc_spec (cos : Bool) {A : ℝ} {e m : ℕ} (he : 844 ≤ e) (he' : e ≤ 1075)
    (hA : A = m * 2 ^ ((e : ℤ) - 1075)) (hlo : 1 / 2 ^ 61 ≤ |pifR (ppFnOf cos) A|) :
    |c64Val (ppAcc cos e m) - pifR (ppFnOf cos) A| ≤ |pifR (ppFnOf cos) A| / 2 ^ 126 := by
  obtain ⟨hj, -, K, hK, hid, hφ⟩ := ppRed_exact (m := m) he he'
  have hA' : ppAcc cos e m = c64Ker (if cos then ((c64RedB ppBn e m).1 + 64) % 256
      else (c64RedB ppBn e m).1) (c64RedB ppBn e m).2.1 (c64RedB ppBn e m).2.2 := rfl
  rw [hA']
  generalize c64RedB ppBn e m = R at hj hK hid hφ ⊢
  set φ := (if R.2.1 then -(R.2.2 : ℝ) else R.2.2) / 2 ^ 224 with hφdef
  have hp := Real.pi_pos
  rw [pifR_of] at hlo ⊢
  have hφ' : |φ| ≤ 1 / 2 + 1 / 2 ^ 227 := le_trans hφ (by norm_num)
  have hfφ : |(if R.2.1 then -(R.2.2 : ℝ) else R.2.2) / 2 ^ 224 - φ| ≤ 1 / 2 ^ 223 := by
    rw [hφdef, sub_self, abs_zero]; positivity
  cases cos
  · simp only [ite_false, Bool.false_eq_true, add_zero] at hlo ⊢
    exact c64Ker_near (X := Real.pi * A) (K := K) hj hK
      (by rw [← hid, hA]; field_simp) hφ' hfφ hlo
  · simp only [ite_true] at hlo ⊢
    exact c64Ker_near (X := Real.pi * A + Real.pi / 2) (K := K + 64) (Nat.mod_lt _ (by norm_num))
      (by push_cast; omega)
      (by rw [add_mul, show Real.pi * A * (128 / Real.pi) = (m : ℝ) * 2 ^ ((e : ℤ) - 1075) * 128 by
            rw [hA]; field_simp,
          hid, show Real.pi / 2 * (128 / Real.pi) = 64 by field_simp; ring]; push_cast; ring)
      hφ' hfφ hlo

/-! ## The word program -/

private theorem ppRed_bounds (e m : ℕ) : (c64RedB ppBn e m).1 < 256 ∧ (c64RedB ppBn e m).2.2 < 2 ^ 224 :=
  red_bounds_aux _ (Nat.mod_lt _ (by positivity))

/-- The accurate path, from the word `xb` of `x`. -/
def gAccP (cos : Bool) (xb : ℕ) : Gen ℕ := do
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
  gFixOut k.1 s

/-- **The accurate path as a word program**: from the word `X` with exponent field `E` in
`[844, 1075]`, with `(N, s) = ppAcc cos E (F + 2^52)` and `N ∈ [2^162, 2^225)`, `gAccP` computes
the word `c64Bits N s'`, where `s'` is `s` for `cospi` and `s` xor the sign of `X` for `sinpi`. -/
private theorem gAccP_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (cos : Bool) {xb : ℕ} {X : BitVec 64}
    (he : 844 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 1075)
    (hlo : 2 ^ 162 ≤ (ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hhi : (ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAccP cos xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64Bits (ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          ((ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2 ^^
            (!cos && decide (X.toNat / 2 ^ 63 = 1)))))) := by
  set E := X.toNat / 2 ^ 52 % 2048
  set F := X.toNat % 2 ^ 52
  have hA : ppAcc cos E (F + 2 ^ 52) = c64Ker (if cos then ((c64RedB ppBn E (F + 2 ^ 52)).1 + 64) % 256
      else (c64RedB ppBn E (F + 2 ^ 52)).1) (c64RedB ppBn E (F + 2 ^ 52)).2.1
      (c64RedB ppBn E (F + 2 ^ 52)).2.2 := rfl
  obtain ⟨hR1', hR2'⟩ := ppRed_bounds E (F + 2 ^ 52)
  rw [hA] at hlo hhi ⊢
  obtain ⟨R, hR⟩ : ∃ R, c64RedB ppBn E (F + 2 ^ 52) = R := ⟨_, rfl⟩
  rw [hR] at hlo hhi hR1' hR2' ⊢
  unfold gAccP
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
  exact Spec.last (gFixOut_spec ρ₀ hk8 hlo hhi)
    (fun vs hv => ⟨hk.mono (by ext_tac), by rw [lval_mono hk (by ext_tac), hkv], hs.mono hv⟩)
    fun _ _ _ h => h

/-- The accurate path on the input word `inp 0`. -/
def gAccPX (cos : Bool) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccP cos x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def accIRP (cos : Bool) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccPX cos 0).1 (gAccPX cos 0).2

/-! ## From the word of `x` -/

/-- `sinpi` is odd and `cospi` even. -/
private theorem ppFn_sign (cos : Bool) {X : ℝ} (b : Bool) (hX : X = (if b then -1 else 1) * |X|) :
    pifR (ppFnOf cos) X = (if (!cos && b) then -1 else 1) * pifR (ppFnOf cos) |X| := by
  conv_lhs => rw [hX]
  cases cos <;> cases b <;> simp [ppFnOf, pifR, mul_neg, Real.sin_neg, Real.cos_neg]

/-- **The word of `x`** with `2^-60 ≤ |x| < 2^52`: its exponent field `E` lies in `[844, 1075]`
and `|x| = m·2^(E-1075)` for its significand `m`. -/
theorem pp_word_abs {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) :
    let w : ℕ := ExecFloat.Binary.toNatBits x
    let E : ℕ := w / 2 ^ 52 % 2048
    844 ≤ E ∧ E ≤ 1075 ∧ |val x| = ((w % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) ∧
      val x = (if w / 2 ^ 63 = 1 then -1 else 1) * |val x| := by
  intro w E
  obtain ⟨hE1, hE2, hX, hsgn⟩ := acc_word_input_k (k := 60) (by norm_num) hx hlo
  set m := w % 2 ^ 52 + 2 ^ 52 with hm
  have hm0 : (2 : ℝ) ^ 52 ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg (w % 2 ^ 52) : (0 : ℝ) ≤ _)]
  -- `|x| = m·2^(E-1075)`
  have hA : |val x| = m * 2 ^ ((E : ℤ) - 1075) := by
    have e1 : (128 : ℝ) * 2 ^ (2046 - E) * 2 ^ 280 = 2 ^ ((1258 : ℤ) - (E - 1075)) := by
      rw [show (128 : ℝ) = 2 ^ (7 : ℤ) by norm_num, show (2 : ℝ) ^ 280 = 2 ^ (280 : ℤ) by norm_num,
        show (2 : ℝ) ^ (2046 - E) = 2 ^ (((2046 - E : ℕ) : ℤ)) from (zpow_natCast 2 _).symm,
        ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; push_cast [show E ≤ 2046 from hE2]; ring
    have e2 : (2 : ℝ) ^ 1258 = 2 ^ ((E : ℤ) - 1075) * 2 ^ ((1258 : ℤ) - (E - 1075)) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    rw [mul_assoc, mul_assoc, ← mul_assoc 128, e1, e2, ← mul_assoc] at hX
    exact mul_right_cancel₀ (by positivity) hX
  have hE3 : E ≤ 1075 := by
    by_contra hc
    have : (2 : ℝ) ^ 52 ≤ |val x| := by
      rw [hA]
      calc (2 : ℝ) ^ 52 = (2 : ℝ) ^ 52 * (2 : ℝ) ^ (0 : ℤ) := by rw [zpow_zero, mul_one]
        _ ≤ (m : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
          gcongr
          · norm_num
          · omega
    linarith
  exact ⟨by omega, hE3, hA, hsgn⟩

/-- **The accurate path, from the word of `x`**: on a finite `x` with `2^-60 ≤ |x| < 2^52` and
`|f(x)| ≥ 2^-61`, with the biased exponent `E` and the fraction `F` of its word and
`(N, s) = ppAcc cos E (F + 2^52)`, the word `c64Bits N s'` is finite and is `RN(v)` for a `v` within
`2^-126·|f(x)|` of `f(x)`; `N` lies in `[2^162, 2^225)`. No axiom. -/
private theorem pp_acc_word_near (cos : Bool) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 2 ^ 52) (hl : 1 / 2 ^ 61 ≤ |pifR (ppFnOf cos) (val x)|) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    let A := ppAcc cos E (w % 2 ^ 52 + 2 ^ 52)
    844 ≤ E ∧ E ≤ 1075 ∧ 2 ^ 162 ≤ A.1 ∧ A.1 < 2 ^ 225 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (c64Bits A.1 (A.2 ^^ (!cos && decide (w / 2 ^ 63 = 1)))) :
        Binary64) ∧
      ∃ v : ℝ, |v - pifR (ppFnOf cos) (val x)| ≤ |pifR (ppFnOf cos) (val x)| / 2 ^ 126 ∧
        val (ExecFloat.Binary.ofNatBits (c64Bits A.1 (A.2 ^^ (!cos && decide (w / 2 ^ 63 = 1)))) :
          Binary64) = Model.roundAt fmt v := by
  intro w E A
  obtain ⟨hE1, hE3, hA, hsgn⟩ := pp_word_abs hx hlo hhi
  set m := w % 2 ^ 52 + 2 ^ 52 with hm
  set sx := decide (w / 2 ^ 63 = 1) with hsx
  have hsgn' : val x = (if sx then -1 else 1) * |val x| := by
    split_ifs at hsgn with hs
    · have : sx = true := by rw [hsx]; exact decide_eq_true hs
      rw [this]; simpa using hsgn
    · have : sx = false := by rw [hsx]; exact decide_eq_false hs
      rw [this]; simpa using hsgn
  have hgs := ppFn_sign cos sx hsgn'
  set g := pifR (ppFnOf cos)
  set b := (!cos && sx) with hb
  have h1 : |(if b then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hga : |g (|val x|)| = |g (val x)| := by rw [hgs, abs_mul, h1, one_mul]
  rw [← hga] at hl ⊢
  have hacc : |c64Val A - g (|val x|)| ≤ |g (|val x|)| / 2 ^ 126 := ppAcc_spec cos (by omega) hE3 hA hl
  have hg1 : |g (|val x|)| ≤ 1 := by
    cases cos
    · exact Real.abs_sin_le_one _
    · exact Real.abs_cos_le_one _
  obtain ⟨hN1, hN2⟩ := acc_N_bounds hl hg1 hacc
  obtain ⟨hfin, hval⟩ := c64Bits_spec hN1 hN2 (A.2 ^^ b)
  refine ⟨by omega, hE3, hN1, hN2, hfin, (if b then -1 else 1) * c64Val A, ?_, ?_⟩
  · rw [hgs, ← mul_sub, abs_mul, h1, one_mul]
    exact hacc
  · rw [hval]
    have hr : Model.roundAt fmt ((if b then -1 else 1) * c64Val A) =
        (if b then -1 else 1) * Model.roundAt fmt (c64Val A) := by
      by_cases hs : b = true <;> simp [hs]
    rw [hr, roundAt_c64Val]
    clear_value b
    cases A.2 <;> cases b <;> simp

/-- What the accurate path computes: a finite binary64, `RN(v)` for a `v` within `2^-126·|f(x)|`
of `f(x)`. -/
def AccNearP (cos : Bool) (x r : Binary64) : Prop :=
  Fin64 r ∧ ∃ v : ℝ, |v - pifR (ppFnOf cos) (val x)| ≤ |pifR (ppFnOf cos) (val x)| / 2 ^ 126 ∧
    val r = Model.roundAt fmt v

/-- **The accurate path in MathriIR**: with the word of a finite `x`, `2^-60 ≤ |x| < 2^52`,
`|f(x)| ≥ 2^-61`, on top of the context, the chain evaluates to `RN(v)` for a `v` near `f(x)`. -/
private theorem accIRP_near (cos : Bool) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ)
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52)
    (hl : 1 / 2 ^ 61 ≤ |pifR (ppFnOf cos) (val x)|) :
    AccNearP cos x ((accIRP cos Γ).evalP pool ρ) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hN1, hN2, hfin, hval⟩ := pp_acc_word_near cos hx hlo hhi hl
  rw [← hX] at he he' hN1 hN2 hfin hval
  have hS : Spec ρ (gAccPX cos) (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64Bits (ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          ((ppAcc cos (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2 ^^
            (!cos && decide (X.toNat / 2 ^ 63 = 1)))))) := by
    unfold gAccPX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccP_spec ρ cos he he' hN1 hN2) (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold accIRP
  generalize hG : gAccPX cos 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (AccNearP cos x)
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (c64Bits_lt hN1 hN2 _)]
  exact ⟨hfin, hval⟩

/-! ## The rounding -/

/-- The axiom for either sign of `x`. -/
private theorem pi64_tmd_abs (cos : Bool) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 2 ^ 52) (hns : ¬ pifSpecial (ppFnOf cos) |val x|) :
    Model.roundAt fmt (pifR (ppFnOf cos) (val x) - |pifR (ppFnOf cos) (val x)| / 2 ^ 120) =
      Model.roundAt fmt (pifR (ppFnOf cos) (val x) + |pifR (ppFnOf cos) (val x)| / 2 ^ 120) := by
  have ax : Pi64TMD (ppFnOf cos) := by cases cos; exact sinpi_tmd; exact cospi_tmd
  rcases le_or_gt 0 (val x) with h0 | h0
  · rw [abs_of_nonneg h0] at hlo hhi hns
    exact ax x hx hlo hhi hns
  · rw [abs_of_neg h0] at hlo hhi hns
    have hn := ax (-x) (neg_fin hx) (by rw [val_neg hx]; exact hlo) (by rw [val_neg hx]; exact hhi)
      (by rw [val_neg hx]; exact hns)
    unfold pi64B at hn
    rw [val_neg hx] at hn
    cases cos
    · have e : pifR (ppFnOf false) (-val x) = -pifR (ppFnOf false) (val x) := by
        simp [ppFnOf, pifR, mul_neg, Real.sin_neg]
      rw [e, abs_neg, show -pifR (ppFnOf false) (val x) - |pifR (ppFnOf false) (val x)| / 2 ^ 120 =
          -(pifR (ppFnOf false) (val x) + |pifR (ppFnOf false) (val x)| / 2 ^ 120) by ring,
        show -pifR (ppFnOf false) (val x) + |pifR (ppFnOf false) (val x)| / 2 ^ 120 =
          -(pifR (ppFnOf false) (val x) - |pifR (ppFnOf false) (val x)| / 2 ^ 120) by ring,
        Model.roundAt_neg_nearest, Model.roundAt_neg_nearest] at hn
      linarith
    · have e : pifR (ppFnOf true) (-val x) = pifR (ppFnOf true) (val x) := by
        simp [ppFnOf, pifR, mul_neg, Real.cos_neg]
      rwa [e] at hn

/-- **A value near `f(x)` rounds right** (axioms `Mathri.TMD.sinpi_tmd`, `cospi_tmd`). -/
private theorem rn_of_near_pi (cos : Bool) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 2 ^ 52) (hns : ¬ pifSpecial (ppFnOf cos) |val x|) {v : ℝ}
    (hv : |v - pifR (ppFnOf cos) (val x)| ≤ |pifR (ppFnOf cos) (val x)| / 2 ^ 126) :
    Model.roundAt fmt v = Model.roundAt fmt (pifR (ppFnOf cos) (val x)) := by
  refine round_eq_of_tmd64 (by positivity) (pi64_tmd_abs cos hx hlo hhi hns) (hv.trans ?_)
  have := abs_nonneg (pifR (ppFnOf cos) (val x))
  gcongr <;> norm_num

set_option compiler.extract_closed false in
/-- The accurate path as the C function `c64_sinpi_accurate` or `c64_cospi_accurate`, on the word
on top of the context. -/
def accCallP (cos : Bool) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) (if cos then "c64_cospi_accurate" else "c64_sinpi_accurate") .cold
    (accIRP cos [.u64]) (.tcons (v# 0) .tnil)

/-- **The accurate path is `RN(f(x))`** (axioms `Mathri.TMD.sinpi_tmd`, `cospi_tmd`): with the word
of a finite `x`, `2^-60 ≤ |x| < 2^52`, `|x|` not a zero of `f`, on top of the context. -/
theorem accCallP_eval (cos : Bool) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty}
    (ρ : Env (.u64 :: Γ)) {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52)
    (hns : ¬ pifSpecial (ppFnOf cos) |val x|) :
    Fin64 ((accCallP cos Γ).evalP pool ρ) ∧
      val ((accCallP cos Γ).evalP pool ρ) = Model.roundAt fmt (pifR (ppFnOf cos) (val x)) := by
  -- the lower bound the kernel asks
  have hl : 1 / 2 ^ 61 ≤ |pifR (ppFnOf cos) (val x)| := by
    have hg := onGrid_val (neg_fin hx)
    have hga : OnGrid |val x| := by
      rcases abs_choice (val x) with h | h <;> rw [h]
      · exact onGrid_val hx
      · rw [← val_neg hx]; exact hg
    have hlo' : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| := by rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hlo
    cases cos
    · have := sin_pi_lower64 hga hlo' (fun n h => hns ⟨n, h⟩)
      have e : |pifR (ppFnOf false) (val x)| = |Real.sin (Real.pi * |val x|)| := by
        rcases abs_choice (val x) with h | h <;> rw [h] <;> simp [ppFnOf, pifR, mul_neg, Real.sin_neg]
      rwa [e]
    · have := cos_pi_lower64 hga (abs_nonneg _) (fun n h => hns ⟨n, h⟩)
      have e : |pifR (ppFnOf true) (val x)| = |Real.cos (Real.pi * |val x|)| := by
        rcases abs_choice (val x) with h | h <;> rw [h] <;> simp [ppFnOf, pifR, mul_neg, Real.cos_neg]
      rwa [e]
  cases ρ with
  | cons w ρ =>
      rw [word_cons_zero] at hw
      rw [accCallP, call_top]
      obtain ⟨hf, v, hv, he⟩ := accIRP_near cos pool _ ((word_cons_zero .nil w).trans hw) hx hlo hhi hl
      exact ⟨hf, he.trans (rn_of_near_pi cos hx hlo hhi hns hv)⟩

end Mathri.Pi
