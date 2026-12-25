/-
The accurate path of the correctly rounded binary64 `cos`: the integer reduction and kernel of the
`sin` one (`Mathri.Sin.F64.CR.Acc`) at the table entry `j + 64 mod 256`, since `x·128/π = K + φ` gives
`(x + π/2)·128/π = (K + 64) + φ` and `cos x = sin(x + π/2)`. `cos` is even: the path runs on `|x|`
and the result keeps the kernel's sign.

As a word program (`gAccC`), from the word of a finite `x` with `|x| ≥ 2^-27`, it computes the word
of `RN(cos x)` under the axiom `Mathri.TMD.cos_tmd`; `accCallC` is the C function
`c64_cos_accurate`.
-/
module

import Mathri.IR.LinInline
public import Mathri.Sin.F64.CR.LinAcc
import Mathri.Sin.F64.CR.Tiny
import Mathri.Cos.F64.Lower
public import Mathri.Cos.F64.CR.TMD
import Mathri.F64.Exact
import Mathri.Sin.F64.PHR

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange
  Formats.Flocq

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The accurate path of `cos` on `X = m·2^(e-1075)`. -/
def c64AccC (e m : ℕ) : ℕ × Bool :=
  let R := c64Red e m
  c64Ker ((R.1 + 64) % 256) R.2.1 R.2.2

/-- **The accurate path**: for `X = m·2^(e-1075)` with `|cos X| ≥ 2^-61`, the result is within
`2^-126·|cos X|` of `cos X`. -/
theorem c64AccC_spec {X : ℝ} {e m : ℕ} (hm : m < 2 ^ 53)
    (hX : X * 128 * 2 ^ (2046 - e) * 2 ^ 280 = m * 2 ^ 1258) (hlo : 1 / 2 ^ 61 ≤ |Real.cos X|) :
    |c64Val (c64AccC e m) - Real.cos X| ≤ |Real.cos X| / 2 ^ 126 := by
  have hA : c64AccC e m = c64Ker (((c64Red e m).1 + 64) % 256) (c64Red e m).2.1 (c64Red e m).2.2 := rfl
  obtain ⟨hj, -, K, hK, φ, hKφ, hφ, hfφ⟩ := c64Red_spec hm hX
  rw [hA]
  generalize c64Red e m = R at hj hK hfφ ⊢
  have hp := Real.pi_pos
  have h := c64Ker_near (X := X + Real.pi / 2) (K := K + 64) (j := (R.1 + 64) % 256)
    (neg := R.2.1) (f := R.2.2) (Nat.mod_lt _ (by norm_num)) (by push_cast; omega)
    (by rw [add_mul, hKφ, show Real.pi / 2 * (128 / Real.pi) = 64 by field_simp; ring]; push_cast; ring)
    hφ hfφ (by rwa [Real.sin_add_pi_div_two])
  rwa [Real.sin_add_pi_div_two] at h

/-- `cos x` rounds to `1` for `|x| < 2^-27`: it lies in `[1 - 2^-55, 1]`. -/
theorem roundAt_cos_tiny64 {x : ℝ} (hx : |x| < 1 / 2 ^ 27) : Model.roundAt fmt (Real.cos x) = 1 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := Real.cos_le_one x
  have hx2 : x ^ 2 < 1 / 2 ^ 54 := by
    rw [← sq_abs]
    have := abs_nonneg x
    calc |x| ^ 2 < (1 / 2 ^ 27) ^ 2 := by gcongr
      _ = 1 / 2 ^ 54 := by norm_num
  have hg1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
  have hr := round_nearest hg1 (Real.cos x)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.cos x)] at hr
  have hd : |Model.roundAt fmt (Real.cos x) - 1| ≤ 1 / 2 ^ 54 := by
    have e : Model.roundAt fmt (Real.cos x) - 1 =
        (Model.roundAt fmt (Real.cos x) - Real.cos x) + (Real.cos x - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonpos (by linarith : Real.cos x - 1 ≤ 0)]
    linarith
  have hd' := abs_le.1 hd
  apply grid_eq_of_close64 (onGrid_roundAt _) hg1 (-1)
  · rw [abs_of_pos (by linarith [hd'.1] : (0 : ℝ) < Model.roundAt fmt (Real.cos x))]
    norm_num; linarith [hd'.1]
  · norm_num
  · refine lt_of_le_of_lt hd ?_; norm_num

/-! ## The rounding -/

/-- The axiom for either sign of `x`: `cos` is even. -/
private theorem cos_tmd_abs {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    Model.roundAt fmt (Real.cos (val x) - Mathri.TMD.cosB (val x)) =
      Model.roundAt fmt (Real.cos (val x) + Mathri.TMD.cosB (val x)) := by
  rcases le_or_gt 0 (val x) with h0 | h0
  · rw [abs_of_nonneg h0] at hlo; exact Mathri.TMD.cos_tmd x hx hlo
  · have hn := Mathri.TMD.cos_tmd (-x) (neg_fin hx) (by rw [val_neg hx]; rwa [abs_of_neg h0] at hlo)
    unfold Mathri.TMD.cosB at hn ⊢
    rwa [val_neg hx, Real.cos_neg] at hn

/-- **A value near `cos x` rounds right** (axiom `Mathri.TMD.cos_tmd`): on a finite `x` with
`|x| ≥ 2^-27`, every `v` within `2^-126·|cos x|` of `cos x` rounds to `RN(cos x)`. -/
private theorem rn_of_near_cos {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) {v : ℝ}
    (hv : |v - Real.cos (val x)| ≤ |Real.cos (val x)| / 2 ^ 126) :
    Model.roundAt fmt v = Model.roundAt fmt (Real.cos (val x)) := by
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.cosB; positivity) (cos_tmd_abs hx hlo) (hv.trans ?_)
  unfold Mathri.TMD.cosB
  have := abs_nonneg (Real.cos (val x))
  gcongr <;> norm_num

/-- **The accurate path, from the word of `x`**: on a finite `x` with `|x| ≥ 2^-27`, with the
biased exponent `E` and the fraction `F` of its word and `(N, s) = c64AccC E (F + 2^52)`, the word
`c64Bits N s` is finite and is `RN(v)` for a `v` within `2^-126·|cos x|` of `cos x`; `N` lies in
`[2^162, 2^225)`. No axiom. -/
private theorem c64C_acc_word_near {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    let A := c64AccC E (w % 2 ^ 52 + 2 ^ 52)
    996 ≤ E ∧ E ≤ 2046 ∧ 2 ^ 162 ≤ A.1 ∧ A.1 < 2 ^ 225 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (c64Bits A.1 A.2) : Binary64) ∧
      ∃ v : ℝ, |v - Real.cos (val x)| ≤ |Real.cos (val x)| / 2 ^ 126 ∧
        val (ExecFloat.Binary.ofNatBits (c64Bits A.1 A.2) : Binary64) = Model.roundAt fmt v := by
  intro w E A
  obtain ⟨hE996, hE2046, hX, -⟩ := acc_word_input hx hlo
  have hmlt : w % 2 ^ 52 + 2 ^ 52 < 2 ^ 53 := by have := Nat.mod_lt w (show 0 < 2 ^ 52 by positivity); omega
  have hcl := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have hacc : |c64Val A - Real.cos (val x)| ≤ |Real.cos (val x)| / 2 ^ 126 := by
    have := c64AccC_spec hmlt hX (by rwa [Real.cos_abs])
    rwa [Real.cos_abs] at this
  obtain ⟨hN1, hN2⟩ := acc_N_bounds hcl (Real.abs_cos_le_one _) hacc
  obtain ⟨hfin, hval⟩ := c64Bits_spec hN1 hN2 A.2
  refine ⟨hE996, hE2046, hN1, hN2, hfin, c64Val A, hacc, ?_⟩
  rw [hval, roundAt_c64Val]

/-! ## The word program -/

/-- The accurate path, from the word `xb` of `x`. -/
def gAccC (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
      "Accurate path of cos(x), in integers: reduce |x|*128/pi = K + phi and take the sine \
          kernel at\nK + 64, since cos x = sin(x + pi/2). cos is even, so the path runs on |x|."
    (Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let o ⇐ Gen.noted
      "\nReduction: o is K (index), the sign of the remainder, and its magnitude in limbs"
    (gRed ax)
  let c64 ⇐ Gen.noted "\nj = (K + 64) mod 256, the table entry of the sine kernel"
    (Gen.emit (.const 64))
  let j1 ⇐ Gen.emit (.add o.1 c64)
  let c255 ⇐ Gen.emit (.const 255)
  let j ⇐ Gen.emit (.and j1 c255)
  let k ⇐ Gen.noted
      "\nKernel: sin at entry j plus the remainder, as a magnitude N (scaled by 2^224) and a \
          sign;\nthe result is then N/2^224 rounded to nearest"
    (gKer j o.2.1 o.2.2)
  gFixOut k.1 k.2

/-- **The accurate path as a word program**: from the word `X` with exponent field `E` in
`[996, 2046]`, with `(N, s) = c64AccC E (F + 2^52)` and `N ∈ [2^162, 2^225)`, `gAccC` computes the
word `c64Bits N s`. -/
private theorem gAccC_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb : ℕ} {X : BitVec 64}
    (he : 996 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 2046)
    (hlo : 2 ^ 162 ≤ (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hhi : (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAccC xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64Bits (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2))) := by
  set E := X.toNat / 2 ^ 52 % 2048
  set F := X.toNat % 2 ^ 52
  have hA : c64AccC E (F + 2 ^ 52) = c64Ker (((c64Red E (F + 2 ^ 52)).1 + 64) % 256)
    (c64Red E (F + 2 ^ 52)).2.1 (c64Red E (F + 2 ^ 52)).2.2 := rfl
  obtain ⟨hR1, hR2⟩ := c64Red_bounds E (F + 2 ^ 52)
  rw [hA] at hlo hhi ⊢
  obtain ⟨R, hR⟩ : ∃ R, c64Red E (F + 2 ^ 52) = R := ⟨_, rfl⟩
  rw [hR] at hlo hhi hR1 hR2 ⊢
  unfold gAccC
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hc.mono hv)) fun ax vs2 e2 hax => ?_
  refine Spec.gen_step (gRed_spec ρ₀ (xb := ax) (e := E) (mant := F) (abs_word X) (Nat.mod_lt _ (by positivity))
      he he') (fun vs hv => hax.mono (by ext_tac)) fun o vs4 e4 ⟨hj, hbit, hf, hf7, hfv⟩ => ?_
  simp only [hR] at hj hbit hfv
  refine Spec.emit_step (w := 64) (fun _ _ => rfl) fun c64 vs5 e5 hc64 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 R.1 + 64)
    (fun vs hv => sem_add (hj.mono (by ext_tac)) (hc64.mono hv)) fun j1 vs6 e6 hj1 => ?_
  refine Spec.emit_step (w := 255) (fun _ _ => rfl) fun c255 vs7 e7 hc255 => ?_
  refine Spec.emit_step (w := (BitVec.ofNat 64 R.1 + 64) &&& 255)
    (fun vs hv => sem_and (hj1.mono (by ext_tac)) (hc255.mono hv)) fun jw vs8 e8 hjw => ?_
  have hJ : ((BitVec.ofNat 64 R.1 + 64) &&& 255 : BitVec 64).toNat = (R.1 + 64) % 256 := by
    rw [show (255 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, bv_and_mask _ _ (by norm_num),
      BitVec.toNat_add, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 from rfl]
    omega
  refine Spec.gen_step (gKer_spec ρ₀ (J := (BitVec.ofNat 64 R.1 + 64) &&& 255) (neg := R.2.1)
      (by rw [hJ]; omega) hf7)
    (fun vs hv => ⟨hjw.mono hv, hbit.mono (by ext_tac), hf.mono (by ext_tac),
      by rw [lval_mono hf (by ext_tac), hfv]; exact hR2⟩)
    fun k vs9 e9 ⟨hk, hk8, hkv, hks⟩ => ?_
  rw [hJ, lval_mono hf (by ext_tac), hfv] at hkv hks
  exact Spec.last (gFixOut_spec ρ₀ hk8 hlo hhi)
    (fun vs hv => ⟨hk.mono (by ext_tac), by rw [lval_mono hk (by ext_tac), hkv], hks.mono hv⟩)
    fun _ _ _ h => h

/-- The accurate path on the input word `inp 0`. -/
def gAccCX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccC x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def accIRC (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccCX 0).1 (gAccCX 0).2

/-- What the accurate path computes: a finite binary64, `RN(v)` for a `v` within `2^-126·|cos x|`
of `cos x`. -/
def AccNearC (x r : Binary64) : Prop :=
  Fin64 r ∧ ∃ v : ℝ, |v - Real.cos (val x)| ≤ |Real.cos (val x)| / 2 ^ 126 ∧ val r = Model.roundAt fmt v

/-- **The accurate path in MathriIR**: with the word of a finite `x`, `|x| ≥ 2^-27`, on top of
the context, the chain evaluates to `RN(v)` for a `v` near `cos x` (`AccNearC`), with no axiom. -/
private theorem accIRC_near (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    AccNearC x ((accIRC Γ).evalP pool ρ) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hN1, hN2, hfin, hval⟩ := c64C_acc_word_near hx hlo
  rw [← hX] at he he' hN1 hN2 hfin hval
  have hS : Spec ρ (gAccCX) (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64Bits (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2))) := by
    unfold gAccCX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccC_spec ρ he he' hN1 hN2) (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold accIRC
  generalize hG : gAccCX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (AccNearC x)
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (c64Bits_lt hN1 hN2 _)]
  exact ⟨hfin, hval⟩

set_option compiler.extract_closed false in
/-- The accurate path as the C function `c64_cos_accurate`, on the word on top of the context. -/
def accCallC (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "c64_cos_accurate" .cold
    (accIRC [.u64]) (.tcons (v# 0) .tnil)

/-- **The accurate path is `RN(cos x)`** (axiom `Mathri.TMD.cos_tmd`): with the word of a finite
`x`, `|x| ≥ 2^-27`, on top of the context. -/
theorem accCallC_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env (.u64 :: Γ))
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 ((accCallC Γ).evalP pool ρ) ∧
      val ((accCallC Γ).evalP pool ρ) = Model.roundAt fmt (Real.cos (val x)) := by
  cases ρ with
  | cons w ρ =>
      rw [word_cons_zero] at hw
      rw [accCallC, call_top]
      obtain ⟨hf, v, hv, he⟩ := accIRC_near pool _ ((word_cons_zero .nil w).trans hw) hx hlo
      exact ⟨hf, he.trans (rn_of_near_cos hx hlo hv)⟩

end Mathri.Cos
