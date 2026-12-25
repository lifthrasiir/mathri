/-
The accurate path of the correctly rounded binary64 `sin` as one straight-line word program
(`gAcc`): from the word of a finite `x` with `|x| ≥ 2^-26`, it computes the word of `RN(sin x)`.

It strips the sign, runs the reduction (`gRed`), the kernel (`gKer`) and the output rounding
(`gFixOut`), and gives the result the sign of the kernel's result times that of `x` (`sin` is odd).
-/
module

public import Mathri.IR.LinInline
public import Mathri.F64.FixOut
public import Mathri.Sin.F64.CR.LinKernel
public import Mathri.Sin.F64.CR.AccOut

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange Formats.Flocq

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The accurate path, from the word `xb` of `x`. -/
def gAcc (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate sin x in integers: reduce |x|, then the kernel; sin is odd." <|
    Gen.emit (.const 0x7fffffffffffffff)
  let ax ⇐ Gen.emit (.and xb c)
  let sx ⇐ Gen.emit (.shr xb 63)
  let o ⇐ Gen.noted "\nReduction: |x|*128/pi = K + phi; o = (K mod 256, sign of phi, |phi|)." <|
    gRed ax
  let k ⇐ Gen.noted "\nKernel: |sin x| as an integer N and the sign of sin |x|." <|
    gKer o.1 o.2.1 o.2.2
  let s ⇐ Gen.noted "\nRound N to a double with the sign of the result." <| Gen.emit (.xor k.2 sx)
  gFixOut k.1 s

/-- The magnitude part of a word: exponent and fraction fields. -/
theorem abs_word (X : BitVec 64) :
    (X &&& 0x7fffffffffffffff).toNat = X.toNat / 2 ^ 52 % 2048 * 2 ^ 52 + X.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (2 : ℕ) ^ 63 = 2 ^ 52 * 2048 by norm_num, Nat.mod_mul]
  ring

/-- The sign of the result: that of the kernel's result, flipped for a negative `x`. -/
theorem sign_xor (X : BitVec 64) (b : Bool) :
    (if b then (1 : BitVec 64) else 0) ^^^ (X >>> 63) =
      if (b ^^ decide (X.toNat / 2 ^ 63 = 1)) then 1 else 0 := by
  have hlt : X.toNat / 2 ^ 63 < 2 := by have := X.isLt; omega
  have hs : X >>> 63 = BitVec.ofNat 64 (X.toNat / 2 ^ 63) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
  rw [hs]
  rcases (by omega : X.toNat / 2 ^ 63 = 0 ∨ X.toNat / 2 ^ 63 = 1) with h | h <;> rw [h] <;>
    cases b <;> decide

/-- The reduction's outputs are in range for the kernel. -/
theorem red_bounds_aux (G : ℕ) (hG : G < 2 ^ 288) : G / 2 ^ 280 < 256 ∧
    (if G % 2 ^ 280 < 2 ^ 279 then 2 ^ 279 - G % 2 ^ 280 else G % 2 ^ 280 - 2 ^ 279) / 2 ^ 56 < 2 ^ 224 := by
  refine ⟨Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hG (by norm_num)), ?_⟩
  have := (c64_mag (G % 2 ^ 280) (Nat.mod_lt _ (by positivity))).1
  exact lt_of_le_of_lt this (by norm_num)

theorem c64Red_bounds (e m : ℕ) : (c64Red e m).1 < 256 ∧ (c64Red e m).2.2 < 2 ^ 224 :=
  red_bounds_aux _ (Nat.mod_lt _ (by positivity))

/-- **The accurate path as a word program**: from the word `X` with exponent field `E` in
`[996, 2046]`, with `(N, s) = c64Acc E (F + 2^52)` and `N ∈ [2^162, 2^225)`, `gAcc` computes the word
`c64Bits N (s xor sign X)`. -/
private theorem gAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb : ℕ} {X : BitVec 64}
    (he : 996 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 2046)
    (hlo : 2 ^ 162 ≤ (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hhi : (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAcc xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64Bits (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          ((c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2 ^^
            decide (X.toNat / 2 ^ 63 = 1))))) := by
  set E := X.toNat / 2 ^ 52 % 2048
  set F := X.toNat % 2 ^ 52
  have hA : c64Acc E (F + 2 ^ 52) = c64Ker (c64Red E (F + 2 ^ 52)).1 (c64Red E (F + 2 ^ 52)).2.1
    (c64Red E (F + 2 ^ 52)).2.2 := rfl
  obtain ⟨hR1, hR2⟩ := c64Red_bounds E (F + 2 ^ 52)
  rw [hA] at hlo hhi ⊢
  obtain ⟨R, hR⟩ : ∃ R, c64Red E (F + 2 ^ 52) = R := ⟨_, rfl⟩
  rw [hR] at hlo hhi hR1 hR2 ⊢
  unfold gAcc
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hc.mono hv)) fun ax vs2 e2 hax => ?_
  refine Spec.emit_step (w := X >>> 63) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 63)
    fun sx vs3 e3 hsx => ?_
  refine Spec.gen_step (gRed_spec ρ₀ (xb := ax) (e := E) (mant := F) (abs_word X) (Nat.mod_lt _ (by positivity))
      he he') (fun vs hv => hax.mono (by ext_tac)) fun o vs4 e4 ⟨hj, hbit, hf, hf7, hfv⟩ => ?_
  simp only [hR] at hj hbit hfv
  have hJ : (BitVec.ofNat 64 R.1).toNat = R.1 :=
    by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine Spec.gen_step (gKer_spec ρ₀ (J := BitVec.ofNat 64 R.1) (neg := R.2.1) (by omega) hf7)
    (fun vs hv => ⟨hj.mono hv, hbit.mono hv, hf.mono hv, by rw [lval_mono hf hv, hfv]; exact hR2⟩)
    fun k vs5 e5 ⟨hk, hk8, hkv, hks⟩ => ?_
  rw [hJ, lval_mono hf (by ext_tac), hfv] at hkv hks
  refine Spec.emit_step
    (w := if ((c64Ker R.1 R.2.1 R.2.2).2 ^^ decide (X.toNat / 2 ^ 63 = 1)) then 1 else 0)
    (fun vs hv => by rw [sem_xor (hks.mono hv) (hsx.mono (by ext_tac)), sign_xor])
    fun s vs6 e6 hs => ?_
  exact Spec.last (gFixOut_spec ρ₀ hk8 hlo hhi)
    (fun vs hv => ⟨hk.mono (by ext_tac), by rw [lval_mono hk (by ext_tac), hkv], hs.mono hv⟩)
    fun _ _ _ h => h

/-- The accurate path on the input word `inp 0`. -/
def gAccX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAcc x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def accIR (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccX 0).1 (gAccX 0).2

/-- What the accurate path computes: a finite binary64, `RN(v)` for a `v` within `2^-126·|sin x|`
of `sin x`. -/
def AccNear (x r : Binary64) : Prop :=
  Fin64 r ∧ ∃ v : ℝ, |v - Real.sin (val x)| ≤ |Real.sin (val x)| / 2 ^ 126 ∧ val r = Model.roundAt fmt v

/-- **The accurate path in MathriIR**: with the word of a finite `x`, `|x| ≥ 2^-26`, on top of
the context, the chain evaluates to `RN(v)` for a `v` near `sin x` (`AccNear`), with no axiom. -/
private theorem accIR_near (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    AccNear x ((accIR Γ).evalP pool ρ) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hN1, hN2, hfin, hval⟩ := c64_acc_word_near hx hlo
  rw [← hX] at he he' hN1 hN2 hfin hval
  have hS : Spec ρ (gAccX) (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64Bits (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          ((c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2 ^^
            decide (X.toNat / 2 ^ 63 = 1))))) := by
    unfold gAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAcc_spec ρ he he' hN1 hN2) (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold accIR
  generalize hG : gAccX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (AccNear x)
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (c64Bits_lt hN1 hN2 _)]
  exact ⟨hfin, hval⟩

/-- **The accurate path in MathriIR is `RN(sin x)`** (axiom `Mathri.TMD.sin_tmd`): with the word of
a finite `x`, `|x| ≥ 2^-26`, on top of the context, the chain evaluates to a finite binary64 of
value `RN(sin x)`. -/
theorem accIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    Fin64 ((accIR Γ).evalP pool ρ) ∧
      val ((accIR Γ).evalP pool ρ) = Model.roundAt fmt (Real.sin (val x)) := by
  obtain ⟨hf, v, hv, he⟩ := accIR_near pool ρ hw hx hlo
  exact ⟨hf, he.trans (rn_of_near hx hlo hv)⟩

/-- A call on the word on top of the context runs its body on that word alone. Stated for any body:
on `accIR` itself the kernel would unfold the whole program to check it. -/
theorem call_top {prm : List String} (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} {t : Ty} (name : String) (h : Inline)
    (body : Exp [.u64] t) (w : BitVec 64) (ρ : Env Γ) :
    (Exp.call (ps := [.u64]) (params := prm) name h body (.tcons (v# 0) .tnil)).evalP pool (.cons w ρ) =
      body.evalP pool (.cons w .nil) := rfl

set_option compiler.extract_closed false in
/-- The accurate path as the C function `c64_accurate`, on the word on top of the context. It is
cold: it runs for one input in thousands, and inlined it would only weigh on the fast path. -/
def accCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "c64_accurate" .cold (accIR [.u64]) (.tcons (v# 0) .tnil)

theorem accCall_near (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env (.u64 :: Γ))
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    AccNear x ((accCall Γ).evalP pool ρ) := by
  cases ρ with
  | cons w ρ =>
      rw [word_cons_zero] at hw
      rw [accCall, call_top]
      exact accIR_near pool _ ((word_cons_zero .nil w).trans hw) hx hlo

theorem accCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env (.u64 :: Γ))
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    Fin64 ((accCall Γ).evalP pool ρ) ∧
      val ((accCall Γ).evalP pool ρ) = Model.roundAt fmt (Real.sin (val x)) := by
  cases ρ with
  | cons w ρ =>
      rw [word_cons_zero] at hw
      rw [accCall, call_top]
      exact accIR_eval pool _ ((word_cons_zero .nil w).trans hw) hx hlo

end Mathri.Sin
