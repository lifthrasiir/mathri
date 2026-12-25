/-
The correctly rounded `πx` below `2^-60` as a word program (`gTinyP`), from the word of `x`: the
integer path of `Mathri.Pi.F64.CR.Tiny`, with the product `m·⌊π·2^126⌋` in 32-bit limbs
(`mulLimbs`). As MathriIR it is the C function `c64_pix_tiny` (`tinyCallP`).
-/
module

public import Mathri.IR.LinInline
public import Mathri.Pi.F64.CR.Tiny
public import Mathri.Sin.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The word program, from the word `xb` of `x`. -/
def gTinyP (xb : ℕ) : Gen ℕ := do
  let xl ⇐ Gen.noted "pi*x correctly rounded for |x| < 2^-60, in integers. First: the sign word sw."
    (Gen.emit (.shl xb 1))
  let ax ⇐ Gen.emit (.shr xl 1)
  let xs ⇐ Gen.emit (.shr xb 63)
  let sw ⇐ Gen.emit (.shl xs 63)
  let e ⇐ Gen.noted "\nSignificand m of |x| and exponent ee (ee = 1 for subnormals)."
    (Gen.emit (.shr ax 52))
  let al ⇐ Gen.emit (.shl ax 12)
  let f ⇐ Gen.emit (.shr al 12)
  let one ⇐ Gen.emit (.const 1)
  let z ⇐ Gen.emit (.const 0)
  let isz ⇐ Gen.emit (.ltu e one)
  let ch ⇐ Gen.emit (.const 0x10000000000000)
  let h ⇐ Gen.emit (.sel isz z ch)
  let m ⇐ Gen.emit (.add f h)
  let ee ⇐ Gen.emit (.sel isz one e)
  let mask ⇐ Gen.emit (.const 0xffffffff)
  let ml ⇐ Gen.emit (.shl m 32)
  let m0 ⇐ Gen.emit (.shr ml 32)
  let m1 ⇐ Gen.emit (.shr m 32)
  let cl ⇐ Gen.noted "\nP = m * floor(pi * 2^126), in 32-bit limbs; r = floor(P / 2^125)."
    (constLimbs piC 4)
  let p ⇐ mulLimbs mask [m0, m1] cl
  let a3 ⇐ Gen.emit (.shr (p.getD 3 0) 29)
  let a4 ⇐ Gen.emit (.shl (p.getD 4 0) 3)
  let a5 ⇐ Gen.emit (.shl (p.getD 5 0) 35)
  let r1 ⇐ Gen.emit (.add a3 a4)
  let r ⇐ Gen.emit (.add r1 a5)
  let c54 ⇐ Gen.noted
    "\nr is below 2^54, below 2^55 or larger: round it to 53 bits for each case and add the exponent."
    (Gen.emit (.const 0x40000000000000))
  let c55 ⇐ Gen.emit (.const 0x80000000000000)
  let lt1 ⇐ Gen.emit (.ltu r c54)
  let lt2 ⇐ Gen.emit (.ltu r c55)
  let t0 ⇐ Gen.emit (.add r one)
  let q0 ⇐ Gen.emit (.shr t0 1)
  let two ⇐ Gen.emit (.const 2)
  let t1 ⇐ Gen.emit (.add r two)
  let q1 ⇐ Gen.emit (.shr t1 2)
  let four ⇐ Gen.emit (.const 4)
  let t2 ⇐ Gen.emit (.add r four)
  let q2 ⇐ Gen.emit (.shr t2 3)
  let em1 ⇐ Gen.emit (.sub ee one)
  let f0 ⇐ Gen.emit (.shl em1 52)
  let o0 ⇐ Gen.emit (.add f0 q0)
  let f1 ⇐ Gen.emit (.shl ee 52)
  let o1 ⇐ Gen.emit (.add f1 q1)
  let ep1 ⇐ Gen.emit (.add ee one)
  let f2 ⇐ Gen.emit (.shl ep1 52)
  let o2 ⇐ Gen.emit (.add f2 q2)
  let s12 ⇐ Gen.emit (.sel lt2 o1 o2)
  let s ⇐ Gen.emit (.sel lt1 o0 s12)
  Gen.emit (.add s sw)

/-- A word given by its number. -/
private theorem bv64_eq {w : BitVec 64} {n : ℕ} (h : w.toNat = n % 2 ^ 64) : w = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat])

/-- The value of a word held as `BitVec.ofNat 64 n`. -/
private theorem has_nat {vs : List (BitVec 64)} {i n : ℕ} (h : Has vs i (BitVec.ofNat 64 n)) :
    (vs.getD i 0).toNat = n % 2 ^ 64 := by rw [h.2, BitVec.toNat_ofNat]

private theorem limb_val {vs : List (BitVec 64)} {l : List ℕ} {k : ℕ} (hl : Limbs vs l) (hk : k < l.length) :
    Has vs (l.getD k 0) (BitVec.ofNat 64 (lval vs l / 2 ^ (32 * k) % 2 ^ 32)) :=
  ⟨(limbs_has hl hk).1, bv64_eq (by
    rw [lval_limb hl hk]; exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (by norm_num))).symm)⟩

/-- Rewrite word arithmetic to numbers. -/
syntax "bvnat" : tactic
macro_rules
  | `(tactic| bvnat) => `(tactic| (simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow] at ⊢; omega))

/-- The word arithmetic of `bvnat`, without `omega`. -/
syntax "bvsimp" : tactic
macro_rules
  | `(tactic| bvsimp) => `(tactic| simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow] at ⊢)

/-- `ltu` of two numbers below `2^64`. -/
private theorem ltu_nat {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if a < b then 1 else 0) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split_ifs <;> rfl

/-- `sel` on a flag held as a number. -/
private theorem sel_nat {c : Prop} [Decidable c] {x y : BitVec 64} :
    (if 0 < (BitVec.ofNat 64 (if c then 1 else 0)).toNat then x else y) = if c then x else y := by
  by_cases hc : c <;> simp [hc]

private theorem tM_eq (N : ℕ) : tM N = N % 2 ^ 52 + (if tE N = 0 then 0 else 2 ^ 52) := by
  unfold tM; split_ifs <;> omega

private theorem tEE_eq (N : ℕ) : tEE N = if tE N = 0 then 1 else tE N := rfl

private theorem tK_eq (N : ℕ) : tK N = (if 2 ^ 54 ≤ tR N then 1 else 0) + (if 2 ^ 55 ≤ tR N then 1 else 0) := rfl

private theorem tR_lt (N : ℕ) : tM N * piC < 2 ^ 181 ∧ tR N < 2 ^ 56 := by
  have h1 := (tM_facts N).1
  have h2 := piC_hi
  have : tM N * piC < 2 ^ 53 * 2 ^ 128 := Nat.mul_lt_mul'' h1 h2
  refine ⟨by simpa using this, ?_⟩
  unfold tR
  exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; simpa using this)

private theorem mod32_div29 (x : ℕ) : x % 2 ^ 32 / 2 ^ 29 < 8 := by omega
private theorem mod32_lt (x : ℕ) : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

private theorem r_split (P : ℕ) (h : P < 2 ^ 181) :
    P / 2 ^ 96 % 2 ^ 32 / 2 ^ 29 + P / 2 ^ 128 % 2 ^ 32 * 8 + P / 2 ^ 160 % 2 ^ 32 * 2 ^ 35 = P / 2 ^ 125 := by
  omega

set_option maxHeartbeats 4000000 in
/-- **The word program computes `tinyWord`** on a word below `2^-60` in magnitude. -/
private theorem gTinyP_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb : ℕ} {X : BitVec 64}
    (hX : X.toNat % 2 ^ 63 < 963 * 2 ^ 52) :
    Spec ρ₀ (gTinyP xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64 (tinyWord X.toNat))) := by
  set N := X.toNat with hNdef
  have hN : N < 2 ^ 64 := X.isLt
  have hEd : tE N = N / 2 ^ 52 % 2048 := rfl
  have hM := tM_eq N
  have hEE := tEE_eq N
  have hM53 := (tM_facts N).1
  obtain ⟨hP, hR56⟩ := tR_lt N
  have hRd : tR N = tM N * piC / 2 ^ 125 := rfl
  unfold gTinyP
  refine Spec.start fun vs0 hx => ?_
  have hx' : Has vs0 xb (BitVec.ofNat 64 N) := by rw [hNdef, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hx
  refine Spec.emit_step (w := BitVec.ofNat 64 (N * 2)) (fun vs hv => bv64_eq (by
    rw [sem_shl (hx'.mono (by ext_tac)) 1]; bvnat)) fun xl vs1 e1 hxl => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (N % 2 ^ 63)) (fun vs hv => bv64_eq (by
    rw [sem_shr (hxl.mono (by ext_tac)) 1]; bvnat)) fun ax vs2 e2 hax => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (N / 2 ^ 63)) (fun vs hv => bv64_eq (by
    rw [sem_shr (hx'.mono (by ext_tac)) 63]; bvnat)) fun xs vs3 e3 hxs => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (N / 2 ^ 63 * 2 ^ 63)) (fun vs hv => bv64_eq (by
    rw [sem_shl (hxs.mono (by ext_tac)) 63]; bvnat)) fun sw vs4 e4 hsw => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tE N)) (fun vs hv => bv64_eq (by
    rw [sem_shr (hax.mono (by ext_tac)) 52]; bvnat)) fun e vs5 e5 he => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (N % 2 ^ 63 * 2 ^ 12)) (fun vs hv => bv64_eq (by
    rw [sem_shl (hax.mono (by ext_tac)) 12]; bvnat)) fun al vs6 e6 hal => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (N % 2 ^ 52)) (fun vs hv => bv64_eq (by
    rw [sem_shr (hal.mono (by ext_tac)) 12]; bvnat)) fun f vs7 e7 hf => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 1) (fun _ _ => rfl) fun one vs8 e8 hone => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 0) (fun _ _ => rfl) fun z vs9 e9 hz => ?_
  have hE2 : tE N < 2048 := by rw [hEd]; omega
  refine Spec.emit_step (w := BitVec.ofNat 64 (if tE N < 1 then 1 else 0)) (fun vs hv => by
    rw [sem_ltu (he.mono (by ext_tac)) (hone.mono (by ext_tac)), ltu_nat (by omega) (by omega)])
    fun isz vs10 e10 hisz => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 0x10000000000000) (fun _ _ => rfl) fun ch vs11 e11 hch => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if tE N = 0 then 0 else 2 ^ 52)) (fun vs hv => by
    rw [sem_sel (hisz.mono (by ext_tac)) (hz.mono (by ext_tac)) (hch.mono (by ext_tac)), sel_nat]
    split_ifs <;> first | rfl | omega) fun h vs12 e12 hh => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tM N)) (fun vs hv => bv64_eq (by
    rw [sem_add (hf.mono (by ext_tac)) (hh.mono (by ext_tac))]; bvnat)) fun m vs13 e13 hm => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tEE N)) (fun vs hv => by
    rw [sem_sel (hisz.mono (by ext_tac)) (hone.mono (by ext_tac)) (he.mono (by ext_tac)), sel_nat, hEE]
    split_ifs <;> first | rfl | omega) fun ee vs14 e14 hee => ?_
  have hEE1 : 1 ≤ tEE N := by rw [hEE]; split_ifs <;> omega
  have hEE2 : tEE N ≤ 962 := by rw [hEE]; split_ifs <;> omega
  refine Spec.emit_step (w := BitVec.ofNat 64 0xffffffff) (fun _ _ => rfl) fun mask vs15 e15 hmask => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tM N * 2 ^ 32 % 2 ^ 64)) (fun vs hv => bv64_eq (by
    rw [sem_shl (hm.mono (by ext_tac)) 32]; bvnat)) fun ml vs16 e16 hml => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tM N % 2 ^ 32)) (fun vs hv => bv64_eq (by
    rw [sem_shr (hml.mono (by ext_tac)) 32]; bvnat)) fun m0 vs17 e17 hm0 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tM N / 2 ^ 32)) (fun vs hv => bv64_eq (by
    rw [sem_shr (hm.mono (by ext_tac)) 32]; bvnat)) fun m1 vs18 e18 hm1 => ?_
  refine Spec.gen_step (constLimbs_spec ρ₀ piC 4) (fun _ _ => trivial)
    fun cl vs19 e19 ⟨hcl, hcl4, hclv⟩ => ?_
  have hml2 : Limbs vs19 [m0, m1] := by
    have h0 := hm0.mono (by ext_tac : Ext vs17 vs19)
    have h1 := hm1.mono (by ext_tac : Ext vs18 vs19)
    refine Limbs.cons.2 ⟨⟨h0.1, by rw [has_nat h0]; omega⟩, Limbs.cons.2 ⟨⟨h1.1, by rw [has_nat h1]; omega⟩, ?_⟩⟩
    simp [Limbs]
  have hmlv : lval vs19 [m0, m1] = tM N := by
    simp only [lval]
    rw [has_nat (hm0.mono (by ext_tac : Ext vs17 vs19)), has_nat (hm1.mono (by ext_tac : Ext vs18 vs19))]
    omega
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [m0, m1] cl (by simp [hcl4]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hml2.mono hv, hcl.mono (by ext_tac)⟩)
    fun p vs20 e20 ⟨hp, hp6, hpv⟩ => ?_
  have hPv : lval vs20 p = tM N * piC := by
    rw [hpv, lval_mono hml2 e20, hmlv, lval_mono hcl e20, hclv, Nat.mod_eq_of_lt piC_hi]
  set PP := tM N * piC with hPP
  have hpl : p.length = 6 := by rw [hp6, hcl4]; rfl
  have hp3 := limb_val hp (k := 3) (by omega)
  have hp4 := limb_val hp (k := 4) (by omega)
  have hp5 := limb_val hp (k := 5) (by omega)
  rw [hPv] at hp3 hp4 hp5
  norm_num only at hp3 hp4 hp5
  refine Spec.emit_step (w := BitVec.ofNat 64 (PP / 2 ^ 96 % 2 ^ 32 / 2 ^ 29)) (fun vs hv => bv64_eq (by
    rw [sem_shr (hp3.mono (by ext_tac)) 29]; bvnat)) fun a3 vs21 e21 ha3 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (PP / 2 ^ 128 % 2 ^ 32 * 8)) (fun vs hv => bv64_eq (by
    rw [sem_shl (hp4.mono (by ext_tac)) 3]; bvnat)) fun a4 vs22 e22 ha4 => ?_
  have h5 : PP / 2 ^ 160 % 2 ^ 32 < 2 ^ 21 := by
    have : PP / 2 ^ 160 < 2 ^ 21 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hP)
    exact lt_of_le_of_lt (Nat.mod_le _ _) this
  have hRs := r_split PP hP
  rw [← hRd] at hRs
  generalize hq3 : PP / 2 ^ 96 % 2 ^ 32 / 2 ^ 29 = q3 at ha3 hRs
  generalize hq4 : PP / 2 ^ 128 % 2 ^ 32 = q4 at ha4 hRs
  generalize hq5 : PP / 2 ^ 160 % 2 ^ 32 = q5 at hp5 h5 hRs
  have hq3' : q3 < 8 := by rw [← hq3]; exact mod32_div29 _
  have hq4' : q4 < 2 ^ 32 := by rw [← hq4]; exact mod32_lt _
  clear hq3 hq4 hq5 hp3 hp4 hP hPv hp hpv hml2 hmlv hcl hclv hp6 hpl hRd hPP hM hX hEd hEE
  refine Spec.emit_step (w := BitVec.ofNat 64 (q5 * 2 ^ 35)) (fun vs hv => bv64_eq (by
    rw [sem_shl (hp5.mono (by ext_tac)) 35]; bvnat)) fun a5 vs23 e23 ha5 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (q3 + q4 * 8)) (fun vs hv => bv64_eq (by
    rw [sem_add (ha3.mono (by ext_tac)) (ha4.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hq3' hq4'; omega)) fun r1 vs24 e24 hr1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tR N)) (fun vs hv => bv64_eq (by
    rw [sem_add (hr1.mono (by ext_tac)) (ha5.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hq3' hq4' h5 hRs; omega)) fun r vs25 e25 hr => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 0x40000000000000) (fun _ _ => rfl) fun c54 vs26 e26 hc54 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 0x80000000000000) (fun _ _ => rfl) fun c55 vs27 e27 hc55 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if tR N < 0x40000000000000 then 1 else 0)) (fun vs hv => by
    rw [sem_ltu (hr.mono (by ext_tac)) (hc54.mono (by ext_tac)), ltu_nat (by omega) (by norm_num)]) fun lt1 vs28 e28 hlt1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if tR N < 0x80000000000000 then 1 else 0)) (fun vs hv => by
    rw [sem_ltu (hr.mono (by ext_tac)) (hc55.mono (by ext_tac)), ltu_nat (by omega) (by norm_num)]) fun lt2 vs29 e29 hlt2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tR N + 1)) (fun vs hv => bv64_eq (by
    rw [sem_add (hr.mono (by ext_tac)) (hone.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hR56; omega)) fun t0 vs30 e30 ht0 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((tR N + 1) / 2)) (fun vs hv => bv64_eq (by
    rw [sem_shr (ht0.mono (by ext_tac)) 1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; clear * - hR56; omega)) fun q0 vs31 e31 hq0 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 2) (fun _ _ => rfl) fun two vs32 e32 htwo => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tR N + 2)) (fun vs hv => bv64_eq (by
    rw [sem_add (hr.mono (by ext_tac)) (htwo.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hR56; omega)) fun t1 vs33 e33 ht1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((tR N + 2) / 4)) (fun vs hv => bv64_eq (by
    rw [sem_shr (ht1.mono (by ext_tac)) 2, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; clear * - hR56; omega)) fun q1 vs34 e34 hq1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 4) (fun _ _ => rfl) fun four vs35 e35 hfour => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tR N + 4)) (fun vs hv => bv64_eq (by
    rw [sem_add (hr.mono (by ext_tac)) (hfour.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hR56; omega)) fun t2 vs36 e36 ht2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((tR N + 4) / 8)) (fun vs hv => bv64_eq (by
    rw [sem_shr (ht2.mono (by ext_tac)) 3, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; clear * - hR56; omega)) fun q2 vs37 e37 hq2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tEE N - 1)) (fun vs hv => bv64_eq (by
    rw [sem_sub (hee.mono (by ext_tac)) (hone.mono (by ext_tac)), BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hEE1 hEE2; omega)) fun em1 vs38 e38 hem1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((tEE N - 1) * 2 ^ 52)) (fun vs hv => bv64_eq (by
    rw [sem_shl (hem1.mono (by ext_tac)) 52, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; clear * - hEE1 hEE2; omega)) fun f0 vs39 e39 hf0 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((tEE N - 1) * 2 ^ 52 + (tR N + 1) / 2)) (fun vs hv => bv64_eq (by
    rw [sem_add (hf0.mono (by ext_tac)) (hq0.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hEE1 hEE2 hR56; omega)) fun o0 vs40 e40 ho0 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tEE N * 2 ^ 52)) (fun vs hv => bv64_eq (by
    rw [sem_shl (hee.mono (by ext_tac)) 52, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; clear * - hEE1 hEE2; omega)) fun f1 vs41 e41 hf1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tEE N * 2 ^ 52 + (tR N + 2) / 4)) (fun vs hv => bv64_eq (by
    rw [sem_add (hf1.mono (by ext_tac)) (hq1.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hEE1 hEE2 hR56; omega)) fun o1 vs42 e42 ho1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tEE N + 1)) (fun vs hv => bv64_eq (by
    rw [sem_add (hee.mono (by ext_tac)) (hone.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hEE1 hEE2; omega)) fun ep1 vs43 e43 hep1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((tEE N + 1) * 2 ^ 52)) (fun vs hv => bv64_eq (by
    rw [sem_shl (hep1.mono (by ext_tac)) 52, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; clear * - hEE1 hEE2; omega)) fun f2 vs44 e44 hf2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((tEE N + 1) * 2 ^ 52 + (tR N + 4) / 8)) (fun vs hv => bv64_eq (by
    rw [sem_add (hf2.mono (by ext_tac)) (hq2.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; clear * - hEE1 hEE2 hR56; omega)) fun o2 vs45 e45 ho2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if tR N < 0x80000000000000 then tEE N * 2 ^ 52 + (tR N + 2) / 4
      else (tEE N + 1) * 2 ^ 52 + (tR N + 4) / 8)) (fun vs hv => by
    rw [sem_sel (hlt2.mono (by ext_tac)) (ho1.mono (by ext_tac)) (ho2.mono (by ext_tac)), sel_nat]; split_ifs <;> rfl) fun s12 vs46 e46 hs12 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if tR N < 0x40000000000000 then (tEE N - 1) * 2 ^ 52 + (tR N + 1) / 2
      else if tR N < 0x80000000000000 then tEE N * 2 ^ 52 + (tR N + 2) / 4
      else (tEE N + 1) * 2 ^ 52 + (tR N + 4) / 8)) (fun vs hv => by
    rw [sem_sel (hlt1.mono (by ext_tac)) (ho0.mono (by ext_tac)) (hs12.mono (by ext_tac)), sel_nat]; split_ifs <;> rfl) fun s vs47 e47 hs => ?_
  have hK := tK_eq N
  have hS : N / 2 ^ 63 < 2 := by omega
  refine Spec.last (Spec.emit (w := BitVec.ofNat 64 (tinyWord N)) (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨bv64_eq (by
      rw [sem_add (hs.mono (by ext_tac)) (hsw.mono (by ext_tac)), BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold tinyWord
      rw [hK]
      clear * - hEE1 hEE2 hR56 hS
      split_ifs <;> norm_num only <;> omega), trivial⟩)
    fun _ _ _ h => h.1

private theorem tinyWord_lt {N : ℕ} (hN : N < 2 ^ 64) (hX : N % 2 ^ 63 < 963 * 2 ^ 52) : tinyWord N < 2 ^ 64 := by
  have hE : tE N ≤ 962 := by unfold tE; omega
  obtain ⟨-, hQ, hF, -⟩ := tiny_round hE
  unfold tinyWord
  omega

/-- The word program on the input word `inp 0`. -/
def gTinyPX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gTinyP x

/-- The word program as MathriIR, on the word on top of the context. -/
def tinyIRP (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gTinyPX 0).1 (gTinyPX 0).2

/-- **The word program in MathriIR** computes `tinyWord` on the word of `x` below `2^-60`. -/
private theorem tinyIRP_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {X : BitVec 64}
    (hw : ρ.word 0 = X) (hX : X.toNat % 2 ^ 63 < 963 * 2 ^ 52) :
    (tinyIRP Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (tinyWord X.toNat) := by
  have hS : Spec ρ gTinyPX (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (tinyWord X.toNat))) := by
    unfold gTinyPX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gTinyP_spec ρ hX) (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold tinyIRP
  generalize hG : gTinyPX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => r = ExecFloat.Binary.ofNatBits (tinyWord X.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tinyWord_lt X.isLt hX)]

set_option compiler.extract_closed false in
/-- The word program as the C function `c64_pix_tiny`, on the word on top of the context. -/
def tinyCallP (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "c64_pix_tiny" .cold (tinyIRP [.u64]) (.tcons (v# 0) .tnil)

theorem tinyCallP_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {X : BitVec 64}
    (hX : X.toNat % 2 ^ 63 < 963 * 2 ^ 52) :
    (tinyCallP Γ).evalP pool (.cons X ρ) = ExecFloat.Binary.ofNatBits (tinyWord X.toNat) := by
  rw [tinyCallP, call_top]
  exact tinyIRP_eval pool _ (word_cons_zero _ _) hX

end Mathri.Pi
