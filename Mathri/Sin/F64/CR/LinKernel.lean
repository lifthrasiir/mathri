/-
The accurate kernel of the correctly rounded binary64 `sin` as a straight-line word program,
proved to compute `Mathri.Sin.c64Ker`.

Fixed-point numbers `a / 2^224` with `a ≤ 2^224` sit in 8 limbs. The product is `gMul`, the
difference (never underflowing in the kernel) `gSub`, the Horner scheme `gHor`.
-/
module

public import Mathri.Sin.F64.CR.Lin
public import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.IR.Lin Mathri.Sin.F64.CR.AccTableData

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

variable {Γ₀ : List Ty}

/-! ## Fixed-point product and difference -/

/-- The body of `gMul`: the product of its arguments `0..7` and `8..15`, without its low 7 limbs,
cut to 8 limbs. -/
def gMulBody : Gen (List ℕ) := do
  let mask ⇐ Gen.noted
    "Fixed-point product floor(a*b/2^224) of numbers in 8 limbs of 32 bits: limbs 7..14 of the \
        full product."
    (Gen.emit (.const 0xffffffff))
  let p ⇐ mulLimbs mask (List.range 8) (List.range' 8 8)
  return (p.drop 7).take 8

private theorem gMulBody_spec :
    Spec (Γ₀ := []) .nil gMulBody
      (fun vs => vs.length = 16 ∧ Limbs vs (List.range 8) ∧ Limbs vs (List.range' 8 8) ∧
        lval vs (List.range 8) ≤ 2 ^ 224)
      (fun r vs => Limbs vs r ∧ r.length = 8 ∧
        lval vs r = c64Mul (lval vs (List.range 8)) (lval vs (List.range' 8 8))) := by
  unfold gMulBody
  refine Spec.start fun vs0 ⟨_, ha, hb, hal⟩ => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hm => ?_
  refine Spec.gen_step (mulLimbs_spec .nil (mask := mask) (List.range 8) (List.range' 8 8) (by simp))
    (fun vs hv => ⟨hm.mono hv, Limbs.mono ha (e1.trans hv), Limbs.mono hb (e1.trans hv)⟩)
    fun p vs3 e3 ⟨hp1, hp2, hp3⟩ => ?_
  refine Spec.ret fun vs hv => ?_
  have e03 : Ext vs0 vs3 := e1.trans e3
  have hbl : lval vs0 (List.range' 8 8) < 2 ^ 256 := by have := lval_lt hb; simpa using this
  refine ⟨Limbs.mono (Limbs.take (Limbs.drop hp1 7) 8) hv, by simp [hp2], ?_⟩
  rw [lval_mono (Limbs.take (Limbs.drop hp1 7) 8) hv, lval_take (Limbs.drop hp1 7), lval_drop hp1, hp3,
    lval_mono ha e03, lval_mono hb e03, lval_mono ha (e03.trans hv), lval_mono hb (e03.trans hv), c64Mul]
  refine Nat.mod_eq_of_lt ?_
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc lval vs0 (List.range 8) * lval vs0 (List.range' 8 8)
      ≤ 2 ^ 224 * lval vs0 (List.range' 8 8) := Nat.mul_le_mul_right _ hal
    _ < 2 ^ 224 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left hbl (by positivity)
    _ = 2 ^ (32 * 8) * 2 ^ (32 * 7) := by norm_num

/-- `c64Mul` on 8-limb operands, as a call of the C function `c64_mul` (`gMulBody`). It is always
inlined: out of line it loses its constant operands and makes the accurate path 60% slower. -/
def gMul (a b : List ℕ) : Gen (List ℕ) :=
  Gen.call "c64_mul" .hot 16 gMulBody (a ++ b)
    (params := ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7",
      "b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"])

private theorem gMul_spec (ρ₀ : Env Γ₀) (a b : List ℕ) (ha8 : a.length = 8) (hb8 : b.length = 8) :
    Spec ρ₀ (gMul a b) (fun vs => Limbs vs a ∧ Limbs vs b ∧ lval vs a ≤ 2 ^ 224)
      (fun r vs => Limbs vs r ∧ r.length = 8 ∧ lval vs r = c64Mul (lval vs a) (lval vs b)) := by
  unfold gMul
  -- the arguments' words, as the callee sees them
  have hA : ∀ vs : List (BitVec 64), lval ((a ++ b).map (vs.getD · 0)) (List.range 8) = lval vs a :=
    fun vs => lval_reidx (by simp [ha8]) fun k hk => by
      simp only [List.length_range] at hk
      have e : (List.range 8).getD k 0 = k := by
        rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range]
      rw [e, args_getD_left (by omega)]
  have hB : ∀ vs : List (BitVec 64), lval ((a ++ b).map (vs.getD · 0)) (List.range' 8 8) = lval vs b :=
    fun vs => lval_reidx (by simp [hb8]) fun k hk => by
      simp only [List.length_range'] at hk
      have e : (List.range' 8 8).getD k 0 = a.length + k := by
        rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range', ha8]; ring
      rw [e, args_getD_right (by omega)]
  have hLA : ∀ vs : List (BitVec 64), Limbs vs a → Limbs ((a ++ b).map (vs.getD · 0)) (List.range 8) :=
    fun vs h => Limbs.reidx (by simp [ha8]) h fun k hk => by
      simp only [List.length_range] at hk
      have e : (List.range 8).getD k 0 = k := by
        rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range]
      rw [e]
      exact ⟨by simp; omega, args_getD_left (by omega)⟩
  have hLB : ∀ vs : List (BitVec 64), Limbs vs b → Limbs ((a ++ b).map (vs.getD · 0)) (List.range' 8 8) :=
    fun vs h => Limbs.reidx (by simp [hb8]) h fun k hk => by
      simp only [List.length_range'] at hk
      have e : (List.range' 8 8).getD k 0 = a.length + k := by
        rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range', ha8]; ring
      rw [e]
      exact ⟨by simp; omega, args_getD_right (by omega)⟩
  refine Spec.intro fun vs0 ⟨ha, hb, hal⟩ => ?_
  refine Spec.conseq ((Spec.call (name := "c64_mul") gMulBody_spec (by simp [ha8, hb8])).frame
      (ext_stable vs0)) (fun vs h => ?_) (fun r vs h => ?_)
  · subst h
    refine ⟨⟨fun ix hix => ?_, by simp [ha8, hb8], hLA _ ha, hLB _ hb, by rw [hA]; exact hal⟩, [], by simp⟩
    rcases List.mem_append.1 hix with h | h
    · exact (ha ix h).1
    · exact (hb ix h).1
  · obtain ⟨⟨cw, ⟨us, rfl⟩, ⟨hq1, hq2, hq3⟩, hrl, hrk⟩, ⟨ws, rfl⟩⟩ := h
    have hw : ∀ ix ∈ List.range 8 ++ List.range' 8 8,
        ix < ((a ++ b).map ((vs0 ++ ws).getD · 0)).length := by
      intro ix hix; simp at hix ⊢; omega
    have hA' : lval ((a ++ b).map ((vs0 ++ ws).getD · 0) ++ us) (List.range 8) = lval (vs0 ++ ws) a := by
      rw [lval_ext (fun ix h => hw ix (List.mem_append_left _ h)), hA]
    have hB' : lval ((a ++ b).map ((vs0 ++ ws).getD · 0) ++ us) (List.range' 8 8) =
        lval (vs0 ++ ws) b := by
      rw [lval_ext (fun ix h => hw ix (List.mem_append_right _ h)), hB]
    refine ⟨Limbs.reidx (by rw [hrl]) hq1 hrk, by rw [hrl, hq2], ?_⟩
    rw [lval_reidx (by rw [hrl]) (fun k hk => (hrk k hk).2), hq3, hA', hB']

/-- `x - y` for `y ≤ x`, in as many limbs as `x`. -/
def gSub (mask one : ℕ) (x y : List ℕ) : Gen (List ℕ) := do
  let r ⇐ subLimbs mask one x y
  return r.take x.length

private theorem gSub_spec (ρ₀ : Env Γ₀) {mask one : ℕ} (x y : List ℕ) (hl : x.length = y.length) :
    Spec ρ₀ (gSub mask one x y)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs x ∧ Limbs vs y ∧ lval vs y ≤ lval vs x)
      (fun r vs => Limbs vs r ∧ r.length = x.length ∧ lval vs r = lval vs x - lval vs y) := by
  unfold gSub
  refine Spec.start fun vs0 ⟨hm, h1, hx, hy, hyx⟩ => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) x y hl)
    (fun vs hv => ⟨hm.mono hv, h1.mono hv, Limbs.mono hx hv, Limbs.mono hy hv⟩)
    fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.ret fun vs hv => ?_
  refine ⟨Limbs.mono (Limbs.take hr1 _) hv, by simp [hr2], ?_⟩
  have hxl := lval_lt hx
  rw [lval_mono (Limbs.take hr1 _) hv, lval_take hr1, lval_mono hx (e1.trans hv), lval_mono hy (e1.trans hv)]
  rw [lval_mono hx e1, lval_mono hy e1] at hr3
  rw [show lval vs1 r = (lval vs0 x - lval vs0 y) + 2 ^ (32 * x.length) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-! ## Horner -/

/-- Coefficients for `gHor`: at most `2^224`, nonincreasing. -/
def c64Desc : List ℕ → Bool
  | [] => true
  | [c] => decide (c ≤ 2 ^ 224)
  | c :: c' :: cs => decide (c ≤ 2 ^ 224) && decide (c' ≤ c) && c64Desc (c' :: cs)

private theorem c64Hor_le (z c : ℕ) (cs : List ℕ) : c64Hor z (c :: cs) ≤ c := by
  cases cs with
  | nil => exact le_refl _
  | cons _ _ => exact Nat.sub_le _ _

private theorem c64CC_desc : c64Desc c64CC = true := by decide +kernel
private theorem c64CS_desc : c64Desc c64CS = true := by decide +kernel

/-- `c64Hor z cs`: `z` in 8 limbs, the coefficients as constants. -/
def gHor (mask one : ℕ) (z : List ℕ) : List ℕ → Gen (List ℕ)
  | [] => constLimbs 0 8
  | [c] => constLimbs c 8
  | c :: c' :: cs => do
      let h ⇐ Gen.noted
        "Horner step in z, alternating signs: c - z*(value of the later coefficients)."
        (gHor mask one z (c' :: cs))
      let m ⇐ gMul z h
      let k ⇐ constLimbs c 8
      gSub mask one k m

theorem gHor_spec (ρ₀ : Env Γ₀) {mask one : ℕ} (z : List ℕ) (hz8 : z.length = 8) :
    ∀ (cs : List ℕ), c64Desc cs = true →
      Spec ρ₀ (gHor mask one z cs)
        (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs z ∧ lval vs z ≤ 2 ^ 224)
        (fun r vs => Limbs vs r ∧ r.length = 8 ∧ lval vs r = c64Hor (lval vs z) cs)
  | [], _ => by
      unfold gHor
      refine Spec.conseq (constLimbs_spec ρ₀ 0 8) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3]; rfl⟩
  | [c], hd => by
      unfold gHor
      simp only [c64Desc, decide_eq_true_eq] at hd
      refine Spec.conseq (constLimbs_spec ρ₀ c 8) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3, c64Hor, Nat.mod_eq_of_lt (by omega)]⟩
  | c :: c' :: cs, hd => by
      unfold gHor
      simp only [c64Desc, Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨⟨hc, hc'⟩, hd'⟩ := hd
      refine Spec.start fun vs0 ⟨hm, h1, hzl, hzv⟩ => ?_
      refine Spec.gen_step (gHor_spec ρ₀ z hz8 (c' :: cs) hd')
        (fun vs hv => ⟨hm.mono hv, h1.mono hv, Limbs.mono hzl hv, by rwa [lval_mono hzl hv]⟩)
        fun h vs1 e1 ⟨hh1, hh2, hh3⟩ => ?_
      refine Spec.gen_step (gMul_spec ρ₀ z h hz8 hh2)
        (fun vs hv => ⟨Limbs.mono hzl (by ext_tac),
          Limbs.mono hh1 hv, by rwa [lval_mono hzl (by ext_tac)]⟩)
        fun m vs2 e2 ⟨hm1, hm2, hm3⟩ => ?_
      refine Spec.gen_step (constLimbs_spec ρ₀ c 8) (fun _ _ => trivial)
        fun k vs3 e3 ⟨hk1, hk2, hk3⟩ => ?_
      have hhv : lval vs1 h ≤ c' := by rw [hh3, lval_mono hzl e1]; exact c64Hor_le _ _ _
      have hmv : lval vs2 m ≤ c' := by
        rw [hm3, lval_mono hh1 e2]
        exact le_trans (c64Mul_le_right (by rw [lval_mono hzl (e1.trans e2)]; exact hzv)) hhv
      have hkv : lval vs3 k = c := by rw [hk3, Nat.mod_eq_of_lt (by norm_num; omega)]
      refine Spec.last (gSub_spec ρ₀ (mask := mask) (one := one) k m (by rw [hk2, hm2]))
        (fun vs hv => ⟨hm.mono (by ext_tac), h1.mono (by ext_tac), Limbs.mono hk1 hv,
          Limbs.mono hm1 (by ext_tac), by rw [lval_mono hk1 hv, lval_mono hm1 (by ext_tac), hkv]; omega⟩)
        fun r vs hv ⟨hr1, hr2, hr3⟩ => ⟨hr1, by rw [hr2, hk2], ?_⟩
      rw [hr3, lval_mono hk1 hv, hkv, lval_mono hm1 (by ext_tac), hm3,
        lval_mono hh1 e2, hh3, lval_mono hzl (by ext_tac : Ext vs0 vs1), lval_mono hzl (by ext_tac : Ext vs0 vs2),
        lval_mono hzl (by ext_tac : Ext vs0 vs)]
      rfl

private theorem c64Hor_le224 (z : ℕ) : ∀ cs : List ℕ, c64Desc cs = true → c64Hor z cs ≤ 2 ^ 224
  | [], _ => by simp [c64Hor]
  | [c], h => by simpa [c64Desc, c64Hor] using h
  | c :: c' :: cs, h => by
      simp only [c64Desc, Bool.and_eq_true, decide_eq_true_eq] at h
      exact le_trans (c64Hor_le _ _ _) h.1.1

/-! ## The table -/

/-- The table `c64T` as one number, 8 limbs an entry. -/
def c64TN : ℕ := ((List.range 65).map fun i => c64T.getD i 0 * 2 ^ (256 * i)).sum

/-- The limbs of `c64TN`, padded to 1024 words (the emitter wants tables of a power-of-two length):
the table the program reads. -/
def c64TL : List (BitVec 64) := digitTab c64TN 1024

private theorem c64TN_ok : (List.range 65).all (fun i => c64TN / 2 ^ (256 * i) % 2 ^ 256 == c64T.getD i 0 &&
    decide (c64T.getD i 0 ≤ 2 ^ 224)) = true := by decide +kernel

private theorem c64TL_entry {i : ℕ} (hi : i ≤ 64) :
    wsVal c64TL (8 * i) 8 = c64T.getD i 0 ∧ c64T.getD i 0 ≤ 2 ^ 224 := by
  have h := List.all_eq_true.1 c64TN_ok i (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨?_, h.2⟩
  rw [c64TL, wsVal_digitTab (by omega), ← h.1]
  congr 2; ring_nf

private theorem c64PI_le : c64PI ≤ 2 ^ 224 := by decide +kernel

/-- The sign word of the kernel: `s₀ xor (¬same ∧ ¬(b ≤ a))`. -/
private theorem c64_sign_word {α : Type} (p q q' r : Prop) [Decidable p] [Decidable q] [Decidable q'] [Decidable r]
    (hq' : q' ↔ ¬q) (A B C : α) :
    BitVec.ofNat 64 (if r then 1 else 0) ^^^ ((BitVec.ofNat 64 (if p then 1 else 0) ^^^ 1) &&&
      (BitVec.ofNat 64 (if q then 1 else 0) ^^^ 1)) =
    if (if p then (A, decide r) else if q' then (B, !decide r) else (C, decide r)).2 then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr, hq']

/-! ## The kernel program -/

/-- The kernel: from the word of `j`, a word that is `0` for a negative reduced argument and `1`
otherwise, and the 7 limbs of `f`, the 8 limbs of the magnitude and a word that is `1` for a
negative result. -/
def gKer (j bit : ℕ) (f : List ℕ) : Gen (List ℕ × ℕ) := do
  let mask ⇐ Gen.noted
    "Fixed-point kernel, scale 2^224: the magnitude and sign of sin(j*pi/128 + phi*pi/128), from \
        j < 256, the sign of phi (bit = 0 if negative) and f = |phi|*2^224."
    (Gen.emit (.const 0xffffffff))
  let zr ⇐ Gen.emit (.const 0)
  let one ⇐ Gen.emit (.const 1)
  let pi ⇐ Gen.noted "\nr = f*pi/128 = |rho|, where rho = phi*pi/128; z = r^2." (constLimbs c64PI 8)
  let r ⇐ gMul (f ++ [zr]) pi
  let z ⇐ gMul r r
  let hc ⇐ Gen.noted "\nu = z*(1/2! - z/4! + ...) = 1 - cos r." (gHor mask one z c64CC)
  let u ⇐ gMul z hc
  let hs ⇐ Gen.noted
    "\nsr = r - r*v = sin r, with v = z*(1/3! - z/5! + ...)."
    (gHor mask one z c64CS)
  let v ⇐ gMul z hs
  let rv ⇐ gMul r v
  let sr ⇐ gSub mask one r rv
  let c127 ⇐ Gen.noted
    "\njj = j mod 128. The table has sin(i*pi/128) for i = 0..64: take the entries iS and iC for \
        |sin| and |cos| of jj*pi/128, mirrored when jj > 64 (gt)."
    (Gen.emit (.const 127))
  let jj ⇐ Gen.emit (.and j c127)
  let c64 ⇐ Gen.emit (.const 64)
  let c128 ⇐ Gen.emit (.const 128)
  let gt ⇐ Gen.emit (.ltu c64 jj)
  let d1 ⇐ Gen.emit (.sub c128 jj)
  let iS ⇐ Gen.emit (.sel gt d1 jj)
  let a1 ⇐ Gen.emit (.sub c64 jj)
  let b1 ⇐ Gen.emit (.sub jj c64)
  let iC ⇐ Gen.emit (.sel gt b1 a1)
  let bS ⇐ Gen.emit (.shl iS 3)
  let bC ⇐ Gen.emit (.shl iC 3)
  let S ⇐ Gen.noted "Each entry has 8 limbs." (tabLimbs "" c64TL bS 0 8)
  let C ⇐ tabLimbs "" c64TL bC 0 8
  let su ⇐ Gen.noted "\nAddition formula: a = S - S*u = S*cos r and b = C*sin r." (gMul S u)
  let a ⇐ gSub mask one S su
  let b ⇐ gMul C sr
  let sum ⇐ Gen.noted
    "The magnitude is a + b or |a - b|, by the signs of rho and cos: compute all, then select."
    (addRow mask none a b)
  let dab ⇐ subLimbs mask one a b
  let dba ⇐ subLimbs mask one b a
  let same ⇐ Gen.emit (.xor bit gt)
  let diff ⇐ selLimbs (dab.getD 8 0) (dab.take 8) (dba.take 8)
  let N ⇐ selLimbs same (sum.take 8) diff
  let s0 ⇐ Gen.noted
    "\nSign: negative for j >= 128, flipped when the difference a - b is negative."
    (Gen.emit (.shr j 7))
  let ns ⇐ Gen.emit (.xor same one)
  let ng ⇐ Gen.emit (.xor (dab.getD 8 0) one)
  let fl ⇐ Gen.emit (.and ns ng)
  let sg ⇐ Gen.emit (.xor s0 fl)
  return (N, sg)

theorem gKer_spec (ρ₀ : Env Γ₀) {j bit : ℕ} {f : List ℕ} {J : BitVec 64} {neg : Bool}
    (hJ : J.toNat < 256) (hf7 : f.length = 7) :
    Spec ρ₀ (gKer j bit f)
      (fun vs => Has vs j J ∧ Has vs bit (if neg then 0 else 1) ∧ Limbs vs f ∧ lval vs f < 2 ^ 224)
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 8 ∧
        lval vs o.1 = (c64Ker J.toNat neg (lval vs f)).1 ∧
        Has vs o.2 (if (c64Ker J.toNat neg (lval vs f)).2 then 1 else 0)) := by
  unfold gKer
  refine Spec.start fun vs0 ⟨hj, hbit, hf, hfv⟩ => ?_
  set F := lval vs0 f with hF
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hmask => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs2 e2 hzr => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs3 e3 hone => ?_
  refine Spec.gen_step (constLimbs_spec ρ₀ c64PI 8) (fun _ _ => trivial)
    fun pi vs4 e4 ⟨hpi1, hpi2, hpi3⟩ => ?_
  have vpi : lval vs4 pi = c64PI := by rw [hpi3, Nat.mod_eq_of_lt (lt_of_le_of_lt c64PI_le (by norm_num))]
  have hf8 : Limbs vs4 (f ++ [zr]) :=
    Limbs.append (Limbs.mono hf (by ext_tac)) (Limbs.of_has (hzr.mono (by ext_tac)) (by simp))
  have vf8 : lval vs4 (f ++ [zr]) = F := by
    have hz4 := (hzr.mono (by ext_tac : Ext vs2 vs4)).2
    simp only [lval_append, lval_mono hf (by ext_tac : Ext vs0 vs4), lval, hz4]
    simp [hF]
  refine Spec.gen_step (gMul_spec ρ₀ (f ++ [zr]) pi (by simp [hf7]) hpi2)
    (fun vs hv => ⟨Limbs.mono hf8 hv, Limbs.mono hpi1 hv,
      by rw [lval_mono hf8 hv, vf8]; omega⟩)
    fun r vs5 e5 ⟨hr1, hr2, hr3⟩ => ?_
  rw [lval_mono hf8 e5, vf8, lval_mono hpi1 e5, vpi] at hr3
  have hrb : lval vs5 r ≤ 2 ^ 224 := by rw [hr3]; exact le_trans (c64Mul_le_left c64PI_le) (by omega)
  set Rv := c64Mul F c64PI with hRv
  refine Spec.gen_step (gMul_spec ρ₀ r r hr2 hr2)
    (fun vs hv => ⟨Limbs.mono hr1 hv, Limbs.mono hr1 hv,
      by rw [lval_mono hr1 hv]; exact hrb⟩)
    fun z vs6 e6 ⟨hz1, hz2, hz3⟩ => ?_
  rw [lval_mono hr1 e6, hr3] at hz3
  set Zv := c64Mul Rv Rv with hZv
  have hzb : lval vs6 z ≤ 2 ^ 224 := by rw [hz3]; exact le_trans (c64Mul_le_left (by omega)) (by omega)
  refine Spec.gen_step (gHor_spec ρ₀ (mask := mask) (one := one) z hz2 c64CC c64CC_desc)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hz1 hv,
      by rw [lval_mono hz1 hv]; exact hzb⟩)
    fun hc vs7 e7 ⟨hc1, hc2, hc3⟩ => ?_
  rw [lval_mono hz1 e7, hz3] at hc3
  refine Spec.gen_step (gMul_spec ρ₀ z hc hz2 hc2)
    (fun vs hv => ⟨Limbs.mono hz1 (by ext_tac),
      Limbs.mono hc1 hv, by rw [lval_mono hz1 (by ext_tac)]; exact hzb⟩)
    fun u vs8 e8 ⟨hu1, hu2, hu3⟩ => ?_
  rw [lval_mono hz1 (by ext_tac), hz3, lval_mono hc1 e8, hc3] at hu3
  set Uv := c64Mul Zv (c64Hor Zv c64CC) with hUv
  have hub : lval vs8 u ≤ 2 ^ 224 := by
    rw [hu3]; exact le_trans (c64Mul_le_right (by omega)) (c64Hor_le224 _ _ c64CC_desc)
  refine Spec.gen_step (gHor_spec ρ₀ (mask := mask) (one := one) z hz2 c64CS c64CS_desc)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac),
      Limbs.mono hz1 (by ext_tac), by rw [lval_mono hz1 (by ext_tac)]; exact hzb⟩)
    fun hs vs9 e9 ⟨hs1, hs2, hs3⟩ => ?_
  rw [lval_mono hz1 (by ext_tac), hz3] at hs3
  refine Spec.gen_step (gMul_spec ρ₀ z hs hz2 hs2)
    (fun vs hv => ⟨Limbs.mono hz1 (by ext_tac),
      Limbs.mono hs1 hv, by rw [lval_mono hz1 (by ext_tac)]; exact hzb⟩)
    fun v vs10 e10 ⟨hv1, hv2, hv3⟩ => ?_
  rw [lval_mono hz1 (by ext_tac), hz3, lval_mono hs1 e10, hs3] at hv3
  set Vv := c64Mul Zv (c64Hor Zv c64CS) with hVv
  have hvb : lval vs10 v ≤ 2 ^ 224 := by
    rw [hv3]; exact le_trans (c64Mul_le_right (by omega)) (c64Hor_le224 _ _ c64CS_desc)
  refine Spec.gen_step (gMul_spec ρ₀ r v hr2 hv2)
    (fun vs hv => ⟨Limbs.mono hr1 (by ext_tac),
      Limbs.mono hv1 hv, by rw [lval_mono hr1 (by ext_tac)]; exact hrb⟩)
    fun rv vs11 e11 ⟨hrv1, hrv2, hrv3⟩ => ?_
  rw [lval_mono hr1 (by ext_tac), hr3, lval_mono hv1 e11, hv3] at hrv3
  refine Spec.gen_step (gSub_spec ρ₀ (mask := mask) (one := one) r rv (by rw [hr2, hrv2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hr1 (by ext_tac),
      Limbs.mono hrv1 hv, by
        rw [lval_mono hr1 (by ext_tac), hr3, lval_mono hrv1 hv, hrv3]
        exact c64Mul_le_left (by rw [← hv3]; exact hvb)⟩)
    fun sr vs12 e12 ⟨hsr1, hsr2, hsr3⟩ => ?_
  rw [lval_mono hr1 (by ext_tac), hr3, lval_mono hrv1 e12, hrv3] at hsr3
  set SRv := Rv - c64Mul Rv Vv with hSRv
  have hsrb : lval vs12 sr ≤ 2 ^ 224 := by rw [hsr3]; exact le_trans (Nat.sub_le _ _) (by omega)
  -- the table indices
  set JJ := J.toNat % 128 with hJJ
  set IS := if JJ ≤ 64 then JJ else 128 - JJ with hIS
  set IC := if JJ ≤ 64 then 64 - JJ else JJ - 64 with hIC
  have hISb : IS ≤ 64 := by rw [hIS]; split_ifs <;> omega
  have hICb : IC ≤ 64 := by rw [hIC]; split_ifs <;> omega
  refine Spec.emit_step (w := 127) (fun _ _ => rfl) fun c127 vs13 e13 hc127 => ?_
  refine Spec.emit_step (w := J &&& 127)
    (fun vs hv => sem_and (hj.mono (by ext_tac)) (hc127.mono (by ext_tac))) fun jj vs14 e14 hjj => ?_
  have vjj : (J &&& 127).toNat = JJ := bv_and_mask J 7 (by norm_num)
  refine Spec.emit_step (w := 64) (fun _ _ => rfl) fun c64 vs15 e15 hc64 => ?_
  refine Spec.emit_step (w := 128) (fun _ _ => rfl) fun c128 vs16 e16 hc128 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if 64 < JJ then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hc64.mono (by ext_tac)) (hjj.mono (by ext_tac)), vjj,
        show (64 : BitVec 64).toNat = 64 from rfl]
      by_cases h : 64 < JJ <;> simp [h]) fun gt vs17 e17 hgt => ?_
  have vgt : 0 < (BitVec.ofNat 64 (if 64 < JJ then 1 else 0)).toNat ↔ 64 < JJ := by
    split_ifs with h <;> simp [h]
  refine Spec.emit_step (w := 128 - (J &&& 127))
    (fun vs hv => sem_sub (hc128.mono (by ext_tac)) (hjj.mono (by ext_tac))) fun d1 vs18 e18 hd1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 IS)
    (fun vs hv => by
      rw [sem_sel (hgt.mono (by ext_tac)) (hd1.mono (by ext_tac)) (hjj.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      have hjb : JJ < 128 := Nat.mod_lt _ (by norm_num)
      by_cases h : 64 < JJ
      · rw [ite_t (vgt.2 h), BitVec.toNat_sub_of_le (by rw [BitVec.le_def, vjj]; simp; omega), vjj,
          BitVec.toNat_ofNat, hIS, ite_f (by omega)]
        simp; omega
      · rw [ite_f (mt vgt.1 h), vjj, BitVec.toNat_ofNat, hIS, ite_t (by omega)]
        omega) fun iS vs19 e19 hiS => ?_
  refine Spec.emit_step (w := 64 - (J &&& 127))
    (fun vs hv => sem_sub (hc64.mono (by ext_tac)) (hjj.mono (by ext_tac))) fun a1 vs20 e20 ha1 => ?_
  refine Spec.emit_step (w := (J &&& 127) - 64)
    (fun vs hv => sem_sub (hjj.mono (by ext_tac)) (hc64.mono (by ext_tac))) fun b1 vs21 e21 hb1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 IC)
    (fun vs hv => by
      rw [sem_sel (hgt.mono (by ext_tac)) (hb1.mono (by ext_tac)) (ha1.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      have hjb : JJ < 128 := Nat.mod_lt _ (by norm_num)
      by_cases h : 64 < JJ
      · rw [ite_t (vgt.2 h), BitVec.toNat_sub_of_le (by rw [BitVec.le_def, vjj]; simp; omega), vjj,
          BitVec.toNat_ofNat, hIC, ite_f (by omega)]
        simp; omega
      · rw [ite_f (mt vgt.1 h), BitVec.toNat_sub_of_le (by rw [BitVec.le_def, vjj]; simp; omega), vjj,
          BitVec.toNat_ofNat, hIC, ite_t (by omega)]
        simp; omega) fun iC vs22 e22 hiC => ?_
  have vsh : ∀ I : ℕ, I ≤ 64 → BitVec.ofNat 64 I <<< 3 = BitVec.ofNat 64 (8 * I) := fun I hI => by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (a := I) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    ring
  refine Spec.emit_step (w := BitVec.ofNat 64 (8 * IS))
    (fun vs hv => by rw [sem_shl (hiS.mono (by ext_tac)), vsh _ hISb]) fun bS vs23 e23 hbS => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (8 * IC))
    (fun vs hv => by rw [sem_shl (hiC.mono (by ext_tac)), vsh _ hICb]) fun bC vs24 e24 hbC => ?_
  have hTL : c64TL.length = 1024 := by simp [c64TL, digitTab]
  have vS8 : (BitVec.ofNat 64 (8 * IS)).toNat = 8 * IS := by rw [BitVec.toNat_ofNat]; omega
  have vC8 : (BitVec.ofNat 64 (8 * IC)).toNat = 8 * IC := by rw [BitVec.toNat_ofNat]; omega
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := c64TL) (base := bS) (b := BitVec.ofNat 64 (8 * IS))
    digitTab_lt 0 8 (by rw [vS8, hTL]; omega) (by rw [hTL]; norm_num))
    (fun vs hv => hbS.mono (by ext_tac)) fun S vs25 e25 ⟨hS1, hS2, hS3⟩ => ?_
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := c64TL) (base := bC) (b := BitVec.ofNat 64 (8 * IC))
    digitTab_lt 0 8 (by rw [vC8, hTL]; omega) (by rw [hTL]; norm_num))
    (fun vs hv => hbC.mono (by ext_tac)) fun C vs26 e26 ⟨hC1, hC2, hC3⟩ => ?_
  rw [vS8, Nat.add_zero, (c64TL_entry hISb).1] at hS3
  rw [vC8, Nat.add_zero, (c64TL_entry hICb).1] at hC3
  set Sv := c64T.getD IS 0 with hSv
  set Cv := c64T.getD IC 0 with hCv
  have hSb : Sv ≤ 2 ^ 224 := (c64TL_entry hISb).2
  have hCb : Cv ≤ 2 ^ 224 := (c64TL_entry hICb).2
  -- `a = S - S·u`, `b = C·sr`
  refine Spec.gen_step (gMul_spec ρ₀ S u hS2 hu2)
    (fun vs hv => ⟨Limbs.mono hS1 (by ext_tac),
      Limbs.mono hu1 (by ext_tac), by rw [lval_mono hS1 (by ext_tac), hS3]; exact hSb⟩)
    fun su vs27 e27 ⟨hsu1, hsu2, hsu3⟩ => ?_
  rw [lval_mono hS1 (by ext_tac), hS3, lval_mono hu1 (by ext_tac), hu3] at hsu3
  refine Spec.gen_step (gSub_spec ρ₀ (mask := mask) (one := one) S su (by rw [hS2, hsu2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hS1 (by ext_tac),
      Limbs.mono hsu1 hv, by
        rw [lval_mono hS1 (by ext_tac), hS3, lval_mono hsu1 hv, hsu3]
        exact c64Mul_le_left (by rw [← hu3]; exact hub)⟩)
    fun a vs28 e28 ⟨ha1, ha2, ha3⟩ => ?_
  rw [lval_mono hS1 (by ext_tac), hS3, lval_mono hsu1 e28, hsu3] at ha3
  set Av := Sv - c64Mul Sv Uv with hAv
  refine Spec.gen_step (gMul_spec ρ₀ C sr hC2 (by rw [hsr2, hr2]))
    (fun vs hv => ⟨Limbs.mono hC1 (by ext_tac),
      Limbs.mono hsr1 (by ext_tac), by rw [lval_mono hC1 (by ext_tac), hC3]; exact hCb⟩)
    fun b vs29 e29 ⟨hb1, hb2, hb3⟩ => ?_
  rw [lval_mono hC1 (by ext_tac), hC3, lval_mono hsr1 (by ext_tac), hsr3] at hb3
  set Bv := c64Mul Cv SRv with hBv
  have hAb : Av ≤ 2 ^ 224 := le_trans (Nat.sub_le _ _) hSb
  have hBb : Bv ≤ 2 ^ 224 := le_trans (c64Mul_le_left (by rw [← hsr3]; exact hsrb)) hCb
  have va : ∀ vs, Ext vs28 vs → lval vs a = Av := fun vs hv => by rw [lval_mono ha1 hv, ha3]
  have vb : ∀ vs, Ext vs29 vs → lval vs b = Bv := fun vs hv => by rw [lval_mono hb1 hv, hb3]
  -- the sum and both differences
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) a b (by rw [ha2, hb2, hS2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono ha1 (by ext_tac), Limbs.mono hb1 hv⟩)
    fun sum vs30 e30 ⟨hsm1, hsm2, hsm3⟩ => ?_
  rw [va _ (by ext_tac), vb _ (by ext_tac), show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hsm3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) a b (by rw [ha2, hb2, hS2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono ha1 (by ext_tac),
      Limbs.mono hb1 (by ext_tac)⟩)
    fun dab vs31 e31 ⟨hdab1, hdab2, hdab3⟩ => ?_
  rw [va _ (by ext_tac), vb _ (by ext_tac), ha2, hS2] at hdab3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) b a (by rw [ha2, hb2, hS2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hb1 (by ext_tac),
      Limbs.mono ha1 (by ext_tac)⟩)
    fun dba vs32 e32 ⟨hdba1, hdba2, hdba3⟩ => ?_
  rw [va _ (by ext_tac), vb _ (by ext_tac), hb2] at hdba3
  have hl8 : a.length = 8 := by rw [ha2, hS2]
  have hbl8 : b.length = 8 := hb2
  rw [hl8] at hdab2
  rw [hbl8] at hdba2
  rw [hl8] at hsm2
  norm_num only at hdab3 hdba3
  -- the comparison word: the top limb of `a - b + 2^256`
  have hge := limbs_has hdab1 (k := 8) (by omega)
  set GW := vs31.getD (dab.getD 8 0) 0 with hGW
  have vGW : GW = BitVec.ofNat 64 (if Bv ≤ Av then 1 else 0) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [hGW, lval_limb hdab1 (by omega), BitVec.toNat_ofNat]
    by_cases h : Bv ≤ Av
    · rw [ite_t h, show lval vs31 dab = (Av - Bv) + 2 ^ 256 by omega, Nat.add_div_right _ (by positivity),
        Nat.div_eq_of_lt (by omega)]; norm_num
    · rw [ite_f h, Nat.div_eq_of_lt (by omega)]; norm_num
  rw [vGW] at hge
  refine Spec.emit_step (w := BitVec.ofNat 64 (if neg = decide (64 < JJ) then 1 else 0))
    (fun vs hv => by
      rw [sem_xor (hbit.mono (by ext_tac)) (hgt.mono (by ext_tac))]
      cases neg <;> by_cases h : 64 < JJ <;> simp [h]) fun same vs33 e33 hsame => ?_
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := dab.getD 8 0) (w := BitVec.ofNat 64 (if Bv ≤ Av then 1 else 0))
    (dab.take 8) (dba.take 8) (by simp [hdab2, hdba2]))
    (fun vs hv => ⟨hge.mono (by ext_tac), Limbs.mono (Limbs.take hdab1 8) (by ext_tac),
      Limbs.mono (Limbs.take hdba1 8) (by ext_tac)⟩)
    fun diff vs34 e34 ⟨hdf1, hdf2, hdf3⟩ => ?_
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := same) (w := BitVec.ofNat 64 (if neg = decide (64 < JJ) then 1 else 0))
    (sum.take 8) diff (by simp [hsm2, hdf2, hdab2]))
    (fun vs hv => ⟨hsame.mono (by ext_tac), Limbs.mono (Limbs.take hsm1 8) (by ext_tac), Limbs.mono hdf1 hv⟩)
    fun N vs35 e35 ⟨hN1, hN2, hN3⟩ => ?_
  refine Spec.emit_step (w := J >>> 7) (fun vs hv => sem_shr (hj.mono (by ext_tac)) 7)
    fun s0 vs36 e36 hs0 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if neg = decide (64 < JJ) then 1 else 0) ^^^ 1)
    (fun vs hv => sem_xor (hsame.mono (by ext_tac)) (hone.mono (by ext_tac))) fun ns vs37 e37 hns => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if Bv ≤ Av then 1 else 0) ^^^ 1)
    (fun vs hv => sem_xor (hge.mono (by ext_tac)) (hone.mono (by ext_tac))) fun ng vs38 e38 hng => ?_
  refine Spec.emit_step (w := (BitVec.ofNat 64 (if neg = decide (64 < JJ) then 1 else 0) ^^^ 1) &&&
      (BitVec.ofNat 64 (if Bv ≤ Av then 1 else 0) ^^^ 1))
    (fun vs hv => sem_and (hns.mono (by ext_tac)) (hng.mono (by ext_tac))) fun fl vs39 e39 hfl => ?_
  refine Spec.emit_step (w := (J >>> 7) ^^^ ((BitVec.ofNat 64 (if neg = decide (64 < JJ) then 1 else 0) ^^^ 1) &&&
      (BitVec.ofNat 64 (if Bv ≤ Av then 1 else 0) ^^^ 1)))
    (fun vs hv => sem_xor (hs0.mono (by ext_tac)) (hfl.mono (by ext_tac))) fun sg vs40 e40 hsg => ?_
  refine Spec.ret fun vs hv => ?_
  -- the model
  have hK : c64Ker J.toNat neg F = if neg = decide (64 < JJ) then (Av + Bv, decide (128 ≤ J.toNat))
      else if Av < Bv then (Bv - Av, !decide (128 ≤ J.toNat)) else (Av - Bv, decide (128 ≤ J.toNat)) := rfl
  have vJ7 : J >>> 7 = BitVec.ofNat 64 (if 128 ≤ J.toNat then 1 else 0) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [bv_shr, BitVec.toNat_ofNat]
    split_ifs <;> omega
  rw [lval_mono hf (by ext_tac), ← hF, hK]
  refine ⟨Limbs.mono hN1 (by ext_tac), by rw [hN2]; simp [hsm2], ?_, ?_⟩
  · rw [lval_mono hN1 (by ext_tac), hN3, lval_mono hdf1 e35, hdf3, lval_mono (Limbs.take hsm1 8) (by ext_tac), lval_take hsm1, hsm3,
      lval_mono (Limbs.take hdab1 8) (by ext_tac), lval_take hdab1,
      lval_mono (Limbs.take hdba1 8) (by ext_tac), lval_take hdba1, show 32 * 8 = 256 from rfl]
    by_cases hs : neg = decide (64 < JJ)
    · rw [ite_t (by rw [ite_t hs]; norm_num), ite_t hs, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_f (by rw [ite_f hs]; norm_num), ite_f hs]
      by_cases hab : Av < Bv
      · rw [ite_f (by rw [ite_f (by omega)]; norm_num), ite_t hab,
          show lval vs32 dba = (Bv - Av) + 2 ^ 256 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_t (by rw [ite_t (by omega)]; norm_num), ite_f hab,
          show lval vs31 dab = (Av - Bv) + 2 ^ 256 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (le_trans (Nat.sub_le _ _) hAb) (by norm_num))]
  · have h := hsg.mono hv
    refine ⟨h.1, h.2.trans ?_⟩
    rw [vJ7]
    exact c64_sign_word _ _ _ _ Nat.not_le.symm _ _ _

end Mathri.Sin
