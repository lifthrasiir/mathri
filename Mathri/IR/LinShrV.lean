/-
A variable shift of a long integer: `⌊A/2^s⌋` for the limbs `A` and a word `s < 2^9` (`gShrV`).

Four stages move whole limbs, by `8`, `4`, `2` and `1` limbs (`s ≥ 256`, `128`, `64`, `32`), each
a `selLimbs` between the list and the list shifted, on the bit of `s`; then `shrWin` shifts by
`s mod 32` bits. The result has as many limbs as `A` (the high ones zero).
-/
module

public import Mathri.IR.LinLimb
public import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.IR.Lin

open Mathri.IR

variable {Γ₀ : List Ty}

/-- `A` shifted right by `2^i` limbs when bit `5 + i` of the word `s` is set: limbs `zr` (the word
`0`) fill the top. -/
def gShrLimbsIf (s zr : ℕ) (i : ℕ) (A : List ℕ) : Gen (List ℕ) := do
  let c ⇐ Gen.emit (.const (ow (2 ^ (5 + i))))
  let b ⇐ Gen.emit (.and s c)
  selLimbs b (A.drop (2 ^ i) ++ List.replicate (min (2 ^ i) A.length) zr) A

/-- **The variable shift**: `⌊A/2^s⌋` in `A.length` limbs, for the word `s < 2^9`. -/
def gShrV (mask s : ℕ) (A : List ℕ) : Gen (List ℕ) := do
  let zr ⇐ Gen.emit (.const 0)
  let A3 ⇐ gShrLimbsIf s zr 3 A
  let A2 ⇐ gShrLimbsIf s zr 2 A3
  let A1 ⇐ gShrLimbsIf s zr 1 A2
  let A0 ⇐ gShrLimbsIf s zr 0 A1
  let c31 ⇐ Gen.emit (.const (ow 31))
  let r ⇐ Gen.emit (.and s c31)
  shrWin mask r (A0 ++ [zr])

private theorem gShrLimbsIf_spec (ρ₀ : Env Γ₀) {s zr i : ℕ} {S : BitVec 64} (hi : i ≤ 3)
    (A : List ℕ) :
    Spec ρ₀ (gShrLimbsIf s zr i A) (fun vs => Has vs s S ∧ Has vs zr 0 ∧ Limbs vs A)
      (fun o vs => Limbs vs o ∧ o.length = A.length ∧
        lval vs o = lval vs A / 2 ^ (32 * (2 ^ i * (S.toNat / 2 ^ (5 + i) % 2)))) := by
  unfold gShrLimbsIf
  refine Spec.start fun vs0 ⟨hs, hz, hA⟩ => ?_
  refine Spec.emit_step (w := ow (2 ^ (5 + i))) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := S &&& ow (2 ^ (5 + i)))
    (fun vs e => sem_and (hs.mono (by ext_tac)) (hc.mono e)) fun b vs2 e2 hb => ?_
  have hpow : 2 ^ (5 + i) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbv : (S &&& ow (2 ^ (5 + i))).toNat = S.toNat / 2 ^ (5 + i) % 2 * 2 ^ (5 + i) := by
    rw [BitVec.toNat_and, show (ow (2 ^ (5 + i))).toNat = 2 ^ (5 + i) by
      rw [ow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpow], Nat.and_two_pow, Nat.toNat_testBit]
  have hAv : Limbs vs2 A := hA.mono (by ext_tac)
  have hzv : Has vs2 zr 0 := hz.mono (by ext_tac)
  have hrep : Limbs vs2 (List.replicate (min (2 ^ i) A.length) zr) := by
    intro ix hix
    rw [List.eq_of_mem_replicate hix]
    exact ⟨hzv.1, by rw [hzv.2]; decide⟩
  have hz0 : ∀ n, lval vs2 (List.replicate n zr) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, lval, ih, hzv.2]; rfl
  refine Spec.last (selLimbs_spec ρ₀ (w := S &&& ow (2 ^ (5 + i))) _ A
    (by simp; omega)) (fun vs e => ⟨hb.mono e, ((hAv.drop _).append hrep).mono e, hAv.mono e⟩)
    fun o vs e ⟨h1, h2, h3⟩ => ?_
  have hlA : lval vs A = lval vs2 A := lval_mono hAv e
  refine ⟨h1, by rw [h2]; simp; omega, ?_⟩
  have hlS : lval vs (A.drop (2 ^ i) ++ List.replicate (min (2 ^ i) A.length) zr)
      = lval vs2 A / 2 ^ (32 * 2 ^ i) := by
    rw [lval_mono ((hAv.drop _).append hrep) e, lval_append, hz0, Nat.mul_zero, Nat.add_zero,
      lval_drop hAv]
  rw [h3, hbv, hlS, hlA]
  rcases Nat.mod_two_eq_zero_or_one (S.toNat / 2 ^ (5 + i)) with h | h <;> rw [h]
  · simp
  · rw [ite_eq_left (by positivity), Nat.mul_one]

/-- **The variable shift as a word program.** -/
theorem gShrV_spec (ρ₀ : Env Γ₀) {mask s : ℕ} {S : BitVec 64} (hS : S.toNat < 2 ^ 9) (A : List ℕ) :
    Spec ρ₀ (gShrV mask s A) (fun vs => Has vs mask 0xffffffff ∧ Has vs s S ∧ Limbs vs A)
      (fun o vs => Limbs vs o ∧ o.length = A.length ∧ lval vs o = lval vs A / 2 ^ S.toNat) := by
  unfold gShrV
  refine Spec.start fun vs0 ⟨hm, hs, hA⟩ => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs1 e1 hz => ?_
  refine Spec.gen_step (gShrLimbsIf_spec ρ₀ (S := S) (show 3 ≤ 3 by norm_num) A)
    (fun vs e => ⟨hs.mono (by ext_tac), hz.mono e, hA.mono (by ext_tac)⟩)
    fun A3 vs2 e2 ⟨h3l, h3n, h3v⟩ => ?_
  refine Spec.gen_step (gShrLimbsIf_spec ρ₀ (S := S) (show 2 ≤ 3 by norm_num) A3)
    (fun vs e => ⟨hs.mono (by ext_tac), hz.mono (by ext_tac), h3l.mono e⟩)
    fun A2 vs3 e3 ⟨h2l, h2n, h2v⟩ => ?_
  refine Spec.gen_step (gShrLimbsIf_spec ρ₀ (S := S) (show 1 ≤ 3 by norm_num) A2)
    (fun vs e => ⟨hs.mono (by ext_tac), hz.mono (by ext_tac), h2l.mono e⟩)
    fun A1 vs4 e4 ⟨h1l, h1n, h1v⟩ => ?_
  refine Spec.gen_step (gShrLimbsIf_spec ρ₀ (S := S) (show 0 ≤ 3 by norm_num) A1)
    (fun vs e => ⟨hs.mono (by ext_tac), hz.mono (by ext_tac), h1l.mono e⟩)
    fun A0 vs5 e5 ⟨h0l, h0n, h0v⟩ => ?_
  refine Spec.emit_step (w := ow 31) (fun _ _ => rfl) fun c31 vs6 e6 hc => ?_
  refine Spec.emit_step (w := S &&& ow 31)
    (fun vs e => sem_and (hs.mono (by ext_tac)) (hc.mono e)) fun r vs7 e7 hr => ?_
  have hR : (S &&& ow 31).toNat = S.toNat % 32 := by
    rw [BitVec.toNat_and, show (ow 31).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hz7 : Has vs7 zr 0 := hz.mono (by ext_tac)
  have h07 : Limbs vs7 A0 := h0l.mono (by ext_tac)
  have hzl : Limbs vs7 [zr] := Limbs.of_has hz7 (by decide)
  have hv : lval vs7 A0 = lval vs0 A / 2 ^ (32 * (S.toNat / 32)) := by
    have hdiv : ∀ x a b : ℕ, x / 2 ^ (32 * a) / 2 ^ (32 * b) = x / 2 ^ (32 * (a + b)) := by
      intro x a b
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add]
    rw [lval_mono h0l (show Ext vs5 vs7 by ext_tac), h0v,
      lval_mono h1l (show Ext vs4 vs5 by ext_tac), h1v,
      lval_mono h2l (show Ext vs3 vs4 by ext_tac), h2v,
      lval_mono h3l (show Ext vs2 vs3 by ext_tac), h3v,
      lval_mono hA (show Ext vs0 vs2 by ext_tac), hdiv, hdiv, hdiv]
    congr 3
    omega
  have hlen : (A0 ++ [zr]).length - 1 = A.length := by
    rw [List.length_append, h0n, h1n, h2n, h3n]; simp
  refine Spec.last (shrWin_spec ρ₀ (K := S &&& ow 31) hR (by omega) (A0 ++ [zr]))
    (fun vs e => ⟨hm.mono (by ext_tac), hr.mono e, (h07.append hzl).mono e⟩)
    fun o vs e ⟨ho1, ho2, ho3⟩ => ?_
  have hA0z : lval vs (A0 ++ [zr]) = lval vs7 A0 := by
    rw [lval_mono (h07.append hzl) e, lval_append,
      show lval vs7 [zr] = 0 by simp only [lval, hz7.2]; rfl, Nat.mul_zero, Nat.add_zero]
  have hA' : lval vs A = lval vs0 A := lval_mono hA (by ext_tac)
  refine ⟨ho1, by rw [ho2, hlen], ?_⟩
  rw [ho3, hlen, hA0z, hA', hv, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 32 * (S.toNat / 32) + S.toNat % 32 = S.toNat from Nat.div_add_mod _ _]
  refine Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ?_)
  exact lval_lt hA

end Mathri.IR.Lin
