/-
Long-integer generators over 32-bit limbs (`Mathri.IR.LinGen`), with their triples.

* `macRow`: `acc + w·b + c`, one row of a schoolbook product (`t = a + w·b + c < 2^64`);
* `mulAcc`: `acc + a·b`, row by row.
-/
import Mathri.IR.LinGen

namespace Mathri.IR.Lin

open Mathri.IR

variable {Γ₀ : List Ty}

/-- `acc + w·b + c` over limbs: the words of `acc` and `b` pair up (`acc` as long as `b`); one
more limb for the last carry. `mask` holds `2^32 - 1`. -/
def macRow (mask w : ℕ) : ℕ → List ℕ → List ℕ → Gen (List ℕ)
  | c, a0 :: acc, b0 :: b => do
      let t1 ← Gen.emit (.mul w b0)
      let t2 ← Gen.emit (.add t1 a0)
      let t3 ← Gen.emit (.add t2 c)
      let l ← Gen.emit (.and t3 mask)
      let c' ← Gen.emit (.shr t3 32)
      let r ← macRow mask w c' acc b
      return l :: r
  | c, _, _ => return [c]

theorem limb_step {a w b c : ℕ} (ha : a < 2 ^ 32) (hw : w < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) :
    w * b + a + c < 2 ^ 64 := by
  have : w * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem macRow_spec (ρ₀ : Env Γ₀) {mask w : ℕ} :
    ∀ (c : ℕ) (acc b : List ℕ), acc.length = b.length →
      Spec ρ₀ (macRow mask w c acc b)
        (fun vs => Has vs mask 0xffffffff ∧ w < vs.length ∧ wv vs w < 2 ^ 32 ∧ Limbs vs [c] ∧
          Limbs vs acc ∧ Limbs vs b)
        (fun r vs => Limbs vs r ∧ r.length = b.length + 1 ∧
          lval vs r = lval vs acc + wv vs w * lval vs b + wv vs c)
  | c, a0 :: acc, b0 :: b, hl => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      unfold macRow
      refine Spec.intro fun vs0 ⟨hm, hw, hw2, hc, ha, hb⟩ => ?_
      obtain ⟨⟨hc0, hc1⟩, -⟩ := Limbs.cons.1 hc
      obtain ⟨⟨ha0, ha1⟩, ha'⟩ := Limbs.cons.1 ha
      obtain ⟨⟨hb0, hb1⟩, hb'⟩ := Limbs.cons.1 hb
      simp only [wv] at hw2
      have hT := limb_step ha1 hw2 hb1 hc1
      set W := vs0.getD w 0
      set A := vs0.getD a0 0
      set B := vs0.getD b0 0
      set C := vs0.getD c 0
      set T := W * B + A + C with hTdef
      have vT : T.toNat = W.toNat * B.toNat + A.toNat + C.toNat := by
        simp only [hTdef, BitVec.toNat_add, BitVec.toNat_mul]
        rw [Nat.mod_eq_of_lt (a := W.toNat * B.toNat) (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have vL : (T &&& 0xffffffff).toNat = T.toNat % 2 ^ 32 := by
        rw [BitVec.toNat_and, show (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have vH : (T >>> 32).toNat = T.toNat / 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have st0 := ext_stable vs0
      refine Spec.conseq (P := fun vs => ∃ us, vs = vs0 ++ us) ?_ (fun vs h => ⟨[], by simp [h]⟩)
        (fun _ _ h => h)
      refine Spec.emit_bind_has (w := W * B) st0
        (fun vs hv => sem_mul (Has.of_ext hw hv) (Has.of_ext hb0 hv)) fun t1 => ?_
      have st1 := has_stable st0 t1 (W * B)
      refine Spec.emit_bind_has (w := W * B + A) st1
        (fun vs hv => sem_add hv.2 (Has.of_ext ha0 hv.1)) fun t2 => ?_
      have st2 := has_stable st1 t2 (W * B + A)
      refine Spec.emit_bind_has (w := T) st2
        (fun vs hv => sem_add hv.2 (Has.of_ext hc0 hv.1.1)) fun t3 => ?_
      have st3 := has_stable st2 t3 T
      have hmask : ∀ vs, (∃ us, vs = vs0 ++ us) → Has vs mask 0xffffffff := fun vs ⟨us, h⟩ => by
        rw [h]; exact hm.ext us
      refine Spec.emit_bind_has (w := T &&& 0xffffffff) st3
        (fun vs hv => sem_and hv.2 (hmask vs hv.1.1.1)) fun l => ?_
      have st4 := has_stable st3 l (T &&& 0xffffffff)
      refine Spec.emit_bind_has (w := T >>> 32) st4 (fun vs hv => sem_shr hv.1.2 32) fun c' => ?_
      have st5 := has_stable st4 c' (T >>> 32)
      refine Spec.bind ((macRow_spec ρ₀ c' acc b hl).frame st5 |>.conseq ?_ (fun _ _ h => h)) ?_
      · intro vs hP5
        refine ⟨?_, hP5⟩
        obtain ⟨⟨⟨⟨⟨hv, -⟩, -⟩, -⟩, -⟩, hc'⟩ := hP5
        obtain ⟨us, rfl⟩ := hv
        refine ⟨hm.ext us, by rw [List.length_append]; omega, ?_, ?_, ha'.ext us, hb'.ext us⟩
        · simp only [wv]; rw [List.getD_append _ _ _ _ hw]; exact hw2
        · refine Limbs.cons.2 ⟨⟨hc'.1, ?_⟩, by simp [Limbs]⟩
          rw [hc'.2, vH]; omega
      · intro r
        refine Spec.pure fun vs hq => ?_
        obtain ⟨⟨hr1, hr2, hr3⟩, ⟨⟨⟨⟨⟨hv, -⟩, -⟩, -⟩, hl'⟩, hc'⟩⟩ := hq
        obtain ⟨us, rfl⟩ := hv
        refine ⟨Limbs.cons.2 ⟨⟨hl'.1, ?_⟩, hr1⟩, by simp [hr2], ?_⟩
        · rw [hl'.2, vL]; omega
        · simp only [lval, hr3, wv]
          rw [hl'.2, hc'.2, vL, vH, List.getD_append _ _ _ _ hw, List.getD_append _ _ _ _ ha0,
            List.getD_append _ _ _ _ hb0, List.getD_append _ _ _ _ hc0,
            lval_ext (fun ix h => (ha' ix h).1), lval_ext (fun ix h => (hb' ix h).1)]
          have := Nat.mod_add_div T.toNat (2 ^ 32)
          rw [vT] at this ⊢
          change _ = A.toNat + _ + W.toNat * (B.toNat + _) + C.toNat
          nlinarith
  | c, [], b, hl => by
      have hb : b = [] := List.eq_nil_of_length_eq_zero hl.symm
      subst hb
      unfold macRow
      exact Spec.pure fun vs ⟨_, _, _, hc, _, _⟩ => ⟨hc, rfl, by simp [lval, wv]⟩
  | c, _ :: _, [], hl => by simp at hl

/-- `acc + a·b` over limbs, row by row (`acc` as long as `b`): `a.length + b.length` limbs. `mask`
holds `2^32 - 1` and `zr` holds `0`. -/
def mulAcc (mask zr : ℕ) : List ℕ → List ℕ → List ℕ → Gen (List ℕ)
  | acc, [], _ => return acc
  | acc, a0 :: a, b => do
      let r ← macRow mask a0 zr acc b
      let rest ← mulAcc mask zr r.tail a b
      return r.headD 0 :: rest

theorem Limbs.of_ext {vs0 vs : List (BitVec 64)} {a : List ℕ} (h : Limbs vs0 a)
    (he : ∃ us, vs = vs0 ++ us) : Limbs vs a := by
  obtain ⟨us, rfl⟩ := he; exact h.ext us

theorem lval_of_ext {vs0 vs : List (BitVec 64)} {a : List ℕ} (h : Limbs vs0 a)
    (he : ∃ us, vs = vs0 ++ us) : lval vs a = lval vs0 a := by
  obtain ⟨us, rfl⟩ := he; exact lval_ext (fun ix hix => (h ix hix).1) us

theorem wv_of_ext {vs0 vs : List (BitVec 64)} {i : ℕ} (h : i < vs0.length)
    (he : ∃ us, vs = vs0 ++ us) : wv vs i = wv vs0 i := by
  obtain ⟨us, rfl⟩ := he; exact wv_append_left h us

theorem mulAcc_spec (ρ₀ : Env Γ₀) {mask zr : ℕ} :
    ∀ (acc a b : List ℕ), acc.length = b.length →
      Spec ρ₀ (mulAcc mask zr acc a b)
        (fun vs => Has vs mask 0xffffffff ∧ Has vs zr 0 ∧ Limbs vs acc ∧ Limbs vs a ∧ Limbs vs b)
        (fun r vs => Limbs vs r ∧ r.length = a.length + b.length ∧
          lval vs r = lval vs acc + lval vs a * lval vs b)
  | acc, [], b, hl => by
      unfold mulAcc
      exact Spec.pure fun vs ⟨_, _, hacc, _, _⟩ => ⟨hacc, by simp [hl], by simp [lval]⟩
  | acc, a0 :: a, b, hl => by
      unfold mulAcc
      refine Spec.intro fun vs0 ⟨hm, hz, hacc, ha, hb⟩ => ?_
      obtain ⟨⟨ha0, ha1⟩, ha'⟩ := Limbs.cons.1 ha
      have hz' : Limbs vs0 [zr] := fun ix hix => by
        simp only [List.mem_singleton] at hix; subst hix
        exact ⟨hz.1, by rw [hz.2]; simp⟩
      refine Spec.bind ((macRow_spec ρ₀ (mask := mask) (w := a0) zr acc b hl).frame (ext_stable vs0)
        |>.conseq ?_ (fun _ _ h => h)) ?_
      · intro vs hv; subst hv
        exact ⟨⟨hm, ha0, ha1, hz', hacc, hb⟩, [], by simp⟩
      · intro r
        refine Spec.intro fun vs1 ⟨⟨hr, hrl, hrv⟩, he1⟩ => ?_
        obtain ⟨r0, rt, rfl⟩ : ∃ r0 rt, r = r0 :: rt := by
          cases r with
          | nil => simp at hrl
          | cons r0 rt => exact ⟨_, _, rfl⟩
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hrl
        obtain ⟨⟨hr00, hr01⟩, hrt⟩ := Limbs.cons.1 hr
        refine Spec.bind ((mulAcc_spec ρ₀ rt a b hrl).frame (ext_stable vs1)
          |>.conseq ?_ (fun _ _ h => h)) ?_
        · intro vs hv; subst hv
          obtain ⟨us, rfl⟩ := he1
          exact ⟨⟨hm.ext us, hz.ext us, hrt, ha'.ext us, hb.ext us⟩, [], by simp⟩
        · intro rest
          refine Spec.pure fun vs ⟨⟨hres, hresl, hresv⟩, he2⟩ => ?_
          have he02 : ∃ us, vs = vs0 ++ us := by
            obtain ⟨u1, rfl⟩ := he1; obtain ⟨u2, rfl⟩ := he2; exact ⟨u1 ++ u2, by simp⟩
          simp only [List.headD_cons]
          refine ⟨Limbs.cons.2 ⟨⟨?_, ?_⟩, hres⟩, by simp [hresl]; omega, ?_⟩
          · obtain ⟨u2, rfl⟩ := he2; rw [List.length_append]; omega
          · rw [show (vs.getD r0 0).toNat = wv vs r0 from rfl, wv_of_ext hr00 he2]; exact hr01
          · simp only [lval] at hrv ⊢
            obtain ⟨u1, rfl⟩ := he1
            have hacc1 := hacc.ext u1
            have ha1' := ha'.ext u1
            have hb1 := hb.ext u1
            have e1 : (vs.getD r0 0).toNat = ((vs0 ++ u1).getD r0 0).toNat := wv_of_ext hr00 he2
            have e2 : (vs.getD a0 0).toNat = ((vs0 ++ u1).getD a0 0).toNat :=
              wv_of_ext (by rw [List.length_append]; omega) he2
            have hz1 : wv (vs0 ++ u1) zr = 0 := by
              rw [wv_append_left hz.1]; simp only [wv]; rw [hz.2]; rfl
            rw [hresv, e1, e2, lval_of_ext hrt he2, lval_of_ext hacc1 he2, lval_of_ext ha1' he2,
              lval_of_ext hb1 he2]
            simp only [wv] at hrv hz1
            rw [hz1] at hrv
            nlinarith [hrv]
