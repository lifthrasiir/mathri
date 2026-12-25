/-
Sums and products of long integers over 32-bit limbs, with short dependency chains.

* `addRow`: `x + y + c`; the limbs add up independently (`addPairs`), then one carry chain
  (`carryAll`). `subLimbs` is `x + ~y + 1`.
* `mulLimbs`: the product, computed in 64-bit words (`Mathri.IR.LinWords`) by a C function for each
  shape, which the programs share: inlined, the products were most of their code.

Nothing adds a zero.
-/
module

public import Mathri.IR.LinWords

@[expose] public section

namespace Mathri.IR.Lin

open Mathri.IR

variable {Γ₀ : List Ty}

/-! ## Sums of long integers -/

/-- `t + c`, no instruction when `c` is absent. -/
def addO (t : ℕ) : Option ℕ → Gen ℕ
  | none => pure t
  | some c => Gen.emit (.add t c)

/-- `t + c`, then the rest. -/
private theorem Spec.addO_step {ρ₀ : Env Γ₀} {t : ℕ} {c : Option ℕ} {T C : BitVec 64} {β : Type}
    {f : ℕ → Gen β} {vsk : List (BitVec 64)} {R : β → List (BitVec 64) → Prop}
    (ht : Has vsk t T) (hc : OHas vsk c C)
    (h : ∀ n vs1, Ext vsk vs1 → Has vs1 n (T + C) → Spec ρ₀ (f n) (Ext vs1) R) :
    Spec ρ₀ (addO t c >>= f) (Ext vsk) R := by
  cases c with
  | none =>
      simp only [OHas] at hc
      subst hc
      refine Spec.bind (Q := fun n vs => n = t ∧ Ext vsk vs) (Spec.pure fun vs hv => ⟨rfl, hv⟩)
        fun n => Spec.intro fun vs ⟨hn, hv⟩ => ?_
      subst hn
      refine (h n vs hv (by rw [show T + 0 = T by simp]; exact ht.mono hv)).conseq
        (fun vs' h' => by subst h'; exact Ext.refl _) (fun _ _ h => h)
  | some c =>
      exact Spec.emit_step (fun vs hv => sem_add (ht.mono hv) (Has.mono hc hv)) h

/-- `xᵢ + yᵢ`, limb by limb, without carries. -/
def addPairs : List ℕ → List ℕ → Gen (List ℕ)
  | x :: xs, y :: ys => do
      let s ← Gen.emit (.add x y)
      let r ← addPairs xs ys
      return s :: r
  | _, _ => pure []

private theorem addPairs_spec (ρ₀ : Env Γ₀) : ∀ (x y : List ℕ), x.length = y.length →
    Spec ρ₀ (addPairs x y) (fun vs => Limbs vs x ∧ Limbs vs y)
      (fun r vs => r.length = x.length ∧ (∀ s ∈ r, s < vs.length ∧ wv vs s < 2 ^ 62) ∧
        lval vs r = lval vs x + lval vs y)
  | [], [], _ => by
      unfold addPairs; exact Spec.pure fun vs _ => ⟨rfl, by simp, by simp [lval]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, hl => by
      unfold addPairs
      refine Spec.start fun vs0 ⟨hx, hy⟩ => ?_
      obtain ⟨⟨hx0, hx1⟩, hxs⟩ := Limbs.cons.1 hx
      obtain ⟨⟨hy0, hy1⟩, hys⟩ := Limbs.cons.1 hy
      have hX : Has vs0 x (vs0.getD x 0) := ⟨hx0, rfl⟩
      have hY : Has vs0 y (vs0.getD y 0) := ⟨hy0, rfl⟩
      refine Spec.emit_step (w := vs0.getD x 0 + vs0.getD y 0)
        (fun vs hv => sem_add (hX.mono hv) (hY.mono hv)) fun s vs1 e1 hs => ?_
      refine Spec.gen_step (addPairs_spec ρ₀ xs ys (by simpa using hl))
        (fun vs hv => ⟨Limbs.mono hxs (by ext_tac), Limbs.mono hys (by ext_tac)⟩)
        fun r vs2 e2 ⟨hr1, hr2, hr3⟩ => ?_
      refine Spec.ret fun vs hv => ?_
      have hs' := hs.mono (e2.trans hv)
      have hsum : (vs0.getD x 0 + vs0.getD y 0).toNat = (vs0.getD x 0).toNat + (vs0.getD y 0).toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by simp [hr1], fun z hz => ?_, ?_⟩
      · simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨hs'.1, by simp only [wv]; rw [hs'.2, hsum]; omega⟩
        · obtain ⟨h1, h2⟩ := hr2 z hz
          obtain ⟨us, rfl⟩ := hv.dest
          refine ⟨by simp; omega, ?_⟩
          simp only [wv] at h2 ⊢; rw [List.getD_append _ _ _ _ h1]; exact h2
      · have hrv : lval vs r = lval vs2 r := by
          obtain ⟨us, rfl⟩ := hv.dest; exact lval_ext (fun z hz => (hr2 z hz).1) us
        simp only [lval]
        rw [hrv, hr3, lval_mono hxs (by ext_tac : Ext vs0 vs2), lval_mono hys (by ext_tac : Ext vs0 vs2),
          lval_mono hxs (by ext_tac : Ext vs0 vs), lval_mono hys (by ext_tac : Ext vs0 vs)]
        rw [hs'.2, hsum, (hX.mono (by ext_tac : Ext vs0 vs)).2, (hY.mono (by ext_tac : Ext vs0 vs)).2]
        ring

/-- The columns `s₀, s₁, …` plus the carry `c` in limbs, all split: one limb more than columns, the
last being the final carry. -/
def carryAll (mask : ℕ) : Option ℕ → List ℕ → Gen (List ℕ)
  | c, s :: ss => do
      let t ← addO s c
      let l ← Gen.emit (.and t mask)
      let c' ← Gen.emit (.shr t 32)
      let r ← carryAll mask (some c') ss
      return l :: r
  | none, [] => do
      let z ← Gen.emit (.const 0)
      return [z]
  | some c, [] => pure [c]

private theorem carryAll_spec (ρ₀ : Env Γ₀) {mask : ℕ} : ∀ (ss : List ℕ) (c : Option ℕ) (C : BitVec 64),
    C.toNat < 2 ^ 32 →
    Spec ρ₀ (carryAll mask c ss)
      (fun vs => Has vs mask 0xffffffff ∧ OHas vs c C ∧ ∀ x ∈ ss, x < vs.length ∧ wv vs x < 2 ^ 62)
      (fun r vs => Limbs vs r ∧ r.length = ss.length + 1 ∧ lval vs r = lval vs ss + C.toNat)
  | [], none, C, _ => by
      unfold carryAll
      refine Spec.start fun vs0 ⟨_, hc, _⟩ => ?_
      simp only [OHas] at hc
      subst hc
      refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun z vs1 e1 hz => Spec.ret fun vs hv => ?_
      have hz' := hz.mono hv
      exact ⟨Limbs.of_has hz' (by simp), rfl, by simp only [lval]; rw [hz'.2]; rfl⟩
  | [], some c, C, hC => by
      unfold carryAll
      exact Spec.pure fun vs ⟨_, hc, _⟩ =>
        ⟨Limbs.of_has hc hC, rfl, by simp only [lval]; rw [(show Has vs c C from hc).2]; simp⟩
  | s :: ss, c, C, hC => by
      unfold carryAll
      refine Spec.start fun vs0 ⟨hm, hc, hs⟩ => ?_
      obtain ⟨hs0, hs1⟩ := hs s (by simp)
      simp only [wv] at hs1
      have hS : Has vs0 s (vs0.getD s 0) := ⟨hs0, rfl⟩
      set S := vs0.getD s 0
      have hT : (S + C).toNat = S.toNat + C.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine Spec.addO_step hS hc fun t vs1 e1 ht => ?_
      refine Spec.emit_step (w := (S + C) &&& 0xffffffff)
        (fun vs hv => sem_and (ht.mono hv) (hm.mono (e1.trans hv))) fun l vs2 e2 hl => ?_
      refine Spec.emit_step (w := (S + C) >>> 32) (fun vs hv => sem_shr (ht.mono (e2.trans hv)) 32)
        fun c' vs3 e3 hc' => ?_
      have vH : ((S + C) >>> 32).toNat = (S.toNat + C.toNat) / 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hT]
      have vL : ((S + C) &&& 0xffffffff).toNat = (S.toNat + C.toNat) % 2 ^ 32 := by
        rw [BitVec.toNat_and, show (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, hT]
      refine Spec.gen_step (carryAll_spec ρ₀ ss (some c') ((S + C) >>> 32)
          (by rw [vH]; exact Nat.div_lt_of_lt_mul (by omega)))
        (fun vs hv => ⟨hm.mono (by ext_tac), hc'.mono hv, fun x hx => by
          obtain ⟨h1, h2⟩ := hs x (by simp [hx])
          obtain ⟨us, rfl⟩ := (show Ext vs0 vs by ext_tac).dest
          refine ⟨by simp; omega, ?_⟩
          simp only [wv] at h2 ⊢; rw [List.getD_append _ _ _ _ h1]; exact h2⟩)
        fun r vs4 e4 ⟨hr1, hr2, hr3⟩ => ?_
      refine Spec.ret fun vs hv => ?_
      have hl' := hl.mono (e3.trans (e4.trans hv))
      refine ⟨Limbs.cons.2 ⟨⟨hl'.1, by rw [hl'.2, vL]; omega⟩, Limbs.mono hr1 hv⟩, by simp [hr2], ?_⟩
      have hsv : ∀ x ∈ ss, x < vs0.length := fun x hx => (hs x (by simp [hx])).1
      have hsl : lval vs ss = lval vs0 ss := by
        obtain ⟨us, rfl⟩ := (show Ext vs0 vs by ext_tac).dest; exact lval_ext hsv us
      have hsl4 : lval vs4 ss = lval vs0 ss := by
        obtain ⟨us, rfl⟩ := (show Ext vs0 vs4 by ext_tac).dest; exact lval_ext hsv us
      conv_lhs => rw [lval]
      rw [lval_mono hr1 hv, hr3, hsl4, hl'.2, vL, vH]
      conv_rhs => rw [lval]
      rw [hsl, (hS.mono (show Ext vs0 vs by ext_tac)).2]
      have := Nat.mod_add_div (S.toNat + C.toNat) (2 ^ 32)
      omega

/-- `x + y + c` for `k`-limb `x, y` and an optional carry word `c < 2^32`, in `k + 1` limbs: the
limbs add up independently, then one carry chain. -/
def addRow (mask : ℕ) (c : Option ℕ) (x y : List ℕ) : Gen (List ℕ) := do
  let s ← addPairs x y
  carryAll mask c s

theorem addRow_spec (ρ₀ : Env Γ₀) {mask : ℕ} (c : Option ℕ) {C : BitVec 64} (hC : C.toNat < 2 ^ 32)
    (x y : List ℕ) (hl : x.length = y.length) :
    Spec ρ₀ (addRow mask c x y)
      (fun vs => Has vs mask 0xffffffff ∧ OHas vs c C ∧ Limbs vs x ∧ Limbs vs y)
      (fun r vs => Limbs vs r ∧ r.length = x.length + 1 ∧
        lval vs r = lval vs x + lval vs y + C.toNat) := by
  unfold addRow
  refine Spec.start fun vs0 ⟨hm, hc, hx, hy⟩ => ?_
  refine Spec.gen_step (addPairs_spec ρ₀ x y hl)
    (fun vs hv => ⟨Limbs.mono hx hv, Limbs.mono hy hv⟩) fun s vs1 e1 ⟨hs1, hs2, hs3⟩ => ?_
  refine Spec.last (carryAll_spec ρ₀ (mask := mask) s c C hC)
    (fun vs hv => ⟨hm.mono (by ext_tac), OHas.mono hc (by ext_tac), fun z hz => by
      obtain ⟨h1, h2⟩ := hs2 z hz
      obtain ⟨us, rfl⟩ := hv.dest
      refine ⟨by simp; omega, ?_⟩
      simp only [wv] at h2 ⊢; rw [List.getD_append _ _ _ _ h1]; exact h2⟩)
    fun r vs hv ⟨hr1, hr2, hr3⟩ => ⟨hr1, by rw [hr2, hs1], ?_⟩
  have hsv : lval vs s = lval vs1 s := by
    obtain ⟨us, rfl⟩ := hv.dest; exact lval_ext (fun z hz => (hs2 z hz).1) us
  rw [hr3, hsv, hs3, lval_mono hx (by ext_tac : Ext vs0 vs1), lval_mono hy (by ext_tac : Ext vs0 vs1),
    lval_mono hx (by ext_tac : Ext vs0 vs), lval_mono hy (by ext_tac : Ext vs0 vs)]


/-- `x - y + 2^(32k)` for `k`-limb `x, y`, in `k + 1` limbs: the low `k` are `x - y` mod `2^(32k)`,
the top one is `1` exactly when `y ≤ x`. `one` holds `1`. -/
def subLimbs (mask one : ℕ) (x y : List ℕ) : Gen (List ℕ) := do
  let ny ← notLimbs mask y
  addRow mask (some one) x ny

theorem subLimbs_spec (ρ₀ : Env Γ₀) {mask one : ℕ} (x y : List ℕ) (hl : x.length = y.length) :
    Spec ρ₀ (subLimbs mask one x y)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs x ∧ Limbs vs y)
      (fun r vs => Limbs vs r ∧ r.length = x.length + 1 ∧
        lval vs r + lval vs y = lval vs x + 2 ^ (32 * x.length)) := by
  unfold subLimbs
  refine Spec.start fun vs0 ⟨hm, h1, hx, hy⟩ => ?_
  refine Spec.gen_step (notLimbs_spec ρ₀ (mask := mask) y)
    (fun vs hv => ⟨hm.mono hv, Limbs.mono hy hv⟩) fun ny vs1 e1 ⟨hn1, hn2, hn3⟩ => ?_
  refine Spec.last (addRow_spec ρ₀ (mask := mask) (some one) (C := 1) (by decide) x ny (by rw [hn2, hl]))
    (fun vs hv => ⟨hm.mono (by ext_tac), h1.mono (by ext_tac), Limbs.mono hx (by ext_tac),
      Limbs.mono hn1 hv⟩)
    fun r vs hv ⟨hr1, hr2, hr3⟩ => ⟨hr1, hr2, ?_⟩
  rw [lval_mono hy e1] at hn3
  rw [hr3, lval_mono hn1 hv, lval_mono hx (show Ext vs0 vs by ext_tac),
    lval_mono hy (show Ext vs0 vs by ext_tac), hl]
  have h1v : (1 : BitVec 64).toNat = 1 := rfl
  omega

/-! ## The product -/

/-- The full product of `a` and `b`, in `a.length + b.length` limbs. -/
def mulLimbs (mask : ℕ) (a b : List ℕ) : Gen (List ℕ) := mulShrL mask none (a.length + b.length) a b

theorem mulLimbs_spec (ρ₀ : Env Γ₀) {mask : ℕ} (a b : List ℕ) (_hab : a.length * b.length ≤ 2 ^ 20) :
    Spec ρ₀ (mulLimbs mask a b) (fun vs => Has vs mask 0xffffffff ∧ Limbs vs a ∧ Limbs vs b)
      (fun r vs => Limbs vs r ∧ r.length = a.length + b.length ∧ lval vs r = lval vs a * lval vs b) := by
  refine Spec.start fun vs0 ⟨hm, ha, hb⟩ => ?_
  refine Spec.last (mulShrL_spec ρ₀ (mask := mask) none (a.length + b.length) a b)
    (fun vs hv => ⟨hm.mono hv, Limbs.mono ha hv, Limbs.mono hb hv⟩) fun r vs hv h => ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2, shrV, Nat.mod_eq_of_lt]
  rw [Nat.mul_add, pow_add]
  exact Nat.mul_lt_mul'' (lval_lt (Limbs.mono ha hv)) (lval_lt (Limbs.mono hb hv))

end Mathri.IR.Lin
