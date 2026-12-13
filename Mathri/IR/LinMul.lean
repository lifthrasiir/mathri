/-
Sums and products of long integers over 32-bit limbs, with short dependency chains.

* `addRow`: `x + y + c`; the limbs add up independently (`addPairs`), then one carry chain
  (`carryAll`). `subLimbs` is `x + ~y + 1`.
* `mulLimbs`: the product by columns (product scanning). The partial products `aᵢ·bⱼ` are
  independent; each is split into its low and high 32 bits, worth `2^(32(i+j))` and
  `2^(32(i+j+1))` (`prodTerms`). Each column of halves is summed by a balanced tree (`sumTree`),
  and the carries are propagated once, across the columns (`carryRow`).

Nothing adds a zero or multiplies by one.
-/
module

public import Mathri.IR.LinLimb

@[expose] public section

namespace Mathri.IR.Lin

open Mathri.IR

variable {Γ₀ : List Ty}

/-! ## Words in columns -/

/-- Words with columns: `(i, k)` is the word `i` worth `wᵢ·2^(32k)`. -/
def tval (vs : List (BitVec 64)) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, k) :: ts => wv vs i * 2 ^ (32 * k) + tval vs ts

/-- The sum of the words `xs`. -/
def lsum (vs : List (BitVec 64)) : List ℕ → ℕ
  | [] => 0
  | i :: xs => wv vs i + lsum vs xs

/-- The words of `ts` in column `k`. -/
def colIdx (k : ℕ) (ts : List (ℕ × ℕ)) : List ℕ := (ts.filter (·.2 = k)).map (·.1)

private theorem lsum_append (vs : List (BitVec 64)) (xs ys : List ℕ) :
    lsum vs (xs ++ ys) = lsum vs xs + lsum vs ys := by
  induction xs with
  | nil => simp [lsum]
  | cons x xs ih => simp only [List.cons_append, lsum, ih]; omega

private theorem tval_append (vs : List (BitVec 64)) (ts us : List (ℕ × ℕ)) :
    tval vs (ts ++ us) = tval vs ts + tval vs us := by
  induction ts with
  | nil => simp [tval]
  | cons t ts ih => obtain ⟨i, k⟩ := t; simp only [List.cons_append, tval, ih]; omega

/-- **Regrouping by column.** -/
private theorem tval_cols (vs : List (BitVec 64)) (N : ℕ) : ∀ ts : List (ℕ × ℕ), (∀ t ∈ ts, t.2 < N) →
    tval vs ts = ∑ k ∈ Finset.range N, lsum vs (colIdx k ts) * 2 ^ (32 * k)
  | [], _ => by simp [tval, colIdx, lsum]
  | (i, k) :: ts, h => by
      have hk : k < N := h (i, k) (by simp)
      have ih := tval_cols vs N ts fun t ht => h t (by simp [ht])
      have e : ∀ k', lsum vs (colIdx k' ((i, k) :: ts)) =
          (if k = k' then wv vs i else 0) + lsum vs (colIdx k' ts) := by
        intro k'
        by_cases hkk : k = k' <;> simp [colIdx, hkk, lsum]
      simp only [tval, ih, e, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]

/-- A column's sum is at most the sum of all the words. -/
private theorem lsum_col_le (vs : List (BitVec 64)) (k : ℕ) : ∀ ts : List (ℕ × ℕ),
    lsum vs (colIdx k ts) ≤ lsum vs (ts.map (·.1))
  | [] => by simp [colIdx, lsum]
  | (i, k') :: ts => by
      have := lsum_col_le vs k ts
      by_cases hk : k' = k <;> simp [colIdx, hk, lsum] at this ⊢ <;> omega

/-- A sum of words below `2^32` is below their number times `2^32`. -/
private theorem lsum_lt (vs : List (BitVec 64)) : ∀ xs : List ℕ, Limbs vs xs → lsum vs xs ≤ xs.length * 2 ^ 32
  | [], _ => by simp [lsum]
  | x :: xs, h => by
      obtain ⟨⟨-, h1⟩, h2⟩ := Limbs.cons.1 h
      have := lsum_lt vs xs h2
      simp only [lsum, wv, List.length_cons]
      nlinarith

/-! ## The partial products -/

/-- The halves of `x·b₀, x·b₁, …` for the limb `x` of weight `2^(32i)`, from `b`'s limb `j` on. -/
def rowTerms (mask x i : ℕ) : List ℕ → ℕ → Gen (List (ℕ × ℕ))
  | [], _ => pure []
  | y :: b, j => do
      let p ← Gen.emit (.mul x y)
      let lo ← Gen.emit (.and p mask)
      let hi ← Gen.emit (.shr p 32)
      let r ← rowTerms mask x i b (j + 1)
      return (lo, i + j) :: (hi, i + j + 1) :: r

/-- The halves of every partial product of `a` (its limbs from weight `2^(32i)` on) and `b`. -/
def prodTerms (mask : ℕ) : List ℕ → ℕ → List ℕ → Gen (List (ℕ × ℕ))
  | [], _, _ => pure []
  | x :: a, i, b => do
      let r ← rowTerms mask x i b 0
      let rest ← prodTerms mask a (i + 1) b
      return r ++ rest

/-- Terms: their words are limbs, they are worth `v`, there are `n` of them, in columns below `N`. -/
def Terms (vs : List (BitVec 64)) (ts : List (ℕ × ℕ)) (v n N : ℕ) : Prop :=
  Limbs vs (ts.map (·.1)) ∧ tval vs ts = v ∧ ts.length = n ∧ ∀ t ∈ ts, t.2 < N

private theorem Terms.mono {a b : List (BitVec 64)} {ts : List (ℕ × ℕ)} {v n N : ℕ} (h : Terms a ts v n N)
    (e : Ext a b) : Terms b ts v n N := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨Limbs.mono h1 e, ?_, h3, h4⟩
  obtain ⟨us, rfl⟩ := e.dest
  rw [← h2]
  clear h2 h3 h4
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨i, k⟩ := t
      simp only [List.map_cons] at h1
      obtain ⟨⟨hi, -⟩, h1'⟩ := Limbs.cons.1 h1
      simp only [tval, ih h1', wv, List.getD_append _ _ _ _ hi]

private theorem rowTerms_spec (ρ₀ : Env Γ₀) {mask x i : ℕ} {X : BitVec 64} (hX : X.toNat < 2 ^ 32) :
    ∀ (b : List ℕ) (j : ℕ),
      Spec ρ₀ (rowTerms mask x i b j) (fun vs => Has vs mask 0xffffffff ∧ Has vs x X ∧ Limbs vs b)
        (fun r vs => Terms vs r (X.toNat * lval vs b * 2 ^ (32 * (i + j))) (2 * b.length)
          (i + j + b.length + 1))
  | [], j => by
      unfold rowTerms
      exact Spec.pure fun vs _ => ⟨by simp [Limbs], by simp [tval, lval], rfl, by simp⟩
  | y :: b, j => by
      unfold rowTerms
      refine Spec.start fun vs0 ⟨hm, hx, hb⟩ => ?_
      obtain ⟨⟨hy0, hy1⟩, hb'⟩ := Limbs.cons.1 hb
      set Y := vs0.getD y 0
      have hY : Has vs0 y Y := ⟨hy0, rfl⟩
      have hP : X.toNat * Y.toNat < 2 ^ 64 := by
        have : X.toNat * Y.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hX hy1
        omega
      refine Spec.emit_step (w := X * Y) (fun vs hv => sem_mul (hx.mono hv) (hY.mono hv))
        fun p vs1 e1 hp => ?_
      refine Spec.emit_step (w := (X * Y) &&& 0xffffffff)
        (fun vs hv => sem_and (hp.mono hv) (hm.mono (e1.trans hv))) fun lo vs2 e2 hlo => ?_
      refine Spec.emit_step (w := (X * Y) >>> 32) (fun vs hv => sem_shr (hp.mono (e2.trans hv)) 32)
        fun hi vs3 e3 hhi => ?_
      refine Spec.gen_step (rowTerms_spec ρ₀ hX b (j + 1))
        (fun vs hv => ⟨hm.mono (by ext_tac), hx.mono (by ext_tac), Limbs.mono hb' (by ext_tac)⟩)
        fun r vs4 e4 ⟨hr1, hr2, hr3, hr4⟩ => ?_
      refine Spec.ret fun vs hv => ?_
      have vXY : (X * Y).toNat = X.toNat * Y.toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hP]
      have vlo : ((X * Y) &&& 0xffffffff).toNat = X.toNat * Y.toNat % 2 ^ 32 := by
        rw [BitVec.toNat_and, show (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, vXY]
      have vhi : ((X * Y) >>> 32).toNat = X.toNat * Y.toNat / 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, vXY]
      have hlo' := hlo.mono (e3.trans (e4.trans hv))
      have hhi' := hhi.mono (e4.trans hv)
      obtain ⟨hr1', hr2', -, -⟩ := Terms.mono ⟨hr1, hr2, hr3, hr4⟩ hv
      rw [lval_mono hb' (by ext_tac : Ext vs0 vs4)] at hr2'
      refine ⟨?_, ?_, by simp [hr3]; omega, ?_⟩
      · simp only [List.map_cons]
        refine Limbs.cons.2 ⟨⟨hlo'.1, ?_⟩, Limbs.cons.2 ⟨⟨hhi'.1, ?_⟩, hr1'⟩⟩
        · rw [hlo'.2, vlo]; omega
        · rw [hhi'.2, vhi]; exact Nat.div_lt_of_lt_mul (by omega)
      · simp only [tval, wv, hr2', hlo'.2, hhi'.2, vlo, vhi, lval]
        rw [lval_mono hb' (by ext_tac : Ext vs0 vs), (hY.mono (by ext_tac : Ext vs0 vs)).2]
        have := Nat.mod_add_div (X.toNat * Y.toNat) (2 ^ 32)
        have e : 2 ^ (32 * (i + j + 1)) = 2 ^ (32 * (i + j)) * 2 ^ 32 := by
          rw [show 32 * (i + j + 1) = 32 * (i + j) + 32 by ring, pow_add]
        rw [show i + (j + 1) = i + j + 1 by ring, e]
        generalize 2 ^ (32 * (i + j)) = Q
        rw [show X.toNat * Y.toNat % 2 ^ 32 * Q + (X.toNat * Y.toNat / 2 ^ 32 * (Q * 2 ^ 32) +
            X.toNat * lval vs0 b * (Q * 2 ^ 32)) = (X.toNat * Y.toNat % 2 ^ 32 +
            2 ^ 32 * (X.toNat * Y.toNat / 2 ^ 32)) * Q + X.toNat * lval vs0 b * (Q * 2 ^ 32) by ring, this]
        ring
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | rfl | ht
        · simp
        · simp
        · have := hr4 t ht; simp at this ⊢; omega

private theorem prodTerms_spec (ρ₀ : Env Γ₀) {mask : ℕ} (b : List ℕ) :
    ∀ (a : List ℕ) (i : ℕ),
      Spec ρ₀ (prodTerms mask a i b) (fun vs => Has vs mask 0xffffffff ∧ Limbs vs a ∧ Limbs vs b)
        (fun r vs => Terms vs r (lval vs a * lval vs b * 2 ^ (32 * i)) (2 * a.length * b.length)
          (i + a.length + b.length))
  | [], i => by
      unfold prodTerms
      exact Spec.pure fun vs _ => ⟨by simp [Limbs], by simp [tval, lval], by simp, by simp⟩
  | x :: a, i => by
      unfold prodTerms
      refine Spec.start fun vs0 ⟨hm, ha, hb⟩ => ?_
      obtain ⟨⟨hx0, hx1⟩, ha'⟩ := Limbs.cons.1 ha
      have hX : Has vs0 x (vs0.getD x 0) := ⟨hx0, rfl⟩
      refine Spec.gen_step (rowTerms_spec ρ₀ (x := x) (i := i) (X := vs0.getD x 0) hx1 b 0)
        (fun vs hv => ⟨hm.mono hv, hX.mono hv, Limbs.mono hb hv⟩)
        fun r vs1 e1 hr => ?_
      refine Spec.gen_step (prodTerms_spec ρ₀ b a (i + 1))
        (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono ha' (by ext_tac), Limbs.mono hb (by ext_tac)⟩)
        fun rest vs2 e2 hrest => ?_
      refine Spec.ret fun vs hv => ?_
      obtain ⟨h1, h2, h3, h4⟩ := Terms.mono hr (e2.trans hv)
      obtain ⟨g1, g2, g3, g4⟩ := Terms.mono hrest hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.map_append]; exact Limbs.append h1 g1
      · rw [tval_append, h2, g2]
        rw [lval_mono hb (by ext_tac : Ext vs0 vs1)] at *
        rw [lval_mono hb (by ext_tac : Ext vs0 vs2), lval_mono hb (by ext_tac : Ext vs0 vs),
          lval_mono ha (by ext_tac : Ext vs0 vs), lval_mono ha' (by ext_tac : Ext vs0 vs2), lval]
        simp only [Nat.add_zero]
        rw [show 32 * (i + 1) = 32 * i + 32 by ring, pow_add]
        ring
      · simp [h3, g3]; ring
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · have := h4 t ht; simp at this ⊢; omega
        · have := g4 t ht; simp at this ⊢; omega

/-! ## Sums by balanced trees -/

/-- The sum of the words `xs` by a balanced tree of additions (`0` for none). -/
def sumTree : List ℕ → Gen ℕ
  | [] => Gen.emit (.const 0)
  | [x] => pure x
  | x :: y :: zs => do
      let l ← sumTree ((x :: y :: zs).take ((zs.length + 2) / 2))
      let r ← sumTree ((x :: y :: zs).drop ((zs.length + 2) / 2))
      Gen.emit (.add l r)
termination_by xs => xs.length
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

private theorem lsum_mono {a b : List (BitVec 64)} {xs : List ℕ} (h : ∀ x ∈ xs, x < a.length) (e : Ext a b) :
    lsum b xs = lsum a xs := by
  obtain ⟨us, rfl⟩ := e.dest
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [lsum, wv, List.getD_append _ _ _ _ (h x (by simp)),
        ih fun y hy => h y (by simp [hy])]

private theorem sumTree_spec (ρ₀ : Env Γ₀) (xs : List ℕ) :
    Spec ρ₀ (sumTree xs) (fun vs => (∀ x ∈ xs, x < vs.length) ∧ lsum vs xs < 2 ^ 64)
      (fun r vs => r < vs.length ∧ wv vs r = lsum vs xs) := by
  match xs with
  | [] =>
      unfold sumTree
      exact Spec.conseq (Spec.emit (w := 0) (F := fun _ => True) (fun _ _ _ => trivial))
        (fun vs _ => ⟨rfl, trivial⟩) (fun r vs h => ⟨h.1.1, by simp only [wv, lsum]; rw [h.1.2]; rfl⟩)
  | [x] =>
      unfold sumTree
      exact Spec.pure fun vs ⟨h1, _⟩ => ⟨h1 x (by simp), by simp [lsum]⟩
  | x :: y :: zs =>
      rw [sumTree]
      refine Spec.start fun vs0 ⟨hin, hs⟩ => ?_
      have hsum := lsum_append vs0 ((x :: y :: zs).take ((zs.length + 2) / 2))
        ((x :: y :: zs).drop ((zs.length + 2) / 2))
      rw [List.take_append_drop] at hsum
      have hinT : ∀ z ∈ (x :: y :: zs).take ((zs.length + 2) / 2), z < vs0.length :=
        fun z hz => hin z (List.mem_of_mem_take hz)
      have hinD : ∀ z ∈ (x :: y :: zs).drop ((zs.length + 2) / 2), z < vs0.length :=
        fun z hz => hin z (List.mem_of_mem_drop hz)
      refine Spec.gen_step (sumTree_spec ρ₀ ((x :: y :: zs).take ((zs.length + 2) / 2)))
        (fun vs hv => ⟨fun z hz => by obtain ⟨us, rfl⟩ := hv.dest; simp; have := hinT z hz; omega,
          by rw [lsum_mono hinT hv]; omega⟩) fun l vs1 e1 ⟨hl1, hl2⟩ => ?_
      refine Spec.gen_step (sumTree_spec ρ₀ ((x :: y :: zs).drop ((zs.length + 2) / 2)))
        (fun vs hv => ⟨fun z hz => by
            obtain ⟨us, rfl⟩ := (e1.trans hv).dest; simp; have := hinD z hz; omega,
          by rw [lsum_mono hinD (e1.trans hv)]; omega⟩) fun r vs2 e2 ⟨hr1, hr2⟩ => ?_
      have hL : Has vs2 l (vs1.getD l 0) := (show Has vs1 l (vs1.getD l 0) from ⟨hl1, rfl⟩).mono e2
      have hR : Has vs2 r (vs2.getD r 0) := ⟨hr1, rfl⟩
      rw [lsum_mono hinT e1] at hl2
      rw [lsum_mono hinD (e1.trans e2)] at hr2
      refine Spec.last (Spec.emit (i := .add l r) (w := vs1.getD l 0 + vs2.getD r 0)
          (F := fun _ => True) (fun _ _ _ => trivial))
        (fun vs hv => ⟨sem_add (hL.mono hv) (hR.mono hv), trivial⟩) fun n vs hv h => ⟨h.1.1, ?_⟩
      rw [lsum_mono hin (e1.trans (e2.trans hv))]
      simp only [wv] at hl2 hr2 ⊢
      rw [h.1.2, BitVec.toNat_add, hl2, hr2, Nat.mod_eq_of_lt (by omega)]
      omega
termination_by xs.length
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)


/-! ## Column sums and the carries -/

private theorem colIdx_sub {k : ℕ} {ts : List (ℕ × ℕ)} {x : ℕ} (h : x ∈ colIdx k ts) : x ∈ ts.map (·.1) := by
  simp only [colIdx, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨t, ⟨ht, -⟩, rfl⟩ := h
  exact ⟨t, ht, rfl⟩

/-- The sums of the columns `k, k + 1, …` (`n` of them) of the terms `ts`, one tree each. -/
def colSums (ts : List (ℕ × ℕ)) : ℕ → ℕ → Gen (List ℕ)
  | _, 0 => pure []
  | k, n + 1 => do
      let s ← sumTree (colIdx k ts)
      let r ← colSums ts (k + 1) n
      return s :: r

private theorem colSums_spec (ρ₀ : Env Γ₀) (ts : List (ℕ × ℕ)) : ∀ (k n : ℕ),
    Spec ρ₀ (colSums ts k n) (fun vs => Limbs vs (ts.map (·.1)) ∧ lsum vs (ts.map (·.1)) < 2 ^ 62)
      (fun r vs => r.length = n ∧ (∀ x ∈ r, x < vs.length ∧ wv vs x < 2 ^ 62) ∧
        lval vs r = ∑ c ∈ Finset.range n, lsum vs (colIdx (k + c) ts) * 2 ^ (32 * c))
  | k, 0 => by
      unfold colSums
      exact Spec.pure fun vs _ => ⟨rfl, by simp, by simp [lval]⟩
  | k, n + 1 => by
      unfold colSums
      refine Spec.start fun vs0 ⟨hl, hs⟩ => ?_
      have hin : ∀ k', ∀ x ∈ colIdx k' ts, x < vs0.length := fun k' x hx => (hl x (colIdx_sub hx)).1
      have hle : ∀ k', lsum vs0 (colIdx k' ts) < 2 ^ 62 := fun k' => by
        have := lsum_col_le vs0 k' ts; omega
      refine Spec.gen_step (sumTree_spec ρ₀ (colIdx k ts))
        (fun vs hv => ⟨fun x hx => by obtain ⟨us, rfl⟩ := hv.dest; simp; have := hin k x hx; omega,
          by rw [lsum_mono (hin k) hv]; have := hle k; omega⟩)
        fun s vs1 e1 ⟨hs1, hs2⟩ => ?_
      refine Spec.gen_step (colSums_spec ρ₀ ts (k + 1) n)
        (fun vs hv => ⟨Limbs.mono hl (by ext_tac), by
          rw [lsum_mono (fun x hx => (hl x hx).1) (by ext_tac : Ext vs0 vs)]; exact hs⟩)
        fun r vs2 e2 ⟨hr1, hr2, hr3⟩ => ?_
      refine Spec.ret fun vs hv => ?_
      rw [lsum_mono (hin k) e1] at hs2
      have hS : Has vs1 s (vs1.getD s 0) := ⟨hs1, rfl⟩
      have hS' := hS.mono (e2.trans hv)
      refine ⟨by simp [hr1], fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · refine ⟨hS'.1, ?_⟩
          simp only [wv] at hs2 ⊢; rw [hS'.2, hs2]; exact hle k
        · obtain ⟨h1, h2⟩ := hr2 x hx
          obtain ⟨us, rfl⟩ := hv.dest
          refine ⟨by simp; omega, ?_⟩
          simp only [wv] at h2 ⊢; rw [List.getD_append _ _ _ _ h1]; exact h2
      · have hr' : lval vs r = lval vs2 r := by
          obtain ⟨us, rfl⟩ := hv.dest
          exact lval_ext (fun x hx => (hr2 x hx).1) us
        simp only [lval]
        rw [hr', hr3, Finset.sum_range_succ', hS'.2]
        simp only [wv] at hs2
        rw [hs2, Nat.add_zero, Nat.mul_zero, pow_zero, Nat.mul_one, Finset.mul_sum]
        have e : ∀ c ∈ Finset.range n, 2 ^ 32 * (lsum vs2 (colIdx (k + 1 + c) ts) * 2 ^ (32 * c)) =
            lsum vs (colIdx (k + (c + 1)) ts) * 2 ^ (32 * (c + 1)) := by
          intro c _
          rw [lsum_mono (hin _) (by ext_tac : Ext vs0 vs2), lsum_mono (hin _) (by ext_tac : Ext vs0 vs),
            show k + 1 + c = k + (c + 1) by ring, show 32 * (c + 1) = 32 * c + 32 by ring, pow_add]
          ring
        rw [Finset.sum_congr rfl e, Nat.add_zero, lsum_mono (hin k) (show Ext vs0 vs by ext_tac)]
        ring

/-- An optional word: absent means `0`. -/
def OHas (vs : List (BitVec 64)) : Option ℕ → BitVec 64 → Prop
  | none, w => w = 0
  | some i, w => Has vs i w

private theorem OHas.mono {a b : List (BitVec 64)} {c : Option ℕ} {w : BitVec 64} (h : OHas a c w)
    (e : Ext a b) : OHas b c w := by
  cases c with
  | none => exact h
  | some i => exact Has.mono h e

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

/-- The columns `s₀, s₁, …` plus the carry `c` in limbs: `tₖ = sₖ + cₖ` gives the limb
`tₖ mod 2^32` and the carry `⌊tₖ/2^32⌋`; the last `t` is kept whole. -/
def carryRow (mask : ℕ) : Option ℕ → List ℕ → Gen (List ℕ)
  | _, [] => pure []
  | c, [s] => do
      let t ← addO s c
      return [t]
  | c, s :: s' :: ss => do
      let t ← addO s c
      let l ← Gen.emit (.and t mask)
      let c' ← Gen.emit (.shr t 32)
      let r ← carryRow mask (some c') (s' :: ss)
      return l :: r

private theorem carryRow_spec (ρ₀ : Env Γ₀) {mask : ℕ} : ∀ (ss : List ℕ) (c : Option ℕ) (C : BitVec 64),
    C.toNat < 2 ^ 32 → (ss = [] → C = 0) →
    Spec ρ₀ (carryRow mask c ss)
      (fun vs => Has vs mask 0xffffffff ∧ OHas vs c C ∧ ∀ x ∈ ss, x < vs.length ∧ wv vs x < 2 ^ 62)
      (fun r vs => r.length = ss.length ∧ Limbs vs r.dropLast ∧ (∀ x ∈ r, x < vs.length) ∧
        lval vs r = lval vs ss + C.toNat)
  | [], c, C, _, h0 => by
      unfold carryRow
      exact Spec.pure fun vs _ => ⟨rfl, by simp [Limbs], by simp, by simp [lval, h0 rfl]⟩
  | [s], c, C, hC, _ => by
      unfold carryRow
      refine Spec.start fun vs0 ⟨_, hc, hs⟩ => ?_
      obtain ⟨hs0, hs1⟩ := hs s (by simp)
      have hS : Has vs0 s (vs0.getD s 0) := ⟨hs0, rfl⟩
      refine Spec.addO_step hS hc fun t vs1 e1 ht => ?_
      refine Spec.ret fun vs hv => ?_
      have ht' := ht.mono hv
      refine ⟨rfl, by simp [Limbs], by simp [ht'.1], ?_⟩
      simp only [lval, wv] at hs1 ⊢
      rw [ht'.2, (hS.mono (e1.trans hv)).2, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      ring
  | s :: s' :: ss, c, C, hC, _ => by
      unfold carryRow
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
      refine Spec.gen_step (carryRow_spec ρ₀ (s' :: ss) (some c') ((S + C) >>> 32)
          (by rw [vH]; exact Nat.div_lt_of_lt_mul (by omega)) (by simp))
        (fun vs hv => ⟨hm.mono (by ext_tac), hc'.mono hv, fun x hx => by
          obtain ⟨h1, h2⟩ := hs x (by simp [hx])
          obtain ⟨us, rfl⟩ := (show Ext vs0 vs by ext_tac).dest
          refine ⟨by simp; omega, ?_⟩
          simp only [wv] at h2 ⊢; rw [List.getD_append _ _ _ _ h1]; exact h2⟩)
        fun r vs4 e4 ⟨hr1, hr2, hr3, hr4⟩ => ?_
      refine Spec.ret fun vs hv => ?_
      have hl' := hl.mono (e3.trans (e4.trans hv))
      have hne : r ≠ [] := by intro h; simp [h] at hr1
      refine ⟨by simp [hr1], ?_, ?_, ?_⟩
      · rw [List.dropLast_cons_of_ne_nil hne]
        refine Limbs.cons.2 ⟨⟨hl'.1, by rw [hl'.2, vL]; omega⟩, Limbs.mono hr2 hv⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hl'.1
        · obtain ⟨us, rfl⟩ := hv.dest; have := hr3 x hx; simp; omega
      · have hrv : lval vs r = lval vs4 r := by
          obtain ⟨us, rfl⟩ := hv.dest
          exact lval_ext hr3 us
        have hsv : ∀ x ∈ s' :: ss, x < vs0.length := fun x hx => (hs x (by simp [hx])).1
        have hsl : lval vs (s' :: ss) = lval vs0 (s' :: ss) := by
          obtain ⟨us, rfl⟩ := (show Ext vs0 vs by ext_tac).dest; exact lval_ext hsv us
        have hsl4 : lval vs4 (s' :: ss) = lval vs0 (s' :: ss) := by
          obtain ⟨us, rfl⟩ := (show Ext vs0 vs4 by ext_tac).dest; exact lval_ext hsv us
        conv_lhs => rw [lval]
        rw [hrv, hr4, hsl4, hl'.2, vL, vH]
        conv_rhs => rw [lval]
        rw [hsl, (hS.mono (show Ext vs0 vs by ext_tac)).2]
        have := Nat.mod_add_div (S.toNat + C.toNat) (2 ^ 32)
        omega


/-! ## Sums of long integers -/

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

/-- The full product of `a` and `b`, in `a.length + b.length` limbs, by columns. -/
def mulLimbs (mask : ℕ) (a b : List ℕ) : Gen (List ℕ) := do
  let ts ← prodTerms mask a 0 b
  let cols ← colSums ts 0 (a.length + b.length)
  carryRow mask none cols

theorem mulLimbs_spec (ρ₀ : Env Γ₀) {mask : ℕ} (a b : List ℕ) (hab : a.length * b.length ≤ 2 ^ 20) :
    Spec ρ₀ (mulLimbs mask a b) (fun vs => Has vs mask 0xffffffff ∧ Limbs vs a ∧ Limbs vs b)
      (fun r vs => Limbs vs r ∧ r.length = a.length + b.length ∧ lval vs r = lval vs a * lval vs b) := by
  unfold mulLimbs
  refine Spec.start fun vs0 ⟨hm, ha, hb⟩ => ?_
  refine Spec.gen_step (prodTerms_spec ρ₀ (mask := mask) b a 0)
    (fun vs hv => ⟨hm.mono hv, Limbs.mono ha hv, Limbs.mono hb hv⟩) fun ts vs1 e1 ⟨ht1, ht2, ht3, ht4⟩ => ?_
  have htot : lsum vs1 (ts.map (·.1)) < 2 ^ 62 := by
    have := lsum_lt vs1 _ ht1
    simp only [List.length_map, ht3] at this
    have : 2 * a.length * b.length * 2 ^ 32 ≤ 2 * 2 ^ 20 * 2 ^ 32 := by
      have := Nat.mul_le_mul_left 2 hab
      exact Nat.mul_le_mul_right _ (by simpa [Nat.mul_assoc] using this)
    omega
  have hts : ∀ x ∈ ts.map (·.1), x < vs1.length := fun x hx => (ht1 x hx).1
  refine Spec.gen_step (colSums_spec ρ₀ ts 0 (a.length + b.length))
    (fun vs hv => ⟨Limbs.mono ht1 hv, by rw [lsum_mono hts hv]; exact htot⟩)
    fun cols vs2 e2 ⟨hc1, hc2, hc3⟩ => ?_
  refine Spec.last (carryRow_spec ρ₀ (mask := mask) cols none 0 (by simp) (fun _ => rfl))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, fun x hx => by
      obtain ⟨h1, h2⟩ := hc2 x hx
      obtain ⟨us, rfl⟩ := hv.dest
      refine ⟨by simp; omega, ?_⟩
      simp only [wv] at h2 ⊢; rw [List.getD_append _ _ _ _ h1]; exact h2⟩)
    fun r vs hv ⟨hr1, hr2, hr3, hr4⟩ => ?_
  -- the value
  have hA := lval_mono ha (show Ext vs0 vs by ext_tac)
  have hB := lval_mono hb (show Ext vs0 vs by ext_tac)
  have hval : lval vs r = lval vs0 a * lval vs0 b := by
    have hcv : lval vs cols = lval vs2 cols := by
      obtain ⟨us, rfl⟩ := hv.dest; exact lval_ext (fun x hx => (hc2 x hx).1) us
    rw [hr4, hcv, hc3]
    simp only [Nat.zero_add]
    have e : ∀ c ∈ Finset.range (a.length + b.length),
        lsum vs2 (colIdx c ts) * 2 ^ (32 * c) = lsum vs1 (colIdx c ts) * 2 ^ (32 * c) := by
      intro c _
      rw [lsum_mono (fun x hx => hts x (colIdx_sub hx)) e2]
    rw [Finset.sum_congr rfl e, ← tval_cols vs1 _ ts (by simpa using ht4), ht2,
      lval_mono ha e1, lval_mono hb e1]
    simp
  refine ⟨?_, by rw [hr1, hc1], by rw [hval, hA, hB]⟩
  -- the top limb is below `2^32`: the product fits
  have hlt : lval vs r < 2 ^ (32 * (a.length + b.length)) := by
    rw [hval, Nat.mul_add, pow_add]
    exact Nat.mul_lt_mul'' (lval_lt ha) (lval_lt hb)
  rcases List.eq_nil_or_concat r with h0 | ⟨L, z, rfl⟩
  · subst h0; simp [Limbs]
  rw [List.concat_eq_append] at *
  rw [List.dropLast_concat] at hr2
  have hz : z < vs.length := hr3 z (by simp)
  refine Limbs.append hr2 (Limbs.cons.2 ⟨⟨hz, ?_⟩, by simp [Limbs]⟩)
  have hlen : (L ++ [z]).length = a.length + b.length := by rw [hr1, hc1]
  rw [lval_append, ← hlen, List.length_append, List.length_singleton, Nat.mul_add, pow_add] at hlt
  simp only [lval, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hlt
  have hP : 0 < 2 ^ (32 * L.length) := by positivity
  by_contra hc
  have := Nat.mul_le_mul_left (2 ^ (32 * L.length)) (Nat.le_of_not_lt hc)
  omega

end Mathri.IR.Lin
