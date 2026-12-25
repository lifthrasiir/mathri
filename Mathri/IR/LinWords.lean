/-
Products of long integers in 64-bit words, for the products of numbers in limbs (`Mathri.IR.LinMul`,
`Mathri.IR.LinLong`).

A number in words is stated by `WV vs l v`: the words `l` are worth `v` in base `2^64`. The product
is the schoolbook one, row by row: each row adds `x·y` to the partial sum with one carry word, which
fits because `(2^64 - 1)^2 + 2·(2^64 - 1) < 2^128`. `packW` and `unpackW` go from and to 32-bit limbs.

A product is a C function of its own (`mulCall`), one for each shape, unless it is small.
-/
module

public import Mathri.IR.LinLimb

@[expose] public section

namespace Mathri.IR.Lin

variable {Γ₀ : List Ty}

/-! ## Numbers in words -/

/-- The value of the words `a`, little-endian in base `2^64`. -/
def wval (vs : List (BitVec 64)) : List ℕ → ℕ
  | [] => 0
  | ix :: a => (vs.getD ix 0).toNat + 2 ^ 64 * wval vs a

/-- The words `l` exist and are worth `v`. -/
def WV (vs : List (BitVec 64)) (l : List ℕ) (v : ℕ) : Prop := (∀ i ∈ l, i < vs.length) ∧ wval vs l = v

private theorem WV.mono {a b : List (BitVec 64)} {l : List ℕ} {v : ℕ} (h : WV a l v) (e : Ext a b) : WV b l v := by
  obtain ⟨ws, rfl⟩ := e.dest
  induction l generalizing v with
  | nil => exact ⟨by simp, h.2⟩
  | cons i l ih =>
      have hi := h.1 i (by simp)
      have hl := ih (v := wval a l) ⟨fun j hj => h.1 j (by simp [hj]), rfl⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · have := h.1 j hj
        rw [List.length_append]; omega
      · rw [wval, hl.2, List.getD_append _ _ _ _ hi]; exact h.2

private theorem WV.nil {vs : List (BitVec 64)} : WV vs [] 0 := ⟨by simp, rfl⟩

private theorem WV.cons {vs : List (BitVec 64)} {i : ℕ} {l : List ℕ} {w : BitVec 64} {v : ℕ} (h : Has vs i w)
    (hl : WV vs l v) : WV vs (i :: l) (w.toNat + 2 ^ 64 * v) :=
  ⟨fun j hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h.1
    · exact hl.1 j hj, by rw [wval, h.2, hl.2]⟩

private theorem WV.eq {vs : List (BitVec 64)} {l : List ℕ} {v v' : ℕ} (h : WV vs l v) (e : v = v') : WV vs l v' :=
  e ▸ h

private theorem WV.uncons {vs : List (BitVec 64)} {i : ℕ} {l : List ℕ} {v : ℕ} (h : WV vs (i :: l) v) :
    ∃ w u, Has vs i w ∧ WV vs l u ∧ v = w.toNat + 2 ^ 64 * u :=
  ⟨_, _, ⟨h.1 i (by simp), rfl⟩, ⟨fun j hj => h.1 j (by simp [hj]), rfl⟩, h.2.symm⟩

/-- The low words of a number are dropped by a division. -/
private theorem WV.drop {vs : List (BitVec 64)} : ∀ {l : List ℕ} {v : ℕ} (q : ℕ), WV vs l v →
    WV vs (l.drop q) (v / 2 ^ (64 * q))
  | l, v, 0, h => by simpa using h
  | [], v, q + 1, h => by
      obtain rfl : 0 = v := h.2
      simpa using WV.nil
  | i :: l, v, q + 1, h => by
      obtain ⟨w, u, -, hl, rfl⟩ := h.uncons
      refine (WV.drop q hl).eq ?_
      rw [show 64 * (q + 1) = 64 + 64 * q by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt w.isLt, Nat.zero_add]

/-! ## Between limbs and words -/

/-- Limbs in pairs as words. -/
def packW : List ℕ → Gen (List ℕ)
  | x :: y :: a => do
      let hi ← Gen.emit (.shl y 32)
      let w ← Gen.emit (.or hi x)
      let r ← packW a
      return w :: r
  | a => pure a

private theorem packW_spec (ρ₀ : Env Γ₀) : ∀ a : List ℕ,
    Spec ρ₀ (packW a) (fun vs => Limbs vs a) (fun r vs => WV vs r (lval vs a))
  | [] => by unfold packW; exact Spec.pure fun vs _ => WV.nil
  | [x] => by
      unfold packW
      exact Spec.pure fun vs h => (WV.cons ⟨(Limbs.cons.1 h).1.1, rfl⟩ WV.nil).eq (by simp [lval])
  | x :: y :: a => by
      unfold packW
      refine Spec.start fun vs0 h => ?_
      obtain ⟨⟨hx, hx'⟩, h1⟩ := Limbs.cons.1 h
      obtain ⟨⟨hy, hy'⟩, ha⟩ := Limbs.cons.1 h1
      have hX : Has vs0 x (vs0.getD x 0) := ⟨hx, rfl⟩
      have hY : Has vs0 y (vs0.getD y 0) := ⟨hy, rfl⟩
      refine Spec.emit_step (fun vs hv => sem_shl (hY.mono hv) 32) fun hi vs1 e1 hhi => ?_
      refine Spec.emit_step (fun vs hv => sem_or (hhi.mono hv) (hX.mono (by ext_tac))) fun w vs2 e2 hw => ?_
      refine Spec.gen_step (packW_spec ρ₀ a) (fun vs hv => Limbs.mono ha (by ext_tac)) fun r vs3 e3 hr => ?_
      refine Spec.ret fun vs hv => (WV.cons (hw.mono (by ext_tac)) (hr.mono hv)).eq ?_
      rw [pair_toNat hx' hy', lval_mono h (show Ext vs0 vs by ext_tac), lval_mono ha (show Ext vs0 vs3 by ext_tac),
        lval, lval]
      ring

/-- The low `n` limbs of a number in words. -/
def unpackW (mask : ℕ) : ℕ → List ℕ → Gen (List ℕ)
  | 0, _ => pure []
  | n + 1, [] => do
      let z ← Gen.emit (.const 0)
      let r ← unpackW mask n []
      return z :: r
  | 1, w :: _ => do
      let lo ← Gen.emit (.and w mask)
      return [lo]
  | n + 2, w :: ws => do
      let lo ← Gen.emit (.and w mask)
      let hi ← Gen.emit (.shr w 32)
      let r ← unpackW mask n ws
      return lo :: hi :: r

private theorem unpack_val (w u n : ℕ) (hw : w < 2 ^ 64) :
    (w + 2 ^ 64 * u) % 2 ^ (32 * (n + 2)) = w % 2 ^ 32 + 2 ^ 32 * (w / 2 ^ 32 + 2 ^ 32 * (u % 2 ^ (32 * n))) := by
  rw [show 32 * (n + 2) = 64 + 32 * n by ring, Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hw, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hw, Nat.zero_add]
  omega

private theorem unpackW_spec (ρ₀ : Env Γ₀) {mask : ℕ} : ∀ (n : ℕ) (l : List ℕ) (v : ℕ),
    Spec ρ₀ (unpackW mask n l) (fun vs => Has vs mask 0xffffffff ∧ WV vs l v)
      (fun r vs => LV vs r n (v % 2 ^ (32 * n)))
  | 0, _, v => by
      unfold unpackW; exact Spec.pure fun vs _ => ⟨by simp [Limbs], rfl, by simp [lval, Nat.mod_one]⟩
  | n + 1, [], v => by
      unfold unpackW
      refine Spec.start fun vs0 ⟨hm, hl⟩ => ?_
      obtain rfl : 0 = v := hl.2
      refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun z vs1 e1 hz => ?_
      refine Spec.gen_step (unpackW_spec ρ₀ n [] 0) (fun vs hv => ⟨hm.mono (by ext_tac), WV.nil⟩)
        fun r vs2 e2 hr => Spec.ret fun vs hv => ?_
      have hz' := hz.mono (e2.trans hv)
      have hr' := hr.mono hv
      refine ⟨Limbs.cons.2 ⟨⟨hz'.1, by rw [hz'.2]; decide⟩, hr'.1⟩, by simp [hr'.2.1], ?_⟩
      rw [lval, hz'.2, hr'.2.2]; simp
  | 1, w :: ws, v => by
      unfold unpackW
      refine Spec.start fun vs0 ⟨hm, hl⟩ => ?_
      obtain ⟨W, u, hw, -, rfl⟩ := hl.uncons
      refine Spec.emit_step (fun vs hv => sem_and (hw.mono hv) (hm.mono hv)) fun lo vs1 e1 hlo => ?_
      refine Spec.ret fun vs hv => ?_
      have h' := hlo.mono hv
      have e : (W &&& 0xffffffff).toNat = W.toNat % 2 ^ 32 := by
        rw [BitVec.toNat_and, show (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      refine ⟨Limbs.of_has h' (by rw [e]; omega), rfl, ?_⟩
      rw [lval, h'.2, e, lval]; omega
  | n + 2, w :: ws, v => by
      unfold unpackW
      refine Spec.start fun vs0 ⟨hm, hl⟩ => ?_
      obtain ⟨W, u, hw, hws, rfl⟩ := hl.uncons
      refine Spec.emit_step (fun vs hv => sem_and (hw.mono hv) (hm.mono hv)) fun lo vs1 e1 hlo => ?_
      refine Spec.emit_step (fun vs hv => sem_shr (hw.mono (by ext_tac)) 32) fun hi vs2 e2 hhi => ?_
      refine Spec.gen_step (unpackW_spec ρ₀ n ws u) (fun vs hv => ⟨hm.mono (by ext_tac), hws.mono (by ext_tac)⟩)
        fun r vs3 e3 hr => Spec.ret fun vs hv => ?_
      have h0 := hlo.mono (show Ext vs1 vs by ext_tac)
      have h1 := hhi.mono (show Ext vs2 vs by ext_tac)
      have h2 := hr.mono hv
      have e0 : (W &&& 0xffffffff).toNat = W.toNat % 2 ^ 32 := by
        rw [BitVec.toNat_and, show (0xffffffff : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have e1 : (W >>> 32).toNat = W.toNat / 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hW := W.isLt
      refine ⟨Limbs.cons.2 ⟨⟨h0.1, by rw [h0.2, e0]; omega⟩, Limbs.cons.2 ⟨⟨h1.1, by rw [h1.2, e1]; omega⟩, h2.1⟩⟩,
        by simp [h2.2.1], ?_⟩
      rw [lval, lval, h0.2, h1.2, h2.2.2, e0, e1, unpack_val _ _ _ hW]

/-! ## The product -/

/-- An optional word: absent means `0`. -/
def OHas (vs : List (BitVec 64)) : Option ℕ → BitVec 64 → Prop
  | none, w => w = 0
  | some i, w => Has vs i w

theorem OHas.mono {a b : List (BitVec 64)} {c : Option ℕ} {w : BitVec 64} (h : OHas a c w)
    (e : Ext a b) : OHas b c w := by
  cases c with
  | none => exact h
  | some i => exact Has.mono h e

/-- The two-word number `(lo, hi)` plus a word, if there is one. -/
def addW (lo hi : ℕ) : Option ℕ → Gen (ℕ × ℕ)
  | none => pure (lo, hi)
  | some z => do
      let sum ⇐ Gen.emit (.add lo z)
      let carry ⇐ Gen.emit (.ltu sum z)
      let hi ⇐ Gen.emit (.add hi carry)
      return (sum, hi)

private theorem addW_val {L H Z : BitVec 64} (h : L.toNat + 2 ^ 64 * H.toNat + Z.toNat < 2 ^ 128) :
    (L + Z).toNat + 2 ^ 64 * (H + if (L + Z).toNat < Z.toNat then 1 else 0).toNat =
      L.toNat + 2 ^ 64 * H.toNat + Z.toNat := by
  have hL := L.isLt; have hH := H.isLt; have hZ := Z.isLt
  have e : (L + Z).toNat = (L.toNat + Z.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  split
  · next hc =>
      rw [e, BitVec.toNat_add H, show (1 : BitVec 64).toNat = 1 from rfl]
      omega
  · next hc =>
      rw [e, BitVec.toNat_add H, show (0 : BitVec 64).toNat = 0 from rfl]
      omega

private theorem addW_spec (ρ₀ : Env Γ₀) {lo hi : ℕ} {z : Option ℕ} {L H Z : BitVec 64}
    (h : L.toNat + 2 ^ 64 * H.toNat + Z.toNat < 2 ^ 128) :
    Spec ρ₀ (addW lo hi z) (fun vs => Has vs lo L ∧ Has vs hi H ∧ OHas vs z Z)
      (fun r vs => ∃ L' H', Has vs r.1 L' ∧ Has vs r.2 H' ∧
        L'.toNat + 2 ^ 64 * H'.toNat = L.toNat + 2 ^ 64 * H.toNat + Z.toNat) := by
  cases z with
  | none =>
      unfold addW
      refine Spec.pure fun vs ⟨h1, h2, h3⟩ => ⟨L, H, h1, h2, ?_⟩
      rw [show Z = 0 from h3]; rfl
  | some z =>
      unfold addW
      refine Spec.start fun vs0 ⟨hl, hh, hz⟩ => ?_
      refine Spec.emit_step (fun vs hv => sem_add (hl.mono hv) (Has.mono hz hv)) fun s vs1 e1 hs => ?_
      refine Spec.emit_step (fun vs hv => sem_ltu (hs.mono hv) (Has.mono hz (by ext_tac))) fun k vs2 e2 hk => ?_
      refine Spec.emit_step (fun vs hv => sem_add (hh.mono (by ext_tac)) (hk.mono hv)) fun o vs3 e3 ho => ?_
      exact Spec.ret fun vs hv => ⟨_, _, hs.mono (by ext_tac), ho.mono hv, addW_val h⟩

/-- `x·y + acc + c` as two words, low and high. -/
def mulAddW (x y : ℕ) (acc c : Option ℕ) : Gen (ℕ × ℕ) := do
  let lo ⇐ Gen.emit (.mul x y)
  let hi ⇐ Gen.emit (.mulhi x y)
  let t ← addW lo hi acc
  addW t.1 t.2 c

private theorem mulAddW_spec (ρ₀ : Env Γ₀) {x y : ℕ} {acc c : Option ℕ} {X Y A C : BitVec 64} :
    Spec ρ₀ (mulAddW x y acc c) (fun vs => Has vs x X ∧ Has vs y Y ∧ OHas vs acc A ∧ OHas vs c C)
      (fun r vs => ∃ L H, Has vs r.1 L ∧ Has vs r.2 H ∧
        L.toNat + 2 ^ 64 * H.toNat = X.toNat * Y.toNat + A.toNat + C.toNat) := by
  have hp : X.toNat * Y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt X.isLt) (Nat.le_sub_one_of_lt Y.isLt)
  have hA := A.isLt; have hC := C.isLt
  have hP : (X * Y).toNat + 2 ^ 64 * (BitVec.ofNat 64 (X.toNat * Y.toNat / 2 ^ 64)).toNat = X.toNat * Y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    generalize X.toNat * Y.toNat = P at hp ⊢
    omega
  unfold mulAddW
  refine Spec.start fun vs0 ⟨hx, hy, ha, hc⟩ => ?_
  refine Spec.emit_step (fun vs hv => sem_mul (hx.mono hv) (hy.mono hv)) fun lo vs1 e1 hlo => ?_
  refine Spec.emit_step (fun vs hv => sem_mulhi (hx.mono (by ext_tac)) (hy.mono (by ext_tac)))
    fun hi vs2 e2 hhi => ?_
  refine Spec.gen_step (addW_spec ρ₀ (Z := A) (by rw [hP]; omega))
    (fun vs hv => ⟨hlo.mono (by ext_tac), hhi.mono hv, OHas.mono ha (by ext_tac)⟩)
    fun t vs3 e3 ⟨L, H, hL, hH, hv1⟩ => ?_
  rw [hP] at hv1
  refine Spec.last (addW_spec ρ₀ (Z := C) (by rw [hv1]; omega))
    (fun vs hv => ⟨hL.mono hv, hH.mono hv, OHas.mono hc (by ext_tac)⟩) fun r vs _ ⟨L', H', h1, h2, h3⟩ => ?_
  exact ⟨L', H', h1, h2, by rw [h3, hv1]⟩

/-- `x·b + acc + c` in one word more than `b`, for `acc` no longer than `b`. -/
def mulRowW (x : ℕ) : Option ℕ → List ℕ → List ℕ → Gen (List ℕ)
  | c, y :: b, acc => do
      let t ← mulAddW x y acc.head? c
      let r ← mulRowW x (some t.2) b acc.tail
      return t.1 :: r
  | none, [], _ => do
      let z ← Gen.emit (.const 0)
      return [z]
  | some c, [], _ => pure [c]

private theorem mulRowW_spec (ρ₀ : Env Γ₀) {x : ℕ} {X : BitVec 64} : ∀ (b acc : List ℕ) (c : Option ℕ)
    (C : BitVec 64) (B A : ℕ), acc.length ≤ b.length →
    Spec ρ₀ (mulRowW x c b acc) (fun vs => Has vs x X ∧ OHas vs c C ∧ WV vs b B ∧ WV vs acc A)
      (fun r vs => r.length = b.length + 1 ∧ WV vs r (X.toNat * B + A + C.toNat))
  | [], acc, none, C, B, A, hl => by
      obtain rfl : acc = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      unfold mulRowW
      refine Spec.start fun vs0 ⟨_, hc, hb, ha⟩ => ?_
      obtain rfl : 0 = B := hb.2
      obtain rfl : 0 = A := ha.2
      refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun z vs1 e1 hz => Spec.ret fun vs hv => ⟨rfl, ?_⟩
      exact (WV.cons (hz.mono hv) WV.nil).eq (by rw [show C = 0 from hc]; simp)
  | [], acc, some c, C, B, A, hl => by
      obtain rfl : acc = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      unfold mulRowW
      refine Spec.pure fun vs ⟨_, hc, hb, ha⟩ => ⟨rfl, ?_⟩
      obtain rfl : 0 = B := hb.2
      obtain rfl : 0 = A := ha.2
      exact (WV.cons (show Has vs c C from hc) WV.nil).eq (by simp)
  | y :: b, acc, c, C, B, A, hl => by
      unfold mulRowW
      refine Spec.start fun vs0 ⟨hx, hc, hb, ha⟩ => ?_
      obtain ⟨Y, B', hy, hb', rfl⟩ := hb.uncons
      obtain ⟨A0, A', ha0, ha', rfl⟩ : ∃ (A0 : BitVec 64) (A' : ℕ), OHas vs0 acc.head? A0 ∧ WV vs0 acc.tail A' ∧
          A = A0.toNat + 2 ^ 64 * A' := by
        cases acc with
        | nil => exact ⟨0, 0, rfl, WV.nil, ha.2.symm⟩
        | cons i l => exact ha.uncons
      refine Spec.gen_step (mulAddW_spec ρ₀ (X := X) (Y := Y) (A := A0) (C := C))
        (fun vs hv => ⟨hx.mono hv, hy.mono hv, OHas.mono ha0 hv, OHas.mono hc hv⟩)
        fun t vs1 e1 ⟨L, H, hL, hH, hv1⟩ => ?_
      refine Spec.gen_step (mulRowW_spec ρ₀ b acc.tail (some t.2) H B' A' (by simp at hl ⊢; omega))
        (fun vs hv => ⟨hx.mono (by ext_tac), hH.mono hv, hb'.mono (by ext_tac), ha'.mono (by ext_tac)⟩)
        fun r vs2 e2 ⟨hr1, hr2⟩ => Spec.ret fun vs hv => ⟨by simp [hr1], ?_⟩
      refine (WV.cons (hL.mono (by ext_tac)) (hr2.mono hv)).eq ?_
      linear_combination hv1

/-- `a·b + acc`, for `acc` no longer than `b`: the rows from the lowest word of `a` on. -/
def mulWI : List ℕ → List ℕ → List ℕ → Gen (List ℕ)
  | [], _, acc => pure acc
  | x :: a, b, acc => do
      let r ← mulRowW x none b acc
      let s ← mulWI a b r.tail
      return r.headD 0 :: s

private theorem mulWI_spec (ρ₀ : Env Γ₀) (b : List ℕ) (B : ℕ) : ∀ (a acc : List ℕ) (A S : ℕ),
    acc.length ≤ b.length →
    Spec ρ₀ (mulWI a b acc) (fun vs => WV vs a A ∧ WV vs b B ∧ WV vs acc S) (fun r vs => WV vs r (A * B + S))
  | [], acc, A, S, _ => by
      unfold mulWI
      refine Spec.pure fun vs ⟨ha, _, hs⟩ => ?_
      obtain rfl : 0 = A := ha.2
      exact hs.eq (by simp)
  | x :: a, acc, A, S, hl => by
      unfold mulWI
      refine Spec.start fun vs0 ⟨ha, hb, hs⟩ => ?_
      obtain ⟨X, A', hx, ha', rfl⟩ := ha.uncons
      refine Spec.gen_step (mulRowW_spec ρ₀ (X := X) b acc none 0 B S hl)
        (fun vs hv => ⟨hx.mono hv, rfl, hb.mono hv, hs.mono hv⟩) fun r vs1 e1 ⟨hr1, hr2⟩ => ?_
      match r, hr1, hr2 with
      | l :: t, hr1, hr2 =>
        obtain ⟨L, T, hL, ht, hv1⟩ := hr2.uncons
        refine Spec.gen_step (mulWI_spec ρ₀ b B a t A' T (by simp at hr1; omega))
          (fun vs hv => ⟨ha'.mono (by ext_tac), hb.mono (by ext_tac), ht.mono hv⟩)
          fun s vs2 e2 h2 => Spec.ret fun vs hv => ?_
        refine (WV.cons (hL.mono (by ext_tac)) (h2.mono hv)).eq ?_
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at hv1
        linear_combination -hv1

/-! ## The quotient by a power of two -/

/-- `⌊a/2^s⌋` in `n` words, for `s < 64`. -/
def shrW (s : ℕ) : ℕ → List ℕ → Gen (List ℕ)
  | 0, _ => pure []
  | n + 1, [] => do
      let z ← Gen.emit (.const 0)
      let r ← shrW s n []
      return z :: r
  | n + 1, [w] => do
      let t ← Gen.emit (.shr w s)
      let r ← shrW s n []
      return t :: r
  | n + 1, w :: w' :: a =>
      if s = 0 then do
        let r ← shrW s n (w' :: a)
        return w :: r
      else do
        let lo ← Gen.emit (.shr w s)
        let hi ← Gen.emit (.shl w' (64 - s))
        let t ← Gen.emit (.or lo hi)
        let r ← shrW s n (w' :: a)
        return t :: r

/-- The low word of a quotient, from the two words it straddles. -/
private theorem shr_word {W W' : BitVec 64} {s u : ℕ} (h0 : 0 < s) (hs : s < 64) :
    (W >>> s ||| W' <<< (64 - s)).toNat + 2 ^ 64 * ((W'.toNat + 2 ^ 64 * u) / 2 ^ s) =
      (W.toNat + 2 ^ 64 * (W'.toNat + 2 ^ 64 * u)) / 2 ^ s := by
  have hW := W.isLt
  have e64 : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
  have hlo : W.toNat / 2 ^ s < 2 ^ (64 - s) := Nat.div_lt_of_lt_mul (by rw [← e64]; exact hW)
  have e1 : (W' <<< (64 - s)).toNat = 2 ^ (64 - s) * (W'.toNat % 2 ^ s) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, e64, Nat.mul_comm (2 ^ s), Nat.mul_mod_mul_left]
  have e2 : (W >>> s ||| W' <<< (64 - s)).toNat = W.toNat / 2 ^ s + 2 ^ (64 - s) * (W'.toNat % 2 ^ s) := by
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e1, Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt hlo, Nat.add_comm]
  have e3 : (W'.toNat + 2 ^ 64 * u) % 2 ^ s = W'.toNat % 2 ^ s := by
    rw [e64, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have e4 := Nat.mod_add_div (W'.toNat + 2 ^ 64 * u) (2 ^ s)
  rw [e3] at e4
  generalize W'.toNat + 2 ^ 64 * u = V at e4 ⊢
  rw [e2]
  conv_rhs => rw [e64, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  conv_lhs => rw [e64]
  linear_combination 2 ^ (64 - s) * e4

private theorem shrW_mod (x v n : ℕ) (hx : x < 2 ^ 64) :
    x + 2 ^ 64 * (v % 2 ^ (64 * n)) = (x + 2 ^ 64 * v) % 2 ^ (64 * (n + 1)) := by
  rw [show 64 * (n + 1) = 64 + 64 * n by ring, Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem shrW_spec (ρ₀ : Env Γ₀) {s : ℕ} (hs : s < 64) : ∀ (n : ℕ) (a : List ℕ) (A : ℕ),
    Spec ρ₀ (shrW s n a) (fun vs => WV vs a A) (fun r vs => WV vs r (A / 2 ^ s % 2 ^ (64 * n)))
  | 0, _, A => by unfold shrW; exact Spec.pure fun vs _ => WV.nil.eq (by simp [Nat.mod_one])
  | n + 1, [], A => by
      unfold shrW
      refine Spec.start fun vs0 ha => ?_
      obtain rfl : 0 = A := ha.2
      refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun z vs1 e1 hz => ?_
      refine Spec.gen_step (shrW_spec ρ₀ hs n [] 0) (fun _ _ => WV.nil) fun r vs2 e2 hr => ?_
      exact Spec.ret fun vs hv => (WV.cons (hz.mono (by ext_tac)) (hr.mono hv)).eq (by simp)
  | n + 1, [w], A => by
      unfold shrW
      refine Spec.start fun vs0 ha => ?_
      obtain ⟨W, u, hw, hu, rfl⟩ := ha.uncons
      obtain rfl : 0 = u := hu.2
      refine Spec.emit_step (fun vs hv => sem_shr (hw.mono hv) s) fun t vs1 e1 ht => ?_
      refine Spec.gen_step (shrW_spec ρ₀ hs n [] 0) (fun _ _ => WV.nil) fun r vs2 e2 hr => ?_
      refine Spec.ret fun vs hv => (WV.cons (ht.mono (by ext_tac)) (hr.mono hv)).eq ?_
      rw [Nat.zero_div, shrW_mod _ _ _ (W >>> s).isLt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mul_zero, Nat.add_zero]
      rfl
  | n + 1, w :: w' :: a, A => by
      unfold shrW
      refine Spec.start fun vs0 ha => ?_
      obtain ⟨W, V, hw, hV, rfl⟩ := ha.uncons
      split
      · next h0 =>
          subst h0
          refine Spec.gen_step (shrW_spec ρ₀ hs n (w' :: a) V) (fun vs hv => hV.mono hv) fun r vs2 e2 hr => ?_
          refine Spec.ret fun vs hv => (WV.cons (hw.mono (by ext_tac)) (hr.mono hv)).eq ?_
          simp only [Nat.pow_zero, Nat.div_one]
          exact shrW_mod _ _ _ W.isLt
      · next h0 =>
          obtain ⟨W', u, hw', -, rfl⟩ := hV.uncons
          refine Spec.emit_step (fun vs hv => sem_shr (hw.mono hv) s) fun lo vs1 e1 hlo => ?_
          refine Spec.emit_step (fun vs hv => sem_shl (hw'.mono (by ext_tac)) (64 - s)) fun hi vs2 e2 hhi => ?_
          refine Spec.emit_step (fun vs hv => sem_or (hlo.mono (by ext_tac)) (hhi.mono hv)) fun t vs3 e3 ht => ?_
          refine Spec.gen_step (shrW_spec ρ₀ hs n (w' :: a) _) (fun vs hv => hV.mono (by ext_tac))
            fun r vs4 e4 hr => ?_
          refine Spec.ret fun vs hv => (WV.cons (ht.mono (by ext_tac)) (hr.mono hv)).eq ?_
          rw [shrW_mod _ _ _ (BitVec.isLt _), shr_word (by omega) hs]

/-! ## The C functions -/

private theorem wval_reidx {vs ws : List (BitVec 64)} : ∀ {a b : List ℕ}, a.length = b.length →
    (∀ k < a.length, vs.getD (a.getD k 0) 0 = ws.getD (b.getD k 0) 0) → wval vs a = wval ws b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, hk => by
      rw [wval, wval, wval_reidx (a := a) (b := b) (by simpa using h)
        (fun k hk' => by simpa using hk (k + 1) (by simpa using hk'))]
      have := hk 0 (by simp)
      simp only [List.getD_cons_zero] at this
      rw [this]

private theorem wv_args {vs : List (BitVec 64)} {a : List ℕ} {s k v : ℕ} (h : s + k ≤ a.length)
    (hv : WV vs ((a.drop s).take k) v) : WV (a.map (vs.getD · 0)) (List.range' s k) v := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [List.mem_range'_1] at hi; simp; omega
  · rw [← hv.2]
    exact wval_reidx (by simp; omega) fun i hi => args_range h i (by simpa using hi)

/-- A product in words and its quotient by a power of two, if one is given: `⌊a·b/2^s⌋` in `n` words. -/
def mulShrWI (sn : Option (ℕ × ℕ)) (a b : List ℕ) : Gen (List ℕ) := do
  let p ← mulWI a b []
  match sn with
  | none => pure p
  | some (s, n) => shrW (s % 64) n (p.drop (s / 64))

/-- What `mulShrWI` computes. -/
def shrV : Option (ℕ × ℕ) → ℕ → ℕ
  | none, v => v
  | some (s, n), v => v / 2 ^ s % 2 ^ (64 * n)

private theorem mulShrWI_spec (ρ₀ : Env Γ₀) (sn : Option (ℕ × ℕ)) (a b : List ℕ) (A B : ℕ) :
    Spec ρ₀ (mulShrWI sn a b) (fun vs => WV vs a A ∧ WV vs b B) (fun r vs => WV vs r (shrV sn (A * B))) := by
  unfold mulShrWI
  refine Spec.start fun vs0 ⟨ha, hb⟩ => ?_
  refine Spec.gen_step (mulWI_spec ρ₀ b B a [] A 0 (by simp)) (fun vs hv => ⟨ha.mono hv, hb.mono hv, WV.nil⟩)
    fun p vs1 e1 hp => ?_
  match sn with
  | none => exact Spec.ret fun vs hv => hp.mono hv
  | some (s, n) =>
    refine Spec.last (shrW_spec ρ₀ (Nat.mod_lt s (by norm_num)) n _ _) (fun vs hv => (hp.mono hv).drop (s / 64))
      fun r vs _ h => h.eq ?_
    rw [shrV, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod, Nat.add_zero]

/-- The name of a product's C function: the bits of the operands and, for a quotient, the exponent and
the bits of the result. -/
def mulName (sn : Option (ℕ × ℕ)) (na nb : ℕ) : String :=
  match sn with
  | none => s!"mul_{64 * na}x{64 * nb}"
  | some (s, n) => s!"mulshr_{64 * na}x{64 * nb}_{s}_{64 * n}"

/-- What a product's C function computes. -/
def mulNote (sn : Option (ℕ × ℕ)) : String :=
  match sn with
  | none => "a * b, all in 64-bit words from the lowest on"
  | some (s, n) => s!"floor(a * b / 2^{s}) mod 2^{64 * n}, all in 64-bit words from the lowest on"

/-- `mulShrWI` by a call of a C function, one for each shape, unless it is so small that a call is not
much shorter. -/
def mulCall (sn : Option (ℕ × ℕ)) (a b : List ℕ) : Gen (List ℕ) :=
  if a.length * b.length ≤ 4 then mulShrWI sn a b else
    Gen.call (mulName sn a.length b.length) .dontCare (a.length + b.length)
      (Gen.noted (mulNote sn) (mulShrWI sn (List.range' 0 a.length) (List.range' a.length b.length)))
      (a ++ b)
      (((List.range a.length).map fun i => s!"a{i}") ++ (List.range b.length).map fun i => s!"b{i}")

private theorem mulCall_spec (ρ₀ : Env Γ₀) (sn : Option (ℕ × ℕ)) (a b : List ℕ) (A B : ℕ) :
    Spec ρ₀ (mulCall sn a b) (fun vs => WV vs a A ∧ WV vs b B) (fun r vs => WV vs r (shrV sn (A * B))) := by
  unfold mulCall
  split
  · exact mulShrWI_spec ρ₀ sn a b A B
  · have tA : ((a ++ b).drop 0).take a.length = a := by simp
    have tB : ((a ++ b).drop a.length).take b.length = b := by simp
    refine Spec.intro fun vs0 ⟨hA, hB⟩ => ?_
    refine Spec.conseq (Spec.call (Spec.noted (mulShrWI_spec _ sn _ _ A B)) (by simp)) (fun vs h => ?_)
      (fun r vs h => ?_)
    · subst h
      refine ⟨fun i hi => ?_, wv_args (by simp) (by rw [tA]; exact hA), wv_args (by simp) (by rw [tB]; exact hB)⟩
      rcases List.mem_append.1 hi with h | h
      · exact hA.1 i h
      · exact hB.1 i h
    · obtain ⟨cw, -, hq, hrl, hrk⟩ := h
      refine ⟨fun i hi => ?_, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
        have := (hrk k hk).1
        rwa [List.getD_eq_getElem _ _ hk] at this
      · rw [← hq.2]; exact wval_reidx hrl fun k hk => (hrk k hk).2

/-- `mulCall` with the shorter operand first, so that fewer shapes occur. -/
def mulOrd (sn : Option (ℕ × ℕ)) (a b : List ℕ) : Gen (List ℕ) :=
  if a.length ≤ b.length then mulCall sn a b else mulCall sn b a

private theorem mulOrd_spec (ρ₀ : Env Γ₀) (sn : Option (ℕ × ℕ)) (a b : List ℕ) (A B : ℕ) :
    Spec ρ₀ (mulOrd sn a b) (fun vs => WV vs a A ∧ WV vs b B) (fun r vs => WV vs r (shrV sn (A * B))) := by
  unfold mulOrd
  split
  · exact mulCall_spec ρ₀ sn a b A B
  · rw [Nat.mul_comm]
    exact (mulCall_spec ρ₀ sn b a B A).conseq (fun _ h => ⟨h.2, h.1⟩) fun _ _ h => h

/-- The product of two numbers in limbs, or its quotient by a power of two in words (`sn`), the low `m`
limbs. -/
def mulShrL (mask : ℕ) (sn : Option (ℕ × ℕ)) (m : ℕ) (a b : List ℕ) : Gen (List ℕ) := do
  let x ← packW a
  let y ← packW b
  let p ← mulOrd sn x y
  unpackW mask m p

theorem mulShrL_spec (ρ₀ : Env Γ₀) {mask : ℕ} (sn : Option (ℕ × ℕ)) (m : ℕ) (a b : List ℕ) :
    Spec ρ₀ (mulShrL mask sn m a b) (fun vs => Has vs mask 0xffffffff ∧ Limbs vs a ∧ Limbs vs b)
      (fun r vs => LV vs r m (shrV sn (lval vs a * lval vs b) % 2 ^ (32 * m))) := by
  unfold mulShrL
  refine Spec.start fun vs0 ⟨hm, ha, hb⟩ => ?_
  refine Spec.gen_step (packW_spec ρ₀ a) (fun vs hv => Limbs.mono ha hv) fun x vs1 e1 hx => ?_
  refine Spec.gen_step (packW_spec ρ₀ b) (fun vs hv => Limbs.mono hb (by ext_tac)) fun y vs2 e2 hy => ?_
  rw [lval_mono ha e1] at hx
  rw [lval_mono hb (e1.trans e2)] at hy
  refine Spec.gen_step (mulOrd_spec ρ₀ sn x y _ _) (fun vs hv => ⟨hx.mono (by ext_tac), hy.mono hv⟩) fun p vs3 e3 h3 => ?_
  refine Spec.last (unpackW_spec ρ₀ (mask := mask) m p _) (fun vs hv => ⟨hm.mono (by ext_tac), h3.mono hv⟩)
    fun r vs hv h => ?_
  rwa [lval_mono ha (show Ext vs0 vs by ext_tac), lval_mono hb (show Ext vs0 vs by ext_tac)]

end Mathri.IR.Lin
