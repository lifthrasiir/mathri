/-
Long-integer helpers of the binary64 `atan`/`asin`/`acos` accurate path as straight-line word
programs (`Mathri.IR.Lin`), over 32-bit limbs.

A number in limbs is stated by `LV vs l n v`: the `n` words `l` are limbs worth `v`. The constant
words `2^32 - 1`, `1` and `0` travel together (`Cst`). On top of `Mathri.IR.LinMul`: the floor of a
quotient by `2^(32k + r)` in `n` limbs (`gShr`), the truncated product (`gMulShr`), the difference
`x - y` of natural numbers, `0` below zero (`gSubSat`), and `2^s` from the word of `s` (`gPow2`).
A callee on two numbers `a`, `b` (`call2_spec`) sees them at its words `0 … na - 1` and
`na … na + nb - 1`.
-/
import Mathri.Atan.F64.CR.Acc
import Mathri.Log2.F64.CR.LinRed
import Mathri.Sin.F64.CR.LinOut

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin
open Mathri.Log2 (ow ow_toNat ow_add ow_mul ow_sub ow_shr ow_shl ow_and ow_and32 ow_sel lval_cons)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Numbers in limbs -/

/-- The `n` words `l` are limbs worth `v`. -/
def LV (vs : List (BitVec 64)) (l : List ℕ) (n v : ℕ) : Prop :=
  Limbs vs l ∧ l.length = n ∧ lval vs l = v

theorem LV.mono {a b : List (BitVec 64)} {l : List ℕ} {n v : ℕ} (h : LV a l n v) (e : Ext a b) :
    LV b l n v :=
  ⟨Limbs.mono h.1 e, h.2.1, by rw [lval_mono h.1 e, h.2.2]⟩

theorem LV.lt {vs : List (BitVec 64)} {l : List ℕ} {n v : ℕ} (h : LV vs l n v) : v < 2 ^ (32 * n) := by
  have := lval_lt h.1; rwa [h.2.1, h.2.2] at this

theorem LV.eq {vs : List (BitVec 64)} {l : List ℕ} {n v v' : ℕ} (h : LV vs l n v) (e : v = v') :
    LV vs l n v' := e ▸ h

theorem LV.take {vs : List (BitVec 64)} {l : List ℕ} {n v : ℕ} (h : LV vs l n v) (m : ℕ) (hm : m ≤ n)
    (hv : v < 2 ^ (32 * m)) : LV vs (l.take m) m v :=
  ⟨Limbs.take h.1 m, by simp [h.2.1, hm], by rw [lval_take h.1, h.2.2, Nat.mod_eq_of_lt hv]⟩

/-- Limb `k` of a number. -/
theorem LV.limb {vs : List (BitVec 64)} {l : List ℕ} {n v k : ℕ} (h : LV vs l n v) (hk : k < n) :
    Has vs (l.getD k 0) (ow (v / 2 ^ (32 * k) % 2 ^ 32)) := by
  have hk' : k < l.length := h.2.1 ▸ hk
  refine ⟨(Mathri.Exp2.limbs_has h.1 hk').1, BitVec.eq_of_toNat_eq ?_⟩
  rw [Mathri.Exp2.lval_limb h.1 hk', h.2.2, ow_toNat (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
    (by norm_num))]

/-- One limb. -/
theorem LV.single {vs : List (BitVec 64)} {i x : ℕ} (h : Has vs i (ow x)) (hx : x < 2 ^ 32) :
    LV vs [i] 1 x :=
  ⟨Limbs.of_has h (by rw [ow_toNat (by omega)]; exact hx), rfl, by
    rw [Mathri.Exp2.lval_single, h.2, ow_toNat (by omega)]⟩

theorem LV.append {vs : List (BitVec 64)} {a b : List ℕ} {na nb va vb : ℕ} (ha : LV vs a na va)
    (hb : LV vs b nb vb) : LV vs (a ++ b) (na + nb) (va + 2 ^ (32 * na) * vb) :=
  ⟨Limbs.append ha.1 hb.1, by simp [ha.2.1, hb.2.1], by rw [lval_append, ha.2.1, ha.2.2, hb.2.2]⟩

/-- `n` zero limbs. -/
theorem LV.zeros {vs : List (BitVec 64)} {z : ℕ} (h : Has vs z 0) : ∀ n, LV vs (List.replicate n z) n 0
  | 0 => ⟨by simp [Limbs], rfl, rfl⟩
  | n + 1 => by
      obtain ⟨h1, h2, h3⟩ := LV.zeros h n
      refine ⟨Limbs.cons.2 ⟨⟨h.1, by rw [h.2]; decide⟩, h1⟩, by simp, ?_⟩
      rw [List.replicate_succ, lval_cons, h3, h.2]; rfl

/-- Zero limbs on top. -/
theorem LV.pad {vs : List (BitVec 64)} {l : List ℕ} {n v z : ℕ} (h : LV vs l n v) (hz : Has vs z 0)
    (m : ℕ) : LV vs (l ++ List.replicate m z) (n + m) v :=
  (h.append (LV.zeros hz m)).eq (by simp)

/-! ## The constant words -/

/-- The words `2^32 - 1`, `1` and `0`. -/
def Cst (vs : List (BitVec 64)) (c : ℕ × ℕ × ℕ) : Prop :=
  Has vs c.1 0xffffffff ∧ Has vs c.2.1 1 ∧ Has vs c.2.2 0

theorem Cst.mono {a b : List (BitVec 64)} {c : ℕ × ℕ × ℕ} (h : Cst a c) (e : Ext a b) : Cst b c :=
  ⟨h.1.mono e, h.2.1.mono e, h.2.2.mono e⟩

def gCst : Gen (ℕ × ℕ × ℕ) := do
  let m ← Gen.emit (.const 0xffffffff)
  let o ← Gen.emit (.const 1)
  let z ← Gen.emit (.const 0)
  return (m, o, z)

theorem gCst_spec (ρ₀ : Env Γ₀) : Spec ρ₀ gCst (fun _ => True) (fun c vs => Cst vs c) := by
  unfold gCst
  refine Spec.start fun vs0 _ => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun m vs1 e1 hm => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun o vs2 e2 ho => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun z vs3 e3 hz => ?_
  exact Spec.ret fun vs hv => ⟨hm.mono (by ext_tac), ho.mono (by ext_tac), hz.mono hv⟩

/-! ## Constants, sums, selections -/

theorem gConst_spec (ρ₀ : Env Γ₀) {c n : ℕ} (hc : c < 2 ^ (32 * n)) :
    Spec ρ₀ (constLimbs c n) (fun _ => True) (fun o vs => LV vs o n c) :=
  (constLimbs_spec ρ₀ c n).conseq (fun _ _ => trivial) fun _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, by rw [h3, Nat.mod_eq_of_lt hc]⟩

/-- `x + y` in one limb more. -/
def gAdd (c : ℕ × ℕ × ℕ) (x y : List ℕ) : Gen (List ℕ) := addRow c.1 none x y

theorem gAdd_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {x y : List ℕ} {n vx vy : ℕ} :
    Spec ρ₀ (gAdd c x y) (fun vs => Cst vs c ∧ LV vs x n vx ∧ LV vs y n vy)
      (fun o vs => LV vs o (n + 1) (vx + vy)) := by
  refine Spec.start fun vs0 ⟨hc, hx, hy⟩ => ?_
  refine Spec.last (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) x y (by rw [hx.2.1, hy.2.1]))
    (fun vs hv => ⟨hc.1.mono hv, rfl, Limbs.mono hx.1 hv, Limbs.mono hy.1 hv⟩)
    fun o vs hv ⟨h1, h2, h3⟩ => ⟨h1, by rw [h2, hx.2.1], ?_⟩
  rw [h3, lval_mono hx.1 hv, lval_mono hy.1 hv, hx.2.2, hy.2.2]; rfl

theorem gSel_spec (ρ₀ : Env Γ₀) {s : ℕ} {w : BitVec 64} {x y : List ℕ} {n vx vy : ℕ} :
    Spec ρ₀ (selLimbs s x y) (fun vs => Has vs s w ∧ LV vs x n vx ∧ LV vs y n vy)
      (fun o vs => LV vs o n (if 0 < w.toNat then vx else vy)) := by
  refine Spec.start fun vs0 ⟨hs, hx, hy⟩ => ?_
  refine Spec.last (selLimbs_spec ρ₀ (c := s) (w := w) x y (by rw [hx.2.1, hy.2.1]))
    (fun vs hv => ⟨hs.mono hv, Limbs.mono hx.1 hv, Limbs.mono hy.1 hv⟩)
    fun o vs hv ⟨h1, h2, h3⟩ => ⟨h1, by rw [h2, hx.2.1], ?_⟩
  rw [h3, lval_mono hx.1 hv, lval_mono hy.1 hv, hx.2.2, hy.2.2]

/-- A selection by a word `0` or `1`. -/
theorem sel01 {α : Type} (b : Bool) (x y : α) :
    (if 0 < (ow (if b then 1 else 0)).toNat then x else y) = if b then x else y := by
  cases b <;> rfl

/-! ## The difference, `0` below zero -/

/-- `x - y` on naturals, in as many limbs as `x`: the top limb of `x - y + 2^(32n)` tells `y ≤ x`. -/
def gSubSat (c : ℕ × ℕ × ℕ) (x y : List ℕ) : Gen (List ℕ) := do
  let t ← subLimbs c.1 c.2.1 x y
  selLimbs (t.getD x.length 0) (t.take x.length) (List.replicate x.length c.2.2)

theorem subSat_top {vx vy n t : ℕ} (hx : vx < 2 ^ (32 * n))
    (ht : t + vy = vx + 2 ^ (32 * n)) :
    (if 0 < t / 2 ^ (32 * n) % 2 ^ 32 then t % 2 ^ (32 * n) else 0) = vx - vy := by
  by_cases h : vy ≤ vx
  · have e : t = (vx - vy) + 2 ^ (32 * n) * 1 := by omega
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.add_mul_mod_self_left]
    rw [Nat.zero_add, show 1 % 2 ^ 32 = 1 from rfl, Mathri.Exp2.ite_t Nat.one_pos]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.div_eq_of_lt (by omega)]; simp; omega

theorem gSubSat_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {x y : List ℕ} {n vx vy : ℕ} :
    Spec ρ₀ (gSubSat c x y) (fun vs => Cst vs c ∧ LV vs x n vx ∧ LV vs y n vy)
      (fun o vs => LV vs o n (vx - vy)) := by
  unfold gSubSat
  refine Spec.start fun vs0 ⟨hc, hx, hy⟩ => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) x y (by rw [hx.2.1, hy.2.1]))
    (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, Limbs.mono hx.1 hv, Limbs.mono hy.1 hv⟩)
    fun t vs1 e1 ⟨ht1, ht2, ht3⟩ => ?_
  rw [lval_mono hy.1 e1, lval_mono hx.1 e1, hx.2.2, hy.2.2, hx.2.1] at ht3
  rw [hx.2.1] at ht2 ⊢
  have hT : LV vs1 t (n + 1) (lval vs1 t) := ⟨ht1, ht2, rfl⟩
  have hlo : LV vs1 (t.take n) n (lval vs1 t % 2 ^ (32 * n)) :=
    ⟨Limbs.take ht1 n, by simp [ht2], lval_take ht1 n⟩
  refine Spec.last (gSel_spec ρ₀ (s := t.getD n 0) (n := n))
    (fun vs hv => ⟨(hT.limb (by omega)).mono hv, hlo.mono hv, (LV.zeros (hc.2.2.mono e1) n).mono hv⟩)
    fun o vs hv h => h.eq ?_
  rw [ow_toNat (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]
  exact subSat_top hx.lt ht3

/-! ## Quotients by powers of two -/

/-- `⌊X/2^(32k + r)⌋ mod 2^(32n)` in `n` limbs, for `r ≤ 32`. -/
def gShr (c : ℕ × ℕ × ℕ) (X : List ℕ) (k r n : ℕ) : Gen (List ℕ) := do
  let p ← Gen.emit (.const (ow r))
  shrWin c.1 p ((X.drop k ++ List.replicate (n + 1) c.2.2).take (n + 1))

theorem shr_mod (a n r : ℕ) (hr : r ≤ 32) :
    a % 2 ^ (32 * (n + 1)) / 2 ^ r % 2 ^ (32 * n) = a / 2 ^ r % 2 ^ (32 * n) := by
  rw [show 2 ^ (32 * (n + 1)) = 2 ^ r * 2 ^ (32 * n + (32 - r)) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem gShr_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {X : List ℕ} {nx vx : ℕ} (k : ℕ) {r : ℕ} (hr : r ≤ 32)
    (n : ℕ) :
    Spec ρ₀ (gShr c X k r n) (fun vs => Cst vs c ∧ LV vs X nx vx)
      (fun o vs => LV vs o n (vx / 2 ^ (32 * k + r) % 2 ^ (32 * n))) := by
  unfold gShr
  refine Spec.start fun vs0 ⟨hc, hX⟩ => ?_
  refine Spec.emit_step (w := ow r) (fun _ _ => rfl) fun p vs1 e1 hp => ?_
  have hD : LV vs1 (X.drop k ++ List.replicate (n + 1) c.2.2) (nx - k + (n + 1)) (vx / 2 ^ (32 * k)) :=
    (LV.pad ⟨Limbs.drop hX.1 k, by simp [hX.2.1], by rw [lval_drop hX.1, hX.2.2]⟩
      hc.2.2 (n + 1)).mono e1
  have hS := hD.take (n + 1) (by omega)
  refine Spec.last (shrWin_spec ρ₀ (mask := c.1) (k := p) (ow_toNat (by omega)) hr _)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hp.mono hv,
      Limbs.mono (Limbs.take hD.1 (n + 1)) hv⟩)
    fun o vs hv ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩
  · rw [h2, List.length_take, hD.2.1]; omega
  · have hl : ((X.drop k ++ List.replicate (n + 1) c.2.2).take (n + 1)).length = n + 1 := by
      rw [List.length_take, hD.2.1]; omega
    rw [h3, hl, Nat.add_sub_cancel, lval_mono (Limbs.take hD.1 (n + 1)) hv, lval_take hD.1, hD.2.2,
      shr_mod _ _ _ hr, Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- `⌊X/2^(32k + r)⌋` in `n` limbs, when it fits. -/
theorem gShr_spec' (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {X : List ℕ} {nx vx : ℕ} (k : ℕ) {r : ℕ} (hr : r ≤ 32)
    (n : ℕ) (hb : vx / 2 ^ (32 * k + r) < 2 ^ (32 * n)) :
    Spec ρ₀ (gShr c X k r n) (fun vs => Cst vs c ∧ LV vs X nx vx)
      (fun o vs => LV vs o n (vx / 2 ^ (32 * k + r))) :=
  (gShr_spec ρ₀ k hr n).conseq (fun _ h => h) fun _ _ h => h.eq (Nat.mod_eq_of_lt hb)

/-- The truncated product `⌊a·b/2^(32k + r)⌋` in `n` limbs. -/
def gMulShr (c : ℕ × ℕ × ℕ) (a b : List ℕ) (k r n : ℕ) : Gen (List ℕ) := do
  let p ← mulLimbs c.1 a b
  gShr c p k r n

theorem gMulShr_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {a b : List ℕ} {na nb va vb : ℕ}
    (hab : na * nb ≤ 2 ^ 20) (k : ℕ) {r : ℕ} (hr : r ≤ 32) (n : ℕ)
    (hb : va * vb / 2 ^ (32 * k + r) < 2 ^ (32 * n)) :
    Spec ρ₀ (gMulShr c a b k r n) (fun vs => Cst vs c ∧ LV vs a na va ∧ LV vs b nb vb)
      (fun o vs => LV vs o n (va * vb / 2 ^ (32 * k + r))) := by
  unfold gMulShr
  refine Spec.start fun vs0 ⟨hc, ha, hb'⟩ => ?_
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := c.1) a b (by rw [ha.2.1, hb'.2.1]; exact hab))
    (fun vs hv => ⟨hc.1.mono hv, Limbs.mono ha.1 hv, Limbs.mono hb'.1 hv⟩)
    fun p vs1 e1 ⟨h1, h2, h3⟩ => ?_
  have hP : LV vs1 p (na + nb) (va * vb) :=
    ⟨h1, by rw [h2, ha.2.1, hb'.2.1], by rw [h3, lval_mono ha.1 e1, lval_mono hb'.1 e1, ha.2.2, hb'.2.2]⟩
  exact Spec.last (gShr_spec' ρ₀ k hr n hb) (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv⟩)
    fun _ _ _ h => h

/-! ## Words -/

/-- `a - b` on natural numbers (`0` below zero), for words. -/
def gSubW (c : ℕ × ℕ × ℕ) (a b : ℕ) : Gen ℕ := do
  let t ← Gen.emit (.sub a b)
  let l ← Gen.emit (.ltu a b)
  Gen.emit (.sel l c.2.2 t)

theorem gSubW_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {a b A B : ℕ} (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) :
    Spec ρ₀ (gSubW c a b) (fun vs => Cst vs c ∧ Has vs a (ow A) ∧ Has vs b (ow B))
      (fun o vs => Has vs o (ow (A - B))) := by
  unfold gSubW
  refine Spec.start fun vs0 ⟨hc, ha, hb⟩ => ?_
  refine Spec.emit_step (w := ow A - ow B) (fun vs hv => sem_sub (ha.mono hv) (hb.mono hv))
    fun t vs1 e1 ht => ?_
  refine Spec.emit_step (w := ow (if A < B then 1 else 0))
    (fun vs hv => by rw [sem_ltu (ha.mono (by ext_tac)) (hb.mono (by ext_tac)), Mathri.Log2.ow_ltu hA hB])
    fun l vs2 e2 hl => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_sel (hl.mono hv) (hc.2.2.mono (by ext_tac)) (ht.mono (by ext_tac))], trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  by_cases h : A < B
  · rw [show (ow (if A < B then 1 else 0)).toNat = 1 by simp [h], Mathri.Exp2.ite_t Nat.one_pos,
      Nat.sub_eq_zero_of_le h.le]; rfl
  · rw [show (ow (if A < B then 1 else 0)).toNat = 0 by simp [h], Mathri.Exp2.ite_f (Nat.lt_irrefl 0)]
    exact ow_sub (by omega) hA

/-! ## Powers of two -/

/-- The limbs `i, …, i + n - 1` of `P·2^(32q)` (`P` the word `p`, `q` the word `q`). -/
def gPowLimbs (c : ℕ × ℕ × ℕ) (p q : ℕ) : ℕ → ℕ → Gen (List ℕ)
  | _, 0 => pure []
  | i, n + 1 => do
      let ci ← Gen.emit (.const (ow i))
      let x ← Gen.emit (.xor q ci)
      let e ← Gen.emit (.ltu x c.2.1)
      let l ← Gen.emit (.sel e p c.2.2)
      let r ← gPowLimbs c p q (i + 1) n
      return l :: r

theorem xor_ow_lt1 {Q i : ℕ} (hQ : Q < 2 ^ 64) (hi : i < 2 ^ 64) :
    (if ((ow Q) ^^^ (ow i)).toNat < (1 : BitVec 64).toNat then (1 : BitVec 64) else 0) =
      ow (if Q = i then 1 else 0) := by
  have e : ((ow Q) ^^^ (ow i)).toNat = 0 ↔ Q = i := by
    constructor
    · intro h
      have : (ow Q) ^^^ (ow i) = 0 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
      have h2 : ow Q = ow i := by
        have := congrArg (· ^^^ ow i) this
        simpa [BitVec.xor_assoc] using this
      have := congrArg BitVec.toNat h2
      rwa [ow_toNat hQ, ow_toNat hi] at this
    · intro h; subst h; simp
  by_cases h : Q = i
  · simp only [h, ↓reduceIte]
    rw [show ((ow i) ^^^ (ow i)).toNat = 0 by simp]
    rfl
  · rw [Mathri.Exp2.ite_f (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega), Mathri.Exp2.ite_f h]; rfl

theorem pow_limbs_step {Q i n Pv : ℕ} :
    (if Q = i then Pv else 0) + 2 ^ (32 * 1) *
        (if i + 1 ≤ Q ∧ Q < i + 1 + n then 2 ^ (32 * (Q - (i + 1))) * Pv else 0) =
      if i ≤ Q ∧ Q < i + (n + 1) then 2 ^ (32 * (Q - i)) * Pv else 0 := by
  by_cases h : Q = i
  · subst h; simp
  · rw [Mathri.Exp2.ite_f h, Nat.zero_add]
    by_cases h2 : i + 1 ≤ Q ∧ Q < i + 1 + n
    · rw [Mathri.Exp2.ite_t h2, Mathri.Exp2.ite_t (by omega), show Q - i = (Q - (i + 1)) + 1 by omega,
        Nat.mul_add, Nat.pow_add]; ring
    · rw [Mathri.Exp2.ite_f h2, Mathri.Exp2.ite_f (by omega), Nat.mul_zero]

theorem gPowLimbs_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {p q Pv Q : ℕ} (hP : Pv < 2 ^ 32)
    (hQ : Q < 2 ^ 64) :
    ∀ i n, i + n < 2 ^ 64 →
      Spec ρ₀ (gPowLimbs c p q i n) (fun vs => Cst vs c ∧ Has vs p (ow Pv) ∧ Has vs q (ow Q))
        (fun o vs => LV vs o n (if i ≤ Q ∧ Q < i + n then 2 ^ (32 * (Q - i)) * Pv else 0))
  | i, 0, _ => by
      unfold gPowLimbs
      exact Spec.pure fun vs _ => ⟨by simp [Limbs], rfl, by simp [lval]⟩
  | i, n + 1, hin => by
      unfold gPowLimbs
      refine Spec.start fun vs0 ⟨hc, hp, hq⟩ => ?_
      refine Spec.emit_step (w := ow i) (fun _ _ => rfl) fun ci vs1 e1 hci => ?_
      refine Spec.emit_step (w := ow Q ^^^ ow i)
        (fun vs hv => sem_xor (hq.mono (by ext_tac)) (hci.mono hv)) fun x vs2 e2 hx => ?_
      refine Spec.emit_step (w := ow (if Q = i then 1 else 0))
        (fun vs hv => by rw [sem_ltu (hx.mono hv) (hc.2.1.mono (by ext_tac)), xor_ow_lt1 hQ (by omega)])
        fun e vs3 e3 he => ?_
      refine Spec.emit_step (w := if Q = i then ow Pv else 0)
        (fun vs hv => by
          rw [sem_sel (he.mono hv) (hp.mono (by ext_tac)) (hc.2.2.mono (by ext_tac))]
          by_cases h : Q = i <;> simp [h]) fun l vs4 e4 hl => ?_
      refine Spec.gen_step (gPowLimbs_spec ρ₀ hP hQ (i + 1) n (by omega))
        (fun vs hv => ⟨hc.mono (by ext_tac), hp.mono (by ext_tac), hq.mono (by ext_tac)⟩)
        fun r vs5 e5 hr => Spec.ret fun vs hv => ?_
      have hl' : LV vs [l] 1 (if Q = i then Pv else 0) :=
        LV.single (by have := hl.mono (e5.trans hv); split_ifs at this ⊢ <;> simpa using this)
          (by split_ifs <;> omega)
      have hA := hl'.append (hr.mono hv)
      refine ⟨hA.1, by simp [hr.2.1], ?_⟩
      have h3 := hA.2.2
      rw [List.singleton_append] at h3
      rw [h3]; exact pow_limbs_step

/-- `2^s mod 2^(32n)` in `n` limbs, from the word of `s < 2^32`. -/
def gPow2 (c : ℕ × ℕ × ℕ) (s n : ℕ) : Gen (List ℕ) := do
  let c31 ← Gen.emit (.const (ow 31))
  let r ← Gen.emit (.and s c31)
  let p ← Gen.emit (.shlv c.2.1 r)
  let q ← Gen.emit (.shr s 5)
  gPowLimbs c p q 0 n

theorem pow2_split (S n : ℕ) :
    (if 0 ≤ S / 32 ∧ S / 32 < 0 + n then 2 ^ (32 * (S / 32 - 0)) * 2 ^ (S % 32) else 0) =
      2 ^ S % 2 ^ (32 * n) := by
  have hS : 2 ^ (32 * (S / 32)) * 2 ^ (S % 32) = 2 ^ S := by
    rw [← Nat.pow_add, Nat.div_add_mod]
  by_cases h : S / 32 < n
  · rw [Mathri.Exp2.ite_t ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero, hS,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
  · rw [Mathri.Exp2.ite_f (by omega), Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))]

theorem gPow2_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {s S : ℕ} (hS : S < 2 ^ 32) (n : ℕ) (hn : n < 2 ^ 32) :
    Spec ρ₀ (gPow2 c s n) (fun vs => Cst vs c ∧ Has vs s (ow S))
      (fun o vs => LV vs o n (2 ^ S % 2 ^ (32 * n))) := by
  unfold gPow2
  refine Spec.start fun vs0 ⟨hc, hs⟩ => ?_
  refine Spec.emit_step (w := ow 31) (fun _ _ => rfl) fun c31 vs1' e1' hc31 => ?_
  refine Spec.emit_step (w := ow (S % 32)) (fun vs hv => by
      rw [sem_and (hs.mono (by ext_tac)) (hc31.mono hv)]
      refine BitVec.eq_of_toNat_eq ?_
      rw [show ow 31 = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl, Mathri.Exp2.bv_and_mask _ _ (by norm_num),
        ow_toNat (by omega), ow_toNat (by omega)]; rfl) fun r vs1'' e1'' hr => ?_
  refine Spec.emit_step (w := ow (2 ^ (S % 32))) (fun vs hv => by
      rw [sem_shlv (hc.2.1.mono (by ext_tac)) (hr.mono hv)]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_shiftLeft, ow_toNat (by omega), ow_toNat (Nat.pow_lt_pow_right (by norm_num) (by omega)),
        Nat.mod_eq_of_lt (a := S % 32) (by omega), show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))])
    fun p vs1 e1 hp => ?_
  refine Spec.emit_step (w := ow (S / 32))
    (fun vs hv => by rw [sem_shr (hs.mono (by ext_tac)), ow_shr (by omega)]; rfl) fun q vs2 e2 hq => ?_
  refine Spec.last (gPowLimbs_spec ρ₀ (Pv := 2 ^ (S % 32)) (Q := S / 32)
      (Nat.pow_lt_pow_right (by norm_num) (by omega)) (by omega) 0 n (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hp.mono (by ext_tac), hq.mono hv⟩)
    fun o vs _ h => h.eq (pow2_split S n)

/-! ## What the word program needs of the data -/

/-- Every entry of the seeds and of `Q` below `2^14`, every entry of `T`, the coefficients and
`PI2` below `2^191` (stated on the elements, so the kernel walks each list once). -/
def ArcLinOK (D : ArcAccData) : Bool :=
  D.SD.all (fun v => decide (v < 2 ^ 14)) && D.RD.all (fun v => decide (v < 2 ^ 14)) &&
    D.Q.all (fun v => decide (v < 2 ^ 14)) && D.T.all (fun v => decide (v < 2 ^ 191)) &&
    D.C.all (fun c => decide (c < 2 ^ 191)) && decide (D.PI2 < 2 ^ 191)

/-- Every entry of a list read with default `0`, from a bound on its elements. -/
theorem getD_lt_of_all {L : List ℕ} {b : ℕ} (h : L.all (fun v => decide (v < b)) = true) (hb : 0 < b)
    (i : ℕ) : L.getD i 0 < b := by
  rw [List.all_eq_true] at h
  rw [List.getD_eq_getElem?_getD]
  cases hL : L[i]? with
  | none => simpa using hb
  | some v => simpa using h v (List.mem_of_getElem? hL)

private theorem arcLinOK_parts {D : ArcAccData} (h : ArcLinOK D = true) :
    D.SD.all (fun v => decide (v < 2 ^ 14)) = true ∧ D.RD.all (fun v => decide (v < 2 ^ 14)) = true ∧
      D.Q.all (fun v => decide (v < 2 ^ 14)) = true ∧ D.T.all (fun v => decide (v < 2 ^ 191)) = true ∧
      (∀ c ∈ D.C, c < 2 ^ 191) ∧ D.PI2 < 2 ^ 191 := by
  simp only [ArcLinOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6⟩
  simpa [List.all_eq_true] using h5

theorem ArcLinOK.sd {D : ArcAccData} (h : ArcLinOK D = true) {i : ℕ} (_hi : i < 1024) :
    D.SD.getD i 0 < 2 ^ 14 := getD_lt_of_all (arcLinOK_parts h).1 (by norm_num) i

theorem ArcLinOK.rd {D : ArcAccData} (h : ArcLinOK D = true) {i : ℕ} (_hi : i < 1024) :
    D.RD.getD i 0 < 2 ^ 14 := getD_lt_of_all (arcLinOK_parts h).2.1 (by norm_num) i

theorem ArcLinOK.q {D : ArcAccData} (h : ArcLinOK D = true) {i : ℕ} (_hi : i < 1024) :
    D.Q.getD i 0 < 2 ^ 14 := getD_lt_of_all (arcLinOK_parts h).2.2.1 (by norm_num) i

theorem ArcLinOK.t {D : ArcAccData} (h : ArcLinOK D = true) {j : ℕ} (_hj : j < 256) :
    D.T.getD j 0 < 2 ^ 191 := getD_lt_of_all (arcLinOK_parts h).2.2.2.1 (by norm_num) j

theorem ArcLinOK.c {D : ArcAccData} (h : ArcLinOK D = true) : ∀ c ∈ D.C, c < 2 ^ 191 :=
  (arcLinOK_parts h).2.2.2.2.1

theorem ArcLinOK.pi {D : ArcAccData} (h : ArcLinOK D = true) : D.PI2 < 2 ^ 191 :=
  (arcLinOK_parts h).2.2.2.2.2

/-- A table of 1024 words. -/
def wTab (A : List ℕ) : List (BitVec 64) := (List.range 1024).map fun i => ow (A.getD i 0)

theorem wTab_read {A : List ℕ} {i : ℕ} (hi : i < 1024) :
    (wTab A).getD (((ow i).setWidth 32).toNat % (wTab A).length) 0 = ow (A.getD i 0) := by
  have hl : (wTab A).length = 1024 := by simp [wTab]
  rw [BitVec.toNat_setWidth, ow_toNat (by omega), Nat.mod_eq_of_lt (a := i) (by omega), hl,
    Nat.mod_eq_of_lt hi]
  simp [wTab, hi]

/-! ## The seeds -/

/-- The index `⌊Z/2^180⌋ mod 1024` of a seed, from the top limb of `Z < 2^192`. -/
theorem seed_idx {Z : ℕ} (hZ : Z < 2 ^ 192) :
    Z / 2 ^ (32 * 5) % 2 ^ 32 / 2 ^ 20 % 2 ^ 10 = Z / 2 ^ 180 % 1024 := by
  rw [Nat.mod_eq_of_lt (a := Z / 2 ^ (32 * 5)) (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega),
    Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rfl

/-- The seed `A[⌊Z/2^180⌋ mod 1024]·2^178` in `n ≥ 6` limbs, from the 6 limbs of `Z`, for `A` below
`2^14`. -/
def gSeed (c : ℕ × ℕ × ℕ) (A : List ℕ) (Z : List ℕ) (n : ℕ) : Gen (List ℕ) := do
  let t ← Gen.emit (.shr (Z.getD 5 0) 20)
  let m ← Gen.emit (.const (ow (2 ^ 10 - 1)))
  let i ← Gen.emit (.and t m)
  let a ← Gen.emit (.tab (wTab A) i)
  let s ← Gen.emit (.shl a 18)
  return List.replicate 5 c.2.2 ++ [s] ++ List.replicate (n - 6) c.2.2

theorem gSeed_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {A Z : List ℕ} {Zv : ℕ} (n : ℕ) (hn : 6 ≤ n)
    (hA : ∀ i < 1024, A.getD i 0 < 2 ^ 14) :
    Spec ρ₀ (gSeed c A Z n) (fun vs => Cst vs c ∧ LV vs Z 6 Zv)
      (fun o vs => LV vs o n (A.getD (Zv / 2 ^ 180 % 1024) 0 * 2 ^ 178)) := by
  unfold gSeed
  refine Spec.start fun vs0 ⟨hc, hZ⟩ => ?_
  have hZlt := hZ.lt
  have hz5 := hZ.limb (k := 5) (by norm_num)
  set I := Zv / 2 ^ 180 % 1024 with hI
  have hIl : I < 1024 := Nat.mod_lt _ (by norm_num)
  have hAI := hA I hIl
  refine Spec.emit_step (w := ow (Zv / 2 ^ (32 * 5) % 2 ^ 32 / 2 ^ 20))
    (fun vs hv => by rw [sem_shr (hz5.mono hv), ow_shr (by omega)]) fun t vs1 e1 ht => ?_
  refine Spec.emit_step (w := ow (2 ^ 10 - 1)) (fun _ _ => rfl) fun m vs2 e2 hm => ?_
  refine Spec.emit_step (w := ow I) (fun vs hv => by
      rw [sem_and (ht.mono (by ext_tac)) (hm.mono hv), ow_and (by omega) (by norm_num), seed_idx hZlt])
    fun i vs3 e3 hi => ?_
  refine Spec.emit_step (w := ow (A.getD I 0)) (fun vs hv => by
      simp only [Ins.sem]; rw [(hi.mono hv).2, wTab_read hIl]) fun a vs4 e4 ha => ?_
  refine Spec.emit_step (w := ow (A.getD I 0 * 2 ^ 18))
    (fun vs hv => by rw [sem_shl (ha.mono hv), ow_shl]) fun s vs5 e5 hs => ?_
  refine Spec.ret fun vs hv => ?_
  have hz := hc.2.2.mono (show Ext vs0 vs by ext_tac)
  have h1 := ((LV.zeros hz 5).append (LV.single (hs.mono hv) (by omega))).append (LV.zeros hz (n - 6))
  refine ⟨h1.1, by rw [h1.2.1]; omega, by rw [h1.2.2]; ring⟩

/-! ## Calls on two numbers -/

theorem args_range {vs : List (BitVec 64)} {a : List ℕ} {s k : ℕ} (h : s + k ≤ a.length) (i : ℕ)
    (hi : i < k) :
    (a.map (vs.getD · 0)).getD ((List.range' s k).getD i 0) 0 =
      vs.getD (((a.drop s).take k).getD i 0) 0 := by
  have e1 : (List.range' s k).getD i 0 = s + i := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range']; simp
  have e2 : ((a.drop s).take k).getD i 0 = a.getD (s + i) 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]; simp
  have hlt : s + i < a.length := by omega
  rw [e1, e2]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

theorem lval_args {vs : List (BitVec 64)} {a : List ℕ} {s k : ℕ} (h : s + k ≤ a.length) :
    lval (a.map (vs.getD · 0)) (List.range' s k) = lval vs ((a.drop s).take k) :=
  lval_reidx (by simp; omega) fun i hi => args_range h i (by simpa using hi)

theorem limbs_args {vs : List (BitVec 64)} {a : List ℕ} {s k : ℕ} (h : s + k ≤ a.length)
    (hl : Limbs vs ((a.drop s).take k)) :
    Limbs (a.map (vs.getD · 0)) (List.range' s k) :=
  Limbs.reidx (by simp; omega) hl fun i hi => by
    simp only [List.length_range'] at hi
    refine ⟨?_, args_range h i hi⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range']; simp; omega

/-- **A call on two numbers**: if the callee computes `f va vb` in `m` limbs from `va` at its words
`0 … na - 1` and `vb` at `na … na + nb - 1`, the call does from `a` and `b`. -/
theorem call2_spec (ρ₀ : Env Γ₀) {name : String} {hint : Inline} {g : Gen (List ℕ)} {na nb m va vb v : ℕ}
    (hg : Spec (Γ₀ := []) .nil g
      (fun vs => LV vs (List.range' 0 na) na va ∧ LV vs (List.range' na nb) nb vb)
      (fun r vs => LV vs r m v))
    {a b : List ℕ} (hal : a.length = na) (hbl : b.length = nb) :
    Spec ρ₀ (Gen.call name hint (na + nb) g (a ++ b)) (fun vs => LV vs a na va ∧ LV vs b nb vb)
      (fun r vs => LV vs r m v) := by
  have hl : (a ++ b).length = na + nb := by simp [hal, hbl]
  have tA : ((a ++ b).drop 0).take na = a := by simp [hal]
  have tB : ((a ++ b).drop na).take nb = b := by
    rw [show na = a.length from hal.symm, List.drop_left]; exact List.take_of_length_le (by omega)
  refine Spec.intro fun vs0 ⟨hA, hB⟩ => ?_
  refine Spec.conseq ((Spec.call (name := name) (hint := hint) hg hl).frame (ext_stable vs0))
    (fun vs h => ?_) (fun r vs h => ?_)
  · subst h
    have aA := lval_args (vs := vs) (a := a ++ b) (s := 0) (k := na) (by omega)
    have aB := lval_args (vs := vs) (a := a ++ b) (s := na) (k := nb) (by omega)
    rw [tA] at aA; rw [tB] at aB
    refine ⟨⟨fun ix hix => ?_, ⟨limbs_args (by omega) (by rw [tA]; exact hA.1), by simp, by rw [aA, hA.2.2]⟩,
      ⟨limbs_args (by omega) (by rw [tB]; exact hB.1), by simp, by rw [aB, hB.2.2]⟩⟩, [], by simp⟩
    rcases List.mem_append.1 hix with h | h
    · exact (hA.1 ix h).1
    · exact (hB.1 ix h).1
  · obtain ⟨⟨cw, ⟨us, rfl⟩, ⟨hq1, hq2, hq3⟩, hrl, hrk⟩, -⟩ := h
    exact ⟨Limbs.reidx (by rw [hrl]) hq1 hrk, by rw [hrl, hq2],
      by rw [lval_reidx (by rw [hrl]) (fun k hk => (hrk k hk).2), hq3]⟩

end Mathri.Atan
