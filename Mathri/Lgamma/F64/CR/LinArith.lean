/-
Signed fixed point on 32-bit limbs for the word programs of the accurate path of `lgamma` and
`tgamma`: a signed value `v`, `|v| < 2^255`, is 8 limbs worth `v mod 2^256` (`SV`). Sum and
difference, negation, the truncated product `Mathri.Lgamma.fmul` from sign and magnitude
(`gFmul`), Horner's scheme `Mathri.Lgamma.fhor` over a table of coefficients (`gFhor`, `coefTab`),
the leading bit (`gLg256`) and the right shift by a variable amount (`gShrVar`).
-/
module

public import Mathri.IR.LinLong
public import Mathri.Lgamma.F64.CR.Acc

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Signed values -/

/-- `v mod 2^256`, the two's complement. -/
def w256 (v : ℤ) : ℕ := (v % 2 ^ 256).toNat

/-- The 8 limbs `l` hold the signed value `v`. -/
def SV (vs : List (BitVec 64)) (l : List ℕ) (v : ℤ) : Prop := LV vs l 8 (w256 v) ∧ |v| < 2 ^ 255

theorem SV.mono {a b : List (BitVec 64)} {l : List ℕ} {v : ℤ} (h : SV a l v) (e : Ext a b) :
    SV b l v := ⟨h.1.mono e, h.2⟩

theorem SV.eq {vs : List (BitVec 64)} {l : List ℕ} {v v' : ℤ} (h : SV vs l v) (e : v = v') :
    SV vs l v' := e ▸ h

theorem w256_lt (v : ℤ) : w256 v < 2 ^ 256 := by unfold w256; omega

theorem w256_nat {n : ℕ} (h : n < 2 ^ 256) : w256 (n : ℤ) = n := by unfold w256; omega

theorem SV.ofNat {vs : List (BitVec 64)} {l : List ℕ} {n : ℕ} (h : LV vs l 8 n) (hn : n < 2 ^ 255) :
    SV vs l (n : ℤ) := by
  refine ⟨h.eq (w256_nat (lt_trans hn (by norm_num))).symm, ?_⟩
  rw [abs_of_nonneg (Int.natCast_nonneg n)]; exact_mod_cast hn

theorem SV.nat {vs : List (BitVec 64)} {l : List ℕ} {v : ℤ} (h : SV vs l v) (h0 : 0 ≤ v) :
    LV vs l 8 v.toNat := by
  refine h.1.eq ?_
  have := h.2
  rw [abs_of_nonneg h0] at this
  unfold w256; omega

/-- `n` limbs of a value modulo `2^(32n)`. -/
theorem LV.takeMod {vs : List (BitVec 64)} {l : List ℕ} {n v : ℕ} (h : LV vs l n v) (m : ℕ)
    (hm : m ≤ n) : LV vs (l.take m) m (v % 2 ^ (32 * m)) :=
  ⟨Limbs.take h.1 m, by simp [h.2.1, hm], by rw [lval_take h.1, h.2.2]⟩

/-- The limbs from `k` on. -/
theorem LV.dropDiv {vs : List (BitVec 64)} {l : List ℕ} {n v : ℕ} (h : LV vs l n v) (k : ℕ) :
    LV vs (l.drop k) (n - k) (v / 2 ^ (32 * k)) :=
  ⟨Limbs.drop h.1 k, by simp [h.2.1], by rw [lval_drop h.1, h.2.2]⟩

/-! ## Sums and differences -/

/-- `x + y` modulo `2^256`. -/
def gSAdd (c : ℕ × ℕ × ℕ) (x y : List ℕ) : Gen (List ℕ) := do
  let t ⇐ gAdd c x y
  return t.take 8

theorem gSAdd_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {x y : List ℕ} {a b : ℤ} (h : |a + b| < 2 ^ 255) :
    Spec ρ₀ (gSAdd c x y) (fun vs => Cst vs c ∧ SV vs x a ∧ SV vs y b)
        (fun o vs => SV vs o (a + b)) := by
  unfold gSAdd
  refine Spec.start fun vs0 ⟨hc, hx, hy⟩ => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 8))
    (fun vs hv => ⟨hc.mono hv, hx.1.mono hv, hy.1.mono hv⟩) fun t vs1 e1 ht => ?_
  refine Spec.ret fun vs hv => ⟨((LV.takeMod ht 8 (by omega)).mono hv).eq ?_, h⟩
  unfold w256; omega

/-- `x - y` modulo `2^256`. -/
def gSSub (c : ℕ × ℕ × ℕ) (x y : List ℕ) : Gen (List ℕ) := do
  let t ⇐ subLimbs c.1 c.2.1 x y
  return t.take 8

theorem gSubL_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {x y : List ℕ} {n vx vy : ℕ} :
    Spec ρ₀ (subLimbs c.1 c.2.1 x y) (fun vs => Cst vs c ∧ LV vs x n vx ∧ LV vs y n vy)
      (fun o vs => LV vs o (n + 1) (vx + 2 ^ (32 * n) - vy)) := by
  refine Spec.start fun vs0 ⟨hc, hx, hy⟩ => ?_
  refine Spec.last (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) x y (by rw [hx.2.1, hy.2.1]))
    (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, Limbs.mono hx.1 hv, Limbs.mono hy.1 hv⟩)
    fun o vs hv ⟨h1, h2, h3⟩ => ⟨h1, by rw [h2, hx.2.1], ?_⟩
  rw [lval_mono hx.1 hv, lval_mono hy.1 hv, hx.2.2, hy.2.2, hx.2.1] at h3
  omega

theorem gSSub_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {x y : List ℕ} {a b : ℤ} (h : |a - b| < 2 ^ 255) :
    Spec ρ₀ (gSSub c x y) (fun vs => Cst vs c ∧ SV vs x a ∧ SV vs y b)
        (fun o vs => SV vs o (a - b)) := by
  unfold gSSub
  refine Spec.start fun vs0 ⟨hc, hx, hy⟩ => ?_
  refine Spec.gen_step (gSubL_spec ρ₀ (c := c) (n := 8))
    (fun vs hv => ⟨hc.mono hv, hx.1.mono hv, hy.1.mono hv⟩) fun t vs1 e1 ht => ?_
  refine Spec.ret fun vs hv => ⟨((LV.takeMod ht 8 (by omega)).mono hv).eq ?_, h⟩
  have hb := w256_lt b
  unfold w256 at hb ⊢; omega

/-! ## Signs -/

/-- `-x` modulo `2^256`. -/
def gNeg (c : ℕ × ℕ × ℕ) (x : List ℕ) : Gen (List ℕ) := gSSub c (List.replicate 8 c.2.2) x

theorem SV.zero {vs : List (BitVec 64)} {z : ℕ} (h : Has vs z 0) : SV vs (List.replicate 8 z) 0 :=
  ⟨(LV.zeros h 8).eq (by simp [w256]), by norm_num⟩

theorem gNeg_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {x : List ℕ} {a : ℤ} :
    Spec ρ₀ (gNeg c x) (fun vs => Cst vs c ∧ SV vs x a) (fun o vs => SV vs o (-a)) := by
  refine Spec.start fun vs0 ⟨hc, hx⟩ => ?_
  refine Spec.last (gSSub_spec ρ₀ (c := c) (a := 0) (b := a)
      (by rw [zero_sub, abs_neg]; exact hx.2))
    (fun vs hv => ⟨hc.mono hv, SV.zero (hc.2.2.mono hv), hx.mono hv⟩)
    fun o vs _ h => h.eq (zero_sub a)

/-- `-x` when the word `s` is `1`, `x` when it is `0`. -/
def gCneg (c : ℕ × ℕ × ℕ) (s : ℕ) (x : List ℕ) : Gen (List ℕ) := do
  let n ⇐ gNeg c x
  selLimbs s n x

theorem gCneg_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {s : ℕ} {b : Bool} {x : List ℕ} {a : ℤ} :
    Spec ρ₀ (gCneg c s x) (fun vs => Cst vs c ∧ Has vs s (ow (if b then 1 else 0)) ∧ SV vs x a)
      (fun o vs => SV vs o (if b then -a else a)) := by
  unfold gCneg
  refine Spec.start fun vs0 ⟨hc, hs, hx⟩ => ?_
  refine Spec.gen_step (gNeg_spec ρ₀ (c := c) (a := a)) (fun vs hv => ⟨hc.mono hv, hx.mono hv⟩)
    fun n vs1 e1 hn => ?_
  refine Spec.last (gSel_spec ρ₀ (s := s) (w := ow (if b then 1 else 0)) (n := 8))
    (fun vs hv => ⟨hs.mono (by ext_tac), hn.1.mono hv, hx.1.mono (by ext_tac)⟩)
    fun o vs _ h => ⟨h.eq (by rw [sel01]; cases b <;> rfl), ?_⟩
  cases b
  · exact hx.2
  · simpa using hx.2

/-- The word `1` if `x < 0`, else `0`. -/
def gSign (x : List ℕ) : Gen ℕ := Gen.emit (.shr (x.getD 7 0) 31)

theorem sign_word {v : ℤ} (h : |v| < 2 ^ 255) :
    w256 v / 2 ^ (32 * 7) % 2 ^ 32 / 2 ^ 31 = if decide (v < 0) then 1 else 0 := by
  rw [abs_lt] at h
  unfold w256
  by_cases hv : v < 0
  · simp only [hv, decide_true, ↓reduceIte]; omega
  · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem gSign_spec (ρ₀ : Env Γ₀) {x : List ℕ} {a : ℤ} :
    Spec ρ₀ (gSign x) (fun vs => SV vs x a)
      (fun o vs => Has vs o (ow (if decide (a < 0) then 1 else 0))) := by
  unfold gSign
  refine Spec.start fun vs0 hx => ?_
  have h7 := hx.1.limb (k := 7) (by norm_num)
  have hw := sign_word hx.2
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial)
      (w := ow (if decide (a < 0) then 1 else 0)))
    (fun vs hv => ⟨by rw [sem_shr (h7.mono hv), ow_shr (by omega), hw], trivial⟩)
    fun _ _ _ h => h.1

/-- The sign and the magnitude. -/
def gAbs (c : ℕ × ℕ × ℕ) (x : List ℕ) : Gen (ℕ × List ℕ) := do
  let s ⇐ gSign x
  let m ⇐ gCneg c s x
  return (s, m)

theorem gAbs_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {x : List ℕ} {a : ℤ} :
    Spec ρ₀ (gAbs c x) (fun vs => Cst vs c ∧ SV vs x a)
      (fun o vs => Has vs o.1 (ow (if decide (a < 0) then 1 else 0)) ∧ LV vs o.2 8 a.natAbs) := by
  unfold gAbs
  refine Spec.start fun vs0 ⟨hc, hx⟩ => ?_
  refine Spec.gen_step (gSign_spec ρ₀ (a := a)) (fun vs hv => hx.mono hv) fun s vs1 e1 hs => ?_
  refine Spec.gen_step (gCneg_spec ρ₀ (c := c) (s := s) (b := decide (a < 0)) (a := a))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv, hx.mono (by ext_tac)⟩) fun m vs2 e2 hm => ?_
  refine Spec.ret fun vs hv => ⟨hs.mono (by ext_tac), ?_⟩
  have h0 : (if decide (a < 0) = true then -a else a) = (a.natAbs : ℤ) := by
    by_cases h : a < 0 <;> simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
      <;> omega
  have hn : a.natAbs < 2 ^ 256 := by
    have := hx.2; rw [abs_lt] at this; omega
  exact ((hm.mono hv).eq h0).1.eq (w256_nat hn)

/-- A sign and a magnitude as a signed value. -/
theorem gCneg_mag_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {s : ℕ} {b : Bool} {x : List ℕ} {n : ℕ}
    (hn : n < 2 ^ 255) :
    Spec ρ₀ (gCneg c s x) (fun vs => Cst vs c ∧ Has vs s (ow (if b then 1 else 0)) ∧ LV vs x 8 n)
      (fun o vs => SV vs o (if b then -(n : ℤ) else n)) := by
  refine Spec.start fun vs0 ⟨hc, hs, hx⟩ => ?_
  exact Spec.last (gCneg_spec ρ₀ (c := c) (s := s) (b := b) (a := n))
    (fun vs hv => ⟨hc.mono hv, hs.mono hv, SV.ofNat (hx.mono hv) hn⟩) fun _ _ _ h => h

/-! ## The product -/

/-- `⌊az·|H|/2^192⌋` with the sign of `sz` xor that of `H`. -/
def gFmul (c : ℕ × ℕ × ℕ) (sz : ℕ) (az H : List ℕ) : Gen (List ℕ) := do
  let h ⇐ gAbs c H
  let P ⇐ gMulShr c az h.2 6 0 8
  let t ⇐ Gen.emit (.xor sz h.1)
  gCneg c t P

theorem fmul_sign (z H : ℤ) : fmul z H =
    if (decide (z < 0) ^^ decide (H < 0)) then -((z.natAbs * H.natAbs / 2 ^ 192 : ℕ) : ℤ)
    else ((z.natAbs * H.natAbs / 2 ^ 192 : ℕ) : ℤ) := by
  unfold fmul
  have key : ((z.natAbs * H.natAbs / 2 ^ 192 : ℕ) : ℤ) =
      ((z.natAbs : ℤ) * (H.natAbs : ℤ)).tdiv (2 ^ 192) := by
    rw [Int.natCast_ediv, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; push_cast; rfl
  rw [key]
  rcases lt_or_ge z 0 with hz | hz <;> rcases lt_or_ge H 0 with hH | hH
  · have e1 : (z.natAbs : ℤ) = -z := by omega
    have e2 : (H.natAbs : ℤ) = -H := by omega
    simp only [hz, hH, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, e1, e2,
        neg_mul_neg]
  · have e1 : (z.natAbs : ℤ) = -z := by omega
    have e2 : (H.natAbs : ℤ) = H := by omega
    simp only [hz, not_lt.2 hH, decide_true, decide_false, Bool.true_xor, Bool.not_false,
        ↓reduceIte,
      e1, e2, neg_mul, Int.neg_tdiv, neg_neg]
  · have e1 : (z.natAbs : ℤ) = z := by omega
    have e2 : (H.natAbs : ℤ) = -H := by omega
    simp only [not_lt.2 hz, hH, decide_true, decide_false, Bool.false_xor, ↓reduceIte,
      e1, e2, mul_neg, Int.neg_tdiv, neg_neg]
  · have e1 : (z.natAbs : ℤ) = z := by omega
    have e2 : (H.natAbs : ℤ) = H := by omega
    simp only [not_lt.2 hz, not_lt.2 hH, decide_false, Bool.xor_self, Bool.false_eq_true,
        ↓reduceIte,
      e1, e2]

theorem bit_xor (a b : Bool) :
    ow (if a then 1 else 0) ^^^ ow (if b then 1 else 0) = ow (if (a ^^ b) then 1 else 0) := by
  cases a <;> cases b <;> rfl

theorem gFmul_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {sz : ℕ} {az H : List ℕ} {z h : ℤ}
    (hb : z.natAbs * h.natAbs < 2 ^ 447) :
    Spec ρ₀ (gFmul c sz az H)
      (fun vs => Cst vs c ∧ Has vs sz (ow (if decide (z < 0) then 1 else 0)) ∧ LV vs az 8 z.natAbs ∧
        SV vs H h)
      (fun o vs => SV vs o (fmul z h)) := by
  have hq : z.natAbs * h.natAbs / 2 ^ 192 < 2 ^ 255 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]; exact hb
  unfold gFmul
  refine Spec.start fun vs0 ⟨hc, hs, ha, hH⟩ => ?_
  refine Spec.gen_step (gAbs_spec ρ₀ (c := c) (a := h)) (fun vs hv => ⟨hc.mono hv, hH.mono hv⟩)
    fun p vs1 e1 ⟨hp1, hp2⟩ => ?_
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := az) (b := p.2) (va := z.natAbs)
      (vb := h.natAbs)
      (na := 8) (nb := 8) (by norm_num) 6 (r := 0) (by norm_num) 8
      (lt_of_lt_of_le (b := 2 ^ 255) hq (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), ha.mono (by ext_tac), hp2.mono hv⟩) fun P vs2 e2 hP => ?_
  refine Spec.emit_step (w := ow (if (decide (z < 0) ^^ decide (h < 0)) then 1 else 0))
    (fun vs hv => by rw [sem_xor (hs.mono (by ext_tac)) (hp1.mono (by ext_tac)), bit_xor])
    fun t vs3 e3 ht => ?_
  refine Spec.last (gCneg_mag_spec ρ₀ (c := c) (s := t) (b := decide (z < 0) ^^ decide (h < 0))
      (n := z.natAbs * h.natAbs / 2 ^ 192) hq)
    (fun vs hv => ⟨hc.mono (by ext_tac), ht.mono hv, hP.mono (by ext_tac)⟩)
    fun o vs _ ho => ho.eq (fmul_sign z h).symm

/-! ## Calls

The product and Horner's step are C functions of their own: the accurate path runs about a hundred
of them, and inlined they were most of its C. -/

/-- The names `<s>0`, …, `<s>7` of the 8 limbs of `s`, as a callee's parameters. -/
def limbNames (s : String) (n : ℕ := 8) : List String := (List.range n).map fun i => s!"{s}{i}"

/-- The result of a call in limbs, from the callee's. -/
theorem callLV_spec (ρ₀ : Env Γ₀) {name : String} {hint : Inline} {n m v : ℕ} {g : Gen (List ℕ)}
    {args : List ℕ} {params : List String} {P : List (BitVec 64) → Prop}
    (hg : Spec (Γ₀ := []) .nil g P (fun r vs => LV vs r m v)) (hn : args.length = n) :
    Spec ρ₀ (Gen.call name hint n g args params)
      (fun vs => (∀ a ∈ args, a < vs.length) ∧ P (args.map (vs.getD · 0)))
      (fun r vs => LV vs r m v) := by
  refine (Spec.call (ρ₀ := ρ₀) (name := name) (hint := hint) hg hn).conseq (fun _ h => h)
    fun r vs h => ?_
  obtain ⟨cw, _, ⟨hq1, hq2, hq3⟩, hrl, hrk⟩ := h
  exact ⟨Limbs.reidx (by rw [hrl]) hq1 hrk, by rw [hrl, hq2],
    by rw [lval_reidx (by rw [hrl]) (fun k hk => (hrk k hk).2), hq3]⟩

/-- Limbs among the arguments of a call. -/
theorem LV.args {vs : List (BitVec 64)} {a l : List ℕ} {s k v : ℕ} (h : LV vs l k v)
    (hs : s + k ≤ a.length) (e : (a.drop s).take k = l) :
    LV (a.map (vs.getD · 0)) (List.range' s k) k v :=
  ⟨limbs_args hs (by rw [e]; exact h.1), by simp, by rw [lval_args hs, e, h.2.2]⟩

/-- The body of `lg_hstep`, on the words of `sz`, `az`, `H` and `a`. -/
def gHStepB : Gen (List ℕ) := do
  let c ⇐ Gen.noted "a + z*H/2^192, a step of Horner's scheme: z by its sign sz and |z| = az" gCst
  let P ⇐ gFmul c 0 (List.range' 1 8) (List.range' 9 8)
  gSAdd c (List.range' 17 8) P

/-- `a + z·H/2^192` as the C function `lg_hstep`, `z` by its sign `sz` and magnitude `az`. -/
def gHStepC (sz : ℕ) (az H a : List ℕ) : Gen (List ℕ) :=
  Gen.call "lg_hstep" .cold 25 gHStepB ([sz] ++ az ++ H ++ a)
    (params := "sz" :: ["az", "H", "a"].flatMap limbNames)

theorem gHStepC_spec (ρ₀ : Env Γ₀) {sz : ℕ} {az Hl al : List ℕ} {z h a : ℤ}
    (hb : z.natAbs * h.natAbs < 2 ^ 447) (hs : |a + fmul z h| < 2 ^ 255) :
    Spec ρ₀ (gHStepC sz az Hl al)
      (fun vs => Has vs sz (ow (if decide (z < 0) then 1 else 0)) ∧ LV vs az 8 z.natAbs ∧
        SV vs Hl h ∧ SV vs al a)
      (fun o vs => SV vs o (a + fmul z h)) := by
  have hbody : Spec (Γ₀ := []) .nil gHStepB
      (fun vs => Has vs 0 (ow (if decide (z < 0) then 1 else 0)) ∧
        LV vs (List.range' 1 8) 8 z.natAbs ∧ SV vs (List.range' 9 8) h ∧
        SV vs (List.range' 17 8) a)
      (fun o vs => LV vs o 8 (w256 (a + fmul z h))) := by
    unfold gHStepB
    refine Spec.start fun vs0 ⟨h0, h1, h2, h3⟩ => ?_
    refine Spec.gen_step (gCst_spec (Γ₀ := []) .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gFmul_spec (Γ₀ := []) .nil (c := c) (sz := 0) (z := z) hb)
      (fun vs hx => ⟨hc.mono hx, h0.mono (by ext_tac), h1.mono (by ext_tac), h2.mono (by ext_tac)⟩)
      fun P vs2 e2 hP => ?_
    exact Spec.last (gSAdd_spec (Γ₀ := []) .nil (c := c) hs)
      (fun vs hx => ⟨hc.mono (by ext_tac), h3.mono (by ext_tac), hP.mono hx⟩) fun _ _ _ h => h.1
  unfold gHStepC
  refine Spec.intro fun vs0 ⟨h0, h1, h2, h3⟩ => ?_
  have l1 := h1.2.1
  have l2 := h2.1.2.1
  have l3 := h3.1.2.1
  have hl : ([sz] ++ az ++ Hl ++ al).length = 25 := by simp [l1, l2, l3]
  have t1 : (([sz] ++ az ++ Hl ++ al).drop 1).take 8 = az := by
    simp [l1]
  have t2 : (([sz] ++ az ++ Hl ++ al).drop 9).take 8 = Hl := by
    rw [show [sz] ++ az ++ Hl ++ al = ([sz] ++ az) ++ (Hl ++ al) by simp,
      show 9 = ([sz] ++ az).length by simp [l1], List.drop_left,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have t3 : (([sz] ++ az ++ Hl ++ al).drop 17).take 8 = al := by
    rw [show 17 = ([sz] ++ az ++ Hl).length by simp [l1, l2], List.drop_left,
      List.take_of_length_le (by omega)]
  refine (callLV_spec ρ₀ (name := "lg_hstep") (hint := .cold) hbody hl).conseq
    (fun vs h => ?_) (fun _ _ h => ⟨h, hs⟩)
  subst h
  refine ⟨fun ix hix => ?_, ⟨by simp, by simpa using h0.2⟩, LV.args h1 (by omega) t1,
    ⟨LV.args h2.1 (by omega) t2, h2.2⟩, ⟨LV.args h3.1 (by omega) t3, h3.2⟩⟩
  simp only [List.mem_append, List.mem_singleton] at hix
  rcases hix with ((h | h) | h) | h
  · rw [h]; exact h0.1
  · exact (h1.1 ix h).1
  · exact (h2.1.1 ix h).1
  · exact (h3.1.1 ix h).1

/-- `gFmul` by the C function `lg_hstep`. -/
def gFmulC (c : ℕ × ℕ × ℕ) (sz : ℕ) (az H : List ℕ) : Gen (List ℕ) :=
  gHStepC sz az H (List.replicate 8 c.2.2)

theorem gFmulC_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {sz : ℕ} {az H : List ℕ} {z h : ℤ}
    (hb : z.natAbs * h.natAbs < 2 ^ 447) :
    Spec ρ₀ (gFmulC c sz az H)
      (fun vs => Cst vs c ∧ Has vs sz (ow (if decide (z < 0) then 1 else 0)) ∧ LV vs az 8 z.natAbs ∧
        SV vs H h)
      (fun o vs => SV vs o (fmul z h)) := by
  have hq : |(0 : ℤ) + fmul z h| < 2 ^ 255 := by
    have : z.natAbs * h.natAbs / 2 ^ 192 < 2 ^ 255 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]; exact hb
    rw [zero_add, fmul_sign, Int.abs_eq_natAbs]
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> exact_mod_cast this
  exact (gHStepC_spec ρ₀ (a := 0) hb hq).conseq
    (fun vs ⟨hc, h1, h2, h3⟩ => ⟨h1, h2, h3, SV.zero hc.2.2⟩) fun _ _ h => h.eq (zero_add _)

/-! ## Horner's scheme -/

/-- A bound of every `fhor z A'`, `A'` a tail of `A`, `|z| ≤ 2^192`. -/
def mbnd : List ℤ → ℕ
  | [] => 0
  | a :: as => a.natAbs + mbnd as

theorem fmul_abs_le {z h : ℤ} (hz : z.natAbs ≤ 2 ^ 192) : (fmul z h).natAbs ≤ h.natAbs := by
  have e : (fmul z h).natAbs = z.natAbs * h.natAbs / 2 ^ 192 := by
    rw [fmul_sign]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
  rw [e]
  refine Nat.div_le_of_le_mul ?_
  exact Nat.mul_le_mul_right _ hz

theorem fhor_abs_le {z : ℤ} (hz : z.natAbs ≤ 2 ^ 192) : ∀ A : List ℤ, (fhor z A).natAbs ≤ mbnd A
  | [] => by simp [fhor, mbnd]
  | [a] => by simp [fhor, mbnd]
  | a :: a' :: as => by
      have ih := fhor_abs_le hz (a' :: as)
      have h := fmul_abs_le (h := fhor z (a' :: as)) hz
      have := Int.natAbs_add_le a (fmul z (fhor z (a' :: as)))
      simp only [fhor, mbnd] at *
      omega

/-- The coefficients of `rows` in limbs, `K` per row (zeros past the end of a row), in `N` words. -/
def coefTab (rows : List (List ℤ)) (K N : ℕ) : List (BitVec 64) :=
  limbTab (rows.flatMap fun r => ((r ++ List.replicate K 0).take K).map w256) 8 N

theorem coefTab_lt (rows : List (List ℤ)) (K N : ℕ) : ∀ w ∈ coefTab rows K N, w.toNat < 2 ^ 32 :=
  limbTab_lt _ _ _

theorem coefTab_length (rows : List (List ℤ)) (K N : ℕ) : (coefTab rows K N).length = N :=
  limbTab_length _ _ _

theorem coefTab_val (rows : List (List ℤ)) {K N i k : ℕ} (hi : i < rows.length) (hk : k < K)
    (hN : rows.length * K * 8 ≤ N) :
    wsVal (coefTab rows K N) (8 * (K * i + k)) 8 = w256 ((rows.getD i []).getD k 0) := by
  have hl : ∀ r : List ℤ, (((r ++ List.replicate K 0).take K).map w256).length = K := fun r => by
    rw [List.length_map, List.length_take, List.length_append, List.length_replicate]; omega
  have hlen : ∀ L : List (List ℤ),
      (L.flatMap fun r => ((r ++ List.replicate K 0).take K).map w256).length = L.length * K := by
    intro L
    induction L with
    | nil => simp
    | cons r L ih =>
        rw [List.flatMap_cons, List.length_append, hl, ih, List.length_cons, Nat.succ_mul]; omega
  have hget : ∀ (L : List (List ℤ)) (i : ℕ), i < L.length →
      (L.flatMap fun r => ((r ++ List.replicate K 0).take K).map w256).getD (K * i + k) 0 =
        w256 ((L.getD i []).getD k 0) := by
    intro L
    induction L with
    | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | cons r L ih =>
        intro i hi
        rw [List.flatMap_cons]
        cases i with
        | zero =>
            rw [Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by rw [hl]; exact hk),
              List.getD_cons_zero, List.getD_eq_getElem _ _ (by rw [hl]; exact hk),
                  List.getElem_map,
              List.getElem_take]
            congr 1
            rcases Nat.lt_or_ge k r.length with h | h
            · rw [List.getElem_append_left h, List.getD_eq_getElem _ _ h]
            · rw [List.getElem_append_right h, List.getD_eq_default _ _ h, List.getElem_replicate]
        | succ i =>
            have e : K * (i + 1) + k = K + (K * i + k) := by ring
            rw [List.getD_append_right _ _ _ _ (by rw [hl, e]; omega), hl, e,
                Nat.add_sub_cancel_left,
              List.getD_cons_succ]
            exact ih i (by simpa using hi)
  unfold coefTab
  have hlt : K * i + k < rows.length * K := by
    have h1 : K * (i + 1) ≤ K * rows.length := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ, Nat.mul_comm K rows.length] at h1; omega
  rw [limbTab_val _ (n := rows.length * K) hlt (by omega), hget rows i hi,
    Nat.mod_eq_of_lt (w256_lt _)]

/-- Horner's scheme from the coefficient at word `base + o` of `ws`, on `m + 1` coefficients, in
`z` given by its sign `sz` and magnitude `az`. -/
def gFhor (c : ℕ × ℕ × ℕ) (ws : List (BitVec 64)) (base sz : ℕ) (az : List ℕ) :
    ℕ → ℕ → Gen (List ℕ)
  | o, 0 => tabLimbs "" ws base o 8
  | o, m + 1 => do
      let H ⇐ gFhor c ws base sz az (o + 8) m
      let a ⇐ tabLimbs "" ws base o 8
      gHStepC sz az H a

theorem gFhor_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {ws : List (BitVec 64)}
    (hws : ∀ w ∈ ws, w.toNat < 2 ^ 32) (hlen : ws.length ≤ 2 ^ 32) {base sz : ℕ} {B : BitVec 64}
    {az : List ℕ} {z : ℤ} (hz : z.natAbs ≤ 2 ^ 192) :
    ∀ (A : List ℤ) (m o : ℕ), A.length = m + 1 → B.toNat + o + 8 * (m + 1) ≤ ws.length →
      (∀ j < m + 1, wsVal ws (B.toNat + o + 8 * j) 8 = w256 (A.getD j 0)) → mbnd A < 2 ^ 254 →
      Spec ρ₀ (gFhor c ws base sz az o m)
        (fun vs => Cst vs c ∧ Has vs base B ∧ Has vs sz (ow (if decide (z < 0) then 1 else 0)) ∧
          LV vs az 8 z.natAbs)
        (fun H vs => SV vs H (fhor z A))
  | A, 0, o, hA, hb, hv, hm => by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hA
      unfold gFhor
      have h0 := hv 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at h0
      have ha : |a| < 2 ^ 255 := by
        simp only [mbnd] at hm; rw [Int.abs_eq_natAbs]; omega
      refine Spec.conseq (tabLimbs_spec ρ₀ hws o 8 (by omega) hlen) (fun _ h => h.2.1)
        fun H vs ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, by rw [h3, h0]; rfl⟩, ha⟩
  | A, m + 1, o, hA, hb, hv, hm => by
      obtain ⟨a, A', rfl⟩ := List.exists_cons_of_length_eq_add_one hA
      have hA' : A'.length = m + 1 := by simpa using hA
      obtain ⟨a', A'', e⟩ := List.exists_cons_of_length_eq_add_one hA'
      have hm' : mbnd A' < 2 ^ 254 := by simp only [mbnd] at hm; omega
      have hv' : ∀ j < m + 1, wsVal ws (B.toNat + (o + 8) + 8 * j) 8 = w256 (A'.getD j 0) := by
        intro j hj
        have := hv (j + 1) (by omega)
        rw [List.getD_cons_succ] at this
        rw [← this]; congr 1; ring
      have h0 := hv 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at h0
      have ha : |a| < 2 ^ 255 := by
        simp only [mbnd] at hm; rw [Int.abs_eq_natAbs]; omega
      have hH := fhor_abs_le hz A'
      have hP := fmul_abs_le (h := fhor z A') hz
      have hsum : |a + fmul z (fhor z A')| < 2 ^ 255 := by
        have := Int.natAbs_add_le a (fmul z (fhor z A'))
        simp only [mbnd] at hm; rw [Int.abs_eq_natAbs]; omega
      have hprod : z.natAbs * (fhor z A').natAbs < 2 ^ 447 :=
        lt_of_le_of_lt (Nat.mul_le_mul hz (show (fhor z A').natAbs ≤ 2 ^ 254 by omega))
          (by norm_num)
      unfold gFhor
      refine Spec.start fun vs0 ⟨hc, hB, hs, haz⟩ => ?_
      refine Spec.gen_step (gFhor_spec ρ₀ hws hlen hz A' m (o + 8) hA' (by omega) hv' hm')
        (fun vs hx => ⟨hc.mono hx, hB.mono hx, hs.mono hx, haz.mono hx⟩) fun H vs1 e1 hH1 => ?_
      refine Spec.gen_step (tabLimbs_spec ρ₀ hws o 8 (by omega) hlen)
          (fun vs hx => hB.mono (by ext_tac))
        fun t vs2 e2 ⟨t1, t2, t3⟩ => ?_
      have ht : SV vs2 t a := ⟨⟨t1, t2, by rw [t3, h0]⟩, ha⟩
      refine Spec.last (gHStepC_spec ρ₀ (sz := sz) (az := az) (Hl := H) (z := z) hprod hsum)
        (fun vs hx => ⟨hs.mono (by ext_tac), haz.mono (by ext_tac), hH1.mono (by ext_tac),
          ht.mono hx⟩)
        fun S vs _ hS => hS.eq ?_
      rw [e]; rfl

end Mathri.Lgamma
