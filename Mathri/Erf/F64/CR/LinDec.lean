/-
The decision of `erf_cr`'s accurate path as words: `eaDec V s e` (whether `V mod 2^s` is more than
`e` from both ends) from the three quotients `⌊V/2^s⌋`, `⌊(V + e)/2^s⌋` and
`⌊(V + 2^s - 1 - e)/2^s⌋`, which need no saturating subtraction; a scaling of `V`, `s` and `e` by
`2^t` does not change it.
-/
module

public import Mathri.IR.LinLong
public import Mathri.Erf.F64.CR.Acc

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The two differences that vanish exactly when `eaDec` holds. -/
def decD (v S e : ℕ) : ℕ := ((v + e) / S - v / S) + (v / S + 1 - (v + (S - 1 - e)) / S)

theorem dec_floor {V s e : ℕ} (he : e + 1 ≤ 2 ^ s) : eaDec V s e = decide (decD V (2 ^ s) e = 0) := by
  have hS : 0 < 2 ^ s := by positivity
  have hdm := Nat.div_add_mod V (2 ^ s)
  have hR := Nat.mod_lt V hS
  set b := V / 2 ^ s
  set R := V % 2 ^ s
  have e1 : V + e = (2 ^ s) * b + (R + e) := by omega
  have e2 : V + (2 ^ s - 1 - e) = (2 ^ s) * b + (R + (2 ^ s - 1 - e)) := by omega
  unfold decD eaDec
  rw [e1, e2, Nat.mul_add_div hS, Nat.mul_add_div hS, Bool.eq_iff_iff, Bool.and_eq_true,
    decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
  by_cases h1 : R + e < 2 ^ s
  · rw [Nat.div_eq_of_lt h1]
    by_cases h2 : e < R
    · have : (R + (2 ^ s - 1 - e)) / 2 ^ s = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this]; omega
    · have : (R + (2 ^ s - 1 - e)) / 2 ^ s = 0 := Nat.div_eq_of_lt (by omega)
      rw [this]; omega
  · have : (R + e) / 2 ^ s = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]; omega

theorem decD_le {v S e : ℕ} (hS : 0 < S) (he : e < S) : decD v S e ≤ 2 := by
  unfold decD
  have h1 : (v + e) / S ≤ (v + S) / S := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ hS] at h1
  have h2 : v / S ≤ (v + (S - 1 - e)) / S := Nat.div_le_div_right (by omega)
  omega

theorem dec_shift (V s e t : ℕ) : eaDec (V * 2 ^ t) (s + t) (e * 2 ^ t) = eaDec V s e := by
  have hm : V * 2 ^ t % 2 ^ (s + t) = V % 2 ^ s * 2 ^ t := by
    rw [Nat.pow_add, Nat.mul_mod_mul_right]
  unfold eaDec
  rw [hm, Nat.pow_add]
  have ht : 0 < 2 ^ t := by positivity
  simp only [Nat.mul_lt_mul_right ht, ← Nat.add_mul]

/-- A word from its two limbs. -/
def gWord2 (l : List ℕ) : Gen ℕ := do
  let h ⇐ Gen.emit (.shl (l.getD 1 0) 32)
  Gen.emit (.add (l.getD 0 0) h)

theorem gWord2_spec (ρ₀ : Env Γ₀) {l : List ℕ} {x : ℕ} (hx : x < 2 ^ 64) :
    Spec ρ₀ (gWord2 l) (fun vs => LV vs l 2 x) (fun o vs => Has vs o (ow x)) := by
  unfold gWord2
  refine Spec.start fun vs0 hl => ?_
  have h0 := hl.limb (k := 0) (by norm_num)
  have h1 := hl.limb (k := 1) (by norm_num)
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one] at h0 h1
  refine Spec.emit_step (w := ow (x / 2 ^ 32 % 2 ^ 32 * 2 ^ 32))
    (fun vs hv => by rw [sem_shl (h1.mono hv), ow_shl]) fun h vs1 e1 hh => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_add (h0.mono (by ext_tac)) (hh.mono hv)], trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  rw [ow_add]; congr 1; omega

/-- `⌊v/2^s⌋` and `decD v (2^s) e` as words, `s = 32k + r`, from `v`, `e` and `2^s - 1 - e` in limbs. -/
def gDec (c : ℕ × ℕ × ℕ) (V E K : List ℕ) (k r : ℕ) : Gen (ℕ × ℕ) := do
  let bl ⇐ Gen.noted
      "With s = 32k + r: b, u, l = V, V + E, V + K shifted right by s, where K = 2^s - 1 - E"
      (gShr c V k r 2)
  let us ⇐ gAdd c V E
  let ul ⇐ gShr c us k r 2
  let ls ⇐ gAdd c V K
  let ll ⇐ gShr c ls k r 2
  let b ⇐ gWord2 bl
  let u ⇐ gWord2 ul
  let l ⇐ gWord2 ll
  let t1 ⇐ Gen.noted
      "d = (u - b) + (b + 1 - l) is 0 exactly when no multiple of 2^s is within E of V"
      (Gen.emit (.sub u b))
  let b1 ⇐ Gen.emit (.add b c.2.1)
  let t2 ⇐ Gen.emit (.sub b1 l)
  let d ⇐ Gen.emit (.add t1 t2)
  return (b, d)

private theorem quo_fit {v a s : ℕ} (ha : a ≤ 2 ^ s) (hv : v / 2 ^ s + 2 < 2 ^ 63) :
    (v + a) / 2 ^ s < 2 ^ 64 ∧ v / 2 ^ s ≤ (v + a) / 2 ^ s ∧ (v + a) / 2 ^ s ≤ v / 2 ^ s + 1 := by
  have hS : 0 < 2 ^ s := by positivity
  have h1 : (v + a) / 2 ^ s ≤ (v + 2 ^ s) / 2 ^ s := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ hS] at h1
  exact ⟨by omega, Nat.div_le_div_right (by omega), h1⟩

theorem gDec_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {V E K : List ℕ} {n v e : ℕ} (k : ℕ) {r : ℕ}
    (hr : r ≤ 32) (he : e + 1 ≤ 2 ^ (32 * k + r)) (hv : v / 2 ^ (32 * k + r) + 2 < 2 ^ 63) :
    Spec ρ₀ (gDec c V E K k r)
      (fun vs => Cst vs c ∧ LV vs V n v ∧ LV vs E n e ∧ LV vs K n (2 ^ (32 * k + r) - 1 - e))
      (fun o vs => Has vs o.1 (ow (v / 2 ^ (32 * k + r))) ∧
        Has vs o.2 (ow (decD v (2 ^ (32 * k + r)) e))) := by
  unfold gDec
  set s := 32 * k + r with hs
  obtain ⟨fu1, fu2, fu3⟩ := quo_fit (v := v) (a := e) (s := s) (by omega) hv
  obtain ⟨fl1, fl2, fl3⟩ := quo_fit (v := v) (a := 2 ^ s - 1 - e) (s := s) (by omega) hv
  refine Spec.start fun vs0 ⟨hc, hV, hE, hK⟩ => ?_
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := V) k hr 2 (by rw [← hs]; omega))
    (fun vs hv => ⟨hc.mono hv, hV.mono hv⟩) fun bl vs1 e1 hbl => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := n))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono (by ext_tac), hE.mono (by ext_tac)⟩)
    fun us vs2 e2 hus => ?_
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := us) k hr 2 (by rw [← hs]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hus.mono hv⟩) fun ul vs3 e3 hul => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := n))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono (by ext_tac), hK.mono (by ext_tac)⟩)
    fun ls vs4 e4 hls => ?_
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := ls) k hr 2 (by rw [← hs]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hls.mono hv⟩) fun ll vs5 e5 hll => ?_
  rw [← hs] at hbl hul hll
  refine Spec.gen_step (gWord2_spec ρ₀ (x := v / 2 ^ s) (by omega)) (fun vs hv => hbl.mono (by ext_tac))
    fun b vs6 e6 hb => ?_
  refine Spec.gen_step (gWord2_spec ρ₀ (x := (v + e) / 2 ^ s) fu1) (fun vs hv => hul.mono (by ext_tac))
    fun u vs7 e7 hu => ?_
  refine Spec.gen_step (gWord2_spec ρ₀ (x := (v + (2 ^ s - 1 - e)) / 2 ^ s) fl1)
    (fun vs hv => hll.mono (by ext_tac)) fun l vs8 e8 hl => ?_
  refine Spec.emit_step (w := ow ((v + e) / 2 ^ s - v / 2 ^ s))
    (fun vs hv => by rw [sem_sub (hu.mono (by ext_tac)) (hb.mono (by ext_tac)), ow_sub fu2 fu1])
    fun t1 vs9 e9 ht1 => ?_
  refine Spec.emit_step (w := ow (v / 2 ^ s + 1))
    (fun vs hv => by
      rw [sem_add (hb.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)), show (1 : BitVec 64) = ow 1 from rfl,
        ow_add])
    fun b1 vs10 e10 hb1 => ?_
  refine Spec.emit_step (w := ow (v / 2 ^ s + 1 - (v + (2 ^ s - 1 - e)) / 2 ^ s))
    (fun vs hv => by rw [sem_sub (hb1.mono (by ext_tac)) (hl.mono (by ext_tac)), ow_sub fl3 (by omega)])
    fun t2 vs11 e11 ht2 => ?_
  refine Spec.emit_step (w := ow (decD v (2 ^ s) e))
    (fun vs hv => by rw [sem_add (ht1.mono (by ext_tac)) (ht2.mono hv), ow_add]; rfl)
    fun d vs12 e12 hd => ?_
  exact Spec.ret fun vs hv => ⟨hb.mono (by ext_tac), hd.mono hv⟩

end Mathri.Erf
