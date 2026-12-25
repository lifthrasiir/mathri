/-
The output of the accurate path of the correctly rounded binary64 `log2` as a straight-line word
program (`gFin`), proved to compute the word `l64Out S1 S2`, in two parts:

* `gDiff`: from the 9 limbs of `S1` and `S2`, both differences (`subLimbs`), whose top limb gives the
  sign, and `T = |S1 - S2|`;
* `gOutT`: from `T` and the sign, the word `l64OutT T s`. `T - 1` gives `T ≠ 0`, and the top limb of
  `T` gives `T ≥ 2^256`. The 8 limbs of `⌊T/2^64⌋` or `⌊T/2^32⌋` (replaced by `2^200` for `T = 0`)
  go to the output of the binary64 `sin` (`Mathri.F64.gFixOut`), which needs them in
  `[2^162, 2^225)`: hence `T = 0` or `T ≥ 2^194`. The binary64 `log` runs it on `T·log 2`.
-/
module

public import Mathri.Log2.F64.CR.LinKernel
public import Mathri.F64.FixOut
import Mathri.Sin.F64.CR.LinKernel
import Mathri.Sin.F64.CR.AccOut

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.IR.Lin Mathri.Exp2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The arithmetic -/

/-- The sign and the magnitude from the two differences. -/
private theorem fin_T {S1 S2 a b : ℕ} (h1 : S1 < 2 ^ (32 * 9)) (h2 : S2 < 2 ^ (32 * 9))
    (ha : a + S2 = S1 + 2 ^ (32 * 9)) (hb : b + S1 = S2 + 2 ^ (32 * 9)) :
    (a / 2 ^ (32 * 9) % 2 ^ 32 < 1 ↔ S1 < S2) ∧
      (if S1 < S2 then b % 2 ^ (32 * 9) else a % 2 ^ (32 * 9)) =
        if S1 < S2 then S2 - S1 else S1 - S2 := by
  by_cases h : S1 < S2
  · have e : a = S1 + 2 ^ (32 * 9) - S2 := by omega
    have ha' : a / 2 ^ (32 * 9) = 0 := Nat.div_eq_of_lt (by omega)
    refine ⟨by rw [ha']; simp [h], ?_⟩
    simp only [h, ↓reduceIte]
    rw [show b = (S2 - S1) + 2 ^ (32 * 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have ha' : a / 2 ^ (32 * 9) = 1 := by
      rw [show a = (S1 - S2) + 2 ^ (32 * 9) * 1 by omega, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (by omega)]
    refine ⟨by rw [ha']; simp [h], ?_⟩
    simp only [h, ↓reduceIte]
    rw [show a = (S1 - S2) + 2 ^ (32 * 9) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `T ≠ 0` from `T - 1 + 2^288`. -/
theorem fin_nz {T m : ℕ} (hT : T < 2 ^ (32 * 9)) (hm : m + 1 = T + 2 ^ (32 * 9)) :
    m / 2 ^ (32 * 9) % 2 ^ 32 = if 0 < T then 1 else 0 := by
  by_cases h : 0 < T
  · rw [ite_t h, show m = (T - 1) + 2 ^ (32 * 9) * 1 by omega, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by omega)]
    norm_num
  · rw [ite_f h, show m = 2 ^ (32 * 9) - 1 by omega, Nat.div_eq_of_lt (by omega)]
    norm_num

/-- The word that `gOut` rounds is in its range. -/
theorem fin_N {T : ℕ} (hT : T < 2 ^ (32 * 9)) (hT0 : T = 0 ∨ 2 ^ 194 ≤ T) :
    2 ^ 162 ≤ (if 0 < T then (if 0 < T / 2 ^ 256 then T / 2 ^ 64 else T / 2 ^ 32) else 2 ^ 200) ∧
      (if 0 < T then (if 0 < T / 2 ^ 256 then T / 2 ^ 64 else T / 2 ^ 32) else 2 ^ 200) < 2 ^ 225 := by
  by_cases h : 0 < T
  · rw [ite_t h]
    have hT' : 2 ^ 194 ≤ T := by omega
    by_cases hb : 0 < T / 2 ^ 256
    · rw [ite_t hb]
      have hb' : 2 ^ 256 ≤ T := by
        by_contra hc; rw [Nat.div_eq_of_lt (by omega)] at hb; exact absurd hb (by decide)
      constructor
      · rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hb'
      · rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hT (by norm_num)
    · rw [ite_f hb]
      have hb' : T < 2 ^ 256 := by
        by_contra hc
        exact hb (Nat.div_pos (by omega) (by positivity))
      constructor
      · rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hT'
      · rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hb' (by norm_num)
  · rw [ite_f h]; norm_num

theorem fin_TV {S1 S2 : ℕ} (h1 : S1 < 2 ^ (32 * 9)) (h2 : S2 < 2 ^ (32 * 9))
    (hT0 : S1 = S2 ∨ 2 ^ 194 + S2 ≤ S1 ∨ 2 ^ 194 + S1 ≤ S2) :
    (if S1 < S2 then S2 - S1 else S1 - S2) < 2 ^ (32 * 9) ∧
      ((if S1 < S2 then S2 - S1 else S1 - S2) = 0 ∨ 2 ^ 194 ≤ if S1 < S2 then S2 - S1 else S1 - S2) := by
  split_ifs <;> omega

/-- The output word fits in 64 bits. -/
theorem l64OutT_lt {T : ℕ} (hTlt : T < 2 ^ (32 * 9)) (hT0 : T = 0 ∨ 2 ^ 194 ≤ T) (s : Bool) :
    l64OutT T s < 2 ^ 64 := by
  unfold l64OutT
  split_ifs with h0 hb
  · norm_num
  · have := Mathri.F64.c64Bits_le (N := T / 2 ^ 64) (s := s)
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hb)
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hTlt (by norm_num))
    calc _ ≤ 2 ^ 63 + 1024 * 2 ^ 52 + 32 * 2 ^ 52 := Nat.add_le_add_right this _
      _ < 2 ^ 64 := by norm_num
  · have hT' : 2 ^ 194 ≤ T := by omega
    have := Mathri.F64.c64Bits_le (N := T / 2 ^ 32) (s := s)
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hT')
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le (not_le.1 hb) (by norm_num))
    exact lt_of_le_of_lt this (by norm_num)

/-- The output word fits in 64 bits. -/
theorem l64Out_lt {S1 S2 : ℕ} (h1 : S1 < 2 ^ (32 * 9)) (h2 : S2 < 2 ^ (32 * 9))
    (hT0 : S1 = S2 ∨ 2 ^ 194 + S2 ≤ S1 ∨ 2 ^ 194 + S1 ≤ S2) : l64Out S1 S2 < 2 ^ 64 := by
  obtain ⟨hTlt, hT0'⟩ := fin_TV h1 h2 hT0
  exact l64OutT_lt hTlt hT0' _

/-- The output word. -/
private theorem fin_out {T : ℕ} (s : Bool) (hT : T < 2 ^ (32 * 9)) (bits : BitVec 64)
    (hbits : 0 < T → bits = BitVec.ofNat 64
      (Mathri.F64.c64Bits (if 0 < T / 2 ^ 256 then T / 2 ^ 64 else T / 2 ^ 32) s)) :
    (if 0 < T then bits + (if 0 < T / 2 ^ 256 then ow (32 * 2 ^ 52) else 0) else 0) =
      ow (l64OutT T s) := by
  have hbig : 0 < T / 2 ^ 256 ↔ 2 ^ 256 ≤ T := by
    constructor
    · intro h; by_contra hc; rw [Nat.div_eq_of_lt (by omega)] at h; exact absurd h (by decide)
    · intro h; exact Nat.div_pos h (by positivity)
  unfold l64OutT
  by_cases h0 : 0 < T
  · rw [ite_t h0, ite_f (show ¬ T = 0 by omega), hbits h0]
    by_cases hb : 0 < T / 2 ^ 256
    · rw [ite_t hb, ite_t hb, ite_t (hbig.1 hb), ow_add]
    · rw [ite_f hb, ite_f hb, ite_f (fun h => hb (hbig.2 h))]; exact BitVec.add_zero _
  · rw [ite_f h0, ite_t (show T = 0 by omega)]; rfl

private theorem sgn_word (c : Prop) [Decidable c] : ow (if c then 1 else 0) = if decide c then 1 else 0 := by
  by_cases h : c <;> simp [h]

/-! ## The program -/

/-- The sign and the magnitude: from the 9 limbs of `S1` and `S2`, the word `1` if `S1 < S2` (else
`0`) and the 9 limbs of `|S1 - S2|`. `mask` and `one` hold `2^32 - 1` and `1`. -/
def gDiff (mask one : ℕ) (S1 S2 : List ℕ) : Gen (ℕ × List ℕ) := do
  let dAB ⇐ Gen.noted "\nT = |S1 - S2| and the sign s (1 if S1 < S2), from both differences."
      (subLimbs mask one S1 S2)
  let dBA ⇐ subLimbs mask one S2 S1
  let s ⇐ Gen.emit (.ltu (dAB.getD 9 0) one)
  let T ⇐ selLimbs s (dBA.take 9) (dAB.take 9)
  return (s, T)

/-- The output: from the word `s` of a sign and the 9 limbs of `T`, the word `l64OutT T s`. -/
def gOutT (mask one s : ℕ) (T : List ℕ) : Gen ℕ := do
  let c1 ⇐ Gen.noted "\nRound T * 2^-256 to double with sign s. T -"
      <| Gen.noted "1 has a top limb that tells whether T is 0."
      (constLimbs 1 9)
  let tm ⇐ subLimbs mask one T c1
  let zr ⇐ Gen.noted "N = T / 2^64 if T >= 2^256, else T / 2^32: keep 8 limbs."
      (Gen.emit (.const 0))
  let N ⇐ selLimbs (T.getD 8 0) (T.drop 2 ++ [zr]) (T.drop 1)
  let C ⇐ Gen.noted "T = 0: convert a dummy value; the result is replaced by 0 below."
      (constLimbs (2 ^ 200) 8)
  let N' ⇐ selLimbs (tm.getD 9 0) N C
  let bits ⇐ Mathri.F64.gFixOut N' s
  let c32 ⇐ Gen.noted "Add 32 to the exponent if N dropped 64 bits rather than 32."
      (Gen.emit (.const (ow (32 * 2 ^ 52))))
  let inc ⇐ Gen.emit (.sel (T.getD 8 0) c32 zr)
  let b2 ⇐ Gen.emit (.add bits inc)
  Gen.emit (.sel (tm.getD 9 0) b2 zr)

/-- The output: from the 9 limbs of `S1` and `S2`, the word `l64Out S1 S2`. -/
def gFin (mask one : ℕ) (S1 S2 : List ℕ) : Gen ℕ := do
  let d ⇐ gDiff mask one S1 S2
  gOutT mask one d.1 d.2

/-- **The sign and the magnitude as a word program.** -/
theorem gDiff_spec (ρ₀ : Env Γ₀) {mask one : ℕ} {S1 S2 : List ℕ} {S1v S2v : ℕ}
    (h1l : S1.length = 9) (h2l : S2.length = 9) :
    Spec ρ₀ (gDiff mask one S1 S2)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs S1 ∧ lval vs S1 = S1v ∧
        Limbs vs S2 ∧ lval vs S2 = S2v)
      (fun r vs => Has vs r.1 (if decide (S1v < S2v) then 1 else 0) ∧ Limbs vs r.2 ∧
        r.2.length = 9 ∧ lval vs r.2 = if S1v < S2v then S2v - S1v else S1v - S2v) := by
  unfold gDiff
  refine Spec.start fun vs0 ⟨hm, hone, hS1, hS1v, hS2, hS2v⟩ => ?_
  have hS1lt : S1v < 2 ^ (32 * 9) := by have := lval_lt hS1; rwa [h1l, hS1v] at this
  have hS2lt : S2v < 2 ^ (32 * 9) := by have := lval_lt hS2; rwa [h2l, hS2v] at this
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) S1 S2 (by rw [h1l, h2l]))
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hS1 hv, Limbs.mono hS2 hv⟩)
    fun dAB vs1 e1 ⟨ha1, ha2, ha3⟩ => ?_
  rw [lval_mono hS1 e1, hS1v, lval_mono hS2 e1, hS2v, h1l] at ha3
  rw [h1l] at ha2
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) S2 S1 (by rw [h1l, h2l]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hS2 (by ext_tac),
      Limbs.mono hS1 (by ext_tac)⟩)
    fun dBA vs2 e2 ⟨hb1, hb2, hb3⟩ => ?_
  rw [lval_mono hS1 (by ext_tac), hS1v, lval_mono hS2 (by ext_tac), hS2v, h2l] at hb3
  rw [h2l] at hb2
  obtain ⟨hsgn, hTv⟩ := fin_T hS1lt hS2lt ha3 hb3
  have hA9 := limbs_has ha1 (k := 9) (by omega)
  have vA9 : (vs1.getD (dAB.getD 9 0) 0).toNat = lval vs1 dAB / 2 ^ (32 * 9) % 2 ^ 32 :=
    lval_limb ha1 (by omega)
  refine Spec.emit_step (w := ow (if S1v < S2v then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hA9.mono (by ext_tac)) (hone.mono (by ext_tac)), vA9,
        show (1 : BitVec 64).toNat = 1 from rfl]
      by_cases h : S1v < S2v
      · rw [ite_t (hsgn.2 h), ite_t h]; rfl
      · rw [ite_f (fun h' => h (hsgn.1 h')), ite_f h]; rfl)
    fun s vs3 e3 hs => ?_
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := s) (w := ow (if S1v < S2v then 1 else 0)) (dBA.take 9)
      (dAB.take 9) (by simp [ha2, hb2]))
    (fun vs hv => ⟨hs.mono hv, Limbs.mono (Limbs.take hb1 9) (by ext_tac),
      Limbs.mono (Limbs.take ha1 9) (by ext_tac)⟩)
    fun T vs4 e4 ⟨hT1, hT2, hT3⟩ => ?_
  rw [ow_sel (c := if S1v < S2v then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_mono (Limbs.take hb1 9) (by ext_tac), lval_take hb1, lval_mono (Limbs.take ha1 9) (by ext_tac),
    lval_take ha1, hTv] at hT3
  simp only [List.length_take, hb2] at hT2
  norm_num only at hT2
  refine Spec.pure fun vs hv => ⟨?_, Limbs.mono hT1 hv, hT2, by rw [lval_mono hT1 hv, hT3]⟩
  rw [← sgn_word]; exact hs.mono (by ext_tac)

/-- **The output as a word program**, for `T = 0` or `T ≥ 2^194`. -/
theorem gOutT_spec (ρ₀ : Env Γ₀) {mask one s : ℕ} {T : List ℕ} {TV : ℕ} (b : Bool)
    (hT2 : T.length = 9) (hT0' : TV = 0 ∨ 2 ^ 194 ≤ TV) :
    Spec ρ₀ (gOutT mask one s T)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs s (if b then 1 else 0) ∧
        Limbs vs T ∧ lval vs T = TV)
      (fun o vs => Has vs o (ow (l64OutT TV b))) := by
  unfold gOutT
  refine Spec.start fun vs4 ⟨hm, hone, hs, hT1, hT3⟩ => ?_
  have hTlt : TV < 2 ^ (32 * 9) := by have := lval_lt hT1; rwa [hT2, hT3] at this
  refine Spec.gen_step (constLimbs_spec ρ₀ 1 9) (fun _ _ => trivial) fun c1 vs5 e5 ⟨hc1, hc2, hc3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hc3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) T c1 (by simp [hT2, hc2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hT1 (by ext_tac),
      Limbs.mono hc1 hv⟩)
    fun tm vs6 e6 ⟨htm1, htm2, htm3⟩ => ?_
  rw [lval_mono hT1 (by ext_tac), hT3, lval_mono hc1 e6, hc3, hT2] at htm3
  rw [hT2] at htm2
  have hnz := limbs_has htm1 (k := 9) (by omega)
  have vnz : (vs6.getD (tm.getD 9 0) 0).toNat = if 0 < TV then 1 else 0 := by
    rw [lval_limb htm1 (by omega)]; exact fin_nz hTlt htm3
  have hT8 := limbs_has hT1 (k := 8) (by omega)
  have vT8 : (vs4.getD (T.getD 8 0) 0).toNat = TV / 2 ^ 256 := by
    rw [lval_limb hT1 (by omega), hT3, Nat.mod_eq_of_lt (by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hTlt (by norm_num))]
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs7 e7 hzr => ?_
  have hD2 : Limbs vs7 (T.drop 2 ++ [zr]) :=
    Limbs.append (Limbs.mono (Limbs.drop hT1 2) (by ext_tac)) (Limbs.of_has hzr (by decide))
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := T.getD 8 0) (w := vs4.getD (T.getD 8 0) 0) (T.drop 2 ++ [zr])
      (T.drop 1) (by simp [hT2]))
    (fun vs hv => ⟨hT8.mono (by ext_tac), hD2.mono hv, Limbs.mono (Limbs.drop hT1 1) (by ext_tac)⟩)
    fun N vs8 e8 ⟨hN1, hN2, hN3⟩ => ?_
  rw [vT8, lval_mono hD2 e8, lval_append, lval_mono (Limbs.drop hT1 2) (by ext_tac), lval_drop hT1, hT3,
    lval_single, hzr.2, lval_mono (Limbs.drop hT1 1) (by ext_tac), lval_drop hT1, hT3,
    show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero,
    show 32 * 2 = 64 from rfl, show 32 * 1 = 32 from rfl] at hN3
  replace hN2 : N.length = 8 := by rw [hN2]; simp [hT2]
  have hN3' : lval vs8 N = if 0 < TV / 2 ^ 256 then TV / 2 ^ 64 else TV / 2 ^ 32 := hN3
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 200) 8) (fun _ _ => trivial)
    fun C vs9 e9 ⟨hC1, hC2, hC3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hC3
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := tm.getD 9 0) (w := vs6.getD (tm.getD 9 0) 0) N C
      (by rw [hN2, hC2]))
    (fun vs hv => ⟨hnz.mono (by ext_tac), Limbs.mono hN1 (by ext_tac), Limbs.mono hC1 hv⟩)
    fun N' vs10 e10 ⟨hN'1, hN'2, hN'3⟩ => ?_
  rw [vnz, ite_pos01, lval_mono hN1 (by ext_tac), hN3', lval_mono hC1 e10, hC3] at hN'3
  rw [hN2] at hN'2
  obtain ⟨hlo, hhi⟩ := fin_N hTlt hT0'
  refine Spec.gen_step (Mathri.F64.gFixOut_spec ρ₀ hN'2 hlo hhi)
    (fun vs hv => ⟨Limbs.mono hN'1 hv, by rw [lval_mono hN'1 hv, hN'3], hs.mono (by ext_tac)⟩)
    fun bits vs11 e11 hbits => ?_
  refine Spec.emit_step (w := ow (32 * 2 ^ 52)) (fun _ _ => rfl) fun c32 vs12 e12 hc32 => ?_
  refine Spec.emit_step (w := if 0 < TV / 2 ^ 256 then ow (32 * 2 ^ 52) else 0)
    (fun vs hv => by
      rw [sem_sel (hT8.mono (by ext_tac)) (hc32.mono (by ext_tac)) (hzr.mono (by ext_tac)), vT8])
    fun inc vs13 e13 hinc => ?_
  set BW := BitVec.ofNat 64 (Mathri.F64.c64Bits
    (if 0 < TV then (if 0 < TV / 2 ^ 256 then TV / 2 ^ 64 else TV / 2 ^ 32) else 2 ^ 200) b) with hBW
  refine Spec.emit_step (w := BW + if 0 < TV / 2 ^ 256 then ow (32 * 2 ^ 52) else 0)
    (fun vs hv => sem_add (hbits.mono (by ext_tac)) (hinc.mono (by ext_tac))) fun b2 vs14 e14 hb2 => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_sel (hnz.mono (by ext_tac)) (hb2.mono (by ext_tac)) (hzr.mono (by ext_tac)), vnz, ite_pos01],
      trivial⟩)
    fun o vs hv ho => ?_
  refine ⟨ho.1.1, ho.1.2.trans ?_⟩
  refine (fin_out b hTlt BW fun h => ?_).trans rfl
  rw [hBW, ite_t h]

/-- **The output from `S1` and `S2` as a word program**, for `S1 = S2` or `|S1 - S2| ≥ 2^194`. -/
theorem gFin_spec (ρ₀ : Env Γ₀) {mask one : ℕ} {S1 S2 : List ℕ} {S1v S2v : ℕ}
    (h1l : S1.length = 9) (h2l : S2.length = 9)
    (hT0 : S1v = S2v ∨ 2 ^ 194 + S2v ≤ S1v ∨ 2 ^ 194 + S1v ≤ S2v) :
    Spec ρ₀ (gFin mask one S1 S2)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs S1 ∧ lval vs S1 = S1v ∧
        Limbs vs S2 ∧ lval vs S2 = S2v)
      (fun o vs => Has vs o (ow (l64Out S1v S2v))) := by
  unfold gFin
  refine Spec.start fun vs0 ⟨hm, hone, hS1, hS1v, hS2, hS2v⟩ => ?_
  have hS1lt : S1v < 2 ^ (32 * 9) := by have := lval_lt hS1; rwa [h1l, hS1v] at this
  have hS2lt : S2v < 2 ^ (32 * 9) := by have := lval_lt hS2; rwa [h2l, hS2v] at this
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := mask) (one := one) (S1v := S1v) (S2v := S2v) h1l h2l)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hS1 hv, by rw [lval_mono hS1 hv, hS1v],
      Limbs.mono hS2 hv, by rw [lval_mono hS2 hv, hS2v]⟩)
    fun d vs1 e1 ⟨hd1, hd2, hd3, hd4⟩ => ?_
  exact Spec.last (gOutT_spec ρ₀ (decide (S1v < S2v)) hd3 (fin_TV hS1lt hS2lt hT0).2)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hd1.mono hv, Limbs.mono hd2 hv,
      by rw [lval_mono hd2 hv, hd4]⟩)
    fun o vs hv h => h

end Mathri.Log2
