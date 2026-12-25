/-
The output of the accurate paths of the binary64 `log2_in` and `log_in` as a straight-line word
program, proved to compute the words of `Mathri.Log2.F64.IN.AccOut`:

* `gOutZ`: from the 8 limbs of `N`, the word `c64BitsZ N s` of `±RZ(N/2^224)`: the top of the
  binary64 `sin`'s output (`Mathri.F64.gTop`: the jammed top 64 bits and `log₂N`), shifted by 11
  bits where `Mathri.F64.gFixOut` rounds;
* `gOutTZ`, `gFinZ`: `gOutT` and `gFin` (`Mathri.Log2.F64.CR.LinOut`) on `gOutZ`, the words
  `l64OutTZ T s` and `l64OutZ S1 S2`.
-/
module

public import Mathri.Log2.F64.CR.LinOut
public import Mathri.Log2.F64.IN.AccOut

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 FloatLib.Numerics

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The truncated output -/

/-- The output: from the 8 limbs of `N` and a word that is `1` for a negative result, the word of
`±RZ(N/2^224)`. -/
def gOutZ (Nl : List ℕ) (sg : ℕ) : Gen ℕ := do
  let o ⇐ Gen.noted "Truncate +-N / 2^224 to binary64: top 64 bits of N (sticky) and log2(N)."
    (Mathri.F64.gTop Nl)
  let q ⇐ Gen.emit (.shr o.1 11)
  let c862 ⇐ Gen.noted "Assemble the word: sign, exponent (log2(N) + 798) and 53 bits of N."
    (Gen.emit (.const 862))
  let E ⇐ Gen.emit (.add o.2.1 c862)
  let es ⇐ Gen.emit (.shl E 52)
  let ss ⇐ Gen.emit (.shl sg 63)
  let b1 ⇐ Gen.emit (.add ss es)
  Gen.emit (.add b1 q)

theorem gOutZ_spec (ρ₀ : Env Γ₀) {Nl : List ℕ} {sg N : ℕ} {sb : Bool} (hl : Nl.length = 8)
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) :
    Spec ρ₀ (gOutZ Nl sg) (fun vs => Limbs vs Nl ∧ lval vs Nl = N ∧ Has vs sg (if sb then 1 else 0))
      (fun o vs => Has vs o (BitVec.ofNat 64 (c64BitsZ N sb))) := by
  unfold gOutZ
  refine Spec.start fun vs0 ⟨hN1, hN2, hsg⟩ => ?_
  refine Spec.gen_step (Mathri.F64.gTop_spec ρ₀ hl hlo hhi)
    (fun vs hv => ⟨Limbs.mono hN1 hv, by rw [lval_mono hN1 hv, hN2]⟩)
    fun o vs30 e30 ⟨hM, he1, _, _, hMb⟩ => ?_
  set Mv := shiftRightJam N (N.log2 - 63) with hMv
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv / 2 ^ 11)) (fun vs hv => by
      rw [sem_shr (hM.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      rw [bv_shr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hMb)])
    fun q vs31 e31 hq => ?_
  refine Spec.emit_step (w := 862) (fun _ _ => rfl) fun c862 vs41 e41 hc862 => ?_
  have hL225 : N.log2 < 225 := (Nat.log2_lt (by positivity)).2 hhi
  have hL162 : 162 ≤ N.log2 := (Nat.le_log2 (by positivity)).2 hlo
  refine Spec.emit_step (w := BitVec.ofNat 64 (N.log2 + 798)) (fun vs hv => by
      rw [sem_add (he1.mono (by ext_tac)) (hc862.mono hv), show (862 : BitVec 64) = BitVec.ofNat 64 862 from rfl,
        ← BitVec.ofNat_add]
      congr 1; omega) fun E vs43 e43 hE => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((N.log2 + 798) * 2 ^ 52)) (fun vs hv => by
      rw [sem_shl (hE.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      have h1 : N.log2 + 798 < 2 ^ 64 := by omega
      have h2 : (N.log2 + 798) * 2 ^ 52 < 2 ^ 64 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show N.log2 + 798 < 2 ^ 12 by omega) (by positivity))
          (by norm_num)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]) fun es vs44 e44 hes => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if sb then 2 ^ 63 else 0)) (fun vs hv => by
      rw [sem_shl (hsg.mono (by ext_tac))]; cases sb <;> rfl) fun ss vs45 e45 hss => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if sb then 2 ^ 63 else 0) + BitVec.ofNat 64 ((N.log2 + 798) * 2 ^ 52))
    (fun vs hv => sem_add (hss.mono hv) (hes.mono (by ext_tac))) fun b1 vs46 e46 hb1 => ?_
  refine Spec.last (Spec.emit (w := BitVec.ofNat 64 (c64BitsZ N sb)) (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_add (hb1.mono hv) (hq.mono (by ext_tac)), ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        c64BitsZ], trivial⟩) fun bits vs _ h => h.1

/-! ## The output from `T` and from `S1`, `S2` -/

/-- The output word. -/
private theorem fin_outZ {T : ℕ} (s : Bool) (hT : T < 2 ^ (32 * 9)) (bits : BitVec 64)
    (hbits : 0 < T → bits = BitVec.ofNat 64
      (c64BitsZ (if 0 < T / 2 ^ 256 then T / 2 ^ 64 else T / 2 ^ 32) s)) :
    (if 0 < T then bits + (if 0 < T / 2 ^ 256 then ow (32 * 2 ^ 52) else 0) else 0) =
      ow (l64OutTZ T s) := by
  have hbig : 0 < T / 2 ^ 256 ↔ 2 ^ 256 ≤ T := by
    constructor
    · intro h; by_contra hc; rw [Nat.div_eq_of_lt (by omega)] at h; exact absurd h (by decide)
    · intro h; exact Nat.div_pos h (by positivity)
  unfold l64OutTZ
  by_cases h0 : 0 < T
  · rw [ite_t h0, ite_f (show ¬ T = 0 by omega), hbits h0]
    by_cases hb : 0 < T / 2 ^ 256
    · rw [ite_t hb, ite_t hb, ite_t (hbig.1 hb), ow_add]
    · rw [ite_f hb, ite_f hb, ite_f (fun h => hb (hbig.2 h))]; exact BitVec.add_zero _
  · rw [ite_f h0, ite_t (show T = 0 by omega)]; rfl

/-- The output: from the word `s` of a sign and the 9 limbs of `T`, the word `l64OutTZZ T s`. -/
def gOutTZ (mask one s : ℕ) (T : List ℕ) : Gen ℕ := do
  let c1 ⇐ Gen.noted "T - 1, whose top limb tells whether T is 0."
    (constLimbs 1 9)
  let tm ⇐ subLimbs mask one T c1
  let zr ⇐ Gen.noted "\nN = T / 2^64 if T >= 2^256, else T / 2^32: keep 8 limbs."
    (Gen.emit (.const 0))
  let N ⇐ selLimbs (T.getD 8 0) (T.drop 2 ++ [zr]) (T.drop 1)
  let C ⇐ Gen.noted "T = 0: convert a dummy value; the result is replaced by 0 below."
    (constLimbs (2 ^ 200) 8)
  let N' ⇐ selLimbs (tm.getD 9 0) N C
  let bits ⇐ gOutZ N' s
  let c32 ⇐ Gen.noted "Add 32 to the exponent if N dropped 64 bits rather than 32."
    (Gen.emit (.const (ow (32 * 2 ^ 52))))
  let inc ⇐ Gen.emit (.sel (T.getD 8 0) c32 zr)
  let b2 ⇐ Gen.emit (.add bits inc)
  Gen.emit (.sel (tm.getD 9 0) b2 zr)

/-- The output: from the 9 limbs of `S1` and `S2`, the word `l64OutZ S1 S2`. -/
def gFinZ (mask one : ℕ) (S1 S2 : List ℕ) : Gen ℕ := do
  let d ⇐ Gen.noted "Sign and magnitude T of S1 - S2." (gDiff mask one S1 S2)
  gOutTZ mask one d.1 d.2

/-- **The output as a word program**, for `T = 0` or `T ≥ 2^194`. -/
theorem gOutTZ_spec (ρ₀ : Env Γ₀) {mask one s : ℕ} {T : List ℕ} {TV : ℕ} (b : Bool)
    (hT2 : T.length = 9) (hT0' : TV = 0 ∨ 2 ^ 194 ≤ TV) :
    Spec ρ₀ (gOutTZ mask one s T)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs s (if b then 1 else 0) ∧
        Limbs vs T ∧ lval vs T = TV)
      (fun o vs => Has vs o (ow (l64OutTZ TV b))) := by
  unfold gOutTZ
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
  refine Spec.gen_step (gOutZ_spec ρ₀ hN'2 hlo hhi)
    (fun vs hv => ⟨Limbs.mono hN'1 hv, by rw [lval_mono hN'1 hv, hN'3], hs.mono (by ext_tac)⟩)
    fun bits vs11 e11 hbits => ?_
  refine Spec.emit_step (w := ow (32 * 2 ^ 52)) (fun _ _ => rfl) fun c32 vs12 e12 hc32 => ?_
  refine Spec.emit_step (w := if 0 < TV / 2 ^ 256 then ow (32 * 2 ^ 52) else 0)
    (fun vs hv => by
      rw [sem_sel (hT8.mono (by ext_tac)) (hc32.mono (by ext_tac)) (hzr.mono (by ext_tac)), vT8])
    fun inc vs13 e13 hinc => ?_
  set BW := BitVec.ofNat 64 (c64BitsZ
    (if 0 < TV then (if 0 < TV / 2 ^ 256 then TV / 2 ^ 64 else TV / 2 ^ 32) else 2 ^ 200) b) with hBW
  refine Spec.emit_step (w := BW + if 0 < TV / 2 ^ 256 then ow (32 * 2 ^ 52) else 0)
    (fun vs hv => sem_add (hbits.mono (by ext_tac)) (hinc.mono (by ext_tac))) fun b2 vs14 e14 hb2 => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_sel (hnz.mono (by ext_tac)) (hb2.mono (by ext_tac)) (hzr.mono (by ext_tac)), vnz, ite_pos01],
      trivial⟩)
    fun o vs hv ho => ?_
  refine ⟨ho.1.1, ho.1.2.trans ?_⟩
  refine (fin_outZ b hTlt BW fun h => ?_).trans rfl
  rw [hBW, ite_t h]

/-- **The output from `S1` and `S2` as a word program**, for `S1 = S2` or `|S1 - S2| ≥ 2^194`. -/
theorem gFinZ_spec (ρ₀ : Env Γ₀) {mask one : ℕ} {S1 S2 : List ℕ} {S1v S2v : ℕ}
    (h1l : S1.length = 9) (h2l : S2.length = 9)
    (hT0 : S1v = S2v ∨ 2 ^ 194 + S2v ≤ S1v ∨ 2 ^ 194 + S1v ≤ S2v) :
    Spec ρ₀ (gFinZ mask one S1 S2)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs S1 ∧ lval vs S1 = S1v ∧
        Limbs vs S2 ∧ lval vs S2 = S2v)
      (fun o vs => Has vs o (ow (l64OutZ S1v S2v))) := by
  unfold gFinZ
  refine Spec.start fun vs0 ⟨hm, hone, hS1, hS1v, hS2, hS2v⟩ => ?_
  have hS1lt : S1v < 2 ^ (32 * 9) := by have := lval_lt hS1; rwa [h1l, hS1v] at this
  have hS2lt : S2v < 2 ^ (32 * 9) := by have := lval_lt hS2; rwa [h2l, hS2v] at this
  refine Spec.gen_step (gDiff_spec ρ₀ (mask := mask) (one := one) (S1v := S1v) (S2v := S2v) h1l h2l)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hS1 hv, by rw [lval_mono hS1 hv, hS1v],
      Limbs.mono hS2 hv, by rw [lval_mono hS2 hv, hS2v]⟩)
    fun d vs1 e1 ⟨hd1, hd2, hd3, hd4⟩ => ?_
  exact Spec.last (gOutTZ_spec ρ₀ (decide (S1v < S2v)) hd3 (fin_TV hS1lt hS2lt hT0).2)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hd1.mono hv, Limbs.mono hd2 hv,
      by rw [lval_mono hd2 hv, hd4]⟩)
    fun o vs hv h => h

end Mathri.Log2
