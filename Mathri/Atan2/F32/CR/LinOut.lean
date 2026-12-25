/-
The binary32 output of the accurate path of `atan2f` as a word program: `gOut32` rounds the jammed
top 64 bits `M` of `N` (`Mathri.F64.gTop`) by 40 bits to nearest-even and puts the exponent field
`log₂N + 126 - k` (from the word `k - 190`) above them, giving the word `c32Bits N k s`;
`gArcOut32` picks `N = V·2^33`, `k = 223` or `N = V·2^34`, `k = 224` by the bit 191 of `V`, as
`Mathri.Atan.gArcOut` does, and gives the word `arcOut32 V s`.
-/
module

public import Mathri.Atan.F64.CR.LinOut
public import Mathri.Atan2.F32.CR.AccOut

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin FloatLib.Numerics
open Mathri.F64 (gTop gTop_spec inc_val)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- Rounding by 40 bits to nearest-even: the quotient, plus one when the guard bit is set and the
sticky bits or the last kept bit are. -/
private theorem round40 (M : ℕ) : roundShiftRightEven M 40 = M / 2 ^ 40 +
    if M / 2 ^ 39 % 2 = 1 ∧ (M % 2 ^ 39 ≠ 0 ∨ M / 2 ^ 40 % 2 = 1) then 1 else 0 := by
  rw [← roundShiftRight_nearestEven, roundShiftRight_eq_guard_sticky _ _ _ (by norm_num)]
  simp only [MagnitudeRounding.increment, Nat.testBit_eq_decide_div_mod_eq, show 40 - 1 = 39 from rfl]
  congr 1
  by_cases h1 : M / 2 ^ 39 % 2 = 1 <;> by_cases h2 : M % 2 ^ 39 = 0 <;> by_cases h3 : M / 2 ^ 40 % 2 = 1 <;>
    simp_all

/-- The binary32 output: from the 8 limbs of `N`, the word `k - 190` and a word that is `1` for a
negative result, the word of `±RN(N/2^k)`. -/
def gOut32 (Nl : List ℕ) (kk sg : ℕ) : Gen ℕ := do
  let o ⇐ Gen.noted "Round N/2^k to binary32, nearest-even. o: the top 64 bits of N (the" <|
          Gen.noted "lost bits jammed into the last), and the shift." (gTop Nl)
  let q ⇐ Gen.noted "q: the 24 bits kept; inc: guard bit and (sticky bits or odd q)."
    (Gen.emit (.shr o.1 40))
  let g1 ⇐ Gen.emit (.shr o.1 39)
  let g ⇐ Gen.emit (.and g1 o.2.2.2)
  let cm ⇐ Gen.emit (.const (BitVec.ofNat 64 (2 ^ 39 - 1)))
  let lw ⇐ Gen.emit (.and o.1 cm)
  let sl ⇐ Gen.emit (.ltu o.2.2.1 lw)
  let od ⇐ Gen.emit (.and q o.2.2.2)
  let t1 ⇐ Gen.emit (.or sl od)
  let inc ⇐ Gen.emit (.and g t1)
  let H ⇐ Gen.emit (.add q inc)
  let E ⇐ Gen.noted "Assemble: sign, exponent field from log2(N) - k, and H, whose leading" <|
          Gen.noted "bit adds one to the exponent." (Gen.emit (.sub o.2.1 kk))
  let es ⇐ Gen.emit (.shl E 23)
  let ss ⇐ Gen.emit (.shl sg 31)
  let b1 ⇐ Gen.emit (.add ss es)
  Gen.emit (.add b1 H)

private theorem gOut32_spec (ρ₀ : Env Γ₀) {Nl : List ℕ} {kk sg N k : ℕ} {sb : Bool} (hl : Nl.length = 8)
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (hk1 : 223 ≤ k) (hk2 : k ≤ 224) :
    Spec ρ₀ (gOut32 Nl kk sg)
      (fun vs => Limbs vs Nl ∧ lval vs Nl = N ∧ Has vs kk (BitVec.ofNat 64 (k - 190)) ∧
        Has vs sg (if sb then 1 else 0))
      (fun o vs => Has vs o (BitVec.ofNat 64 (c32Bits N k sb))) := by
  unfold gOut32
  refine Spec.start fun vs0 ⟨hN1, hN2, hkk, hsg⟩ => ?_
  refine Spec.gen_step (gTop_spec ρ₀ hl hlo hhi)
    (fun vs hv => ⟨Limbs.mono hN1 hv, by rw [lval_mono hN1 hv, hN2]⟩)
    fun o vs30 e30 ⟨hM, he1, hzr, hone, hMb⟩ => ?_
  set Mv := shiftRightJam N (N.log2 - 63) with hMv
  -- rounding by 40 bits
  have vM : ∀ k, (BitVec.ofNat 64 Mv >>> k).toNat = Mv / 2 ^ k := fun k => by
    rw [bv_shr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMb]
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv / 2 ^ 40)) (fun vs hv => by
      rw [sem_shr (hM.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      rw [vM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hMb)])
    fun q vs31 e31 hq => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 Mv >>> 39) (fun vs hv => sem_shr (hM.mono (by ext_tac)) 39)
    fun g1 vs32 e32 hg1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv / 2 ^ 39 % 2)) (fun vs hv => by
      rw [sem_and (hg1.mono hv) (hone.mono (by ext_tac))]; refine BitVec.eq_of_toNat_eq ?_
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask _ _ (by norm_num), vM,
        BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))).symm)
    fun gb vs33 e33 hgb => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (2 ^ 39 - 1)) (fun _ _ => rfl) fun cm vs34 e34 hcm => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv % 2 ^ 39)) (fun vs hv => by
      rw [sem_and (hM.mono (by ext_tac)) (hcm.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      rw [bv_and_mask _ _ (by norm_num), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMb, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))).symm)
    fun lw vs35 e35 hlw => ?_
  have hlw64 : Mv % 2 ^ 39 < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)
  refine Spec.emit_step (w := BitVec.ofNat 64 (if Mv % 2 ^ 39 = 0 then 0 else 1)) (fun vs hv => by
      rw [sem_ltu (hzr.mono (by ext_tac)) (hlw.mono hv), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlw64,
        show (0 : BitVec 64).toNat = 0 from rfl]
      by_cases h : Mv % 2 ^ 39 = 0
      · rw [ite_f (by omega), ite_t h]; rfl
      · rw [ite_t (by omega), ite_f h]; rfl) fun sl vs36 e36 hsl => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv / 2 ^ 40 % 2)) (fun vs hv => by
      rw [sem_and (hq.mono (by ext_tac)) (hone.mono (by ext_tac))]; refine BitVec.eq_of_toNat_eq ?_
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask _ _ (by norm_num),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hMb), BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))).symm)
    fun od vs37 e37 hod => ?_
  refine Spec.emit_step
    (w := BitVec.ofNat 64 (if Mv % 2 ^ 39 = 0 then 0 else 1) ||| BitVec.ofNat 64 (Mv / 2 ^ 40 % 2))
    (fun vs hv => sem_or (hsl.mono (by ext_tac)) (hod.mono hv)) fun t1 vs38 e38 ht1 => ?_
  set INC := if Mv / 2 ^ 39 % 2 = 1 ∧ (Mv % 2 ^ 39 ≠ 0 ∨ Mv / 2 ^ 40 % 2 = 1) then 1 else 0 with hINC
  refine Spec.emit_step (w := BitVec.ofNat 64 INC) (fun vs hv => by
      rw [sem_and (hgb.mono (by ext_tac)) (ht1.mono hv), hINC]
      exact inc_val _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))) fun inc vs39 e39 hinc => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (roundShiftRightEven Mv 40)) (fun vs hv => by
      rw [sem_add (hq.mono (by ext_tac)) (hinc.mono hv), round40, ← hINC, BitVec.ofNat_add])
    fun H vs40 e40 hH => ?_
  -- the exponent, the sign and the word
  have hL225 : N.log2 < 225 := (Nat.log2_lt (by positivity)).2 hhi
  have hL162 : 162 ≤ N.log2 := (Nat.le_log2 (by positivity)).2 hlo
  refine Spec.emit_step (w := BitVec.ofNat 64 (N.log2 + 126 - k)) (fun vs hv => by
      rw [sem_sub (he1.mono (by ext_tac)) (hkk.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k - 190 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show N.log2 - 64 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show N.log2 + 126 - k < 2 ^ 64 by omega)]
      omega) fun E vs43 e43 hE => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((N.log2 + 126 - k) * 2 ^ 23)) (fun vs hv => by
      rw [sem_shl (hE.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      have h1 : N.log2 + 126 - k < 2 ^ 64 := by omega
      have h2 : (N.log2 + 126 - k) * 2 ^ 23 < 2 ^ 64 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show N.log2 + 126 - k < 2 ^ 12 by omega) (by positivity))
          (by norm_num)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]) fun es vs44 e44 hes => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if sb then 2 ^ 31 else 0)) (fun vs hv => by
      rw [sem_shl (hsg.mono (by ext_tac))]; cases sb <;> rfl) fun ss vs45 e45 hss => ?_
  refine Spec.emit_step
    (w := BitVec.ofNat 64 (if sb then 2 ^ 31 else 0) + BitVec.ofNat 64 ((N.log2 + 126 - k) * 2 ^ 23))
    (fun vs hv => sem_add (hss.mono hv) (hes.mono (by ext_tac))) fun b1 vs46 e46 hb1 => ?_
  refine Spec.last (Spec.emit (w := BitVec.ofNat 64 (c32Bits N k sb)) (F := fun _ => True)
      (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_add (hb1.mono hv) (hH.mono (by ext_tac)), ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        c32Bits], trivial⟩) fun bits vs _ h => h.1

/-- The binary32 output, from the 6 limbs of `V`, by `o32` on the limbs of `N` and the word `k - 190`:
`N = V·2^33`, `k = 223` or `N = V·2^34`, `k = 224` by the bit 191 of `V`. -/
def gArcOut32G (o32 : List ℕ → ℕ → Gen ℕ) (c : ℕ × ℕ × ℕ) (V : List ℕ) : Gen ℕ := do
  let big ⇐ Gen.noted "V is the angle times 2^190, below 2^192. big: it is 2 or more."
    (Gen.emit (.shr (V.getD 5 0) 31))
  let c31 ⇐ Gen.noted "N = V*2^33 and k = 223 if big, else N = V*2^34 and k = 224."
    (Gen.emit (.const (ow 31)))
  let c30 ⇐ Gen.emit (.const (ow 30))
  let r ⇐ Gen.emit (.sel big c31 c30)
  let N ⇐ shrWin c.1 r ([c.2.2, c.2.2] ++ V ++ [c.2.2])
  let c33 ⇐ Gen.emit (.const (ow 33))
  let c34 ⇐ Gen.emit (.const (ow 34))
  let kk ⇐ Gen.emit (.sel big c33 c34)
  o32 N kk

/-- The binary32 output word, from the 6 limbs of `V` and the word `sg` of the sign. -/
def gArcOut32 (c : ℕ × ℕ × ℕ) (V : List ℕ) (sg : ℕ) : Gen ℕ :=
  gArcOut32G (fun N kk => gOut32 N kk sg) c V

/-- **The binary32 output as a word program**, for an `o32` that computes `F N k` from the limbs of
`N` and the word `k - 190` (and what `X` says, which longer lists keep). -/
theorem gArcOut32G_spec (ρ₀ : Env Γ₀) {o32 : List ℕ → ℕ → Gen ℕ} {F : ℕ → ℕ → ℕ}
    {X : List (BitVec 64) → Prop} (hX : ∀ vs vs', Ext vs vs' → X vs → X vs')
    (ho : ∀ (Nl : List ℕ) (kk N k : ℕ), Nl.length = 8 → 2 ^ 162 ≤ N → N < 2 ^ 225 → 223 ≤ k →
      k ≤ 224 → Spec ρ₀ (o32 Nl kk)
        (fun vs => Limbs vs Nl ∧ lval vs Nl = N ∧ Has vs kk (BitVec.ofNat 64 (k - 190)) ∧ X vs)
        (fun o vs => Has vs o (ow (F N k))))
    {c : ℕ × ℕ × ℕ} {V : List ℕ} {Vv : ℕ} (hlo : 2 ^ 130 ≤ Vv) (hhi : Vv < 2 ^ 192) :
    Spec ρ₀ (gArcOut32G o32 c V) (fun vs => Cst vs c ∧ LV vs V 6 Vv ∧ X vs)
      (fun o vs => Has vs o
        (ow (if 2 * Mathri.Atan.aF ≤ Vv then F (Vv * 2 ^ 33) 223 else F (Vv * 2 ^ 34) 224))) := by
  unfold gArcOut32G
  refine Spec.start fun vs0 ⟨hc, hV, hsg⟩ => ?_
  set b := decide (2 * Mathri.Atan.aF ≤ Vv) with hb
  refine Spec.emit_step (w := ow (if b then 1 else 0))
    (fun vs hv => by
      rw [sem_shr ((hV.limb (by norm_num)).mono hv), ow_shr (by omega), Mathri.Atan.out_big hhi, hb]
      by_cases h : 2 * Mathri.Atan.aF ≤ Vv <;> simp [h]) fun big vs1 e1 hbig => ?_
  refine Spec.emit_step (w := ow 31) (fun _ _ => rfl) fun c31 vs2 e2 hc31 => ?_
  refine Spec.emit_step (w := ow 30) (fun _ _ => rfl) fun c30 vs3 e3 hc30 => ?_
  refine Spec.emit_step (w := ow (if b then 31 else 30))
    (fun vs hv => by
      rw [sem_sel (hbig.mono (by ext_tac)) (hc31.mono (by ext_tac)) (hc30.mono hv), Mathri.IR.Lin.sel01]
      cases b <;> rfl) fun r vs4 e4 hr => ?_
  have hz := hc.2.2.mono (show Ext vs0 vs4 by ext_tac)
  have hsrc : LV vs4 ([c.2.2, c.2.2] ++ V ++ [c.2.2]) (2 + 6 + 1) (Vv * 2 ^ 64) := by
    have h1 : LV vs4 [c.2.2, c.2.2] 2 0 := LV.zeros hz 2
    refine ((h1.append (hV.mono (by ext_tac))).pad hz 1).eq ?_
    ring
  have hK : (ow (if b then 31 else 30)).toNat = if b then 31 else 30 := by cases b <;> rfl
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := c.1) (k := r) hK (by split <;> omega) _)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hr.mono hv, Limbs.mono hsrc.1 hv⟩) fun N vs5 e5 hN => ?_
  obtain ⟨hN1, hN2, hN3⟩ := hN
  rw [hsrc.2.1, lval_mono hsrc.1 e5, hsrc.2.2] at hN3
  rw [hsrc.2.1] at hN2
  set Nv := if b then Vv * 2 ^ 33 else Vv * 2 ^ 34 with hNv
  have hNe : Vv * 2 ^ 64 / 2 ^ (if b then 31 else 30) % 2 ^ (32 * (2 + 6 + 1 - 1)) = Nv := by
    rw [hNv]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show Vv * 2 ^ 64 = Vv * 2 ^ 34 * 2 ^ 30 by ring, Nat.mul_div_cancel _ (by positivity),
        Nat.mod_eq_of_lt (by norm_num; omega)]
    · simp only [↓reduceIte]
      rw [show Vv * 2 ^ 64 = Vv * 2 ^ 33 * 2 ^ 31 by ring, Nat.mul_div_cancel _ (by positivity),
        Nat.mod_eq_of_lt (by norm_num; omega)]
  rw [hNe] at hN3
  have hNlo : 2 ^ 162 ≤ Nv := by rw [hNv]; split_ifs <;> norm_num at hlo ⊢ <;> omega
  have hNhi : Nv < 2 ^ 225 := by
    rw [hNv, hb]
    by_cases h : 2 * Mathri.Atan.aF ≤ Vv
    · simp only [h, decide_true, ↓reduceIte]; norm_num at hhi ⊢; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      norm_num [Mathri.Atan.aF] at h ⊢; omega
  refine Spec.emit_step (w := ow 33) (fun _ _ => rfl) fun c33 vs6 e6 hc33 => ?_
  refine Spec.emit_step (w := ow 34) (fun _ _ => rfl) fun c34 vs7 e7 hc34 => ?_
  set kv := if b then 223 else 224 with hkv
  refine Spec.emit_step (w := BitVec.ofNat 64 (kv - 190))
    (fun vs hv => by
      rw [sem_sel (hbig.mono (by ext_tac)) (hc33.mono (by ext_tac)) (hc34.mono hv), Mathri.IR.Lin.sel01,
        hkv]
      cases b <;> rfl) fun kk vs8 e8 hkk => ?_
  refine Spec.last (ho _ _ Nv kv (by simpa using hN2) hNlo hNhi
      (by rw [hkv]; split_ifs <;> norm_num) (by rw [hkv]; split_ifs <;> norm_num))
    (fun vs hv => ⟨Limbs.mono hN1 (by ext_tac), by rw [lval_mono hN1 (by ext_tac), hN3],
      hkk.mono hv, hX _ _ (by ext_tac) hsg⟩) fun o vs _ h => ?_
  rw [hNv, hkv, hb] at h
  by_cases h' : 2 * Mathri.Atan.aF ≤ Vv
  · simpa only [h', decide_true, ↓reduceIte] using h
  · simpa only [h', decide_false, Bool.false_eq_true, ↓reduceIte] using h

/-- **The binary32 output as a word program.** -/
theorem gArcOut32_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {V : List ℕ} {sg Vv : ℕ} (s : Bool)
    (hlo : 2 ^ 130 ≤ Vv) (hhi : Vv < 2 ^ 192) :
    Spec ρ₀ (gArcOut32 c V sg) (fun vs => Cst vs c ∧ LV vs V 6 Vv ∧ Has vs sg (if s then 1 else 0))
      (fun o vs => Has vs o (ow (arcOut32 Vv s))) :=
  gArcOut32G_spec ρ₀ (F := fun N k => c32Bits N k s) (fun _ _ e h => h.mono e)
    (fun _ _ _ _ hl hlo hhi hk1 hk2 => Spec.conseq (gOut32_spec ρ₀ (sb := s) hl hlo hhi hk1 hk2)
      (fun _ h => h) (fun _ _ h => h)) hlo hhi

end Mathri.Atan2
