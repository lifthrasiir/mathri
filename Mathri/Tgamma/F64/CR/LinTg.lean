/-
`tgCellA` of the accurate path of the correctly rounded binary64 `tgamma` as a straight-line word
program (`gTgCell`), from `V = ±A` (`A < 2^202` in 7 limbs, the sign as a word):

    `Toff` in 9 limbs (`gTgToff`);
    `R = paExp D Toff` in 9 limbs (`Mathri.Pow.gPExpG`);
    the cell (`gTgOut`), from `R` and the top limb of `Toff`.
-/
module

public import Mathri.Pow.F64.CR.LinOut
public import Mathri.Tgamma.F64.CR.Acc
public import Mathri.Lgamma.F64.CR.LinHor

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.IR.Lin Mathri.Lgamma

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2500

/-! ## `Toff` -/

/-- `tgToff V` from `|V|` and its sign, on naturals. -/
def tgToffN (neg : Bool) (A : ℕ) : ℕ :=
  if neg then 2048 * 2 ^ 256 - (A * iln2W.toNat + (2 ^ 191 - 1)) / 2 ^ 191
  else 2048 * 2 ^ 256 + A * iln2W.toNat / 2 ^ 191

private theorem iln2W_toNat : iln2W.toNat =
    83526336458424194121492813280623765993638341316565525075423201372268130284103 := by
  decide +kernel

private theorem iln2W_cast : iln2W = (iln2W.toNat : ℤ) := by
  have : 0 ≤ iln2W := by
    have e : iln2W =
        83526336458424194121492813280623765993638341316565525075423201372268130284103 := by
      decide +kernel
    rw [e]; norm_num
  exact (Int.toNat_of_nonneg this).symm

theorem tgToff_eq (neg : Bool) (A : ℕ) :
    tgToff (if neg then -(A : ℤ) else A) = tgToffN neg A := by
  unfold tgToff tgToffN
  generalize hI : iln2W.toNat = I
  rw [iln2W_cast, hI]
  cases neg
  · simp only [Bool.false_eq_true, ite_false]
    rw [show (A : ℤ) * (I : ℤ) = ((A * I : ℕ) : ℤ) by push_cast; ring]
    generalize A * I = M
    norm_num
    omega
  · simp only [ite_true]
    rw [show -(A : ℤ) * (I : ℤ) = -((A * I : ℕ) : ℤ) by push_cast; ring]
    generalize A * I = M
    norm_num
    omega

/-- `Toff` in 9 limbs, from `|V|` in 7 limbs and the sign word `s`. -/
def gTgToff (c : ℕ × ℕ × ℕ) (A : List ℕ) (s : ℕ) : Gen (List ℕ) := do
  let I ⇐ Gen.noted "Toff = floor(V * (2^255/ln 2) / 2^191) + 2048 * 2^256, V = +-|V| by s:"
    (Gen.noted "log2|Gamma(x)| + 2048, scaled by 2^256." <| constLimbs iln2W.toNat 8)
  let X ⇐ mulLimbs c.1 A I
  let B ⇐ Gen.noted "For negative V add 2^191 - 1 before the shift, so that the floor is correct."
    (constLimbs (2 ^ 191 - 1) 15)
  let Z ⇐ constLimbs 0 15
  let D ⇐ selLimbs s B Z
  let Y ⇐ addRow c.1 none X D
  let Q ⇐ gShr c Y 5 31 9
  let K ⇐ constLimbs (2048 * 2 ^ 256) 9
  let P ⇐ addRow c.1 none K Q
  let M ⇐ subLimbs c.1 c.2.1 K Q
  selLimbs s (M.take 9) (P.take 9)

theorem gTgToff_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {A : List ℕ} {s A' : ℕ} {S : BitVec 64}
    (hA' : A' < 2 ^ 202) :
    Spec ρ₀ (gTgToff c A s) (fun vs => Cst vs c ∧ LV vs A 7 A' ∧ Has vs s S)
      (fun o vs => LV vs o 9 (tgToffN (decide (0 < S.toNat)) A') ∧
        tgToffN (decide (0 < S.toNat)) A' < 2 ^ 268) := by
  unfold gTgToff
  refine Spec.start fun vs0 ⟨hc, hA, hs⟩ => ?_
  have hI : iln2W.toNat < 2 ^ 256 := by rw [iln2W_toNat]; norm_num
  refine Spec.gen_step (gConst_spec ρ₀ (c := iln2W.toNat) (n := 8) (by norm_num; omega))
    (fun _ _ => trivial) fun I vs1 e1 hI1 => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (a := A) (b := I) (na := 7) (nb := 8)
      (va := A') (vb := iln2W.toNat) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono (by ext_tac), hI1.mono hv⟩) fun X vs2 e2 hX => ?_
  set M := A' * iln2W.toNat with hM
  have hMb : M < 2 ^ 458 := by
    calc M < 2 ^ 202 * 2 ^ 256 := Nat.mul_lt_mul'' hA' hI
      _ = 2 ^ 458 := by norm_num
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 191 - 1) (n := 15) (by norm_num))
    (fun _ _ => trivial) fun B vs3 e3 hB => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 0) (n := 15) (by positivity))
    (fun _ _ => trivial) fun Z vs4 e4 hZ => ?_
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := s) (w := S) B Z (by rw [hB.2.1, hZ.2.1]))
    (fun vs hv => ⟨hs.mono (by ext_tac), Limbs.mono hB.1 (by ext_tac), Limbs.mono hZ.1 hv⟩)
    fun D vs5 e5 ⟨hD1, hD2, hD3⟩ => ?_
  set E : ℕ := if 0 < S.toNat then 2 ^ 191 - 1 else 0 with hE
  have hDv : lval vs5 D = E := by
    rw [hD3, lval_mono hB.1 (by ext_tac), hB.2.2, lval_mono hZ.1 e5, hZ.2.2]
  have hEb : E < 2 ^ 191 := by rw [hE]; split_ifs <;> norm_num
  have hXn : X.length = 15 := hX.2.1
  refine Spec.gen_step (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) X D
      (by rw [hXn, hD2, hB.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), rfl, Limbs.mono hX.1 (by ext_tac),
      Limbs.mono hD1 hv⟩) fun Y vs6 e6 ⟨hY1, hY2, hY3⟩ => ?_
  rw [lval_mono hX.1 (by ext_tac), hX.2.2, lval_mono hD1 e6, hDv,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hY3
  have hYv : LV vs6 Y 16 (M + E) := ⟨hY1, by rw [hY2, hXn], hY3⟩
  set Q := (M + E) / 2 ^ 191 with hQ
  have hQb : Q ≤ 2048 * 2 ^ 256 := by
    rw [hQ, show (2048 : ℕ) * 2 ^ 256 = 2 ^ 267 by norm_num]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by positivity),
      show Nat.succ (2 ^ 267) * 2 ^ 191 = 2 ^ 458 + 2 ^ 191 by rw [Nat.succ_mul]; norm_num]
    omega
  have hQs : (M + E) / 2 ^ (32 * 5 + 31) = Q := by rw [hQ]
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := Y) (nx := 16) (vx := M + E) 5 (r := 31)
      (by norm_num) 9 (by
        rw [hQs]
        exact lt_of_le_of_lt hQb (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hYv.mono hv⟩) fun q vs7 e7 hq => ?_
  rw [hQs] at hq
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2048 * 2 ^ 256) (n := 9) (by norm_num))
    (fun _ _ => trivial) fun K vs8 e8 hK => ?_
  refine Spec.gen_step (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) K q
      (by rw [hK.2.1, hq.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), rfl, Limbs.mono hK.1 hv,
      Limbs.mono hq.1 (by ext_tac)⟩) fun P vs9 e9 ⟨hP1, _, hP3⟩ => ?_
  rw [lval_mono hK.1 e9, hK.2.2, lval_mono hq.1 (by ext_tac), hq.2.2,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hP3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) K q
      (by rw [hK.2.1, hq.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac),
      Limbs.mono hK.1 (by ext_tac), Limbs.mono hq.1 (by ext_tac)⟩)
    fun m vs10 e10 ⟨hm1, _, hm3⟩ => ?_
  rw [lval_mono hq.1 (by ext_tac), hq.2.2, lval_mono hK.1 (by ext_tac), hK.2.2, hK.2.1,
    show (32 : ℕ) * 9 = 288 from rfl] at hm3
  have hmv : LV vs10 (m.take 9) 9 (2048 * 2 ^ 256 - Q) := by
    refine ⟨Limbs.take hm1 9, ?_, ?_⟩
    · rename_i hml _; simp [hml, hK.2.1]
    · rw [lval_take hm1, show lval vs10 m = 2048 * 2 ^ 256 - Q + 2 ^ 288 by omega,
        show (32 : ℕ) * 9 = 288 from rfl, Nat.add_mod_right, Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
  have hPv : LV vs10 (P.take 9) 9 (2048 * 2 ^ 256 + Q) := by
    refine ⟨Limbs.mono (Limbs.take hP1 9) (by ext_tac), ?_, ?_⟩
    · rename_i hPl _ _ _; simp [hPl, hK.2.1]
    · rw [lval_mono (Limbs.take hP1 9) (by ext_tac), lval_take hP1, hP3, Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt (Nat.add_le_add_left hQb _) (by norm_num)
  refine Spec.last (selLimbs_spec ρ₀ (c := s) (w := S) (m.take 9) (P.take 9)
      (by rw [hmv.2.1, hPv.2.1]))
    (fun vs hv => ⟨hs.mono (by ext_tac), Limbs.mono hmv.1 hv, Limbs.mono hPv.1 hv⟩)
    fun o vs hv ⟨h1, h2, h3⟩ => ?_
  have ev : tgToffN (decide (0 < S.toNat)) A' =
      if 0 < S.toNat then 2048 * 2 ^ 256 - Q else 2048 * 2 ^ 256 + Q := by
    unfold tgToffN
    by_cases h : 0 < S.toNat
    · simp only [h, decide_true, ite_true, hQ, hE, hM]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, hQ, hE, hM, Nat.add_zero]
  refine ⟨⟨h1, by rw [h2, hmv.2.1], ?_⟩, ?_⟩
  · rw [h3, lval_mono hmv.1 hv, hmv.2.2, lval_mono hPv.1 hv, hPv.2.2, ev]
  · rw [ev]
    split_ifs
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
    · rename_i h
      have hlt : Q < 2 ^ 267 := by
        rw [hQ, hE, ite_eq_right h, Nat.add_zero, Nat.div_lt_iff_lt_mul (by positivity),
          ← Nat.pow_add]
        exact hMb
      exact lt_of_lt_of_le (Nat.add_lt_add_left hlt _) (by norm_num)

/-! ## The cell -/

/-- `⌊X/2^203⌋` from the limbs 6, 7 and 8 of `X < 2^260`. -/
private theorem out_J203 (X : ℕ) (h : X < 2 ^ 260) :
    X / 2 ^ 192 % 2 ^ 32 / 2 ^ 11 + X / 2 ^ 224 % 2 ^ 32 * 2 ^ 21 + X / 2 ^ 256 % 2 ^ 32 * 2 ^ 53 =
      X / 2 ^ 203 := by
  omega

private theorem tg_limb_has {vs : List (BitVec 64)} {l : List ℕ} {k : ℕ} (h : Limbs vs l)
    (hk : k < l.length) : Has vs (l.getD k 0) (ow (lval vs l / 2 ^ (32 * k) % 2 ^ 32)) :=
  ⟨(limbs_has h hk).1,
    BitVec.eq_of_toNat_eq (by rw [lval_limb h hk, ow_toNat (by omega)])⟩

/-- `⌊X/2^203⌋` as one word (`X < 2^260`). -/
private theorem gJ_spec (ρ₀ : Env Γ₀) {X : List ℕ} (hX : 9 ≤ X.length) :
    Spec ρ₀ (Pow.gJ X) (fun vs => Limbs vs X ∧ lval vs X < 2 ^ 260)
      (fun o vs => Has vs o (ow (lval vs X / 2 ^ 203))) := by
  unfold Pow.gJ
  refine Spec.start fun vs0 ⟨hXl, hXv⟩ => ?_
  have h6 := tg_limb_has hXl (k := 6) (by omega)
  have h7 := tg_limb_has hXl (k := 7) (by omega)
  have h8 := tg_limb_has hXl (k := 8) (by omega)
  set XV := lval vs0 X with hXV
  refine Spec.emit_step (w := ow (XV / 2 ^ 192 % 2 ^ 32 / 2 ^ 11))
    (fun vs hv => by rw [sem_shr (h6.mono hv), ow_shr (by omega)]) fun a6 vs1 e1 ha6 => ?_
  refine Spec.emit_step (w := ow (XV / 2 ^ 224 % 2 ^ 32 * 2 ^ 21))
    (fun vs hv => by rw [sem_shl (h7.mono (by ext_tac)), ow_shl]) fun a7 vs2 e2 ha7 => ?_
  refine Spec.emit_step (w := ow (XV / 2 ^ 256 % 2 ^ 32 * 2 ^ 53))
    (fun vs hv => by rw [sem_shl (h8.mono (by ext_tac)), ow_shl]) fun a8 vs3 e3 ha8 => ?_
  refine Spec.emit_step (w := ow (XV / 2 ^ 192 % 2 ^ 32 / 2 ^ 11 + XV / 2 ^ 224 % 2 ^ 32 * 2 ^ 21))
    (fun vs hv => by rw [sem_add (ha6.mono (by ext_tac)) (ha7.mono (by ext_tac)), ow_add])
    fun s vs4 e4 hs => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial) (i := .add s a8)
      (w := ow (XV / 2 ^ 203)))
    (fun vs hv => ⟨by
      rw [sem_add (hs.mono hv) (ha8.mono (by ext_tac)), ow_add, out_J203 XV hXv], trivial⟩)
    fun o vs hv ⟨ho, _⟩ => ?_
  rw [lval_mono hXl (show Ext vs0 vs by ext_tac)]
  exact ho

/-- The cell from the 9 limbs of `R` and the word of `ie'`. -/
def gTgOut (c : ℕ × ℕ × ℕ) (R : List ℕ) (ie : ℕ) : Gen ℕ := do
  let Cp ⇐ Gen.noted "Cell of |Gamma(x)| = 2^(ie-2048) * N/2^256, N = 2^256 + R: take the leading"
    (Gen.noted "bits of N + 2^133 and of N - 2^133 (the error bound); they must agree."
      <| constLimbs (2 ^ 256 + 2 ^ 133) 9)
  let Cm ⇐ constLimbs (2 ^ 256 - 2 ^ 133) 9
  let Xp ⇐ addRow c.1 none R Cp
  let Xm ⇐ addRow c.1 none R Cm
  let wp ⇐ Pow.gJ Xp
  let wm ⇐ Pow.gJ Xm
  let c1026 ⇐ Gen.noted "Below ie = 1026 the result is subnormal: shift down by 1026 - ie more."
    (Gen.emit (.const (ow 1026)))
  let lt ⇐ Gen.emit (.ltu ie c1026)
  let d ⇐ Gen.emit (.sub c1026 ie)
  let sh ⇐ Gen.emit (.sel lt d c.2.2)
  let Jp ⇐ Gen.emit (.shrv wp sh)
  let Jm ⇐ Gen.emit (.shrv wm sh)
  let x ⇐ Gen.emit (.xor Jp Jm)
  let nz ⇐ Gen.emit (.ltu c.2.2 x)
  let e1 ⇐ Gen.noted "Add the exponent; if the two shifted values differ the result is undecided."
    (Gen.emit (.sub ie c1026))
  let E ⇐ Gen.emit (.sel lt c.2.2 e1)
  let e53 ⇐ Gen.emit (.shl E 53)
  let w ⇐ Gen.emit (.add Jm e53)
  let cU ⇐ Gen.emit (.const (ow und))
  let w1 ⇐ Gen.emit (.sel nz cU w)
  let c963 ⇐ Gen.noted "Zero below ie = 963, infinity from ie = 3072 on."
    (Gen.emit (.const (ow 963)))
  let lo ⇐ Gen.emit (.ltu ie c963)
  let w2 ⇐ Gen.emit (.sel lo c.2.2 w1)
  let c3072 ⇐ Gen.emit (.const (ow 3072))
  let hi ⇐ Gen.emit (.ltu ie c3072)
  let cI ⇐ Gen.emit (.const (ow (2047 * 2 ^ 53)))
  Gen.emit (.sel hi w2 cI)

private theorem tgOut_words {R IE : ℕ} (hR : R < 7 * 2 ^ 256) :
    tgOut R IE =
      if IE < 3072 then
        if IE < 963 then 0
        else
          let sh := if IE < 1026 then 1026 - IE else 0
          let Jp := (R + (2 ^ 256 + 2 ^ 133)) / 2 ^ 203 / 2 ^ sh
          let Jm := (R + (2 ^ 256 - 2 ^ 133)) / 2 ^ 203 / 2 ^ sh
          if Jp ≠ Jm then und else Jm + (if IE < 1026 then 0 else IE - 1026) * 2 ^ 53
      else 2047 * 2 ^ 53 := by
  unfold tgOut tgEU
  by_cases h1 : IE < 3072
  swap
  · rw [ite_eq_right h1, ite_eq_left (show 3072 ≤ IE by omega)]
  rw [ite_eq_left h1, ite_eq_right (show ¬ 3072 ≤ IE by omega)]
  simp only
  have e1 : 2 ^ 256 + R + 2 ^ 133 = R + (2 ^ 256 + 2 ^ 133) := by ring
  have e2 : 2 ^ 256 + R - 2 ^ 133 = R + (2 ^ 256 - 2 ^ 133) := by omega
  rw [e1, e2]
  have hsh : (if 1026 ≤ IE then 203 else 203 + (1026 - IE)) =
      203 + (if IE < 1026 then 1026 - IE else 0) := by split_ifs <;> omega
  have hex : (if 1026 ≤ IE then (IE - 1026) * 2 ^ 53 else 0) =
      (if IE < 1026 then 0 else IE - 1026) * 2 ^ 53 := by
    split_ifs <;> omega
  rw [hsh, hex, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  by_cases h2 : IE < 963
  · have hz : ∀ X, X < 2 ^ 260 → X / 2 ^ 203 / 2 ^ (if IE < 1026 then 1026 - IE else 0) = 0 := by
      intro X hX
      apply Nat.div_eq_of_lt
      have : X / 2 ^ 203 < 2 ^ 57 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [← Nat.pow_add] using hX
      refine lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) ?_)
      split_ifs <;> omega
    rw [hz _ (by omega), hz _ (by omega), ite_eq_left h2,
      ite_eq_right (by simp), ite_eq_left (show IE < 1026 by omega)]
    norm_num
  · rw [ite_eq_right h2]
    ring_nf

private theorem ow_xor_pos {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (0 : BitVec 64).toNat < (ow a ^^^ ow b).toNat then (1 : BitVec 64) else 0) =
      ow (if a ≠ b then 1 else 0) := by
  have h : (0 : BitVec 64).toNat < (ow a ^^^ ow b).toNat ↔ a ≠ b := by
    rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.pos_iff_ne_zero, Ne,
      show ∀ z : BitVec 64, z.toNat = 0 ↔ z = 0#64 from fun z => by
        constructor
        · intro h; exact BitVec.eq_of_toNat_eq h
        · intro h; rw [h]; rfl,
      BitVec.xor_eq_zero_iff]
    constructor
    · intro h e; exact h (by rw [e])
    · intro h e; apply h; rw [← ow_toNat ha, ← ow_toNat hb, e]
  by_cases hab : a ≠ b
  · rw [ite_eq_left (h.2 hab), ite_eq_left hab]; rfl
  · rw [ite_eq_right (fun x => hab (h.1 x)), ite_eq_right hab]; rfl

theorem gTgOut_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {R : List ℕ} {ie RV IE : ℕ}
    (hRV : RV < 7 * 2 ^ 256) (hIE : IE < 2 ^ 12) :
    Spec ρ₀ (gTgOut c R ie) (fun vs => Cst vs c ∧ LV vs R 9 RV ∧ Has vs ie (ow IE))
      (fun o vs => Has vs o (ow (tgOut RV IE))) := by
  unfold gTgOut
  refine Spec.start fun vs0 ⟨hc, hR, hie⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 256 + 2 ^ 133) (n := 9) (by norm_num))
    (fun _ _ => trivial) fun Cp vs1 e1 hCp => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 256 - 2 ^ 133) (n := 9) (by norm_num))
    (fun _ _ => trivial) fun Cm vs2 e2 hCm => ?_
  refine Spec.gen_step (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) R Cp
      (by rw [hR.2.1, hCp.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), rfl, Limbs.mono hR.1 (by ext_tac),
      Limbs.mono hCp.1 (by ext_tac)⟩) fun Xp vs3 e3 ⟨hXp1, hXp2, hXp3⟩ => ?_
  rw [lval_mono hR.1 (by ext_tac), hR.2.2, lval_mono hCp.1 (by ext_tac), hCp.2.2,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hXp3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) R Cm
      (by rw [hR.2.1, hCm.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), rfl, Limbs.mono hR.1 (by ext_tac),
      Limbs.mono hCm.1 (by ext_tac)⟩) fun Xm vs4 e4 ⟨hXm1, hXm2, hXm3⟩ => ?_
  rw [lval_mono hR.1 (by ext_tac), hR.2.2, lval_mono hCm.1 (by ext_tac), hCm.2.2,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hXm3
  refine Spec.gen_step (gJ_spec ρ₀ (X := Xp) (by rw [hXp2, hR.2.1]; norm_num))
    (fun vs hv => ⟨Limbs.mono hXp1 (by ext_tac), by
      rw [lval_mono hXp1 (by ext_tac), hXp3]; omega⟩) fun wp vs5 e5 hwp => ?_
  rw [lval_mono hXp1 (by ext_tac), hXp3] at hwp
  refine Spec.gen_step (gJ_spec ρ₀ (X := Xm) (by rw [hXm2, hR.2.1]; norm_num))
    (fun vs hv => ⟨Limbs.mono hXm1 (by ext_tac), by
      rw [lval_mono hXm1 (by ext_tac), hXm3]; omega⟩) fun wm vs6 e6 hwm => ?_
  rw [lval_mono hXm1 (by ext_tac), hXm3] at hwm
  set WP := (RV + (2 ^ 256 + 2 ^ 133)) / 2 ^ 203 with hWP
  set WM := (RV + (2 ^ 256 - 2 ^ 133)) / 2 ^ 203 with hWM
  have hWPl : WP < 2 ^ 57 := by rw [hWP, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hWMl : WM < 2 ^ 57 := by rw [hWM, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hz : Has vs0 c.2.2 (ow 0) := hc.2.2
  -- the shift
  refine Spec.emit_step (w := ow 1026) (fun _ _ => rfl) fun c1026 vs7 e7 hc1026 => ?_
  refine Spec.emit_step (w := ow (if IE < 1026 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hie.mono (by ext_tac)) (hc1026.mono hv), ow_ltu (by omega) (by norm_num)])
    fun lt vs8 e8 hlt => ?_
  refine Spec.emit_step (w := ow 1026 - ow IE)
    (fun vs hv => sem_sub (hc1026.mono (by ext_tac)) (hie.mono (by ext_tac)))
    fun d vs9 e9 hd => ?_
  set sh := (if IE < 1026 then 1026 - IE else 0) with hshd
  have hshb : sh < 2 ^ 12 := by rw [hshd]; split_ifs <;> omega
  refine Spec.emit_step (w := ow sh)
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hd.mono hv) (hz.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), ite_pos01, hshd]
      split_ifs with h
      · exact ow_sub (by omega) (by norm_num)
      · rfl)
    fun shw vs10 e10 hsh => ?_
  have hshv : (ow sh).toNat = sh := ow_toNat (by omega)
  set JP := WP / 2 ^ (sh % 64) with hJP
  set JM := WM / 2 ^ (sh % 64) with hJM
  have hJPl : JP < 2 ^ 57 := lt_of_le_of_lt (Nat.div_le_self _ _) hWPl
  have hJMl : JM < 2 ^ 57 := lt_of_le_of_lt (Nat.div_le_self _ _) hWMl
  refine Spec.emit_step (w := ow JP)
    (fun vs hv => by
      rw [sem_shrv (hwp.mono (by ext_tac)) (hsh.mono hv), hshv, ow_shr (by omega)])
    fun Jp vs11 e11 hJp => ?_
  refine Spec.emit_step (w := ow JM)
    (fun vs hv => by
      rw [sem_shrv (hwm.mono (by ext_tac)) (hsh.mono (by ext_tac)), hshv, ow_shr (by omega)])
    fun Jm vs12 e12 hJm => ?_
  refine Spec.emit_step (w := ow JP ^^^ ow JM)
    (fun vs hv => sem_xor (hJp.mono (by ext_tac)) (hJm.mono hv)) fun x vs13 e13 hx => ?_
  refine Spec.emit_step (w := ow (if JP ≠ JM then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hz.mono (by ext_tac)) (hx.mono hv)]
      exact ow_xor_pos (by omega) (by omega))
    fun nz vs14 e14 hnz => ?_
  -- the word
  refine Spec.emit_step (w := ow IE - ow 1026)
    (fun vs hv => sem_sub (hie.mono (by ext_tac)) (hc1026.mono (by ext_tac)))
    fun e1w vs15 e15 he1 => ?_
  set EV := (if IE < 1026 then 0 else IE - 1026) with hEV
  refine Spec.emit_step (w := ow EV)
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hz.mono (by ext_tac)) (he1.mono hv),
        ow_sel (by split_ifs <;> norm_num), ite_pos01, hEV]
      split_ifs with h
      · rfl
      · exact ow_sub (by omega) (by omega))
    fun Ew vs16 e16 hE => ?_
  refine Spec.emit_step (w := ow (EV * 2 ^ 53))
    (fun vs hv => by rw [sem_shl (hE.mono hv), ow_shl]) fun e53 vs17 e17 he53 => ?_
  refine Spec.emit_step (w := ow (JM + EV * 2 ^ 53))
    (fun vs hv => by rw [sem_add (hJm.mono (by ext_tac)) (he53.mono hv), ow_add])
    fun w vs18 e18 hw => ?_
  refine Spec.emit_step (w := ow und) (fun _ _ => rfl) fun cU vs19 e19 hcU => ?_
  set W1 := (if JP ≠ JM then und else JM + EV * 2 ^ 53) with hW1
  refine Spec.emit_step (w := ow W1)
    (fun vs hv => by
      rw [sem_sel (hnz.mono (by ext_tac)) (hcU.mono hv) (hw.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), ite_pos01, hW1]
      split_ifs <;> rfl)
    fun w1 vs20 e20 hw1 => ?_
  refine Spec.emit_step (w := ow 963) (fun _ _ => rfl) fun c963 vs21 e21 hc963 => ?_
  refine Spec.emit_step (w := ow (if IE < 963 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hie.mono (by ext_tac)) (hc963.mono hv), ow_ltu (by omega) (by norm_num)])
    fun lo vs22 e22 hlo => ?_
  set W2 := (if IE < 963 then 0 else W1) with hW2
  refine Spec.emit_step (w := ow W2)
    (fun vs hv => by
      rw [sem_sel (hlo.mono hv) (hz.mono (by ext_tac)) (hw1.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), ite_pos01, hW2]
      split_ifs <;> rfl)
    fun w2 vs23 e23 hw2 => ?_
  refine Spec.emit_step (w := ow 3072) (fun _ _ => rfl) fun c3072 vs24 e24 hc3072 => ?_
  refine Spec.emit_step (w := ow (if IE < 3072 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hie.mono (by ext_tac)) (hc3072.mono hv), ow_ltu (by omega) (by norm_num)])
    fun hi vs25 e25 hhi => ?_
  refine Spec.emit_step (w := ow (2047 * 2 ^ 53)) (fun _ _ => rfl) fun cI vs26 e26 hcI => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial) (i := .sel hi w2 cI)
      (w := ow (tgOut RV IE)))
    (fun vs hv => ⟨by
      rw [sem_sel (hhi.mono (by ext_tac)) (hw2.mono (by ext_tac)) (hcI.mono hv),
        ow_sel (by split_ifs <;> norm_num), ite_pos01, tgOut_words hRV]
      simp only [← hshd, ← hWP, ← hWM, ← hEV]
      have hs : sh % 64 = sh ∨ IE < 963 := by
        by_cases h : IE < 963
        · exact Or.inr h
        · exact Or.inl (Nat.mod_eq_of_lt (by rw [hshd]; split_ifs <;> omega))
      by_cases h1 : IE < 3072
      swap
      · rw [ite_eq_right h1, ite_eq_right h1]
      rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : IE < 963
      · rw [hW2, ite_eq_left h2, ite_eq_left h2]
      · have h3 := hs.resolve_right h2
        rw [hW2, ite_eq_right h2, ite_eq_right h2, hW1, hJP, hJM, h3], trivial⟩)
    fun o vs hv ⟨ho, _⟩ => ?_
  exact ho

/-! ## `tgCellA` -/

/-- `tgCellA D (±A)` from `|V|` in 7 limbs and the sign word `s`. -/
def gTgCell (D : Pow.PAccData) (c : ℕ × ℕ × ℕ) (A : List ℕ) (s : ℕ) : Gen ℕ := do
  let T ⇐ Gen.noted "Cell of |Gamma(x)| from V = log|Gamma(x)| * 2^192: 2^x, then round."
    (gTgToff c A s)
  let R ⇐ Pow.gPExpG (fun v => gHorEC v D.E) c.1 D T
  gTgOut c R (T.getD 8 0)

theorem gTgCell_spec (ρ₀ : Env Γ₀) {D : Pow.PAccData}
    (hA0 : ∀ i < 64, D.A0.getD i 0 < 2 ^ 256) (hA1 : ∀ i < 64, D.A1.getD i 0 < 2 ^ 256)
    (hE : Pow.paHorELinOK D.E = true) {c : ℕ × ℕ × ℕ} {A : List ℕ} {s A' : ℕ} {S : BitVec 64}
    (hA' : A' < 2 ^ 202) :
    Spec ρ₀ (gTgCell D c A s) (fun vs => Cst vs c ∧ LV vs A 7 A' ∧ Has vs s S)
      (fun o vs => Has vs o
        (ow (tgCellA D (if 0 < S.toNat then -(A' : ℤ) else A')))) := by
  have eT : tgToff (if 0 < S.toNat then -(A' : ℤ) else A') =
      tgToffN (decide (0 < S.toNat)) A' := by
    rw [← tgToff_eq]; simp only [decide_eq_true_eq]
  unfold gTgCell tgCellA
  simp only
  rw [eT]
  set TV := tgToffN (decide (0 < S.toNat)) A' with hTV
  refine Spec.start fun vs0 h0 => ?_
  have hc := h0.1
  refine Spec.gen_step (gTgToff_spec ρ₀ (c := c) (A := A) (s := s) (S := S) hA')
    (fun vs hv => ⟨hc.mono hv, h0.2.1.mono hv, h0.2.2.mono hv⟩)
    fun T vs1 e1 ⟨hT, hTb⟩ => ?_
  rw [← hTV] at hT hTb
  refine Spec.gen_step (Pow.gPExpG_spec ρ₀ (hor := fun v => gHorEC v D.E) (mask := c.1)
      (D := D) (fun v hv => gHorEC_spec ρ₀ v hv D.E hE) hA0 hA1 (Tf := T) hT.2.1)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), Limbs.mono hT.1 hv⟩)
    fun R vs2 e2 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hT.1 e2, hT.2.2] at hR3
  have hIE : TV / 2 ^ 256 < 2 ^ 12 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_lt_of_le hTb (by norm_num)
  have h8 := tg_limb_has hT.1 (k := 8) (by rw [hT.2.1]; norm_num)
  rw [hT.2.2, show (32 : ℕ) * 8 = 256 from rfl,
    Nat.mod_eq_of_lt (lt_trans hIE (by norm_num))] at h8
  refine Spec.last (gTgOut_spec ρ₀ (c := c) (R := R) (ie := T.getD 8 0)
      (RV := Pow.paExp D TV) (IE := TV / 2 ^ 256) (by rw [← hR3]; exact hR4) hIE)
    (fun vs hv => ⟨hc.mono (by ext_tac), ⟨Limbs.mono hR1 hv, hR2,
      by rw [lval_mono hR1 hv, hR3]⟩, h8.mono (by ext_tac)⟩)
    fun _ _ _ h => h

end Mathri.Tgamma
