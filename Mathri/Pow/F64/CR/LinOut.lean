/-
The output of the accurate path of the correctly rounded binary64 `pow` as a straight-line word
program (`gPOut`), proved to compute `Mathri.Pow.paOut R ie'` from the 9 limbs of `R < 7·2^256` and
the word of `ie'`.

`X± = R + 2^256 ± 64` are exact in 10 limbs, and `⌊X±/2^203⌋ < 2^57` is one word from their limbs
6–8. `J± = ⌊X±/2^203⌋ >> a` with `a = paSh ie'`, the shift that `shrv` takes modulo 64 (`a ≤ 54` in
the range of `ie'` where the word is used). The cases of `ie'` are selections, outermost last.
-/
module

public import Mathri.Pow.F64.CR.LinExp

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Log2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Words -/

private theorem ow_and01 (a b : Prop) [Decidable a] [Decidable b] :
    ow (if a then 1 else 0) &&& ow (if b then 1 else 0) = ow (if a ∧ b then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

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

private theorem ow_odd {a : ℕ} (ha : a < 2 ^ 64) : ow a &&& 1 = ow (if a % 2 = 1 then 1 else 0) := by
  rw [show (1 : BitVec 64) = ow (2 ^ 1 - 1) from rfl, ow_and ha (by norm_num)]
  congr 1; split_ifs <;> omega

/-- `⌊X/2^203⌋` from the limbs 6, 7 and 8 of `X < 2^260`. -/
private theorem out_J203 (X : ℕ) (h : X < 2 ^ 260) :
    X / 2 ^ 192 % 2 ^ 32 / 2 ^ 11 + X / 2 ^ 224 % 2 ^ 32 * 2 ^ 21 + X / 2 ^ 256 % 2 ^ 32 * 2 ^ 53 =
      X / 2 ^ 203 := by
  omega

/-- `⌊X/2^203⌋` as one word, from the limbs 6, 7 and 8 of `X`. -/
def gJ (X : List ℕ) : Gen ℕ := do
  let a6 ⇐ Gen.noted "One word floor(X / 2^203) from the limbs 6, 7 and 8 of X" <|
      Gen.emit (.shr (X.getD 6 0) 11)
  let a7 ⇐ Gen.emit (.shl (X.getD 7 0) 21)
  let a8 ⇐ Gen.emit (.shl (X.getD 8 0) 53)
  let s ⇐ Gen.emit (.add a6 a7)
  Gen.emit (.add s a8)

theorem limb_has {vs : List (BitVec 64)} {l : List ℕ} {k : ℕ} (h : Limbs vs l) (hk : k < l.length) :
    Has vs (l.getD k 0) (ow (lval vs l / 2 ^ (32 * k) % 2 ^ 32)) :=
  ⟨(limbs_has h hk).1, BitVec.eq_of_toNat_eq (by rw [lval_limb h hk, ow_toNat (by omega)])⟩

private theorem gJ_spec (ρ₀ : Env Γ₀) {X : List ℕ} (hX : 9 ≤ X.length) :
    Spec ρ₀ (gJ X) (fun vs => Limbs vs X ∧ lval vs X < 2 ^ 260)
      (fun o vs => Has vs o (ow (lval vs X / 2 ^ 203))) := by
  unfold gJ
  refine Spec.start fun vs0 ⟨hXl, hXv⟩ => ?_
  have h6 := limb_has hXl (k := 6) (by omega)
  have h7 := limb_has hXl (k := 7) (by omega)
  have h8 := limb_has hXl (k := 8) (by omega)
  set XV := lval vs0 X with hXV
  refine Spec.emit_step (w := ow (XV / 2 ^ 192 % 2 ^ 32 / 2 ^ 11))
    (fun vs hv => by rw [sem_shr (h6.mono hv), ow_shr (by omega)]) fun a6 vs1 e1 ha6 => ?_
  refine Spec.emit_step (w := ow (XV / 2 ^ 224 % 2 ^ 32 * 2 ^ 21))
    (fun vs hv => by rw [sem_shl (h7.mono (by ext_tac)), ow_shl]) fun a7 vs2 e2 ha7 => ?_
  refine Spec.emit_step (w := ow (XV / 2 ^ 256 % 2 ^ 32 * 2 ^ 53))
    (fun vs hv => by rw [sem_shl (h8.mono (by ext_tac)), ow_shl]) fun a8 vs3 e3 ha8 => ?_
  refine Spec.emit_step (w := ow (XV / 2 ^ 192 % 2 ^ 32 / 2 ^ 11 + XV / 2 ^ 224 % 2 ^ 32 * 2 ^ 21))
    (fun vs hv => by rw [sem_add (ha6.mono (by ext_tac)) (ha7.mono (by ext_tac)), ow_add]) fun s vs4 e4 hs => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial) (i := .add s a8)
      (w := ow (XV / 2 ^ 203)))
    (fun vs hv => ⟨by rw [sem_add (hs.mono hv) (ha8.mono (by ext_tac)), ow_add, out_J203 XV hXv], trivial⟩)
    fun o vs hv ⟨ho, _⟩ => ?_
  rw [lval_mono hXl (show Ext vs0 vs by ext_tac)]
  exact ho

/-! ## The output program -/

/-- The output word from the 9 limbs of `R` and the word of `ie'`. -/
def gPOut (mask one : ℕ) (R : List ℕ) (ie : ℕ) : Gen ℕ := do
  let Cp ⇐ Gen.noted "\nRounding: R has error below 64 units. Take X+- = R + 2^256 +- 64 and" <|
      Gen.noted "J+- = floor(X+- / 2^203) >> sh" <|
      constLimbs (2 ^ 256 + 64) 9
  let Cm ⇐ constLimbs (2 ^ 256 - 64) 9
  let Xp ⇐ addRow mask none R Cp
  let Xm ⇐ addRow mask none R Cm
  let wp ⇐ gJ Xp
  let wm ⇐ gJ Xm
  let c1026 ⇐ Gen.noted "ie = binary exponent of the result + 2048." <|
      Gen.noted "A subnormal result (ie < 1026) is shifted" <|
      Gen.noted "right by sh = 1026 - ie, else sh = 0" <|
      Gen.emit (.const (ow 1026))
  let lt ⇐ Gen.emit (.ltu ie c1026)
  let d ⇐ Gen.emit (.sub c1026 ie)
  let zr ⇐ Gen.emit (.const 0)
  let sh ⇐ Gen.emit (.sel lt d zr)
  let Jp ⇐ Gen.emit (.shrv wp sh)
  let Jm ⇐ Gen.emit (.shrv wm sh)
  let x ⇐ Gen.noted "\nJ+ != J- and J+ odd: a midpoint lies inside the error interval," <|
      Gen.noted "so undecided" <|
      Gen.emit (.xor Jp Jm)
  let nz ⇐ Gen.emit (.ltu zr x)
  let od ⇐ Gen.emit (.and Jp one)
  let und ⇐ Gen.emit (.and nz od)
  let e1 ⇐ Gen.noted "\nResult word: (J+ + 1) / 2 rounds to nearest; E =" <|
      Gen.noted "max(0, ie - 1026) goes to the exponent" <|
      Gen.emit (.sub ie c1026)
  let E ⇐ Gen.emit (.sel lt zr e1)
  let q1 ⇐ Gen.emit (.add Jp one)
  let q2 ⇐ Gen.emit (.shr q1 1)
  let e52 ⇐ Gen.emit (.shl E 52)
  let w ⇐ Gen.emit (.add q2 e52)
  let cU ⇐ Gen.noted "An undecided case returns the all-ones word" <| Gen.emit (.const (ow paUnd))
  let w1 ⇐ Gen.emit (.sel und cU w)
  let c972 ⇐ Gen.noted "ie < 972: below half the smallest subnormal, so 0" <|
      Gen.emit (.const (ow 972))
  let lo ⇐ Gen.emit (.ltu ie c972)
  let w2 ⇐ Gen.emit (.sel lo zr w1)
  let c3072 ⇐ Gen.noted "ie >= 3072: overflow, +inf" <| Gen.emit (.const (ow 3072))
  let hi ⇐ Gen.emit (.ltu ie c3072)
  let cI ⇐ Gen.emit (.const (ow 0x7ff0000000000000))
  Gen.emit (.sel hi w2 cI)

/-- `paOut` in words: what the selections compute. -/
def paOutW (Rv IE : ℕ) : ℕ :=
  let sh := paSh IE % 64
  let Jp := (Rv + (2 ^ 256 + 64)) / 2 ^ 203 / 2 ^ sh
  let Jm := (Rv + (2 ^ 256 - 64)) / 2 ^ 203 / 2 ^ sh
  if IE < 3072 then
    if IE < 972 then 0
    else if Jp ≠ Jm ∧ Jp % 2 = 1 then paUnd
    else (Jp + 1) / 2 + (if 1026 ≤ IE then IE - 1026 else 0) * 2 ^ 52
  else 0x7ff0000000000000

private theorem paOutW_eq {Rv IE : ℕ} (hR : Rv < 7 * 2 ^ 256) (hIE : IE < 2 ^ 12) :
    paOutW Rv IE = paOut Rv IE := by
  unfold paOutW paOut paEU
  simp only
  by_cases h1 : IE < 3072
  · rw [ite_eq_left h1, ite_eq_right (show ¬ 3072 ≤ IE by omega)]
    by_cases h2 : IE < 972
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      have hs : paSh IE % 64 = paSh IE := Nat.mod_eq_of_lt (by unfold paSh; split_ifs <;> omega)
      have e1 : Rv + (2 ^ 256 + 64) = 2 ^ 256 + Rv + 64 := by ring
      have e2 : Rv + (2 ^ 256 - 64) = 2 ^ 256 + Rv - 64 := by omega
      rw [hs, e1, e2]
  · rw [ite_eq_right h1, ite_eq_left (show 3072 ≤ IE by omega)]

theorem paOut_lt64 {Rv IE : ℕ} (hR : Rv < 7 * 2 ^ 256) (hIE : IE < 2 ^ 12) : paOut Rv IE < 2 ^ 64 := by
  unfold paOut paEU paUnd
  simp only
  have hJ : (2 ^ 256 + Rv + 64) / 2 ^ 203 / 2 ^ paSh IE < 2 ^ 57 := by
    calc _ ≤ (2 ^ 256 + Rv + 64) / 2 ^ 203 := Nat.div_le_self _ _
      _ < 2 ^ 57 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  split_ifs <;> omega

theorem gPOut_spec (ρ₀ : Env Γ₀) {mask one : ℕ} {R : List ℕ} {ie IE : ℕ} (hR9 : R.length = 9) (hIE : IE < 2 ^ 12) :
    Spec ρ₀ (gPOut mask one R ie)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs R ∧ lval vs R < 7 * 2 ^ 256 ∧
        Has vs ie (ow IE))
      (fun o vs => Has vs o (ow (paOut (lval vs R) IE))) := by
  unfold gPOut
  refine Spec.start fun vs0 ⟨hm, hone, hR, hRv, hie⟩ => ?_
  set RV := lval vs0 R with hRV
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 256 + 64) 9) (fun _ _ => trivial)
    fun Cp vs1 e1 ⟨hCp1, hCp2, hCp3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hCp3
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 256 - 64) 9) (fun _ _ => trivial)
    fun Cm vs2 e2 ⟨hCm1, hCm2, hCm3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hCm3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) R Cp (by rw [hR9, hCp2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hR (by ext_tac), Limbs.mono hCp1 (by ext_tac)⟩)
    fun Xp vs3 e3 ⟨hXp1, hXp2, hXp3⟩ => ?_
  rw [lval_mono hR (by ext_tac), ← hRV, lval_mono hCp1 (by ext_tac), hCp3,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hXp3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) R Cm (by rw [hR9, hCm2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hR (by ext_tac), Limbs.mono hCm1 (by ext_tac)⟩)
    fun Xm vs4 e4 ⟨hXm1, hXm2, hXm3⟩ => ?_
  rw [lval_mono hR (by ext_tac), ← hRV, lval_mono hCm1 (by ext_tac), hCm3,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hXm3
  refine Spec.gen_step (gJ_spec ρ₀ (X := Xp) (by rw [hXp2, hR9]; norm_num))
    (fun vs hv => ⟨Limbs.mono hXp1 (by ext_tac), by rw [lval_mono hXp1 (by ext_tac), hXp3]; omega⟩)
    fun wp vs5 e5 hwp => ?_
  rw [lval_mono hXp1 (by ext_tac), hXp3] at hwp
  refine Spec.gen_step (gJ_spec ρ₀ (X := Xm) (by rw [hXm2, hR9]; norm_num))
    (fun vs hv => ⟨Limbs.mono hXm1 (by ext_tac), by rw [lval_mono hXm1 (by ext_tac), hXm3]; omega⟩)
    fun wm vs6 e6 hwm => ?_
  rw [lval_mono hXm1 (by ext_tac), hXm3] at hwm
  set WP := (RV + (2 ^ 256 + 64)) / 2 ^ 203 with hWP
  set WM := (RV + (2 ^ 256 - 64)) / 2 ^ 203 with hWM
  have hWPl : WP < 2 ^ 57 := by rw [hWP, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hWMl : WM < 2 ^ 57 := by rw [hWM, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  -- the shift
  refine Spec.emit_step (w := ow 1026) (fun _ _ => rfl) fun c1026 vs7 e7 hc1026 => ?_
  refine Spec.emit_step (w := ow (if IE < 1026 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hie.mono (by ext_tac)) (hc1026.mono hv), ow_ltu (by omega) (by norm_num)])
    fun lt vs8 e8 hlt => ?_
  refine Spec.emit_step (w := ow 1026 - ow IE)
    (fun vs hv => sem_sub (hc1026.mono (by ext_tac)) (hie.mono (by ext_tac))) fun d vs9 e9 hd => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs10 e10 hzr => ?_
  refine Spec.emit_step (w := ow (paSh IE))
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hd.mono (by ext_tac)) (hzr.mono hv),
        ow_sel (by split_ifs <;> norm_num), ite_pos01, paSh]
      split_ifs with h1 h2 <;> first | omega | rfl | exact ow_sub (by omega) (by norm_num))
    fun sh vs11 e11 hsh => ?_
  have hshv : (ow (paSh IE)).toNat = paSh IE := ow_toNat (by unfold paSh; split_ifs <;> omega)
  set JP := WP / 2 ^ (paSh IE % 64) with hJP
  set JM := WM / 2 ^ (paSh IE % 64) with hJM
  have hJPl : JP < 2 ^ 57 := lt_of_le_of_lt (Nat.div_le_self _ _) hWPl
  have hJMl : JM < 2 ^ 57 := lt_of_le_of_lt (Nat.div_le_self _ _) hWMl
  refine Spec.emit_step (w := ow JP)
    (fun vs hv => by rw [sem_shrv (hwp.mono (by ext_tac)) (hsh.mono hv), hshv, ow_shr (by omega)])
    fun Jp vs12 e12 hJp => ?_
  refine Spec.emit_step (w := ow JM)
    (fun vs hv => by rw [sem_shrv (hwm.mono (by ext_tac)) (hsh.mono (by ext_tac)), hshv, ow_shr (by omega)])
    fun Jm vs13 e13 hJm => ?_
  refine Spec.emit_step (w := ow JP ^^^ ow JM)
    (fun vs hv => sem_xor (hJp.mono (by ext_tac)) (hJm.mono hv)) fun x vs14 e14 hx => ?_
  refine Spec.emit_step (w := ow (if JP ≠ JM then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hzr.mono (by ext_tac)) (hx.mono hv), ow_xor_pos (by omega) (by omega)])
    fun nz vs15 e15 hnz => ?_
  refine Spec.emit_step (w := ow (if JP % 2 = 1 then 1 else 0))
    (fun vs hv => by rw [sem_and (hJp.mono (by ext_tac)) (hone.mono (by ext_tac)), ow_odd (by omega)])
    fun od vs16 e16 hod => ?_
  refine Spec.emit_step (w := ow (if JP ≠ JM ∧ JP % 2 = 1 then 1 else 0))
    (fun vs hv => by rw [sem_and (hnz.mono (by ext_tac)) (hod.mono hv), ow_and01])
    fun und vs17 e17 hund => ?_
  -- the word
  refine Spec.emit_step (w := ow IE - ow 1026)
    (fun vs hv => sem_sub (hie.mono (by ext_tac)) (hc1026.mono (by ext_tac))) fun e1w vs18 e18 he1 => ?_
  refine Spec.emit_step (w := ow (if 1026 ≤ IE then IE - 1026 else 0))
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hzr.mono (by ext_tac)) (he1.mono hv),
        ow_sel (by split_ifs <;> norm_num), ite_pos01]
      split_ifs with h1 h2 <;> first | omega | rfl | exact ow_sub (by omega) (by omega))
    fun Ew vs19 e19 hE => ?_
  refine Spec.emit_step (w := ow (JP + 1))
    (fun vs hv => by rw [sem_add (hJp.mono (by ext_tac)) (hone.mono (by ext_tac)),
      show (1 : BitVec 64) = ow 1 from rfl, ow_add])
    fun q1 vs20 e20 hq1 => ?_
  refine Spec.emit_step (w := ow ((JP + 1) / 2))
    (fun vs hv => by rw [sem_shr (hq1.mono hv), ow_shr (by omega), pow_one]) fun q2 vs21 e21 hq2 => ?_
  refine Spec.emit_step (w := ow ((if 1026 ≤ IE then IE - 1026 else 0) * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (hE.mono (by ext_tac)), ow_shl]) fun e52 vs22 e22 he52 => ?_
  refine Spec.emit_step (w := ow ((JP + 1) / 2 + (if 1026 ≤ IE then IE - 1026 else 0) * 2 ^ 52))
    (fun vs hv => by rw [sem_add (hq2.mono (by ext_tac)) (he52.mono hv), ow_add]) fun w vs23 e23 hw => ?_
  refine Spec.emit_step (w := ow paUnd) (fun _ _ => rfl) fun cU vs24 e24 hcU => ?_
  set WD := (JP + 1) / 2 + (if 1026 ≤ IE then IE - 1026 else 0) * 2 ^ 52 with hWD
  refine Spec.emit_step (w := ow (if JP ≠ JM ∧ JP % 2 = 1 then paUnd else WD))
    (fun vs hv => by
      rw [sem_sel (hund.mono (by ext_tac)) (hcU.mono hv) (hw.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), ite_pos01]
      split_ifs <;> rfl)
    fun w1 vs25 e25 hw1 => ?_
  refine Spec.emit_step (w := ow 972) (fun _ _ => rfl) fun c972 vs26 e26 hc972 => ?_
  refine Spec.emit_step (w := ow (if IE < 972 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hie.mono (by ext_tac)) (hc972.mono hv), ow_ltu (by omega) (by norm_num)])
    fun lo vs27 e27 hlo => ?_
  refine Spec.emit_step (w := ow (if IE < 972 then 0 else if JP ≠ JM ∧ JP % 2 = 1 then paUnd else WD))
    (fun vs hv => by
      rw [sem_sel (hlo.mono hv) (hzr.mono (by ext_tac)) (hw1.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), ite_pos01]
      split_ifs <;> rfl)
    fun w2 vs28 e28 hw2 => ?_
  refine Spec.emit_step (w := ow 3072) (fun _ _ => rfl) fun c3072 vs29 e29 hc3072 => ?_
  refine Spec.emit_step (w := ow (if IE < 3072 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hie.mono (by ext_tac)) (hc3072.mono hv), ow_ltu (by omega) (by norm_num)])
    fun hi vs30 e30 hhi => ?_
  refine Spec.emit_step (w := ow 0x7ff0000000000000) (fun _ _ => rfl) fun cI vs31 e31 hcI => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial) (i := .sel hi w2 cI)
      (w := ow (paOut RV IE)))
    (fun vs hv => ⟨by
      rw [sem_sel (hhi.mono (by ext_tac)) (hw2.mono (by ext_tac)) (hcI.mono hv),
        ow_sel (by split_ifs <;> norm_num), ite_pos01, ← paOutW_eq hRv hIE]
      unfold paOutW
      simp only [← hWP, ← hWM, ← hJP, ← hJM, hWD]
      split_ifs <;> rfl, trivial⟩)
    fun o vs hv ⟨ho, _⟩ => ?_
  rw [lval_mono hR (show Ext vs0 vs by ext_tac), ← hRV]
  exact ho

end Mathri.Pow
