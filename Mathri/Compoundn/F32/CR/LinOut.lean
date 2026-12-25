/-
The output of the accurate path of `compoundnf` as a straight-line word program (`gCmOut`), proved
to compute both words of `Mathri.Compoundn.cmOut2 R ie'` (`cmOut` below bit 32 for `compoundnf_cr`,
`cmOutIn` above for `compoundnf_in`) from the 9 limbs of `R < 7·2^256` and the word of `ie'`.

`N± = 2^256 + R ± 2^120` are exact in 10 limbs, and `⌊N±/2^232⌋ < 2^27` is one word from their
limbs 7 and 8. `A± = ⌊N±/2^232⌋ >> a` with `a = pfA ie' ≤ 26`; the significand rounds `A+` at its
last bit, to even where `A+ ≠ A-` and `A+` is odd (a midpoint within `2^120`); the exponent field
`pfE ie'` is added at bit 23, and the word saturates at `+∞`. The interval word takes
`T± = A± >> 1`, adds the exponent field and `2^31` where `T+ ≠ T-`, and is `+∞` where
`⌊N+/2^232⌋ + ie'·2^28` reaches `2175·2^28 + 2^25 - 1`.
-/
module

public import Mathri.Compoundn.F32.CR.AccOutIn
public import Mathri.IR.LinLong

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.Pow

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `⌊(R + C)/2^232⌋` as one word, from the 9 limbs of `R`. -/
def gHi232 (c : ℕ × ℕ × ℕ) (R : List ℕ) (C : ℕ) : Gen ℕ := do
  let K ⇐ constLimbs C 9
  let A ⇐ gAdd c R K
  let l ⇐ Gen.emit (.shr (A.getD 7 0) 8)
  let h ⇐ Gen.emit (.shl (A.getD 8 0) 24)
  Gen.emit (.add l h)

theorem gHi232_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {R : List ℕ} {Rv C : ℕ} (hR : Rv < 7 * 2 ^ 256)
    (hC : C < 2 ^ 257) :
    Spec ρ₀ (gHi232 c R C) (fun vs => Cst vs c ∧ LV vs R 9 Rv)
      (fun o vs => Has vs o (ow ((Rv + C) / 2 ^ 232))) := by
  unfold gHi232
  refine Spec.start fun vs0 ⟨hc, hRv⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := C) (n := 9) (by omega)) (fun _ _ => trivial)
    fun K vs1 e1 hK => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 9))
    (fun vs hv => ⟨hc.mono (by ext_tac), hRv.mono (by ext_tac), hK.mono hv⟩) fun A vs2 e2 hA => ?_
  have h8 := hA.limb (k := 8) (by norm_num)
  have h7 := hA.limb (k := 7) (by norm_num)
  refine Spec.emit_step (w := ow ((Rv + C) / 2 ^ (32 * 7) % 2 ^ 32 / 2 ^ 8))
    (fun vs hv => by rw [sem_shr (h7.mono hv), ow_shr (by omega)]) fun l vs3 e3 hl => ?_
  refine Spec.emit_step (w := ow ((Rv + C) / 2 ^ (32 * 8) % 2 ^ 32 * 2 ^ 24))
    (fun vs hv => by rw [sem_shl (h8.mono (by ext_tac)), ow_shl]) fun h vs4 e4 hh => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_add (hl.mono (by ext_tac)) (hh.mono hv), ow_add], trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  congr 1
  omega

/-- **The output word**, from the 9 limbs of `R` and the word `ie` of `ie'`. -/
def gCmOut (c : ℕ × ℕ × ℕ) (R : List ℕ) (ie : ℕ) : Gen ℕ := do
  let wp ⇐ Gen.noted "Output word from R (9 limbs of 32 bits). wp and wm are the top bits of N+ ="
      (Gen.noted "2^256 + R + 2^120 and N- = 2^256 + R - 2^120, the two ends of the error"
      (Gen.noted "interval."
      (gHi232 c R (2 ^ 256 + 2 ^ 120))))
  let wm ⇐ gHi232 c R (2 ^ 256 - 2 ^ 120)
  let c1922 ⇐ Gen.noted "\nThe shift a = min(ie - 1922 (unsigned), 26) keeps the significand and one more"
      (Gen.noted "bit."
      (Gen.emit (.const (ow 1922))))
  let t ⇐ gSubW c c1922 ie
  let c26 ⇐ Gen.emit (.const (ow 26))
  let lt ⇐ Gen.emit (.ltu t c26)
  let a ⇐ Gen.emit (.sel lt t c26)
  let Ap ⇐ Gen.emit (.shrv wp a)
  let Am ⇐ Gen.emit (.shrv wm a)
  let d ⇐ Gen.noted "\nRound to nearest. Where the two ends differ and A+ is odd, it is a midpoint"
      (Gen.noted "within the error: round to even."
      (Gen.emit (.xor Ap Am)))
  let nz ⇐ Gen.emit (.ltu c.2.2 d)
  let od ⇐ Gen.emit (.and Ap c.2.1)
  let cnd ⇐ Gen.emit (.and nz od)
  let q0 ⇐ Gen.emit (.add Ap c.2.1)
  let q1 ⇐ Gen.emit (.shr q0 1)
  let b ⇐ Gen.emit (.and q1 c.2.1)
  let q2 ⇐ Gen.emit (.sub q1 b)
  let P ⇐ Gen.emit (.sel cnd q2 q1)
  let E ⇐ Gen.noted "\nAdd the exponent field at bit 23; saturate at +inf (0x7f800000)."
      (gSubW c ie c1922)
  let Es ⇐ Gen.emit (.shl E 23)
  let wd ⇐ Gen.emit (.add P Es)
  let cinf ⇐ Gen.emit (.const (ow 0x7f800000))
  let lt2 ⇐ Gen.emit (.ltu wd cinf)
  let ocr ⇐ Gen.emit (.sel lt2 wd cinf)
  -- the interval word: `T± = A± >> 1`, `2^31` where they differ, `+∞` from `2^128 - 2^103` up
  let T1 ⇐ Gen.noted "\nInterval word, in the high half: truncate both ends, set bit 31 where they"
      (Gen.noted "differ, and saturate at +inf."
      (Gen.emit (.shr Ap 1)))
  let T0 ⇐ Gen.emit (.shr Am 1)
  let d2 ⇐ Gen.emit (.xor T1 T0)
  let nz2 ⇐ Gen.emit (.ltu c.2.2 d2)
  let fl ⇐ Gen.emit (.shl nz2 31)
  let wi0 ⇐ Gen.emit (.add T1 Es)
  let wi ⇐ Gen.emit (.add wi0 fl)
  let ies ⇐ Gen.emit (.shl ie 28)
  let X ⇐ Gen.emit (.add wp ies)
  let cth ⇐ Gen.emit (.const (ow (2175 * 2 ^ 28 + 2 ^ 25 - 1)))
  let st ⇐ Gen.emit (.ltu X cth)
  let inw ⇐ Gen.emit (.sel st wi cinf)
  let hiw ⇐ Gen.emit (.shl inw 32)
  Gen.emit (.add ocr hiw)

private theorem ow_and01 (a b : Prop) [Decidable a] [Decidable b] :
    ow (if a then 1 else 0) &&& ow (if b then 1 else 0) = ow (if a ∧ b then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

private theorem ow_odd {a : ℕ} (ha : a < 2 ^ 64) :
    ow a &&& 1 = ow (if a % 2 = 1 then 1 else 0) := by
  rw [show (1 : BitVec 64) = ow (2 ^ 1 - 1) from rfl, ow_and ha (by norm_num)]
  congr 1; split_ifs <;> omega

/-- Two words are equal exactly when their `xor` is zero. -/
private theorem xor_pos_iff {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    0 < (ow a ^^^ ow b).toNat ↔ a ≠ b := by
  constructor
  · intro h hab; subst hab; simp at h
  · intro hab
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply hab
    have : ow a ^^^ ow b = 0 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    have := BitVec.xor_eq_zero_iff.1 this
    rw [← ow_toNat ha, ← ow_toNat hb, this]

theorem gCmOut_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {R : List ℕ} {ie Rv IE : ℕ}
    (hR : Rv < 7 * 2 ^ 256) (hIE : IE < 2 ^ 12) :
    Spec ρ₀ (gCmOut c R ie) (fun vs => Cst vs c ∧ LV vs R 9 Rv ∧ Has vs ie (ow IE))
      (fun o vs => Has vs o (ow (cmOut2 Rv IE))) := by
  unfold gCmOut
  refine Spec.start fun vs0 ⟨hc, hRv, hie⟩ => ?_
  refine Spec.gen_step (gHi232_spec ρ₀ (c := c) (C := 2 ^ 256 + 2 ^ 120) hR (by norm_num))
    (fun vs hv => ⟨hc.mono hv, hRv.mono hv⟩) fun wp vs1 e1 hwp => ?_
  refine Spec.gen_step (gHi232_spec ρ₀ (c := c) (C := 2 ^ 256 - 2 ^ 120) hR (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hRv.mono (by ext_tac)⟩) fun wm vs2 e2 hwm => ?_
  set WP := (Rv + (2 ^ 256 + 2 ^ 120)) / 2 ^ 232 with hWP
  set WM := (Rv + (2 ^ 256 - 2 ^ 120)) / 2 ^ 232 with hWM
  have hWPl : WP < 2 ^ 28 := by rw [hWP, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hWMl : WM < 2 ^ 28 := by rw [hWM, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  refine Spec.emit_step (w := ow 1922) (fun _ _ => rfl) fun c1922 vs3 e3 hc1922 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := 1922) (B := IE) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hc1922.mono hv, hie.mono (by ext_tac)⟩)
    fun t vs4 e4 ht => ?_
  refine Spec.emit_step (w := ow 26) (fun _ _ => rfl) fun c26 vs5 e5 hc26 => ?_
  refine Spec.emit_step (w := ow (if 1922 - IE < 26 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (ht.mono (by ext_tac)) (hc26.mono hv),
        Mathri.IR.Lin.ow_ltu (by omega) (by norm_num)])
    fun lt vs6 e6 hlt => ?_
  set a := pfA IE with ha
  have hae : a = if 1922 - IE < 26 then 1922 - IE else 26 := by
    rw [ha]; unfold pfA; split_ifs <;> omega
  refine Spec.emit_step (w := ow a)
    (fun vs hv => by
      rw [sem_sel (hlt.mono hv) (ht.mono (by ext_tac)) (hc26.mono (by ext_tac)),
        Mathri.IR.Lin.ow_sel (by split_ifs <;> norm_num), hae]
      split_ifs <;> simp_all)
    fun aw vs7 e7 haw => ?_
  have ha26 : a ≤ 26 := by rw [hae]; split_ifs <;> omega
  refine Spec.emit_step (w := ow (WP / 2 ^ a))
    (fun vs hv => by
      rw [sem_shrv (hwp.mono (by ext_tac)) (haw.mono hv), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shr (by omega)])
    fun Ap vs8 e8 hAp => ?_
  refine Spec.emit_step (w := ow (WM / 2 ^ a))
    (fun vs hv => by
      rw [sem_shrv (hwm.mono (by ext_tac)) (haw.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shr (by omega)])
    fun Am vs9 e9 hAm => ?_
  set AP := WP / 2 ^ a with hAP
  set AM := WM / 2 ^ a with hAM
  have hAPl : AP < 2 ^ 28 := lt_of_le_of_lt (Nat.div_le_self _ _) hWPl
  have hAMl : AM < 2 ^ 28 := lt_of_le_of_lt (Nat.div_le_self _ _) hWMl
  refine Spec.emit_step (w := ow AP ^^^ ow AM)
    (fun vs hv => sem_xor (hAp.mono (by ext_tac)) (hAm.mono hv)) fun d vs10 e10 hd => ?_
  refine Spec.emit_step (w := ow (if AP ≠ AM then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hc.2.2.mono (by ext_tac)) (hd.mono hv),
        show BitVec.toNat (0 : BitVec 64) = 0 from rfl]
      by_cases h : AP ≠ AM
      · rw [ite_eq_left ((xor_pos_iff (by omega) (by omega)).2 h), ite_eq_left h]; rfl
      · rw [ite_eq_right ((not_congr (xor_pos_iff (by omega) (by omega))).2 h),
          ite_eq_right h]; rfl)
    fun nz vs11 e11 hnz => ?_
  refine Spec.emit_step (w := ow (if AP % 2 = 1 then 1 else 0))
    (fun vs hv => by
      rw [sem_and (hAp.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)), ow_odd (by omega)])
    fun od vs12 e12 hod => ?_
  refine Spec.emit_step (w := ow (if AP ≠ AM ∧ AP % 2 = 1 then 1 else 0))
    (fun vs hv => by rw [sem_and (hnz.mono (by ext_tac)) (hod.mono hv), ow_and01])
    fun cnd vs13 e13 hcnd => ?_
  refine Spec.emit_step (w := ow (AP + 1))
    (fun vs hv => by
      rw [sem_add (hAp.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)),
        show (1 : BitVec 64) = ow 1 from rfl, ow_add])
    fun q0 vs14 e14 hq0 => ?_
  refine Spec.emit_step (w := ow ((AP + 1) / 2))
    (fun vs hv => by rw [sem_shr (hq0.mono hv), ow_shr (by omega), pow_one])
    fun q1 vs15 e15 hq1 => ?_
  refine Spec.emit_step (w := ow ((AP + 1) / 2 % 2))
    (fun vs hv => by
      rw [sem_and (hq1.mono hv) (hc.2.1.mono (by ext_tac)),
        show (1 : BitVec 64) = ow (2 ^ 1 - 1) from rfl, ow_and (by omega) (by norm_num), pow_one])
    fun b vs16 e16 hb => ?_
  refine Spec.emit_step (w := ow ((AP + 1) / 2 - (AP + 1) / 2 % 2))
    (fun vs hv => by
      rw [sem_sub (hq1.mono (by ext_tac)) (hb.mono hv), ow_sub (Nat.mod_le _ _) (by omega)])
    fun q2 vs17 e17 hq2 => ?_
  -- the significand `cmQ`
  obtain ⟨P, hPd⟩ : ∃ P, P = cmQ (2 ^ 256 + Rv) a := ⟨_, rfl⟩
  have hQ : P = if AP ≠ AM ∧ AP % 2 = 1 then
      (AP + 1) / 2 - (AP + 1) / 2 % 2 else (AP + 1) / 2 := by
    have e1 : (2 ^ 256 + Rv + cmEU) / 2 ^ (232 + a) = AP := by
      rw [hAP, hWP, Nat.div_div_eq_div_mul, ← pow_add,
        show 2 ^ 256 + Rv + cmEU = Rv + (2 ^ 256 + 2 ^ 120) by unfold cmEU; ring]
    have e2 : (2 ^ 256 + Rv - cmEU) / 2 ^ (232 + a) = AM := by
      rw [hAM, hWM, Nat.div_div_eq_div_mul, ← pow_add,
        show 2 ^ 256 + Rv - cmEU = Rv + (2 ^ 256 - 2 ^ 120) by unfold cmEU; omega]
    rw [hPd]
    unfold cmQ
    rw [e1, e2]
  have hPl : P < 2 ^ 28 := by
    rw [hQ]
    by_cases h : AP ≠ AM ∧ AP % 2 = 1
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  refine Spec.emit_step (w := ow P)
    (fun vs hv => by
      rw [sem_sel (hcnd.mono (by ext_tac)) (hq2.mono hv) (hq1.mono (by ext_tac)),
        Mathri.IR.Lin.ow_sel (by split_ifs <;> norm_num), hQ]
      by_cases h : AP ≠ AM ∧ AP % 2 = 1
      · rw [ite_eq_left h, ite_eq_left Nat.one_pos, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right (Nat.lt_irrefl 0), ite_eq_right h])
    fun Pw vs18 e18 hPw => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := IE) (B := 1922) (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hie.mono (by ext_tac), hc1922.mono (by ext_tac)⟩)
    fun E vs19 e19 hE => ?_
  refine Spec.emit_step (w := ow ((IE - 1922) * 2 ^ 23))
    (fun vs hv => by rw [sem_shl (hE.mono hv), ow_shl]) fun Es vs20 e20 hEs => ?_
  have hEe : pfE IE = IE - 1922 := by unfold pfE; split_ifs <;> omega
  have hWd : P + pfE IE * 2 ^ 23 < 2 ^ 64 := by rw [hEe]; omega
  set Wd := P + pfE IE * 2 ^ 23 with hWdd
  refine Spec.emit_step (w := ow Wd)
    (fun vs hv => by rw [sem_add (hPw.mono (by ext_tac)) (hEs.mono hv), ow_add, hWdd, hEe])
    fun wd vs21 e21 hwd => ?_
  refine Spec.emit_step (w := ow 0x7f800000) (fun _ _ => rfl) fun cinf vs22 e22 hcinf => ?_
  refine Spec.emit_step (w := ow (if Wd < 0x7f800000 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hwd.mono (by ext_tac)) (hcinf.mono hv), Mathri.IR.Lin.ow_ltu hWd (by norm_num)])
    fun lt2 vs23 e23 hlt2 => ?_
  refine Spec.emit_step (w := ow (cmOut Rv IE))
    (fun vs hv => by
      rw [sem_sel (hlt2.mono hv) (hwd.mono (by ext_tac)) (hcinf.mono (by ext_tac)),
        Mathri.IR.Lin.ow_sel (by split_ifs <;> norm_num)]
      unfold cmOut
      rw [← ha, ← hPd, ← hWdd]
      by_cases h : Wd < 0x7f800000
      · rw [ite_eq_left h, ite_eq_left Nat.one_pos, min_eq_left h.le]
      · rw [ite_eq_right h, ite_eq_right (Nat.lt_irrefl 0), min_eq_right (not_lt.1 h)])
    fun ocr vs24 e24 hocr => ?_
  -- the interval word
  refine Spec.emit_step (w := ow (AP / 2))
    (fun vs hv => by rw [sem_shr (hAp.mono (by ext_tac)), ow_shr (by omega), pow_one])
    fun T1 vs25 e25 hT1 => ?_
  refine Spec.emit_step (w := ow (AM / 2))
    (fun vs hv => by rw [sem_shr (hAm.mono (by ext_tac)), ow_shr (by omega), pow_one])
    fun T0 vs26 e26 hT0 => ?_
  refine Spec.emit_step (w := ow (AP / 2) ^^^ ow (AM / 2))
    (fun vs hv => sem_xor (hT1.mono (by ext_tac)) (hT0.mono hv)) fun d2 vs27 e27 hd2 => ?_
  refine Spec.emit_step (w := ow (if AP / 2 ≠ AM / 2 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hc.2.2.mono (by ext_tac)) (hd2.mono hv),
        show BitVec.toNat (0 : BitVec 64) = 0 from rfl]
      by_cases h : AP / 2 ≠ AM / 2
      · rw [ite_eq_left ((xor_pos_iff (by omega) (by omega)).2 h), ite_eq_left h]; rfl
      · rw [ite_eq_right ((not_congr (xor_pos_iff (by omega) (by omega))).2 h),
          ite_eq_right h]; rfl)
    fun nz2 vs28 e28 hnz2 => ?_
  refine Spec.emit_step (w := ow ((if AP / 2 ≠ AM / 2 then 1 else 0) * 2 ^ 31))
    (fun vs hv => by rw [sem_shl (hnz2.mono hv), ow_shl]) fun fl vs29 e29 hfl => ?_
  refine Spec.emit_step (w := ow (AP / 2 + (IE - 1922) * 2 ^ 23))
    (fun vs hv => by rw [sem_add (hT1.mono (by ext_tac)) (hEs.mono (by ext_tac)), ow_add])
    fun wi0 vs30 e30 hwi0 => ?_
  refine Spec.emit_step
    (w := ow (AP / 2 + (IE - 1922) * 2 ^ 23 + (if AP / 2 ≠ AM / 2 then 1 else 0) * 2 ^ 31))
    (fun vs hv => by rw [sem_add (hwi0.mono (by ext_tac)) (hfl.mono (by ext_tac)), ow_add])
    fun wi vs31 e31 hwi => ?_
  refine Spec.emit_step (w := ow (IE * 2 ^ 28))
    (fun vs hv => by rw [sem_shl (hie.mono (by ext_tac)), ow_shl]) fun ies vs32 e32 hies => ?_
  refine Spec.emit_step (w := ow (WP + IE * 2 ^ 28))
    (fun vs hv => by rw [sem_add (hwp.mono (by ext_tac)) (hies.mono hv), ow_add])
    fun X vs33 e33 hX => ?_
  refine Spec.emit_step (w := ow (2175 * 2 ^ 28 + 2 ^ 25 - 1)) (fun _ _ => rfl)
    fun cth vs34 e34 hcth => ?_
  refine Spec.emit_step (w := ow (if WP + IE * 2 ^ 28 < 2175 * 2 ^ 28 + 2 ^ 25 - 1 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hX.mono (by ext_tac)) (hcth.mono hv),
        Mathri.IR.Lin.ow_ltu (by omega) (by norm_num)])
    fun st vs35 e35 hst => ?_
  -- `cmOutIn`
  have hXe : (2 ^ 256 + Rv + 2 ^ 120) / 2 ^ 232 = WP := by
    rw [hWP, show 2 ^ 256 + Rv + 2 ^ 120 = Rv + (2 ^ 256 + 2 ^ 120) by ring]
  have h1e : (2 ^ 256 + Rv + 2 ^ 120) / 2 ^ (233 + a) = AP / 2 := by
    rw [hAP, hWP, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    congr 1
    · ring
    · rw [← pow_succ, ← pow_add]; congr 1; omega
  have h0e : (2 ^ 256 + Rv - 2 ^ 120) / 2 ^ (233 + a) = AM / 2 := by
    have e : (2 : ℕ) ^ 232 * (2 ^ a * 2) = 2 ^ (233 + a) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [hAM, hWM, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, e, add_comm (2 ^ 256) Rv,
      Nat.add_sub_assoc (by norm_num : 2 ^ 120 ≤ 2 ^ 256)]
  refine Spec.emit_step (w := ow (cmOutIn Rv IE))
    (fun vs hv => by
      rw [sem_sel (hst.mono hv) (hwi.mono (by ext_tac)) (hcinf.mono (by ext_tac)),
        Mathri.IR.Lin.ow_sel (by split_ifs <;> norm_num)]
      unfold cmOutIn
      rw [← ha, hXe, h1e, h0e, hEe]
      by_cases h : WP + IE * 2 ^ 28 < 2175 * 2 ^ 28 + 2 ^ 25 - 1
      · rw [ite_eq_left h, ite_eq_left Nat.one_pos, ite_eq_right (not_le.2 h)]
        by_cases h' : AP / 2 = AM / 2
        · rw [ite_eq_left h', ite_eq_right (not_not.2 h')]; simp
        · rw [ite_eq_right h', ite_eq_left h']; simp
      · rw [ite_eq_right h, ite_eq_right (Nat.lt_irrefl 0), ite_eq_left (not_lt.1 h)])
    fun inw vs36 e36 hinw => ?_
  refine Spec.emit_step (w := ow (cmOutIn Rv IE * 2 ^ 32))
    (fun vs hv => by rw [sem_shl (hinw.mono hv), ow_shl]) fun hiw vs37 e37 hhiw => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_add (hocr.mono (by ext_tac)) (hhiw.mono hv), ow_add], trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  unfold cmOut2
  congr 1
  ring

end Mathri.Compoundn
