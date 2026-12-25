/-
The small accurate path of the correctly rounded binary64 `log2p1` (`|x| < 2^-8`) as a straight-line
word program (`gAccS`), proved to compute `Mathri.Log2p1.lpAccS`.

Both branches run and a select picks one. Normal `x`: `a = ⌊|x|·2^128⌋ = ⌊m'·2^t/2^128⌋` with
`t = E - 819` (`0` below, where `m' = 0` and `a = 0`), log2's Horner scheme `H` (`gHorL`),
`N = 2·mx·H` (`2^180` for a subnormal `x`, so that the output's spec applies), the word of
`±RN(N/2^224)` (`gFixOut`) and the exponent shifted by `E - 979`. Subnormal `x`:
`⌊(m·(2C₁ - 3) + 2^127)/2^128⌋` with the sign bit.
-/
module

public import Mathri.IR.LinLong
public import Mathri.Log2p1.F64.CR.Acc
public import Mathri.Log2.F64.CR.LinKernel
public import Mathri.F64.FixOut

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.IR.Lin Mathri.Log2 Mathri.F64

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The small accurate path, from the word `wb` of `x`. -/
def gAccS (C : List ℕ) (wb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Normal and subnormal results are both computed; a select picks one."
    (gCst)
  let e0 ⇐ Gen.noted "Unpack x: biased exponent eT, significand mx (and sign sg)."
    (Gen.emit (.shr wb 52))
  let c11 ⇐ Gen.emit (.const (ow (2 ^ 11 - 1)))
  let eT ⇐ Gen.emit (.and e0 c11)
  let c52 ⇐ Gen.emit (.const (ow (2 ^ 52 - 1)))
  let m ⇐ Gen.emit (.and wb c52)
  let h52 ⇐ Gen.emit (.const (ow (2 ^ 52)))
  let mx ⇐ Gen.emit (.add m h52)
  let sg ⇐ Gen.emit (.shr wb 63)
  -- `a`
  let c819 ⇐ Gen.noted "\na = floor(|x| * 2^128) = floor(mx * 2^(eT-819) / 2^128); 0 if eT < 819."
    (Gen.emit (.const (ow 819)))
  let t ⇐ gSubW c eT c819
  let lt ⇐ Gen.emit (.ltu eT c819)
  let ms ⇐ Gen.emit (.sel lt c.2.2 mx)
  let ms0 ⇐ Gen.emit (.and ms c.1)
  let ms1 ⇐ Gen.emit (.shr ms 32)
  let P2 ⇐ gPow2 c t 7
  let a ⇐ gMulShr c [ms0, ms1] P2 4 0 4
  -- `N` and the normal word
  let H ⇐ Gen.noted "\nH ~ log2(1 + x)/x, in fixed point, by Horner's scheme."
    (gHorL c.1 c.2.1 sg a C)
  let mx0 ⇐ Gen.noted "N = 2*mx*H (a dummy 2^180 for a subnormal x)."
    (Gen.emit (.and mx c.1))
  let mx1 ⇐ Gen.emit (.shr mx 32)
  let NH ⇐ mulLimbs c.1 [mx0, mx1] H
  let N2 ⇐ gAdd c NH NH
  let isSub ⇐ Gen.emit (.ltu eT c.2.1)
  let Cs ⇐ constLimbs (2 ^ 180) 8
  let N ⇐ selLimbs isSub Cs (N2 ++ [c.2.2])
  let bits ⇐ Gen.noted "Round +-N / 2^224 to binary64; adjust the exponent by eT - 979."
    (gFixOut N sg)
  let es ⇐ Gen.emit (.shl eT 52)
  let b1 ⇐ Gen.emit (.add bits es)
  let c979 ⇐ Gen.emit (.const (ow (979 * 2 ^ 52)))
  let rN ⇐ Gen.emit (.sub b1 c979)
  -- the subnormal word
  let m0 ⇐ Gen.noted "\nSubnormal x: log2(1 + x) ~ x/log 2, rounded to nearest."
    (Gen.emit (.and m c.1))
  let m1 ⇐ Gen.emit (.shr m 32)
  let K1 ⇐ constLimbs (2 * C.getD 0 0 - 3) 5
  let Q ⇐ mulLimbs c.1 [m0, m1] K1
  let R7 ⇐ constLimbs (2 ^ 127) 7
  let Q2 ⇐ gAdd c Q R7
  let q ⇐ gShr c Q2 4 0 2
  let qh ⇐ Gen.emit (.shl (q.getD 1 0) 32)
  let qw ⇐ Gen.emit (.add (q.getD 0 0) qh)
  let ss ⇐ Gen.emit (.shl sg 63)
  let rS ⇐ Gen.emit (.add qw ss)
  Gen.emit (.sel isSub rS rN)

/-- `N` of the small accurate path, for a normal `x`. -/
def lpN (C : List ℕ) (W : ℕ) : ℕ :=
  2 * ((2 ^ 52 + W % 2 ^ 52) *
    l64Hor (decide (W / 2 ^ 63 = 1)) (lpA (2 ^ 52 + W % 2 ^ 52) (W / 2 ^ 52 % 2048)) C)

/-- What the word program needs of the data and of the word `W` of `x`. -/
def LpSPre (C : List ℕ) (W : ℕ) : Prop :=
  l64HorOK C = true ∧ l64HorLinOK C = true ∧ C.getD 0 0 < 2 ^ 130 ∧ 2 ≤ C.getD 0 0 ∧
    (W / 2 ^ 52 % 2048 ≠ 0 → W / 2 ^ 52 % 2048 ≤ 1014 ∧
      lpA (2 ^ 52 + W % 2 ^ 52) (W / 2 ^ 52 % 2048) ≤ 2 ^ 120 ∧
      2 ^ 180 ≤ lpN C W ∧ lpN C W < 2 ^ 225)

/-- Two words as two limbs. -/
private theorem lv_two' {vs : List (BitVec 64)} {i0 i1 V : ℕ} (hV : V < 2 ^ 64)
    (h0 : Has vs i0 (ow (V % 2 ^ 32))) (h1 : Has vs i1 (ow (V / 2 ^ 32))) : LV vs [i0, i1] 2 V := by
  have hl := (LV.single h0 (Nat.mod_lt _ (by norm_num))).append
    (LV.single h1 (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega))
  exact hl.eq (by omega)

/-- `a` is `lpA`. -/
private theorem a_val {mx E : ℕ} (hmx : mx < 2 ^ 53) (hE : E ≤ 1014) :
    (if E < 819 then 0 else mx) * (2 ^ (E - 819) % 2 ^ (32 * 7)) / 2 ^ (32 * 4 + 0) = lpA mx E := by
  unfold lpA
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)), show 32 * 4 + 0 = 128 by norm_num]
  by_cases h1 : E < 819
  · rw [ite_eq_left h1, ite_eq_right (by omega), Nat.zero_mul, Nat.zero_div, eq_comm, Nat.div_eq_zero_iff_lt
      (by positivity)]
    exact lt_of_lt_of_le hmx (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [ite_eq_right h1]
  by_cases h2 : 947 ≤ E
  · rw [ite_eq_left h2, show E - 819 = (E - 947) + 128 by omega, Nat.pow_add, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by positivity)]
  · rw [ite_eq_right h2, show (128 : ℕ) = (947 - E) + (E - 819) by omega, Nat.pow_add,
      Nat.mul_div_mul_right _ _ (by positivity)]

/-- The word of `±` a sign bit. -/
private theorem ow_sgn {W : ℕ} (hW : W < 2 ^ 64) :
    ow (W / 2 ^ 63) = ow (if decide (W / 2 ^ 63 = 1) then 1 else 0) := by
  by_cases h : W / 2 ^ 63 = 1
  · rw [decide_eq_true h, ite_eq_left rfl, h]
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, show W / 2 ^ 63 = 0 by omega]

private theorem bv_sgn (b : Bool) : ow (if b then 1 else 0) = (if b then 1 else 0 : BitVec 64) := by
  cases b <;> rfl

/-- The normal word. -/
private theorem norm_word {N E : ℕ} (s : Bool) (hlo : 2 ^ 180 ≤ N) (hhi : N < 2 ^ 225) (hE : 1 ≤ E)
    (hE2 : E ≤ 1014) :
    BitVec.ofNat 64 (c64Bits N s) + ow (E * 2 ^ 52) - ow (979 * 2 ^ 52) =
      ow (c64Bits N s + E * 2 ^ 52 - 979 * 2 ^ 52) := by
  have h1 := c64Bits_le (le_trans (by norm_num) hlo) hhi s
  have hN0 : N ≠ 0 := by positivity
  have hL : 180 ≤ N.log2 := (Nat.le_log2 hN0).2 hlo
  have h2 : (N.log2 + 798) * 2 ^ 52 ≤ c64Bits N s := by unfold c64Bits; omega
  show ow (c64Bits N s) + ow (E * 2 ^ 52) - ow (979 * 2 ^ 52) = _
  generalize c64Bits N s = B at h1 h2 ⊢
  have hb1 : 979 * 2 ^ 52 ≤ B + E * 2 ^ 52 := by
    have h3 : 978 * 2 ^ 52 ≤ (N.log2 + 798) * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    have h4 : 1 * 2 ^ 52 ≤ E * 2 ^ 52 := Nat.mul_le_mul_right _ hE
    linarith only [h2, h3, h4]
  have hb2 : B + E * 2 ^ 52 < 2 ^ 64 := by
    have h3 : E * 2 ^ 52 ≤ 1014 * 2 ^ 52 := Nat.mul_le_mul_right _ hE2
    linarith only [h1, h3]
  rw [ow_add, ow_sub hb1 hb2]

/-- The subnormal word. -/
private theorem sub_word {qV s : ℕ} (hq : qV < 2 ^ 63) (_hs : s < 2) :
    ow (qV % 2 ^ 32) + ow (qV / 2 ^ 32 % 2 ^ 32 * 2 ^ 32) + ow (s * 2 ^ 63) = ow (qV + s * 2 ^ 63) := by
  rw [ow_add, ow_add]; congr 1; omega

/-- **The small accurate path as a word program.** -/
theorem gAccS_spec (ρ₀ : Env Γ₀) {C : List ℕ} {wb W : ℕ} (hW : W < 2 ^ 64) (hP : LpSPre C W) :
    Spec ρ₀ (gAccS C wb) (fun vs => Has vs wb (ow W))
      (fun o vs => Has vs o (ow (lpAccS C W))) := by
  obtain ⟨hH, hHL, hC1, hC2, hN⟩ := hP
  unfold gAccS
  refine Spec.start fun vs0 hw => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := ow (W / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hw.mono (by ext_tac)), ow_shr hW]) fun e0 vs2 e2 he0 => ?_
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun c11 vs3 e3 hc11 => ?_
  refine Spec.emit_step (w := ow (W / 2 ^ 52 % 2 ^ 11))
    (fun vs hv => by
      rw [sem_and (he0.mono (by ext_tac)) (hc11.mono hv), ow_and (by omega) (by norm_num)])
    fun eT vs4 e4 heT => ?_
  set E := W / 2 ^ 52 % 2 ^ 11 with hEd
  have hE' : W / 2 ^ 52 % 2048 = E := rfl
  rw [hE'] at hN
  have hE11 : E < 2048 := Nat.mod_lt _ (by norm_num)
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun c52 vs5 e5 hc52 => ?_
  refine Spec.emit_step (w := ow (W % 2 ^ 52))
    (fun vs hv => by rw [sem_and (hw.mono (by ext_tac)) (hc52.mono hv), ow_and hW (by norm_num)])
    fun m vs6 e6 hm => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun h52 vs7 e7 hh52 => ?_
  set MX := 2 ^ 52 + W % 2 ^ 52 with hMX
  have hMX53 : MX < 2 ^ 53 := by omega
  refine Spec.emit_step (w := ow MX)
    (fun vs hv => by rw [sem_add (hm.mono (by ext_tac)) (hh52.mono hv), ow_add, Nat.add_comm])
    fun mx vs8 e8 hmx => ?_
  set sb := decide (W / 2 ^ 63 = 1) with hsb
  refine Spec.emit_step (w := ow (if sb then 1 else 0))
    (fun vs hv => by rw [sem_shr (hw.mono (by ext_tac)), ow_shr hW, ow_sgn hW]) fun sg vs9 e9 hsg => ?_
  -- `a`
  refine Spec.emit_step (w := ow 819) (fun _ _ => rfl) fun c819 vs10 e10 hc819 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := E) (B := 819) (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), heT.mono (by ext_tac), hc819.mono hv⟩)
    fun t vs11 e11 ht => ?_
  refine Spec.emit_step (w := ow (if E < 819 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (heT.mono (by ext_tac)) (hc819.mono (by ext_tac)), ow_ltu (by omega) (by norm_num)])
    fun lt vs12 e12 hlt => ?_
  set MS := if E < 819 then 0 else MX with hMS
  have hMS53 : MS < 2 ^ 53 := by rw [hMS]; split_ifs <;> omega
  refine Spec.emit_step (w := ow MS)
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)) (hmx.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), hMS]
      split_ifs <;> simp_all)
    fun ms vs13 e13 hms => ?_
  refine Spec.emit_step (w := ow (MS % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hms.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun ms0 vs14 e14 hms0 => ?_
  refine Spec.emit_step (w := ow (MS / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hms.mono (by ext_tac)), ow_shr (by omega)]) fun ms1 vs15 e15 hms1 => ?_
  have hMSl : LV vs15 [ms0, ms1] 2 MS := lv_two' (by omega) (hms0.mono (by ext_tac)) hms1
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := t) (S := E - 819) (by omega) 7 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), ht.mono (by ext_tac)⟩)
    fun P2 vs16 e16 hP2 => ?_
  -- the value of `a`
  set AV := MS * (2 ^ (E - 819) % 2 ^ (32 * 7)) / 2 ^ (32 * 4 + 0) with hAV
  have hAV0 : E = 0 → AV = 0 := by
    intro h0; rw [hAV, hMS, ite_eq_left (by omega)]; simp
  have hAVl : E ≠ 0 → AV = lpA MX E := fun h0 => a_val hMX53 (hN h0).1
  have hA120 : AV ≤ 2 ^ 120 := by
    by_cases h0 : E = 0
    · rw [hAV0 h0]; positivity
    · rw [hAVl h0]; exact (hN h0).2.1
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := [ms0, ms1]) (b := P2) (by norm_num) 4
      (by norm_num) 4 (lt_of_le_of_lt hA120 (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hMSl.mono (by ext_tac), hP2.mono hv⟩)
    fun a vs17 e17 ha => ?_
  rw [← hAV] at ha
  -- `H`, `N`
  refine Spec.gen_step (gHorL_spec ρ₀ (mask := c.1) (one := c.2.1) (neg := sg) (nb := sb) a ha.2.1 C hH hHL)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), hsg.mono (by ext_tac),
      Limbs.mono ha.1 hv, by rw [lval_mono ha.1 hv, ha.2.2]; exact hA120⟩)
    fun H vs18 e18 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono ha.1 e18, ha.2.2] at hH3
  set HV := l64Hor sb AV C with hHV
  have hHl : LV vs18 H 4 HV := ⟨hH1, hH2, hH3⟩
  refine Spec.emit_step (w := ow (MX % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hmx.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun mx0 vs19 e19 hmx0 => ?_
  refine Spec.emit_step (w := ow (MX / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hmx.mono (by ext_tac)), ow_shr (by omega)]) fun mx1 vs20 e20 hmx1 => ?_
  have hMXl : LV vs20 [mx0, mx1] 2 MX := lv_two' (by omega) (hmx0.mono (by ext_tac)) hmx1
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hMXl.mono hv, hHl.mono (by ext_tac)⟩)
    fun NH vs21 e21 hNH => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hNH.mono hv, hNH.mono hv⟩)
    fun N2 vs22 e22 hN2 => ?_
  refine Spec.emit_step (w := ow (if E < 1 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (heT.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)), ow_toNat (by omega),
        show (1 : BitVec 64).toNat = 1 from rfl]
      split_ifs <;> rfl)
    fun isSub vs23 e23 hisSub => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 180) (n := 8) (by norm_num))
    (fun _ _ => trivial) fun Cs vs24 e24 hCs => ?_
  have hN2p : LV vs24 (N2 ++ [c.2.2]) 8 (MX * HV + MX * HV) :=
    (hN2.mono (by ext_tac)).pad (hc.2.2.mono (by ext_tac)) 1
  refine Spec.gen_step (gSel_spec ρ₀ (s := isSub) (w := ow (if E < 1 then 1 else 0)))
    (fun vs hv => ⟨hisSub.mono (by ext_tac), hCs.mono hv, hN2p.mono hv⟩)
    fun N vs25 e25 hNl => ?_
  rw [ow_sel (by split_ifs <;> norm_num), ite_pos01] at hNl
  set NV := if E < 1 then 2 ^ 180 else MX * HV + MX * HV with hNV
  have hNVb : 2 ^ 180 ≤ NV ∧ NV < 2 ^ 225 := by
    rw [hNV]
    by_cases h0 : E < 1
    · rw [ite_eq_left h0]; norm_num
    · rw [ite_eq_right h0]
      obtain ⟨-, -, h1, h2⟩ := hN (by omega)
      have e : MX * HV + MX * HV = lpN C W := by
        rw [lpN, hE', ← hsb, ← hMX, hHV, hAVl (by omega)]; ring
      rw [e]; exact ⟨h1, h2⟩
  refine Spec.gen_step (gFixOut_spec ρ₀ (sb := sb) hNl.2.1 (le_trans (by norm_num) hNVb.1) hNVb.2)
    (fun vs hv => ⟨Limbs.mono hNl.1 hv, by rw [lval_mono hNl.1 hv, hNl.2.2],
      by rw [← bv_sgn]; exact hsg.mono (by ext_tac)⟩)
    fun bits vs26 e26 hbits => ?_
  refine Spec.emit_step (w := ow (E * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (heT.mono (by ext_tac)), ow_shl]) fun es vs27 e27 hes => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (c64Bits NV sb) + ow (E * 2 ^ 52))
    (fun vs hv => sem_add (hbits.mono (by ext_tac)) (hes.mono hv)) fun b1 vs28 e28 hb1 => ?_
  refine Spec.emit_step (w := ow (979 * 2 ^ 52)) (fun _ _ => rfl) fun c979 vs29 e29 hc979 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (c64Bits NV sb) + ow (E * 2 ^ 52) - ow (979 * 2 ^ 52))
    (fun vs hv => sem_sub (hb1.mono (by ext_tac)) (hc979.mono hv)) fun rN vs30 e30 hrN => ?_
  -- the subnormal word
  refine Spec.emit_step (w := ow (W % 2 ^ 52 % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hm.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun m0 vs31 e31 hm0 => ?_
  refine Spec.emit_step (w := ow (W % 2 ^ 52 / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hm.mono (by ext_tac)), ow_shr (by omega)]) fun m1 vs32 e32 hm1 => ?_
  have hml : LV vs32 [m0, m1] 2 (W % 2 ^ 52) := lv_two' (by omega) (hm0.mono (by ext_tac)) hm1
  set K1 := 2 * C.getD 0 0 - 3 with hK1
  have hK1b : K1 < 2 ^ (32 * 5) := by omega
  refine Spec.gen_step (gConst_spec ρ₀ (c := K1) (n := 5) hK1b) (fun _ _ => trivial)
    fun K vs33 e33 hK => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hml.mono (by ext_tac), hK.mono hv⟩)
    fun Q vs34 e34 hQ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 127) (n := 7) (by norm_num)) (fun _ _ => trivial)
    fun R7 vs35 e35 hR7 => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), (hQ.mono (by ext_tac)).eq rfl, hR7.mono hv⟩)
    fun Q2 vs36 e36 hQ2 => ?_
  set qV := (W % 2 ^ 52 * K1 + 2 ^ 127) / 2 ^ (32 * 4 + 0) with hqV
  have hqb : qV < 2 ^ 63 := by
    rw [hqV, Nat.div_lt_iff_lt_mul (by positivity)]
    have : W % 2 ^ 52 * K1 < 2 ^ 52 * 2 ^ 131 := Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt _ (by norm_num))
      (by omega) (by positivity)
    have e : (2 : ℕ) ^ 52 * 2 ^ 131 = 2 ^ 183 := by norm_num
    omega
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := Q2) 4 (r := 0) (by norm_num) 2
      (by rw [← hqV]; exact lt_of_lt_of_le hqb (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hQ2.mono hv⟩)
    fun q vs37 e37 hq => ?_
  rw [← hqV] at hq
  have hq0 := hq.limb (k := 0) (by norm_num)
  have hq1 := hq.limb (k := 1) (by norm_num)
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one] at hq0 hq1
  refine Spec.emit_step (w := ow (qV / 2 ^ 32 % 2 ^ 32 * 2 ^ 32))
    (fun vs hv => by rw [sem_shl (hq1.mono hv), ow_shl]) fun qh vs38 e38 hqh => ?_
  refine Spec.emit_step (w := ow (qV % 2 ^ 32) + ow (qV / 2 ^ 32 % 2 ^ 32 * 2 ^ 32))
    (fun vs hv => sem_add (hq0.mono (by ext_tac)) (hqh.mono hv)) fun qw vs39 e39 hqw => ?_
  refine Spec.emit_step (w := ow ((if sb then 1 else 0) * 2 ^ 63))
    (fun vs hv => by rw [sem_shl (hsg.mono (by ext_tac)), ow_shl]) fun ss vs40 e40 hss => ?_
  refine Spec.emit_step
    (w := ow (qV % 2 ^ 32) + ow (qV / 2 ^ 32 % 2 ^ 32 * 2 ^ 32) + ow ((if sb then 1 else 0) * 2 ^ 63))
    (fun vs hv => sem_add (hqw.mono (by ext_tac)) (hss.mono hv)) fun rS vs41 e41 hrS => ?_
  -- the choice
  have hsub : E = 0 → lpAccS C W = qV + (if sb then 1 else 0) * 2 ^ 63 := by
    intro h0
    have e1 : (if sb then 1 else 0) = W / 2 ^ 63 := by
      by_cases h : W / 2 ^ 63 = 1
      · rw [hsb, decide_eq_true h, ite_eq_left rfl, h]
      · rw [hsb, decide_eq_false h, ite_eq_right Bool.false_ne_true]; omega
    rw [e1, hqV]
    unfold lpAccS lpSub
    rw [hE', ite_eq_left h0]
  have hnorm : E ≠ 0 → lpAccS C W = c64Bits NV sb + E * 2 ^ 52 - 979 * 2 ^ 52 := by
    intro h0
    rw [hNV, ite_eq_right (by omega)]
    have eN : 2 * ((2 ^ 52 + W % 2 ^ 52) * l64Hor (decide (W / 2 ^ 63 = 1)) (lpA (2 ^ 52 + W % 2 ^ 52) E) C) =
        MX * HV + MX * HV := by
      rw [← hMX, ← hsb, ← hAVl h0, ← hHV]; ring
    unfold lpAccS
    rw [hE', ite_eq_right h0]
    dsimp only
    rw [eN]
  refine (Spec.emit (ρ₀ := ρ₀) (i := .sel isSub rS rN) (w := ow (lpAccS C W)) (F := fun _ => True)
    (fun _ _ _ => trivial)).conseq (fun vs hv => ⟨?_, trivial⟩) (fun o vs h => h.1)
  rw [sem_sel (ρ₀ := ρ₀) (hisSub.mono (by ext_tac)) (hrS.mono hv) (hrN.mono (by ext_tac)),
    ow_sel (c := if E < 1 then 1 else 0) (by split_ifs <;> norm_num)]
  by_cases h0 : E < 1
  · rw [ite_eq_left h0, ite_eq_left (by norm_num), sub_word hqb (by split_ifs <;> norm_num), hsub (by omega)]
  · rw [ite_eq_right h0, ite_eq_right (by norm_num)]
    obtain ⟨hE2, -, -, -⟩ := hN (by omega)
    rw [norm_word sb hNVb.1 hNVb.2 (by omega) hE2, hnorm (by omega)]

/-- The word of the small accurate path fits in 64 bits. -/
theorem lpAccS_lt {C : List ℕ} {W : ℕ} (hW : W < 2 ^ 64) (hP : LpSPre C W) : lpAccS C W < 2 ^ 64 := by
  obtain ⟨-, -, hC1, -, hN⟩ := hP
  unfold lpAccS
  split_ifs with h0
  · unfold lpSub
    have hs : W / 2 ^ 63 ≤ 1 := by omega
    have h1 : W % 2 ^ 52 * (2 * C.getD 0 0 - 3) < 2 ^ 52 * 2 ^ 131 :=
      Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by omega) (by positivity)
    have hq : (W % 2 ^ 52 * (2 * C.getD 0 0 - 3) + 2 ^ 127) / 2 ^ 128 < 2 ^ 63 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have e : (2 : ℕ) ^ 52 * 2 ^ 131 + 2 ^ 127 ≤ 2 ^ 63 * 2 ^ 128 := by norm_num
      linarith only [h1, e]
    have h2 : W / 2 ^ 63 * 2 ^ 63 ≤ 1 * 2 ^ 63 := Nat.mul_le_mul_right _ hs
    have e : (2 : ℕ) ^ 63 + 1 * 2 ^ 63 = 2 ^ 64 := by norm_num
    linarith only [hq, h2, e]
  · obtain ⟨hE2, -, h1, h2⟩ := hN h0
    have hb := c64Bits_le (le_trans (by norm_num) h1) h2 (decide (W / 2 ^ 63 = 1))
    unfold lpN at h1 h2 hb
    dsimp only
    have h3 : W / 2 ^ 52 % 2048 * 2 ^ 52 ≤ 1014 * 2 ^ 52 := Nat.mul_le_mul_right _ hE2
    have h4 := Nat.sub_le (c64Bits (2 * ((2 ^ 52 + W % 2 ^ 52) * l64Hor (decide (W / 2 ^ 63 = 1))
      (lpA (2 ^ 52 + W % 2 ^ 52) (W / 2 ^ 52 % 2048)) C)) (decide (W / 2 ^ 63 = 1)) +
        W / 2 ^ 52 % 2048 * 2 ^ 52) (979 * 2 ^ 52)
    have e : (2 : ℕ) ^ 63 + 1024 * 2 ^ 52 + 1014 * 2 ^ 52 < 2 ^ 64 := by norm_num
    linarith only [hb, h3, h4, e]

end Mathri.Log2p1
