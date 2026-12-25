/-
The small path of `erf_cr`'s accurate path (`Mathri.Erf.eaSmall`, `|x| < 1/16`) as a
straight-line word program (`gSmall`), from the word of `x`.

`A = ⌊|x|·2^128⌋` as in `log2p1`'s small path, `U = ⌊A²/2^128⌋`, `T` by log2's Horner scheme
(`gHorL`, all terms added), `V = M·T` in 6 limbs. `V` is doubled when `V < 2^180`, so that the
decision (`gDec`) is at `2^127` whatever `j`.
-/
module

public import Mathri.Erf.F64.CR.LinDec
public import Mathri.Log2.F64.CR.LinKernel
import Mathri.Erf.F64.CR.LinCell

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.IR.Lin Mathri.Log2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **The small path** from the word `wb` of `x`. -/
def gSmall (C : List ℕ) (wb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
      "Small path, |x| < 1/16, in integers: find the cell of |erf x| on the grid of 54-bit \
          numbers"
      (gCst)
  let e0 ⇐ Gen.noted
      "E: the exponent field; M: the mantissa, |x| = M*2^(max(E, 1) - 1075); km = max(E, 1) - 1"
      (Gen.emit (.shr wb 52))
  let c11 ⇐ Gen.emit (.const (ow (2 ^ 11 - 1)))
  let E ⇐ Gen.emit (.and e0 c11)
  let c52 ⇐ Gen.emit (.const (ow (2 ^ 52 - 1)))
  let m ⇐ Gen.emit (.and wb c52)
  let h52 ⇐ Gen.emit (.const (ow (2 ^ 52)))
  let mh ⇐ Gen.emit (.add m h52)
  let isSub ⇐ Gen.emit (.ltu E c.2.1)
  let M ⇐ Gen.emit (.sel isSub m mh)
  let km ⇐ gSubW c E c.2.1
  -- `A`, `U`, `T`, `V`
  let c819 ⇐ Gen.noted
      "\nA = floor(|x|*2^128) (0 for E < 819), U = A^2 / 2^128, T = Horner in U, V = M*T"
      (Gen.emit (.const (ow 819)))
  let t ⇐ gSubW c E c819
  let lt ⇐ Gen.emit (.ltu E c819)
  let ms ⇐ Gen.emit (.sel lt c.2.2 M)
  let ms0 ⇐ Gen.emit (.and ms c.1)
  let ms1 ⇐ Gen.emit (.shr ms 32)
  let P2 ⇐ gPow2 c t 7
  let A ⇐ gMulShr c [ms0, ms1] P2 4 0 4
  let U ⇐ gMulShr c A A 4 0 4
  let T ⇐ gHorL c.1 c.2.1 c.2.2 U C
  let M0 ⇐ Gen.emit (.and M c.1)
  let M1 ⇐ Gen.emit (.shr M 32)
  let V ⇐ mulLimbs c.1 [M0, M1] T
  -- `V·2^(1 - j)`, `4M·2^(1 - j)`
  let c20 ⇐ Gen.noted
      "\nNormalize: if V < 2^180, double V and the error bound 4*M, so one decision position \
          serves"
      (Gen.emit (.const (ow (2 ^ 20))))
  let lo ⇐ Gen.emit (.ltu (V.getD 5 0) c20)
  let V2 ⇐ gAdd c V V
  let V' ⇐ selLimbs lo V2 (V ++ [c.2.2])
  let e4 ⇐ Gen.emit (.shl M 2)
  let e8 ⇐ Gen.emit (.shl M 3)
  let e ⇐ Gen.emit (.sel lo e8 e4)
  let el ⇐ Gen.emit (.and e c.1)
  let eh ⇐ Gen.emit (.shr e 32)
  let K0 ⇐ Gen.noted
      "Is V farther than the error bound from every multiple of 2^127? K = 2^127 - 1 - e"
      (constLimbs (2 ^ 127 - 1) 7)
  let K ⇐ gSubSat c K0 ([el, eh] ++ List.replicate 5 c.2.2)
  let bd ⇐ gDec c V' ([el, eh] ++ List.replicate 5 c.2.2) K 3 31
  let k1 ⇐ Gen.noted
      "\nThe cell: the exponent in bits 53 and up plus floor(V / 2^127); 0 if undecided"
      (Gen.emit (.add km c.2.1))
  let kj ⇐ Gen.emit (.sel lo km k1)
  let ks ⇐ Gen.emit (.shl kj 53)
  let n ⇐ Gen.emit (.add bd.1 ks)
  Gen.emit (.sel bd.2 c.2.2 n)

/-- `A` is `eaA`. -/
private theorem a_val {M E : ℕ} (hE : E ≤ 1018) :
    (if E < 819 then 0 else M) * (2 ^ (E - 819) % 2 ^ (32 * 7)) / 2 ^ (32 * 4 + 0) = eaA M E := by
  unfold eaA
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)), show 32 * 4 + 0 = 128 by norm_num]
  by_cases h1 : E < 819
  · rw [ite_eq_left h1, ite_eq_left h1, Nat.zero_mul, Nat.zero_div]
  · rw [ite_eq_right h1, ite_eq_right h1]

private theorem a_lt {M E : ℕ} (hM : M < 2 ^ 53) (hE : E ≤ 1018) : eaA M E < 2 ^ 124 := by
  unfold eaA
  split_ifs
  · positivity
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc M * 2 ^ (E - 819) < 2 ^ 53 * 2 ^ 199 :=
          Nat.mul_lt_mul_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      _ = 2 ^ 124 * 2 ^ 128 := by norm_num

/-- `eaSmall` from the doubled `V`. -/
private theorem small_out {V Mv km : ℕ} (hM : Mv < 2 ^ 53) :
    (if 0 < (ow (decD (V * 2 ^ (1 - eaJ V)) (2 ^ 127) (4 * Mv * 2 ^ (1 - eaJ V)))).toNat then 0 else
      V * 2 ^ (1 - eaJ V) / 2 ^ 127 + (km + eaJ V) * 2 ^ 53) =
      (if eaDec V (126 + eaJ V) (4 * Mv) then (km + eaJ V) * 2 ^ 53 + V / 2 ^ (126 + eaJ V) else 0) := by
  have hj : eaJ V ≤ 1 := by unfold eaJ; split_ifs <;> omega
  set t := 1 - eaJ V with ht
  have h127 : 127 = (126 + eaJ V) + t := by omega
  have hb : V * 2 ^ t / 2 ^ 127 = V / 2 ^ (126 + eaJ V) := by
    rw [h127, Nat.pow_add, Nat.mul_div_mul_right _ _ (by positivity)]
  have het : 4 * Mv * 2 ^ t < 2 ^ 127 := by
    have : 2 ^ t ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 * Mv * 2 ^ t ≤ 4 * Mv * 2 := Nat.mul_le_mul_left _ (by simpa using this)
      _ < 2 ^ 127 := by omega
  have hd := dec_floor (V := V * 2 ^ t) (s := 127) (e := 4 * Mv * 2 ^ t) (by omega)
  rw [h127, dec_shift, ← h127] at hd
  have hD : decD (V * 2 ^ t) (2 ^ 127) (4 * Mv * 2 ^ t) ≤ 2 := decD_le (by positivity) het
  rw [ow_toNat (by omega), hd, hb]
  by_cases h0 : decD (V * 2 ^ t) (2 ^ 127) (4 * Mv * 2 ^ t) = 0
  · rw [h0]; simp; ring
  · have hp : 0 < decD (V * 2 ^ t) (2 ^ 127) (4 * Mv * 2 ^ t) := Nat.pos_of_ne_zero h0
    simp only [Nat.reducePow] at hp h0 ⊢
    simp [hp, h0]

/-- **The small path as a word program.** -/
theorem gSmall_spec (ρ₀ : Env Γ₀) {C : List ℕ} (hH : l64HorOK C = true) (hHL : l64HorLinOK C = true)
    {wb W : ℕ} (hW : W < 2 ^ 64) (hs : W % 2 ^ 63 < 0x3fb0000000000000) :
    Spec ρ₀ (gSmall C wb) (fun vs => Has vs wb (ow W)) (fun o vs => Has vs o (ow (eaSmall C W))) := by
  have hEw : W / 2 ^ 52 % 2 ^ 11 = eaE W := by unfold eaE; omega
  have hE18 : eaE W ≤ 1018 := by unfold eaE; omega
  have hMw : (if eaE W < 1 then W % 2 ^ 52 else W % 2 ^ 52 + 2 ^ 52) = eaM W := by
    unfold eaM; by_cases h : eaE W = 0 <;> simp [h]
  have hK : eaE W - 1 = eaK W - 1 := by unfold eaK; split_ifs <;> omega
  have hM53 : eaM W < 2 ^ 53 := by unfold eaM; split_ifs <;> omega
  have hV : eaV C W = eaM W * l64Hor false (eaA (eaM W) (eaE W) * eaA (eaM W) (eaE W) / 2 ^ 128) C := rfl
  unfold gSmall eaSmall
  rw [← hK]
  generalize eaV C W = V at hV
  generalize eaE W = E at hEw hE18 hMw hV
  generalize eaM W = M at hMw hM53 hV
  refine Spec.start fun vs0 hw => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := ow (W / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hw.mono (by ext_tac)), ow_shr hW]) fun e0 vs2 e2 he0 => ?_
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun c11 vs3 e3 hc11 => ?_
  refine Spec.emit_step (w := ow E)
    (fun vs hv => by
      rw [sem_and (he0.mono (by ext_tac)) (hc11.mono hv), ow_and (by omega) (by norm_num), hEw])
    fun eE vs4 e4 hE => ?_
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun c52 vs5 e5 hc52 => ?_
  refine Spec.emit_step (w := ow (W % 2 ^ 52))
    (fun vs hv => by rw [sem_and (hw.mono (by ext_tac)) (hc52.mono hv), ow_and hW (by norm_num)])
    fun m vs6 e6 hm => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun h52 vs7 e7 hh52 => ?_
  refine Spec.emit_step (w := ow (W % 2 ^ 52 + 2 ^ 52))
    (fun vs hv => by rw [sem_add (hm.mono (by ext_tac)) (hh52.mono hv), ow_add])
    fun mh vs8 e8 hmh => ?_
  refine Spec.emit_step (w := ow (if E < 1 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hE.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)), ow_toNat (by omega),
        show (1 : BitVec 64).toNat = 1 from rfl]
      split_ifs <;> rfl)
    fun isSub vs9 e9 hisSub => ?_
  refine Spec.emit_step (w := ow M)
    (fun vs hv => by
      rw [sem_sel (hisSub.mono (by ext_tac)) (hm.mono (by ext_tac)) (hmh.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), ite_pos01, ← hMw]
      split_ifs <;> rfl)
    fun mM vs10 e10 hM => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := E) (B := 1) (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono (by ext_tac), hc.2.1.mono (by ext_tac)⟩)
    fun km vs11 e11 hkm => ?_
  -- `A`, `U`, `T`, `V`
  refine Spec.emit_step (w := ow 819) (fun _ _ => rfl) fun c819 vs12 e12 hc819 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := E) (B := 819) (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono (by ext_tac), hc819.mono hv⟩)
    fun t vs13 e13 ht => ?_
  refine Spec.emit_step (w := ow (if E < 819 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hE.mono (by ext_tac)) (hc819.mono (by ext_tac)), ow_ltu (by omega) (by norm_num)])
    fun lt vs14 e14 hlt => ?_
  set MS := if E < 819 then 0 else M with hMS
  have hMS53 : MS < 2 ^ 53 := by rw [hMS]; split_ifs <;> omega
  refine Spec.emit_step (w := ow MS)
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)) (hM.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), hMS]
      split_ifs <;> simp_all)
    fun ms vs15 e15 hms => ?_
  refine Spec.emit_step (w := ow (MS % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hms.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun ms0 vs16 e16 hms0 => ?_
  refine Spec.emit_step (w := ow (MS / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hms.mono (by ext_tac)), ow_shr (by omega)]) fun ms1 vs17 e17 hms1 => ?_
  have hMSl : LV vs17 [ms0, ms1] 2 MS := lv_two (by omega) (hms0.mono (by ext_tac)) hms1
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := t) (S := E - 819) (by omega) 7 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), ht.mono (by ext_tac)⟩)
    fun P2 vs18 e18 hP2 => ?_
  have hA : MS * (2 ^ (E - 819) % 2 ^ (32 * 7)) / 2 ^ (32 * 4 + 0) = eaA M E := a_val hE18
  have hA124 := a_lt hM53 hE18
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := [ms0, ms1]) (b := P2) (by norm_num) 4
      (by norm_num) 4 (by rw [hA]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hMSl.mono (by ext_tac), hP2.mono hv⟩)
    fun A vs19 e19 hAl => ?_
  rw [hA] at hAl
  set Av := eaA M E with hAv
  have hU : Av * Av / 2 ^ (32 * 4 + 0) ≤ 2 ^ 120 := by
    rw [show 32 * 4 + 0 = 128 by norm_num, Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have : Av * Av ≤ 2 ^ 124 * 2 ^ 124 := Nat.mul_le_mul hA124.le hA124.le
    have e : (2 : ℕ) ^ 124 * 2 ^ 124 = 2 ^ 120 * 2 ^ 128 := by norm_num
    omega
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := A) (b := A) (by norm_num) 4 (by norm_num) 4
      (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hAl.mono hv, hAl.mono hv⟩)
    fun U vs20 e20 hUl => ?_
  rw [show 32 * 4 + 0 = 128 by norm_num] at hUl hU
  refine Spec.gen_step (gHorL_spec ρ₀ (mask := c.1) (one := c.2.1) (neg := c.2.2) (nb := false) U hUl.2.1
      C hH hHL)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), hc.2.2.mono (by ext_tac),
      Limbs.mono hUl.1 hv, by rw [lval_mono hUl.1 hv, hUl.2.2]; exact hU⟩)
    fun T vs21 e21 ⟨hT1, hT2, hT3⟩ => ?_
  rw [lval_mono hUl.1 e21, hUl.2.2] at hT3
  have hTl : LV vs21 T 4 (l64Hor false (Av * Av / 2 ^ 128) C) := ⟨hT1, hT2, hT3⟩
  refine Spec.emit_step (w := ow (M % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hM.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun M0 vs22 e22 hM0 => ?_
  refine Spec.emit_step (w := ow (M / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hM.mono (by ext_tac)), ow_shr (by omega)]) fun M1 vs23 e23 hM1 => ?_
  have hMl : LV vs23 [M0, M1] 2 M := lv_two (by omega) (hM0.mono (by ext_tac)) hM1
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hMl.mono hv, hTl.mono (by ext_tac)⟩)
    fun Vl vs24 e24 hVl => ?_
  rw [← hV] at hVl
  have hV181 : V < 2 ^ 181 := by
    have hT := hTl.lt
    rw [hV]
    calc M * _ < 2 ^ 53 * 2 ^ (32 * 4) := Nat.mul_lt_mul_of_lt_of_le hM53 hT.le (by positivity)
      _ = 2 ^ 181 := by norm_num
  -- doubling
  have h5 := hVl.limb (k := 5) (by norm_num)
  simp only [Nat.reduceMul] at h5
  have hq1 : V / 2 ^ 160 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_lt_of_le hV181 (by norm_num)
  have hlo_iff : V / 2 ^ 160 % 2 ^ 32 < 2 ^ 20 ↔ eaJ V = 0 := by
    rw [Nat.mod_eq_of_lt hq1, Nat.div_lt_iff_lt_mul (by positivity)]
    unfold eaJ
    split_ifs with h
    · simp only [iff_false, not_lt]; exact le_of_eq_of_le (by norm_num) h
    · simp only [iff_true]; exact lt_of_lt_of_eq (not_le.1 h) (by norm_num)
  refine Spec.emit_step (w := ow (2 ^ 20)) (fun _ _ => rfl) fun c20 vs25 e25 hc20 => ?_
  refine Spec.emit_step (w := ow (if eaJ V = 0 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (h5.mono (by ext_tac)) (hc20.mono hv), ow_ltu (by omega) (by norm_num)]
      congr 2; exact propext hlo_iff)
    fun lo vs26 e26 hlo => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 2 + 4))
    (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono (by ext_tac), hVl.mono (by ext_tac)⟩)
    fun V2 vs27 e27 hV2 => ?_
  have hVp : LV vs27 (Vl ++ [c.2.2]) (2 + 4 + 1) V :=
    (hVl.mono (by ext_tac)).pad (hc.2.2.mono (by ext_tac)) 1
  refine Spec.gen_step (gSel_spec ρ₀ (s := lo) (n := 2 + 4 + 1))
    (fun vs hv => ⟨hlo.mono (by ext_tac), hV2.mono hv, hVp.mono hv⟩)
    fun V' vs28 e28 hV' => ?_
  have hj1 : eaJ V ≤ 1 := by unfold eaJ; split_ifs <;> omega
  rw [ow_sel (by split_ifs <;> norm_num), ite_pos01,
    show (if eaJ V = 0 then V + V else V) = V * 2 ^ (1 - eaJ V) by
      split_ifs with h <;> [rw [h]; (rw [show 1 - eaJ V = 0 by omega])] <;> ring] at hV'
  refine Spec.emit_step (w := ow (M * 2 ^ 2))
    (fun vs hv => by rw [sem_shl (hM.mono (by ext_tac)), ow_shl]) fun e4 vs29 e29 he4 => ?_
  refine Spec.emit_step (w := ow (M * 2 ^ 3))
    (fun vs hv => by rw [sem_shl (hM.mono (by ext_tac)), ow_shl]) fun e8 vs30 e30 he8 => ?_
  set ev := 4 * M * 2 ^ (1 - eaJ V) with hev
  have hev56 : ev < 2 ^ 56 := by
    have : 2 ^ (1 - eaJ V) ≤ 2 := by
      calc 2 ^ (1 - eaJ V) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
    rw [hev]
    calc 4 * M * 2 ^ (1 - eaJ V) ≤ 4 * M * 2 := Nat.mul_le_mul_left _ this
      _ < 2 ^ 56 := by omega
  refine Spec.emit_step (w := ow ev)
    (fun vs hv => by
      rw [sem_sel (hlo.mono (by ext_tac)) (he8.mono hv) (he4.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), ite_pos01, hev]
      split_ifs with h
      · rw [h]; ring_nf
      · rw [show 1 - eaJ V = 0 by omega]; ring_nf)
    fun ew vs31 e31 hew => ?_
  refine Spec.emit_step (w := ow (ev % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hew.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun el vs32 e32 hel => ?_
  refine Spec.emit_step (w := ow (ev / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hew.mono (by ext_tac)), ow_shr (by omega)]) fun eh vs33 e33 heh => ?_
  have hE7 : LV vs33 ([el, eh] ++ List.replicate 5 c.2.2) (2 + 4 + 1) ev :=
    ((lv_two (by omega) (hel.mono (by ext_tac)) heh).pad (hc.2.2.mono (by ext_tac)) 5).eq rfl
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 127 - 1) (n := 2 + 4 + 1) (by norm_num))
    (fun _ _ => trivial) fun K0 vs34 e34 hK0 => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hK0.mono hv, hE7.mono (by ext_tac)⟩)
    fun K vs35 e35 hKl => ?_
  have hVv : V * 2 ^ (1 - eaJ V) < 2 ^ 182 := by
    have : 2 ^ (1 - eaJ V) ≤ 2 := by
      calc 2 ^ (1 - eaJ V) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
    calc V * 2 ^ (1 - eaJ V) ≤ V * 2 := Nat.mul_le_mul_left _ this
      _ < 2 ^ 182 := by omega
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) (n := 2 + 4 + 1) (v := V * 2 ^ (1 - eaJ V)) (e := ev) 3
      (r := 31) (by norm_num) (by norm_num; omega) (by norm_num; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV'.mono (by ext_tac), hE7.mono (by ext_tac), hKl.mono hv⟩)
    fun bd vs36 e36 ⟨hb, hd⟩ => ?_
  rw [show 32 * 3 + 31 = 127 by norm_num] at hb hd
  refine Spec.emit_step (w := ow (E - 1 + 1))
    (fun vs hv => by
      rw [sem_add (hkm.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)), show (1 : BitVec 64) = ow 1 from rfl,
        ow_add])
    fun k1 vs37 e37 hk1 => ?_
  refine Spec.emit_step (w := ow (E - 1 + eaJ V))
    (fun vs hv => by
      rw [sem_sel (hlo.mono (by ext_tac)) (hkm.mono (by ext_tac)) (hk1.mono hv),
        ow_sel (by split_ifs <;> norm_num), ite_pos01]
      split_ifs with h
      · rw [h, Nat.add_zero]
      · rw [show eaJ V = 1 by omega])
    fun kj vs38 e38 hkj => ?_
  refine Spec.emit_step (w := ow ((E - 1 + eaJ V) * 2 ^ 53))
    (fun vs hv => by rw [sem_shl (hkj.mono hv), ow_shl]) fun ks vs39 e39 hks => ?_
  refine Spec.emit_step (w := ow (V * 2 ^ (1 - eaJ V) / 2 ^ 127 + (E - 1 + eaJ V) * 2 ^ 53))
    (fun vs hv => by rw [sem_add (hb.mono (by ext_tac)) (hks.mono hv), ow_add]) fun n vs40 e40 hn => ?_
  refine (Spec.emit (ρ₀ := ρ₀) (F := fun _ => True) (fun _ _ _ => trivial)).conseq
    (fun vs hv => ⟨?_, trivial⟩) (fun o vs h => h.1)
  rw [sem_sel (ρ₀ := ρ₀) (hd.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)) (hn.mono hv),
    show (0 : BitVec 64) = ow 0 from rfl, hev, ← small_out hM53]
  split_ifs <;> rfl

end Mathri.Erf
