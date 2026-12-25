/-
`erfc_cr`'s accurate path above `7/16` (`Mathri.Erfc.ecuN`) as a straight-line word program
(`gEcu`), from the word of `x`:

* `M' = (2^52 + f)·2^(E - 1021)` in one word, `M'^2·I` in limbs, `Y = 2^139 - 2 - ⌊M'^2·I/2^128⌋`;
* the binary64 `exp2`'s kernel on `Y` (`Mathri.Exp2.gSplit`, `Mathri.Exp2.gKer`): `V = 2^128 + R`;
* the cell's Horner scheme on its 25 coefficients (`Mathri.Erf.gHorC`) from one table of 32-bit
  limbs (`ecTab`): `Q`;
* `T = Q·V`, the two top words of `⌊T/2^128⌋`, and the output stage `gEcOut`.
-/
module

public import Mathri.Erfc.F64.CR.LinOut
public import Mathri.Erf.F64.CR.LinCell
public import Mathri.Exp2.F64.CR.LinKernel
public import Mathri.Exp2.F64.CR.LinRed
import Mathri.IR.LinWord
import Mathri.Erfc.F64.CR.AccCell

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.IR.Lin Mathri.Erf Mathri.Exp2

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000

/-- The coefficients of the 96 cells modulo `2^128`, 25 per cell. -/
def ecFlat (cells : List XACell) : List ℕ :=
  (List.range 2400).map fun t => ((cells.getD (t / 25) XACell.dflt).A.getD (t % 25) 0 % 2 ^ 128).toNat

/-- Their table of 32-bit limbs, padded with zeros to a power of two (the printer's mask). -/
def ecTab (cells : List XACell) : List (BitVec 64) := limbTab (ecFlat cells) 4 16384

private theorem ecCo_lt (a : ℤ) : (a % 2 ^ 128).toNat < 2 ^ 128 := by
  have h1 := Int.emod_nonneg a (show (2 : ℤ) ^ 128 ≠ 0 by norm_num)
  have h2 := Int.emod_lt_of_pos a (show (0 : ℤ) < 2 ^ 128 by norm_num)
  omega

private theorem ecTab_val (cells : List XACell) {i k : ℕ} (hi : i < 96) (hk : k < 25) :
    wsVal (ecTab cells) (100 * i + 4 * k) 4 =
      ((cells.getD i XACell.dflt).A.map fun a : ℤ => (a % 2 ^ 128).toNat).getD k 0 := by
  unfold ecTab
  rw [show 100 * i + 4 * k = 4 * (25 * i + k) by ring,
    limbTab_val (ecFlat cells) (n := 2400) (by omega) (by norm_num)]
  unfold ecFlat
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    show (25 * i + k) / 25 = i by omega, show (25 * i + k) % 25 = k by omega,
    Nat.mod_eq_of_lt (ecCo_lt _)]
  generalize (cells.getD i XACell.dflt).A = A
  by_cases hk' : k < A.length
  · rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]; rfl

/-- The program, from the word `wb` of `x`. -/
def gEcu (I : ℕ) (D : A64Data) (ws : List (BitVec 64)) (wb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "erfc(x) for 7/16 <= x < 27.25 in fixed point: erfc(x) = exp(-x^2)*erfcx(x).\nE = exponent field of x."
    (gCst)
  let e0 ⇐ Gen.emit (.shr wb 52)
  let c11 ⇐ Gen.emit (.const (ow (2 ^ 11 - 1)))
  let E ⇐ Gen.emit (.and e0 c11)
  let c52 ⇐ Gen.noted "\nM = (2^52 + fraction) * 2^(E - 1021) = x*2^54, in one word."
    (Gen.emit (.const (ow (2 ^ 52 - 1))))
  let m ⇐ Gen.emit (.and wb c52)
  let h52 ⇐ Gen.emit (.const (ow (2 ^ 52)))
  let mM ⇐ Gen.emit (.add m h52)
  let k1021 ⇐ Gen.emit (.const (ow 1021))
  let s ⇐ Gen.emit (.sub E k1021)
  let M ⇐ Gen.emit (.shlv mM s)
  let m0 ⇐ Gen.emit (.and M c.1)
  let m1 ⇐ Gen.emit (.shr M 32)
  let M2 ⇐ Gen.noted "\nY = 2^139 - 2 - floor(M^2*I / 2^128), about (2^11 - x^2/ln 2)*2^128, I ~ 2^148/ln 2."
    (mulLimbs c.1 [m0, m1] [m0, m1])
  let Ic ⇐ constLimbs I 5
  let Q ⇐ mulLimbs c.1 M2 Ic
  let K ⇐ constLimbs (2 ^ 139 - 2) 5
  let Yl ⇐ subLimbs c.1 c.2.1 K ((Q.drop 4).take 5)
  let o ⇐ Gen.noted "\nexp2 kernel of binary64 on Y: V = 2^128 + R, the power of 2 of the fraction of Y."
    (gSplit (Yl.take 5))
  let R ⇐ gKer D o.1 o.2.1
  let C128 ⇐ constLimbs (2 ^ 128) 6
  let V ⇐ gAdd c C128 R
  let i0 ⇐ Gen.noted "\nCell of erfcx: i = top 16 bits of x, less those of 7/16. 25 coefficients per cell,\neach 4 limbs of the table."
    (Gen.emit (.shr wb 48))
  let k16348 ⇐ Gen.emit (.const (ow 16348))
  let i ⇐ Gen.emit (.sub i0 k16348)
  let k100 ⇐ Gen.emit (.const (ow 100))
  let base ⇐ Gen.emit (.mul i k100)
  let c48 ⇐ Gen.noted "zt = low 48 bits of x, shifted to the top: the position in the cell."
    (Gen.emit (.const (ow (2 ^ 48 - 1))))
  let z48 ⇐ Gen.emit (.and wb c48)
  let zt ⇐ Gen.emit (.shl z48 16)
  let z0 ⇐ Gen.emit (.and zt c.1)
  let z1 ⇐ Gen.emit (.shr zt 32)
  let C60 ⇐ Gen.noted "N = zt*2^60 and -N mod 2^128, for Horner's scheme modulo 2^128."
    (constLimbs (2 ^ 60) 2)
  let N ⇐ mulLimbs c.1 [z0, z1] C60
  let Z4 := List.replicate 4 c.2.2
  let NZ ⇐ subLimbs c.1 c.2.1 Z4 N
  let Qh ⇐ Gen.noted "\nQh ~ erfcx(x) from the cell's polynomial of degree 24."
    (gHorC c ws base [z0, z1] (NZ.take 4) Z4 0 24)
  let T ⇐ Gen.noted "\nT = Qh*V, the product erfcx * exp; keep its words 2 and 3 (floor(T / 2^128))."
    (mulLimbs c.1 Qh (V.take 5))
  let Th := (T.drop 4).take 4
  let lo ⇐ gWord2 (Th.take 2)
  let hi ⇐ gWord2 (Th.drop 2)
  gEcOut c lo hi o.2.2 E

private theorem ow_mod64' (x : ℕ) : ow (x % 2 ^ 64) = ow x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod])

/-- `P = ⌊M'^2·I/2^128⌋ ≤ 2^139 - 2` when `J ≥ 976`. -/
private theorem P_le {I w : ℕ} (hJ : 976 ≤ ecY I w / 2 ^ 128) :
    ecM w * ecM w * I / 2 ^ 128 ≤ 2 ^ 139 - 2 := by
  unfold ecY at hJ
  by_contra h
  rw [show 2 ^ 139 - 2 - ecM w * ecM w * I / 2 ^ 128 = 0 by omega] at hJ
  norm_num at hJ

/-- **The program computes `ecuN`.** -/
theorem gEcu_spec (ρ₀ : Env Γ₀) {I : ℕ} {D : A64Data} {cells : List XACell} (hI : I < 2 ^ 150)
    (hD : A64LinOK D = true) (hL : XALayout cells = true) {wb w : ℕ}
    (h1 : 0x3fdc000000000000 ≤ w) (h2 : w < 0x403b400000000000) (hM : ecM w < 2 ^ 59)
    (hJ1 : 976 ≤ ecY I w / 2 ^ 128) (hJ2 : ecY I w / 2 ^ 128 ≤ 2047)
    (hV : 2 ^ 128 + (a64KerY D (ecY I w)).1 < 2 ^ 129) (hQ : ecQ cells w < 2 ^ 127) :
    Spec ρ₀ (gEcu I D (ecTab cells) wb) (fun vs => Has vs wb (ow w))
      (fun o vs => Has vs o (ow (ecuN D I cells w))) := by
  obtain ⟨hi96, -, -, hE1, hE2, hZ, -, hAl⟩ := ec_word_nat hL h1 (by omega)
  have hw : w < 2 ^ 64 := by omega
  have hEw : w / 2 ^ 52 % 2 ^ 11 = ecE w := by unfold ecE; omega
  have hMw : (2 ^ 52 + w % 2 ^ 52) * 2 ^ (ecE w - 1021) = ecM w := rfl
  have hm53 : 2 ^ 52 + w % 2 ^ 52 < 2 ^ 53 := by omega
  have hIw : w / 2 ^ 48 - 16348 = ecI w := rfl
  have hZw : w % 2 ^ 48 * 2 ^ 16 = ecZ w := rfl
  have hP := P_le hJ1
  unfold gEcu
  refine Spec.start fun vs0 hwb => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := ow (w / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hwb.mono (by ext_tac)), ow_shr hw]) fun e0 vs2 e2 he0 => ?_
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun c11 vs3 e3 hc11 => ?_
  refine Spec.emit_step (w := ow (ecE w))
    (fun vs hv => by
      rw [sem_and (he0.mono (by ext_tac)) (hc11.mono hv), ow_and (by omega) (by norm_num), hEw])
    fun eE vs4 e4 hE => ?_
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun c52 vs5 e5 hc52 => ?_
  refine Spec.emit_step (w := ow (w % 2 ^ 52))
    (fun vs hv => by rw [sem_and (hwb.mono (by ext_tac)) (hc52.mono hv), ow_and hw (by norm_num)])
    fun m vs6 e6 hm => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun h52 vs7 e7 hh52 => ?_
  refine Spec.emit_step (w := ow (2 ^ 52 + w % 2 ^ 52))
    (fun vs hv => by rw [sem_add (hm.mono (by ext_tac)) (hh52.mono hv), ow_add, Nat.add_comm])
    fun mM vs8 e8 hmM => ?_
  refine Spec.emit_step (w := ow 1021) (fun _ _ => rfl) fun k1021 vs9 e9 hk1021 => ?_
  refine Spec.emit_step (w := ow (ecE w - 1021))
    (fun vs hv => by
      rw [sem_sub (hE.mono (by ext_tac)) (hk1021.mono hv), ow_sub (by omega) (by omega)])
    fun s vs10 e10 hs => ?_
  refine Spec.emit_step (w := ow (ecM w))
    (fun vs hv => by
      rw [sem_shlv (hmM.mono (by ext_tac)) (hs.mono hv), ow_toNat (by omega),
        Nat.mod_eq_of_lt (show ecE w - 1021 < 64 by omega), ow_shl, hMw])
    fun Mw vs11 e11 hMw' => ?_
  refine Spec.emit_step (w := ow (ecM w % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hMw'.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun m0 vs12 e12 hm0 => ?_
  refine Spec.emit_step (w := ow (ecM w / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hMw'.mono (by ext_tac)), ow_shr (by omega)]) fun m1 vs13 e13 hm1 => ?_
  have hML : LV vs13 [m0, m1] 2 (ecM w) := lv_two (by omega) (hm0.mono (by ext_tac)) hm1
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hML.mono hv, hML.mono hv⟩)
    fun M2 vs14 e14 hM2 => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := I) (n := 5) (by norm_num; omega)) (fun _ _ => trivial)
    fun Ic vs15 e15 hIc => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hM2.mono (by ext_tac), hIc.mono hv⟩)
    fun Q vs16 e16 hQl => ?_
  set PV := ecM w * ecM w * I / 2 ^ 128 with hPV
  have hPl : LV vs16 ((Q.drop 4).take 5) 5 PV := by
    refine ⟨Limbs.take (Limbs.drop hQl.1 4) 5, by simp [hQl.2.1], ?_⟩
    rw [lval_take (Limbs.drop hQl.1 4), lval_drop hQl.1, hQl.2.2]
    exact Nat.mod_eq_of_lt (by norm_num at hP ⊢; omega)
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 139 - 2) (n := 5) (by norm_num)) (fun _ _ => trivial)
    fun K vs17 e17 hK => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) K ((Q.drop 4).take 5)
      (by rw [hK.2.1, hPl.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hK.1 hv,
      Limbs.mono hPl.1 (by ext_tac)⟩)
    fun Yl vs18 e18 ⟨hy1, hy2, hy3⟩ => ?_
  rw [lval_mono hK.1 e18, hK.2.2, lval_mono hPl.1 (by ext_tac), hPl.2.2, hK.2.1] at hy3
  set YV := ecY I w with hYV
  have hYv : YV = 2 ^ 139 - 2 - PV := rfl
  have hY : LV vs18 (Yl.take 5) 5 YV := by
    refine ⟨Limbs.take hy1 5, by simp [hy2, hK.2.1], ?_⟩
    rw [lval_take hy1, show lval vs18 Yl = YV + 2 ^ 160 by norm_num at hy3 ⊢; omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by norm_num [hYv]; omega)
  refine Spec.gen_step (gSplit_spec ρ₀ (Yl.take 5) (YV := YV) (by norm_num [hYv]; omega))
    (fun vs hv => ⟨Limbs.mono hY.1 hv, hY.2.1, by rw [lval_mono hY.1 hv]; exact hY.2.2⟩)
    fun o vs19 e19 ⟨hU1, hU2, hU3, hi0, hie0⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hU2 (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hU1 hv, by rw [lval_mono hU1 hv, hU3]; exact Nat.mod_lt _ (by positivity),
      hi0.mono hv⟩)
    fun R vs20 e20 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hU1 e20, hU3] at hR3
  set RV := (a64KerY D YV).1 with hRV
  have hRe : lval vs20 R = RV := hR3
  have hRL : LV vs20 R 6 RV := ⟨hR1, hR2, hRe⟩
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 128) (n := 6) (by norm_num)) (fun _ _ => trivial)
    fun C128 vs21 e21 hC128 => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hC128.mono hv, hRL.mono (by ext_tac)⟩)
    fun V vs22 e22 hVl => ?_
  have hV5 : LV vs22 (V.take 5) 5 (2 ^ 128 + RV) := by
    have := lv_takeMod hVl 5 (by omega)
    rwa [Nat.mod_eq_of_lt (by norm_num at hV ⊢; omega)] at this
  -- the cell
  refine Spec.emit_step (w := ow (w / 2 ^ 48))
    (fun vs hv => by rw [sem_shr (hwb.mono (by ext_tac)), ow_shr hw]) fun i0 vs23 e23 hi0' => ?_
  refine Spec.emit_step (w := ow 16348) (fun _ _ => rfl) fun k16 vs24 e24 hk16 => ?_
  refine Spec.emit_step (w := ow (ecI w))
    (fun vs hv => by
      rw [sem_sub (hi0'.mono (by ext_tac)) (hk16.mono hv), ow_sub (by omega) (by omega), hIw])
    fun iw vs25 e25 hiw => ?_
  refine Spec.emit_step (w := ow 100) (fun _ _ => rfl) fun k100 vs26 e26 hk100 => ?_
  refine Spec.emit_step (w := ow (ecI w * 100))
    (fun vs hv => by rw [sem_mul (hiw.mono (by ext_tac)) (hk100.mono hv), ow_mul])
    fun base vs27 e27 hbase => ?_
  refine Spec.emit_step (w := ow (2 ^ 48 - 1)) (fun _ _ => rfl) fun c48 vs28 e28 hc48 => ?_
  refine Spec.emit_step (w := ow (w % 2 ^ 48))
    (fun vs hv => by rw [sem_and (hwb.mono (by ext_tac)) (hc48.mono hv), ow_and hw (by norm_num)])
    fun z48 vs29 e29 hz48 => ?_
  refine Spec.emit_step (w := ow (ecZ w))
    (fun vs hv => by rw [sem_shl (hz48.mono hv), ow_shl, hZw]) fun zt vs30 e30 hzt => ?_
  refine Spec.emit_step (w := ow (ecZ w % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hzt.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 hZ])
    fun z0 vs31 e31 hz0 => ?_
  refine Spec.emit_step (w := ow (ecZ w / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hzt.mono (by ext_tac)), ow_shr hZ]) fun z1 vs32 e32 hz1 => ?_
  have hz : LV vs32 [z0, z1] 2 (ecZ w) := lv_two hZ (hz0.mono (by ext_tac)) hz1
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 60) (n := 2) (by norm_num)) (fun _ _ => trivial)
    fun C60 vs33 e33 hC60 => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hz.mono (by ext_tac), hC60.mono hv⟩)
    fun N vs34 e34 hN => ?_
  have hZ4 : LV vs34 (List.replicate 4 c.2.2) 4 0 := LV.zeros (hc.2.2.mono (by ext_tac)) 4
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) (List.replicate 4 c.2.2) N
      (by rw [hZ4.2.1, hN.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hZ4.1 hv,
      Limbs.mono hN.1 hv⟩)
    fun NZ vs35 e35 ⟨hn1, hn2, hn3⟩ => ?_
  rw [lval_mono hZ4.1 e35, hZ4.2.2, lval_mono hN.1 e35, hN.2.2, hZ4.2.1] at hn3
  have hNZ : LV vs35 NZ (4 + 1) (2 ^ 128 - ecZ w * 2 ^ 60) :=
    ⟨hn1, by rw [hn2, List.length_replicate], by omega⟩
  have hNZ4 := lv_takeMod hNZ 4 (by omega)
  have hTlen : (ecTab cells).length = 16384 := limbTab_length _ _ _
  refine Spec.gen_step (gHorC_spec ρ₀ (ws := ecTab cells) (limbTab_lt _ _ _) (by rw [hTlen]; norm_num)
      (B := ow (ecI w * 100)) (Zt := ecZ w) 24 0 (by rw [hTlen, ow_toNat (by omega)]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hbase.mono (by ext_tac), hz.mono (by ext_tac),
      hNZ4.mono hv, hZ4.mono (by ext_tac)⟩)
    fun Qh vs36 e36 hQh => ?_
  have htl : tl (ecTab cells) (ow (ecI w * 100)).toNat 0 (24 + 1) =
      (cells.getD (ecI w) XACell.dflt).A.map fun a : ℤ => (a % 2 ^ 128).toNat := by
    refine tl_eq _ _ 25 0 _ (by rw [List.length_map, hAl]) fun j hj => ?_
    rw [ow_toNat (by omega), Nat.add_zero, Nat.mul_comm (ecI w) 100, ecTab_val cells hi96 hj]
  rw [htl] at hQh
  change LV vs36 Qh 4 (ecQ cells w) at hQh
  -- `T = Q·V` and the top words of `⌊T/2^128⌋`
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hQh.mono hv, hV5.mono (by ext_tac)⟩)
    fun T vs37 e37 hT => ?_
  have hTv : ecQ cells w * (2 ^ 128 + RV) = ecT D I cells w := rfl
  rw [hTv] at hT
  have hT256 : ecT D I cells w < 2 ^ 256 := by
    rw [← hTv]
    calc _ < 2 ^ 127 * 2 ^ 129 := Nat.mul_lt_mul'' hQ hV
      _ = 2 ^ 256 := by norm_num
  set Th := ecT D I cells w / 2 ^ 128 with hThd
  have hTh : LV vs37 ((T.drop 4).take 4) 4 Th := by
    refine ⟨Limbs.take (Limbs.drop hT.1 4) 4, by simp [hT.2.1], ?_⟩
    rw [lval_take (Limbs.drop hT.1 4), lval_drop hT.1, hT.2.2]
    exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at hT256 ⊢; omega)
  have hTh128 : Th < 2 ^ 128 := by
    rw [hThd, Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at hT256 ⊢; omega
  have hlo := lv_takeMod hTh 2 (by omega)
  have hhi : LV vs37 (((T.drop 4).take 4).drop 2) 2 (Th / 2 ^ 64) :=
    ⟨Limbs.drop hTh.1 2, by simp [hTh.2.1], by rw [lval_drop hTh.1, hTh.2.2]⟩
  refine Spec.gen_step (gWord2_spec ρ₀ (Nat.mod_lt _ (by norm_num))) (fun vs hv => hlo.mono hv)
    fun lo vs38 e38 hlo' => ?_
  refine Spec.gen_step (gWord2_spec ρ₀ (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at hTh128 ⊢; omega))
    (fun vs hv => hhi.mono (by ext_tac)) fun hi vs39 e39 hhi' => ?_
  refine Spec.last (gEcOut_spec ρ₀ (c := c) (H := Th / 2 ^ 64) (L := Th % 2 ^ 64) (JV := YV / 2 ^ 128)
      (EV := ecE w) (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at hTh128 ⊢; omega)
      (Nat.mod_lt _ (by norm_num)) hJ1 hJ2 hE1 hE2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hlo'.mono (by ext_tac), hhi'.mono hv,
      (hie0.mono (by ext_tac) : Has vs o.2.2 (ow (YV / 2 ^ 128))), hE.mono (by ext_tac)⟩)
    fun o vs _ h => ?_
  rw [ecuN_eq, ← hThd, ← hYV]
  rwa [Nat.mul_comm, Nat.div_add_mod] at h

end Mathri.Erfc
