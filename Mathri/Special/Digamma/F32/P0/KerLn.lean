/-
The logarithm of the fast binary32 `digamma` (`lnM`) is within `2^-40` of `log z` for `8 ≤ z ≤ 2^129`, in every rounding mode (`lnM_spec`).
-/
module

public import Mathri.Special.Digamma.F32.P0.Ker
import Mathri.Special.Digamma.F32.P0.KerPoly
import Mathri.Asinh.F32.CR.CellPoly.Tab
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.Log.F32.Spec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Digamma.F32.Fast

open Mathri.IR Mathri.F64 Mathri.Asinh FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The Taylor polynomial. -/
private theorem taylor {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2 ^ 7) : |lP ρ - Real.log (1 + ρ)| ≤ 1 / 2 ^ 41 + 1 / 2 ^ 46 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -ρ) (by rw [abs_neg, abs_of_nonneg h0]; norm_num at h1 ⊢; linarith only [h1]) 5
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h6 : ρ ^ 6 ≤ (1 / 2 ^ 7) ^ 6 := pow_le_pow_left₀ h0 h1 6
  have hd : ρ ^ (5 + 1) / (1 - ρ) ≤ 1 / 2 ^ 41 := by
    rw [div_le_iff₀ (by norm_num at h1; linarith only [h1])]
    norm_num at h6 h1 ⊢; linarith only [h6, h1]
  have h3 : ρ ^ 3 ≤ 1 := pow_le_one₀ h0 (h1.trans (by norm_num))
  have h5 : ρ ^ 5 ≤ 1 := pow_le_one₀ h0 (h1.trans (by norm_num))
  have p3 : 0 ≤ ρ ^ 3 := by positivity
  have p5 : 0 ≤ ρ ^ 5 := by positivity
  have h' := h.trans hd
  have e : lP ρ - Real.log (1 + ρ) = -(((0 : ℝ) + (-ρ) ^ (0 + 1) / ((0 : ℕ) + 1) + (-ρ) ^ (1 + 1) / ((1 : ℕ) + 1) +
      (-ρ) ^ (2 + 1) / ((2 : ℕ) + 1) + (-ρ) ^ (3 + 1) / ((3 : ℕ) + 1) + (-ρ) ^ (4 + 1) / ((4 : ℕ) + 1)) + Real.log (1 + ρ)) +
      (ρ ^ 3 * (6004799503160661 / 2 ^ 54 - 1 / 3) + ρ ^ 5 * (3602879701896397 / 2 ^ 54 - 1 / 5)) := by
    unfold lP; push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine add_le_add h' ?_
  rw [abs_le]
  constructor <;> norm_num <;> linarith only [h3, h5, p3, p5]

/-- The errors together. -/
private theorem last_real {y B A K K2 lh ll l P t2 r2 : ℝ} (h1 : |y - (B + l)| ≤ 106 / 2 ^ 52) (h2 : |B - (A + lh)| ≤ 104 / 2 ^ 52)
    (h3 : |A - K| ≤ 101 / 2 ^ 52) (h4 : |K - K2| ≤ 129 / 2 ^ 54) (h5 : |l - P| ≤ 1 / 2 ^ 49) (h6 : |P - r2| ≤ 1 / 2 ^ 41 + 1 / 2 ^ 46)
    (h7 : -(1 / 2 ^ 80) ≤ lh + ll - t2 ∧ lh + ll - t2 ≤ 1 / 2 ^ 80) (h8 : -(1 / 2 ^ 44) ≤ ll ∧ ll ≤ 1 / 2 ^ 44) :
    |y - (K2 + t2 + r2)| ≤ 1 / 2 ^ 40 := by
  rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  constructor
  · linarith only [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.2]
  · linarith only [h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.1]

/-- The word of a number from 1 to 2. -/
private theorem mant {w : ℕ} (hw : w < 2 ^ 64) :
    Fin64 (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 w &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 w &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat) : Binary64) =
        1 + (w % 2 ^ 52 : ℕ) / 2 ^ 52 := by
  have e : ((BitVec.ofNat 64 w &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat = 2 ^ 52 * 1023 + w % 2 ^ 52 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x3ff0000000000000#64).toNat = 2 ^ 52 * 1023 from rfl, Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity))]
  rw [e]
  have hF : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  set F := w % 2 ^ 52
  have hb := toNatBits_ofNatBits_lt (2 ^ 52 * 1023 + F) (by omega)
  have fx : Fin64 (ExecFloat.Binary.ofNatBits (2 ^ 52 * 1023 + F) : Binary64) :=
    (fin_iff_word64 _).2 (by rw [hb]; omega)
  refine ⟨fx, ?_⟩
  rw [val_of_word _ fx (by rw [hb]; omega), hb, ite_eq_right (by omega), one_mul,
    show (2 ^ 52 * 1023 + F) / 2 ^ 52 % 2048 = 1023 by omega, show (2 ^ 52 * 1023 + F) % 2 ^ 52 = F by omega]
  push_cast
  norm_num
  ring

/-- **The logarithm.** -/
theorem lnM_spec (m : Mode) {z : Binary64} (fz : Fin64 z) (h0 : 8 ≤ val z) (h1 : val z ≤ 2 ^ 129) :
    Fin64 (lnM m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))) ∧
      |val (lnM m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))) - Real.log (val z)| ≤ 1 / 2 ^ 40 := by
  have hw := toNatBits_lt64 z
  have hp : 0 < val z := by linarith only [h0]
  have hs : ExecFloat.Binary.toNatBits z < 2 ^ 63 := by
    by_contra c; exact absurd ((val_word_sign z fz).2.1 (not_lt.1 c)) (not_le.2 hp)
  have hfin := (fin_iff_word64 z).1 fz
  have E0 : 1 ≤ ExecFloat.Binary.toNatBits z / 2 ^ 52 := by
    by_contra c
    have := abs_lt_of_word fz (T := 1) le_rfl (by omega)
    rw [abs_of_pos hp] at this
    have h2 : (2 : ℝ) ^ (((1 : ℕ) : ℤ) - 1023) ≤ 1 := by
      rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, h2, h0]
  have E2 : ExecFloat.Binary.toNatBits z / 2 ^ 52 ≤ 1152 := by
    by_contra c
    have := (le_abs_of_word fz (T := 1153) (by norm_num) (by omega)).1
    rw [abs_of_pos hp, show (((1153 : ℕ) : ℤ) - 1023) = ((130 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
    have h2 : (2 : ℝ) ^ 130 = 2 * 2 ^ 129 := by norm_num
    linarith only [this, h1, h2, show (0 : ℝ) < 2 ^ 129 by positivity]
  have E1 : 1026 ≤ ExecFloat.Binary.toNatBits z / 2 ^ 52 := by
    by_contra c
    have := abs_lt_of_word fz (T := 1026) (by norm_num) (by omega)
    rw [abs_of_pos hp, show (((1026 : ℕ) : ℤ) - 1023) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
    linarith only [this, h0]
  have vz := val_of_word z fz (by omega)
  rw [ite_eq_right (by omega), one_mul] at vz
  obtain ⟨fM, vM⟩ := mant hw
  set w := ExecFloat.Binary.toNatBits z
  have vE : ((BitVec.ofNat 64 w) >>> 52).toNat = w / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]
  have vj : (((BitVec.ofNat 64 w) >>> 45).setWidth 32 &&& 127#32).toNat = w / 2 ^ 45 % 128 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftRight_eq_div_pow, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hF := cpWordsOK_spec Mathri.Asinh.F32.CR.CellPoly.Inst.asinhf_words
  have hj : w / 2 ^ 45 % 128 < 128 := Nat.mod_lt _ (by norm_num)
  obtain ⟨fI, fH, -, E⟩ := hF.tab _ hj
  obtain ⟨fL, hL⟩ := Mathri.Log.ln2w_spec
  have hl2 := Mathri.Real.log2_lt
  have hl0 := Mathri.Real.log2_pos
  have f1 : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
    have := of_decodes (w := w1) (q := 1) (by decide +kernel); push_cast at this; exact this
  have f23 : Fin64 (d64 w1023) ∧ val (d64 w1023) = 1023 := by
    have := of_decodes (w := w1023) (q := 1023) (by decide +kernel); push_cast at this; exact this
  unfold lnM
  dsimp only
  rw [vj, hF.lenIT, hF.lenLH, Nat.mod_eq_of_lt hj]
  -- the parts of `z`
  have hFj : w % 2 ^ 52 = 2 ^ 45 * (w / 2 ^ 45 % 128) + w % 2 ^ 45 := by omega
  have hlo : w % 2 ^ 45 < 2 ^ 45 := Nat.mod_lt _ (by positivity)
  set j := w / 2 ^ 45 % 128
  set F := w % 2 ^ 52
  set e := w / 2 ^ 52 with he
  set it := val (ExecFloat.Binary.ofNatBits (lgW.IT.getD j 0).toNat : Binary64)
  set lh := val (ExecFloat.Binary.ofNatBits (lgW.LH.getD j 0).toNat : Binary64)
  set ll := val (ExecFloat.Binary.ofNatBits (lgW.LL.getD j 0).toNat : Binary64) with hlld
  set M : ℝ := 1 + (F : ℕ) / 2 ^ 52 with hM
  set t : ℝ := 1 + (j : ℕ) / 128 with ht
  have ht0 : 1 ≤ t := by rw [ht]; linarith only [show (0 : ℝ) ≤ (j : ℕ) / 128 by positivity]
  have ht2 : t ≤ 2 := by
    have : ((j : ℕ) : ℝ) ≤ 128 := by exact_mod_cast hj.le
    rw [ht]; linarith only [this]
  have hMt : M = t + (w % 2 ^ 45 : ℕ) / 2 ^ 52 := by
    rw [hM, ht, hFj]; push_cast; ring
  have hlo' : ((w % 2 ^ 45 : ℕ) : ℝ) ≤ 2 ^ 45 := by exact_mod_cast hlo.le
  have hlo0 : (0 : ℝ) ≤ (w % 2 ^ 45 : ℕ) := Nat.cast_nonneg _
  generalize ((w % 2 ^ 45 : ℕ) : ℝ) = lo at hMt hlo' hlo0
  set ρ : ℝ := lo / 2 ^ 52 / t with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 ^ 7 := by
    rw [hρ, div_le_iff₀ (by linarith only [ht0])]
    norm_num at hlo' ⊢; linarith only [hlo', ht0]
  have hMρ : M = t * (1 + ρ) := by rw [hMt, hρ]; field_simp
  have hk : (val z : ℝ) = M * 2 ^ (e - 1023) := by
    rw [vz, show w / 2 ^ 52 % 2048 = e by omega, hM,
      show ((e : ℕ) : ℤ) - 1075 = ((e - 1023 : ℕ) : ℤ) - 52 by omega, zpow_sub₀ (by norm_num), zpow_natCast,
      show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_cast]
    push_cast; field_simp; norm_num
  set k := e - 1023 with hkd
  have hk1 : k ≤ 129 := by omega
  have hk1' : (k : ℝ) ≤ 129 := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hlog : Real.log (val z) = k * Real.log 2 + Real.log t + Real.log (1 + ρ) := by
    rw [hk, hMρ, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  -- `r`
  have hitE := E.itE
  have hprod : |M * it - (1 + ρ)| ≤ 1 / 2 ^ 52 := by
    rw [hMρ, show t * (1 + ρ) * it - (1 + ρ) = (1 + ρ) * (t * it - 1) by ring, abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul (show 1 + ρ ≤ 2 by norm_num at hρ1; linarith only [hρ1]) hitE (abs_nonneg _) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have hp1 := abs_le.1 hprod
  have hρ7 : ρ ≤ 1 / 128 := by norm_num at hρ1; exact hρ1
  obtain ⟨fp, ep, -⟩ := mulS m fM fI (S := 102 / 100) (by
    rw [vM]; change |M * it| ≤ _
    rw [abs_le]; norm_num at hp1; constructor <;> linarith only [hp1.1, hp1.2, hρ0, hρ7]) (by norm_num)
  rw [vM] at ep
  have ep' : |val (mul64M m (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 w &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat))
      (ExecFloat.Binary.ofNatBits (lgW.IT.getD j 0).toNat)) - (1 + ρ)| ≤ 21 / 10 / 2 ^ 52 := by
    have := abs_add_le (val (mul64M m (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 w &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat))
      (ExecFloat.Binary.ofNatBits (lgW.IT.getD j 0).toNat)) - M * it) (M * it - (1 + ρ))
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add ep hprod).trans ?_)
    norm_num
  set p := mul64M m (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 w &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat))
      (ExecFloat.Binary.ofNatBits (lgW.IT.getD j 0).toNat)
  have hp2 := abs_le.1 ep'
  obtain ⟨fr, er, -⟩ := subS m fp f1.1 (S := 1 / 100) (by
    rw [f1.2]; change |val p - 1| ≤ _
    rw [abs_le]; norm_num at hp2; constructor <;> linarith only [hp2.1, hp2.2, hρ0, hρ7]) (by norm_num)
  rw [f1.2] at er
  have er' : |val (sub64M m p (d64 w1)) - ρ| ≤ 1 / 2 ^ 51 * (109 / 100) := by
    have := abs_add_le (val (sub64M m p (d64 w1)) - (val p - 1)) (val p - (1 + ρ))
    rw [show val (sub64M m p (d64 w1)) - (val p - 1) + (val p - (1 + ρ)) = val (sub64M m p (d64 w1)) - ρ by ring] at this
    refine this.trans ((add_le_add er ep').trans ?_)
    norm_num
  set r := sub64M m p (d64 w1)
  obtain ⟨fl, el⟩ := lOps_spec m fr (R := ρ) (by rwa [abs_of_nonneg hρ0]) (er'.trans (by norm_num))
  have hT := taylor hρ0 hρ1
  have hlg0 : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith only [hρ0])
  have hlg1 : Real.log (1 + ρ) ≤ 1 / 128 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ρ by linarith only [hρ0]); linarith only [this, hρ7]
  set l := (SL.runM m lOps [r]).getD 0 (SL.word 0)
  -- `k`
  obtain ⟨fc, vc⟩ := cvt64M_small m (a := (BitVec.ofNat 64 w) >>> 52) (by rw [vE]; omega)
  rw [vE] at vc
  have ek : (e : ℝ) - 1023 = k := by rw [hkd, Nat.cast_sub (by omega)]; norm_num
  obtain ⟨fd, vd⟩ := subM_spec m fc f23.1 (by
    rw [vc, f23.2, ek, abs_of_nonneg hk0]; exact hk1'.trans (by norm_num))
  rw [vc, f23.2, ek, roundAtM_of_onGrid m (by
    have := onGrid_int (k : ℤ) (by rw [abs_of_nonneg (by positivity)]; omega)
    exact_mod_cast this)] at vd
  have vd' : val (sub64M m (cvt64M m (BitVec.ofNat 64 w >>> 52)) (d64 w1023)) = k := vd
  set kd := sub64M m (cvt64M m (BitVec.ofNat 64 w >>> 52)) (d64 w1023)
  have hL' : |val (d64 wLn2) - Real.log 2| ≤ 1 / 2 ^ 54 := hL
  have hLb := abs_le.1 hL'
  set L := val (d64 wLn2) with hLd
  have hL1 : L ≤ 7 / 10 := by norm_num at hLb; linarith only [hLb.2, hl2]
  have hL0 : 0 ≤ L := by
    have := Mathri.Real.log2_gt; norm_num at hLb; linarith only [hLb.1, this]
  have hkL : k * L ≤ 129 * (7 / 10) := mul_le_mul hk1' hL1 hL0 (by norm_num)
  have hkL0 : 0 ≤ k * L := mul_nonneg hk0 hL0
  have hlh := abs_le.1 E.lhB
  obtain ⟨fa, ea, -⟩ := mulS m fd (show Fin64 (d64 wLn2) from fL) (S := 100) (by
    rw [vd', abs_of_nonneg hkL0]; linarith only [hkL]) (by norm_num)
  rw [vd'] at ea
  have ea' : |val (mul64M m kd (d64 wLn2)) - k * L| ≤ 101 / 2 ^ 52 := ea.trans (by norm_num)
  set a := mul64M m kd (d64 wLn2)
  have ha := abs_le.1 (ea'.trans (by norm_num : (101 : ℝ) / 2 ^ 52 ≤ 1))
  obtain ⟨fb, eb, -⟩ := addS m fa fH (S := 103) (by
    change |val a + lh| ≤ 103
    rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hlh.1, hlh.2, hkL, hkL0]) (by norm_num)
  have eb' : |val (add64M m a (ExecFloat.Binary.ofNatBits (lgW.LH.getD j 0).toNat)) - (val a + lh)| ≤ 104 / 2 ^ 52 := eb.trans (by norm_num)
  set b := add64M m a (ExecFloat.Binary.ofNatBits (lgW.LH.getD j 0).toNat)
  have hb := abs_le.1 (eb'.trans (by norm_num : (104 : ℝ) / 2 ^ 52 ≤ 1))
  have hl := abs_le.1 (el.trans (by norm_num : (1 : ℝ) / 2 ^ 49 ≤ 1 / 4))
  have hT' := abs_le.1 (hT.trans (by norm_num : (1 : ℝ) / 2 ^ 41 + 1 / 2 ^ 46 ≤ 1 / 4))
  obtain ⟨fy, ey, -⟩ := addS m fb fl (S := 105) (by
    rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hlh.1, hlh.2, hkL, hkL0, hb.1, hb.2, hl.1, hl.2, hT'.1, hT'.2, hlg0, hlg1])
    (by norm_num)
  have ey' : |val (add64M m b l) - (val b + val l)| ≤ 106 / 2 ^ 52 := ey.trans (by norm_num)
  refine ⟨fy, ?_⟩
  rw [hlog]
  have hkl : |(k : ℝ) * L - k * Real.log 2| ≤ 129 / 2 ^ 54 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hk0]
    exact (mul_le_mul hk1' hL' (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hEl := abs_le.1 E.logE
  have hll := abs_le.1 E.llB
  exact last_real ey' eb' ea' hkl el hT hEl hll

end Mathri.Special.Digamma.F32.Fast
