/-
**The binary64 `expm1_in` keeps its promise** (`em64InFG_spec`, axiom `Mathri.TMD.expm1_in_tmd`),
around any kernel of `exp` that keeps `Mathri.Exp.EfKerGood`, any Horner scheme and product error
of `p0` (`HorGood`, `LoGood`), and the truncating accurate paths of `Mathri.Expm1.F64.IN.LinAcc`.

On a finite `x`:
* `|x| < 2^-54`: `x = RN(e^x - 1)` and `e^x - 1 > x` unless `x = 0`, so `endsSF(x, |x|)` gives `[x, x]`
  at `±0` and `[x, next above]` elsewhere (`em_tiny_encl`);
* otherwise a strict truncation `z` of `e^x - 1` (`emInZ_trunc`), and `endsSF(z, z)`
  (`Mathri.F64.enclX_trunc`): the fast paths' steps past the test (`emPolyStep_trunc`,
  `emExpStep_trunc`), else the accurate path of the range and sign; the largest finite binary64
  from `0x1.62e42fefa39fp9` up, where `e^x - 1 ≥ 2^1024`; `-1 + 2^-53` from `-0x1.2b708872320e2p+5`
  down, where `-1 < e^x - 1 < -1 + 2^-53`.
-/
module

public import Mathri.Expm1.F64.P0.Spec
public import Mathri.Expm1.F64.IN.Fn
public import Mathri.Expm1.F64.IN.AccPath
import Mathri.Expm1.F64.IN.Poly
import Mathri.Expm1.F64.IN.Exp
import Mathri.Sinh.F64.IN.Big
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.EndsX
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (inf64 ninf64)

set_option exponentiation.threshold 2000

private theorem mask_toNat (a : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits a % 2 ^ 63 := by
  rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]

private theorem wordOf_toNat (x : Binary64) : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)

/-! ## `|x| < 2^-54` -/

set_option maxRecDepth 10000 in
/-- **Below `2^-54`**: `endsSF(x, |x|)` encloses `e^x - 1` strictly. -/
theorem em_tiny_encl {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 54) :
    EnclX (endsSF x (wordOf x &&& 0x7fffffffffffffff#64)).1
      (endsSF x (wordOf x &&& 0x7fffffffffffffff#64)).2 (Real.exp (val x) - 1) := by
  set e := wordOf x &&& 0x7fffffffffffffff#64 with hed
  have he : e.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := mask_toNat x
  have hee : e &&& 0x7fffffffffffffff#64 = e := by rw [hed, BitVec.and_assoc, BitVec.and_self]
  have hs := val_word_sign x hx
  by_cases h0 : val x = 0
  · have hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hc; exact hs.2.2.1 hc h0
    have e0 : e = 0#64 := BitVec.eq_of_toNat_eq (by rw [he, hw0]; rfl)
    rw [endsSF_zero_mag x (by rw [hee, e0]; rfl), h0, Real.exp_zero, sub_self, ← h0]
    exact enclX_self hx
  · have hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun hc => h0 (hs.2.2.2 hc)
    have hr : 0 < Real.exp (val x) - 1 - val x := by
      have := Real.add_one_lt_exp h0; linarith only [this]
    refine enclX_ends (endsOK_of_near hx h0 (nearest_of_rn (roundAt_expm1_tiny hx h).symm)
      (by rw [sub_self, abs_zero, abs_of_pos hr]; exact hr) ⟨fun hz => ?_, fun _ _ => hr, fun _ hn => ?_⟩)
    · rw [hee] at hz
      exact absurd (by rw [← he, hz]; rfl) hw0
    · exfalso; apply hn
      rw [BitVec.lt_def, he]
      exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)

/-! ## The truncation -/

private theorem c_poly : wPolyE.toNat = 0x3fb0000000000000 := rfl
private theorem c_hi : wHiE.toNat = 0x40862e42fefa39f0 := rfl
private theorem c_loAbs : wLoAbsE.toNat = 0x4042b708872320e2 := rfl
private theorem c_s : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl

/-- `e^x - 1 ≥ 2^1024` from `0x1.62e42fefa39fp9` up. -/
private theorem em_big {v : ℝ} (h : 6243314768165360 / 2 ^ 43 ≤ v) : 2 ^ 1024 ≤ Real.exp v - 1 := by
  have hl := Mathri.Real.ln2_mem.2
  have h1 : 1024 * Real.log 2 + 1 / 2 ^ 44 ≤ v := by
    have : (1024 * Mathri.Real.ln2Hi + 1 / 2 ^ 44 : ℚ) ≤ 6243314768165360 / 2 ^ 43 := by
      unfold Mathri.Real.ln2Hi; norm_num
    have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this
    linarith only [this, hl, h]
  have e1 : Real.exp (1024 * Real.log 2) = 2 ^ 1024 := by
    rw [show (1024 : ℝ) * Real.log 2 = Real.log (2 ^ 1024) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have e2 : Real.exp v ≥ Real.exp (1024 * Real.log 2) * (1 + 1 / 2 ^ 44) := by
    have := Real.add_one_le_exp (v - 1024 * Real.log 2)
    have h3 : Real.exp v = Real.exp (1024 * Real.log 2) * Real.exp (v - 1024 * Real.log 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith only [this, h1]) (Real.exp_pos _).le
  rw [e1] at e2
  linarith only [e2]

set_option maxRecDepth 10000 in
/-- `-1 + 2^-53` truncates `e^x - 1` from `-0x1.2b708872320e2p+5` down. -/
private theorem em_lo_trunc {v : ℝ} (h : v ≤ -emLoT) :
    TruncOK (d64 wM1Z) (Real.exp v - 1) := by
  have hadj : adjW 0xbff0000000000000 0xbfefffffffffffff = true := by decide
  have o1 := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  have o2 := of_decodes (w := 0xbfefffffffffffff) (q := -(1 - 1 / 2 ^ 53)) (by decide +kernel)
  have t := truncOK_of_adjW hadj (v := Real.exp v - 1) (by
      rw [o1.2]; have := Real.exp_pos v; push_cast; linarith only [this])
    (by rw [o2.2]; have := exp_lt_lo h; push_cast; linarith only [this])
  exact t

set_option maxRecDepth 100000 in
/-- **The truncation on a finite `x` from `2^-54` up in magnitude.** -/
theorem emInZ_trunc (poly ex : Binary64 → Binary64)
    (hpoly : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 54 ≤ |val x| → |val x| < 1 / 16 →
      TruncOK (poly x) (Real.exp (val x) - 1))
    (hex : ∀ x : Binary64, Fin64 x → 1 / 16 ≤ |val x| → -emLoT < val x →
      val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 → TruncOK (ex x) (Real.exp (val x) - 1))
    {x : Binary64} (hx : Fin64 x) (ht : 1 / 2 ^ 54 ≤ |val x|) :
    TruncOK (emInZ poly ex x) (Real.exp (val x) - 1) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  have hL := Mathri.Real.log2_pos
  unfold emInZ
  simp only [wordOf_toNat, mask_toNat, c_poly, c_hi, c_loAbs, c_s, or_flag_pos]
  set W := ExecFloat.Binary.toNatBits x
  by_cases h2 : W % 2 ^ 63 < 0x3fb0000000000000
  · have := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 h2
    rw [wordAbs_emPoly] at this
    simp only [h2, ite_true]; exact hpoly x hx ht this
  have hp := word_ge hx (c := 0x3fb0000000000000) (by norm_num) h2
  rw [wordAbs_emPoly] at hp
  simp only [h2, ite_false]
  have h0 : 2 ^ 52 ≤ W % 2 ^ 63 := by omega
  by_cases hor : W % 2 ^ 63 < 0x4042b708872320e2 ∨ W < 0x40862e42fefa39f0
  · simp only [hor, ite_true]
    by_cases hposW : W < 2 ^ 63
    · have hpos := (sign_word hx h0).1 hposW
      have hWlt : W < 0x40862e42fefa39f0 := by
        rcases hor with ha | hlt
        · have : W = W % 2 ^ 63 := (Nat.mod_eq_of_lt hposW).symm; omega
        · exact hlt
      have hb := Mathri.Exp.word_le hx (c := 0x40862e42fefa39ef) (by norm_num) (by omega)
      rw [Mathri.Exp.wordAbs_hiE', abs_of_pos hpos] at hb
      refine hex x hx hp (by linarith only [hpos, show (0 : ℝ) < emLoT by unfold emLoT; norm_num]) ?_
      linarith only [hb, Mathri.Exp.hiE_le]
    · have hneg := (sign_word hx h0).2 (by omega)
      have halt : W % 2 ^ 63 < 0x4042b708872320e2 := by
        rcases hor with ha | hlt
        · exact ha
        · omega
      have hb := (word_cmp hx (c := 0x4042b708872320e2) (by norm_num)).1 halt
      rw [wordAbs_emLo, abs_of_neg hneg] at hb
      exact hex x hx hp (by linarith only [hb]) (by nlinarith only [hneg, hL])
  simp only [hor, ite_false]
  push Not at hor
  by_cases h4 : W < 2 ^ 63
  · simp only [h4, ite_true]
    have hpos := (sign_word hx h0).1 h4
    have hb := word_ge hx (c := 0x40862e42fefa39f0) (by norm_num) (by omega)
    rw [Mathri.Exp.wordAbs_hiE, abs_of_pos hpos] at hb
    exact Mathri.Sinh.maxF_truncOK (em_big hb)
  · simp only [h4, ite_false]
    have hneg := (sign_word hx h0).2 (by omega)
    have hb := word_ge hx (c := 0x4042b708872320e2) (by norm_num) (by omega)
    rw [wordAbs_emLo, abs_of_neg hneg] at hb
    exact em_lo_trunc (by linarith only [hb])

/-! ## The whole function -/

set_option maxRecDepth 100000 in
/-- **The shell**: the enclosure on finite inputs from the two truncations, and the special
inputs. -/
theorem emInG_spec (poly ex : Binary64 → Binary64)
    (hpoly : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 54 ≤ |val x| → |val x| < 1 / 16 →
      TruncOK (poly x) (Real.exp (val x) - 1))
    (hex : ∀ x : Binary64, Fin64 x → 1 / 16 ≤ |val x| → -emLoT < val x →
      val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 → TruncOK (ex x) (Real.exp (val x) - 1)) :
    Expm1Spec64In (emInG poly ex) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · have hf := sp64_fin_lt hx
    unfold emInG
    have c1 : ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
      rw [mask_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]; exact hf
    simp only [c1, ite_true]
    split_ifs with h1
    · rw [mask_toNat, show wTinyE.toNat = 0x3c90000000000000 from rfl] at h1
      have := (word_cmp hx (c := 0x3c90000000000000) (by norm_num)).1 h1
      rw [wordAbs_emTiny] at this
      exact em_tiny_encl hx this
    · rw [mask_toNat, show wTinyE.toNat = 0x3c90000000000000 from rfl] at h1
      have ht := word_ge hx (c := 0x3c90000000000000) (by norm_num) h1
      rw [wordAbs_emTiny] at ht
      exact enclX_trunc (emInZ_trunc poly ex hpoly hex hx ht)
  · have hn := sp64_nan_word hx
    unfold emInG
    have c1 : ¬ ((wordOf x) &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
      rw [mask_toNat, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
    have c2 : ¬ wordOf x = 0xfff0000000000000#64 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [wordOf_toNat, show (0xfff0000000000000#64).toNat = 2 ^ 63 + 0x7ff0000000000000 from rfl] at this
      omega
    simp only [c1, c2, ite_false]
    exact ⟨hx, hx⟩
  · unfold emInG inf64; simp +decide only [ite_false]
  · unfold emInG ninf64 mone64; simp +decide only [ite_true, ite_false]

/-- The sign of `x` from its word, for `|x| ≥ 1/16`. -/
private theorem em_word_sign {x : Binary64} (hx : Fin64 x) (ha : 1 / 16 ≤ |val x|) :
    ((wordOf x).toNat < (0x8000000000000000#64).toNat → 1 / 16 ≤ val x) ∧
      (¬ (wordOf x).toNat < (0x8000000000000000#64).toNat → val x ≤ -(1 / 16)) := by
  obtain ⟨hn, -⟩ := Mathri.Atan.arc_word hx (by linarith only [ha])
  have hv := sp64_val_sign hx hn
  have hp := wordAbs_pos (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  rw [wordOf_toNat, c_s]
  constructor
  · intro h
    rw [ite_eq_left h, one_mul] at hv
    rw [hv] at ha ⊢; rwa [abs_of_pos hp] at ha
  · intro h
    rw [ite_eq_right h, neg_one_mul] at hv
    rw [hv] at ha ⊢; rw [abs_neg, abs_of_pos hp] at ha; linarith only [ha]

set_option maxRecDepth 100000 in
/-- **`expm1_in` keeps its promise**, around any kernel of `exp`, Horner scheme and product error
that keep theirs. -/
theorem em64InFG_spec {ker : Mathri.Exp2.Ker64} {hor : Binary64 → Binary64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64} (hK : Mathri.Exp.EfKerGood ker)
    (hH : HorGood hor) (hL : LoGood lo) {I : ℕ} (hI : AE64Inst I) {D : A64Data}
    (hD : A64DataOK D = true) (hLn : A64LinOK D = true) :
    Expm1Spec64In (em64InF ker hor lo emAccSZF (emAccPZF I D) (emAccNZF I D)) := by
  refine emInG_spec _ _ (fun x hx h0 h1 => ?_) (fun x hx ha hlo hhi => ?_)
  · unfold emPolyZ emZS
    simp only [mask_toNat]
    split_ifs with ht
    · exact emPolyStep_trunc hH hL hx h0 h1 ht
    · exact emAccSZ_trunc hx h0 h1
  · have hlo' : -1075 * Real.log 2 < val x := by
      have : emLoT < 1075 * Real.log 2 := by
        have := Real.log_two_gt_d9; unfold emLoT; norm_num; linarith only [this]
      linarith only [this, hlo]
    have hhi' : val x < 1024 * Real.log 2 := by
      have := Mathri.Real.log2_pos; nlinarith only [hhi, this]
    have hok := emExpP_spec hx (hK x hx hlo' hhi') ha hlo hhi
    unfold emExpZ emZS
    simp only [mask_toNat]
    split_ifs with ht h
    · exact emExpStep_trunc hok ht
    · exact emAccPZPath_trunc hI hD hLn hx ((em_word_sign hx ha).1 h) hhi
    · exact emAccNZPath_trunc hI hD hLn hx ((em_word_sign hx ha).2 h) hlo

/-- **`expm1_in` as a program**, with FMA, around a kernel program of `exp`. -/
theorem em64InFn_spec {kerIR : Mathri.Exp2.Ker64IR} {ker : Mathri.Exp2.Ker64}
    (hk : Mathri.Exp2.Ker64IR.Eval kerIR ker) (hK : Mathri.Exp.EfKerGood ker) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Expm1Spec64In (em64InFn kerIR (fun {_} => emEstIR) (fun {_} => fmaLoIR) emAccSZCall
      (emAccPZCall I D) (emAccNZCall I D) name).run := by
  rw [show (em64InFn kerIR (fun {_} => emEstIR) (fun {_} => fmaLoIR) emAccSZCall
      (emAccPZCall I D) (emAccNZCall I D) name).run =
      em64InF ker emEst fmaLo emAccSZF (emAccPZF I D) (emAccNZF I D) from
    funext (em64InFn_run hk (fun x ρ => emEstIR_eval _ x ρ)
      (fun x hx x2h ρ => fmaLoIR_eval x hx x2h ρ) emAccSZCall_ir (emAccPZCall_ir I D)
      (emAccNZCall_ir I D) name)]
  exact em64InFG_spec hK emEst_good fmaLo_good hI hD hLn

/-- **`expm1_in` without FMA as a program**, around a kernel program of `exp`. -/
theorem em64nInFn_spec {kerIR : Mathri.Exp2.Ker64IR} {ker : Mathri.Exp2.Ker64}
    (hk : Mathri.Exp2.Ker64IR.Eval kerIR ker) (hK : Mathri.Exp.EfKerGood ker) {I : ℕ} (hI : AE64Inst I)
    {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true) (name : String) :
    Expm1Spec64In (em64InFn kerIR (fun {_} => emEstNIR) (fun {_} => dkLoIR) emAccSZCall
      (emAccPZCall I D) (emAccNZCall I D) name).run := by
  rw [show (em64InFn kerIR (fun {_} => emEstNIR) (fun {_} => dkLoIR) emAccSZCall
      (emAccPZCall I D) (emAccNZCall I D) name).run =
      em64InF ker emEstN dkP emAccSZF (emAccPZF I D) (emAccNZF I D) from
    funext (em64InFn_run hk (fun x ρ => emEstNIR_eval _ x ρ)
      (fun x hx x2h ρ => dkLoIR_eval x hx x2h ρ) emAccSZCall_ir (emAccPZCall_ir I D)
      (emAccNZCall_ir I D) name)]
  exact em64InFG_spec hK emEstN_good dkLo_good hI hD hLn

end Mathri.Expm1
