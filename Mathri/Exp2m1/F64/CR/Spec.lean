/-
**`cr` of the binary64 `2^x - 1` is correctly rounded** (`crF64_spec`, axiom `Mathri.TMD.exp2m1_tmd`),
around any kernel of `exp2` that keeps `Mathri.Exp2.E64KerGood`, any Horner scheme and product
error of `expm1`'s `p0` (`HorGood`, `LoGood`), the accurate paths of `Mathri.Exp2m1.F64.CR.LinIR` on
`exp2`'s data, and a tiny accurate path that keeps `TinyGood`.

The shell: `±0` is itself; `0 < |x| < 2^-53` the tiny path; `2^-53 ≤ |x| < 23/256` the small path
(Ziv's test, then the series); the integers `1 ≤ x ≤ 54`, `-53 ≤ x ≤ -1` are one rounded
subtraction; the rest up to `1024` and down to `-54` the exp path (Ziv's test, then `expm1`'s accurate
differences); `-1` below.
-/
module

public import Mathri.Exp2m1.F64.CR.AccPath
public import Mathri.Exp2m1.F64.CR.Small
public import Mathri.Exp2m1.F64.CR.ExpRes
public import Mathri.Exp2m1.F64.CR.Int
public import Mathri.Exp2m1.Spec
public import Mathri.Exp2.F64.Spec
public import Mathri.Expm1.F64.P0.Spec
import Mathri.Exp2m1.F64.Spec
import Mathri.Expm1.F64.Tiny
import Mathri.Sin.F64.CR.Tiny
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.IR Mathri.Exp2 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the tiny accurate path must keep: `RN(2^x - 1)` on `0 < |x| < 2^-53`. -/
def TinyGood (accT : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → val x ≠ 0 → |val x| < 1 / 2 ^ 53 →
    Fin64 (accT (wordOf x)) ∧ val (accT (wordOf x)) = Model.roundAt fmt ((2 : ℝ) ^ val x - 1)

/-- **`RN(2^X - 1) = -1`** from `-54` down. -/
theorem roundAt_e2_lo {X : ℝ} (h : X ≤ -54) : Model.roundAt fmt ((2 : ℝ) ^ X - 1) = -1 := by
  have h0 := Mathri.Real.two_rpow_pos X
  have he : (2 : ℝ) ^ X ≤ 1 / 2 ^ 54 := by
    have := Mathri.Real.two_rpow_le h
    rwa [show (2 : ℝ) ^ (-54 : ℝ) = 1 / 2 ^ 54 by rw [Real.rpow_neg (by norm_num)]; norm_num] at this
  have hg : OnGrid (-1 : ℝ) := onGrid_neg onGrid_one
  have hr := round_nearest hg ((2 : ℝ) ^ X - 1)
  have e1 : |(-1 : ℝ) - ((2 : ℝ) ^ X - 1)| = (2 : ℝ) ^ X := by
    rw [show (-1 : ℝ) - ((2 : ℝ) ^ X - 1) = -(2 : ℝ) ^ X by ring, abs_neg, abs_of_pos h0]
  rw [e1] at hr
  have hb := abs_le.1 hr
  -- the tie `-1 + 2^-54` rounds to the even `-1`
  rcases lt_or_eq_of_le he with he' | he'
  · refine Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hg (-1) ?_ (by norm_num) ?_
    · rw [abs_of_neg (by linarith only [hb.2, he'])]; norm_num; linarith only [hb.2, he']
    · rw [abs_lt]; norm_num; constructor <;> linarith only [hb.1, hb.2, he']
  · rw [he']
    have hab : (ExecFloat.Binary.ofNatBits (969 * 2 ^ 52) : Binary64) - d64 wOne64 = mone64 := by
      decide +kernel
    obtain ⟨-, va⟩ := pow_word (n := 969) (by norm_num) (by norm_num)
    obtain ⟨-, vO⟩ := pow_word (n := 1023) (by norm_num) (by norm_num)
    obtain ⟨fm, vm⟩ := mone64_spec
    have := sub_val (a := (ExecFloat.Binary.ofNatBits (969 * 2 ^ 52) : Binary64)) (b := d64 wOne64)
      (by rw [hab]; exact fm)
    rw [hab, vm, va, show d64 wOne64 = ExecFloat.Binary.ofNatBits (1023 * 2 ^ 52) from rfl, vO] at this
    rw [this]; norm_num

private theorem c53 : wT53.toNat = 970 * 2 ^ 52 := rfl
private theorem cSm : wSm.toNat = 0x3fb7000000000000 := rfl
private theorem cN54 : wN54.toNat = 2 ^ 63 + 0x404b000000000000 := rfl
private theorem c1 : (1#64).toNat = 1 := rfl
private theorem a53 : wordAbs (970 * 2 ^ 52) = 1 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem aSm : wordAbs 0x3fb7000000000000 = 23 / 256 := by unfold wordAbs; norm_num
private theorem a54' : wordAbs 0x404b000000000000 = 54 := by unfold wordAbs; norm_num

/-- `54` has one word: the exp path, past `intOK`, never sees it. -/
theorem ne54 {x : Binary64} (hx : Fin64 x) (h : intOK (wordOf x) = false) : val x ≠ 54 := by
  intro h54
  have hw := toNatBits_lt64 x
  obtain ⟨-, sN, -, -⟩ := val_word_sign x hx
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc; have := sN (by omega); linarith only [this, h54]
  obtain ⟨c1', c2', c3'⟩ := word_cmp hx (c := 0x404b000000000000) (by norm_num)
  rw [a54', h54, abs_of_pos (by norm_num)] at *
  have hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x404b000000000000 := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x404b000000000000 with hl | he | hg
    · have := c1' hl; norm_num at this
    · exact he
    · have := c3' hg; norm_num at this
  have hW : wordOf x = 0x404b000000000000#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [word64_toNat]; rw [Nat.mod_eq_of_lt hp] at hA; rw [hA]; rfl
  rw [hW, intOK_54] at h
  exact Bool.false_ne_true h.symm

set_option maxRecDepth 100000 in
/-- **The shell on finite inputs below `1024`.** -/
theorem crF64_fin {ker : Ker64} (hK : E64KerGood ker) {hor : Binary64 → Binary64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64} (hH : HorGood hor) (hL : LoGood lo)
    {accT : BitVec 64 → Binary64} (hT : TinyGood accT) {D : A64Data} (hD : A64DataOK D = true)
    (hLn : A64LinOK D = true) {x : Binary64} (hx : Fin64 x) (hhi : val x < 1024) :
    Fin64 (crF64 ker hor lo accT accSF (accPF D) (accNF D) x) ∧
      val (crF64 ker hor lo accT accSF (accPF D) (accNF D) x) =
        Model.roundAt fmt ((2 : ℝ) ^ val x - 1) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  obtain ⟨-, -, sNZ, sZ⟩ := val_word_sign x hx
  unfold crF64 crG
  simp only [word64_toNat, word64_abs_toNat, c53, cSm, c_hi, c_sign, c_inf, cN54, c1]
  by_cases h53 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52
  · have hlt := (word_cmp hx (c := 970 * 2 ^ 52) (by norm_num)).1 h53
    rw [a53] at hlt
    simp only [h53, ite_true]
    by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1
    · simp only [h0, ite_true]
      have hv : val x = 0 := sZ (by omega)
      refine ⟨hx, ?_⟩
      rw [hv, Real.rpow_zero, sub_self, ← hv]; exact (roundAt_of_onGrid (onGrid_val hx)).symm
    · simp only [h0, ite_false]
      exact hT x hx (sNZ (by omega)) hlt
  · have hge := word_ge hx (c := 970 * 2 ^ 52) (by norm_num) h53
    rw [a53] at hge
    simp only [h53, ite_false]
    by_cases hS : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb7000000000000
    · have hlt := (word_cmp hx (c := 0x3fb7000000000000) (by norm_num)).1 hS
      rw [aSm] at hlt
      simp only [hS, ite_true]
      rcases smCRF_spec (acc := accSF) hH hL hx hge hlt with e | r
      · rw [e]; exact e2AccSPath_spec hx hge hlt
      · exact r
    · have ha := word_ge hx (c := 0x3fb7000000000000) (by norm_num) hS
      rw [aSm] at ha
      have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      have htiny : 1 / 2 ^ 56 ≤ |val x| := le_trans (by norm_num) ha
      simp only [hS, ite_false]
      by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · have xpos := (sign_word hx h0).1 hp
        have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
          Nat.mod_eq_of_lt hp
        rw [abs_of_pos xpos] at ha
        have hhiw : ExecFloat.Binary.toNatBits x < 1033 * 2 ^ 52 := by
          by_contra hc
          have := word_ge hx (c := 1033 * 2 ^ 52) (by norm_num) (by omega)
          rw [wordAbs_hi, abs_of_pos xpos] at this
          linarith only [this, hhi]
        simp only [hhiw, ite_true]
        unfold exI
        cases hi : intOK (wordOf x)
        · simp only [Bool.false_eq_true, ite_false]
          have hK' := hK x hx (by linarith only [xpos]) hhi htiny
          rcases e2ExpCRF_spec (accP := accPF D) (accN := accNF D) hx hK'
            (by rw [abs_of_pos xpos]; exact ha) (by linarith only [xpos]) (f64_lt_1024 hx hhi) with e | r
          · rw [e, word64_toNat, c_sign, ite_eq_left hp]
            exact e2AccPPath_spec hD hLn hx ha (f64_lt_1024 hx hhi) (ne54 hx hi)
          · exact r
        · simp only [ite_true]; exact intV_spec hx hi
      · have xneg := (sign_word hx h0).2 (by omega)
        rw [abs_of_neg xneg] at ha
        have hn1 : ¬ ExecFloat.Binary.toNatBits x < 1033 * 2 ^ 52 := by omega
        simp only [hn1, hp, ite_false]
        by_cases h54 : ExecFloat.Binary.toNatBits x < 2 ^ 63 + 0x404b000000000000
        · have := (word_cmp hx (c := 0x404b000000000000) (by norm_num)).1 (by omega)
          rw [a54', abs_of_neg xneg] at this
          simp only [h54, ite_true]
          unfold exI
          cases hi : intOK (wordOf x)
          · simp only [Bool.false_eq_true, ite_false]
            have hK' := hK x hx (by linarith only [this]) hhi htiny
            rcases e2ExpCRF_spec (accP := accPF D) (accN := accNF D) hx hK'
              (by rw [abs_of_neg xneg]; linarith only [ha]) (by linarith only [this])
              (by linarith only [xneg]) with e | r
            · rw [e, word64_toNat, c_sign, ite_eq_right hp]
              exact e2AccNPath_spec hD hLn hx (by linarith only [ha]) (by linarith only [this])
            · exact r
          · simp only [ite_true]; exact intV_spec hx hi
        · have := word_ge hx (c := 0x404b000000000000) (by norm_num) (by omega)
          rw [a54', abs_of_neg xneg] at this
          have hlt : ExecFloat.Binary.toNatBits x < 2 ^ 63 + 2047 * 2 ^ 52 := by omega
          simp only [h54, ite_false]
          rw [ite_eq_left (by rw [show (0xfff0000000000000#64).toNat = 0xfff0000000000000 from rfl]; omega)]
          obtain ⟨f1, v1⟩ := mlo64_spec
          exact ⟨f1, by rw [v1, roundAt_e2_lo (by linarith only [this])]⟩

set_option maxRecDepth 100000 in
/-- **The ends and the non-finite inputs.** -/
theorem crF64_ends (ker : Ker64) (hor : Binary64 → Binary64)
    (lo : Binary64 → Binary64 → Binary64 → Binary64) (accT accS accP accN : BitVec 64 → Binary64) :
    Exp2m1SpecEnds64 (crF64 ker hor lo accT accS accP accN) := by
  refine ⟨fun x hx h => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have hf := sp64_fin_lt hx
    have hw := toNatBits_lt64 x
    have hpos : 0 < val x := by linarith only [h]
    have hge : (1 : ℝ) / 2 ^ 56 ≤ |val x| := by rw [abs_of_pos hpos]; linarith only [h]
    have h0 := word_normal hge
    have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (sign_word hx h0).2 (by omega); linarith only [this, hpos]
    have hhiw : ¬ ExecFloat.Binary.toNatBits x < 1033 * 2 ^ 52 := by
      intro hc
      have := (word_cmp hx (c := 1033 * 2 ^ 52) (by norm_num)).1 (by omega)
      rw [wordAbs_hi, abs_of_pos hpos] at this; linarith only [this, h]
    have h53 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52 := by omega
    have hS : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb7000000000000 := by omega
    unfold crF64 crG
    simp only [word64_toNat, word64_abs_toNat, c53, cSm, c_hi, c_sign, c_inf, h53, hS, hhiw, hp,
      ite_true, ite_false]
    rw [ite_eq_left (by omega)]
    rfl
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := toNatBits_lt64 x
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      intro h
      exact hnf ((fin_iff_word64 x).2 (by omega))
    have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 2047 * 2 ^ 52 := by
      intro h
      have := sp64_nan_word hx
      omega
    have h53 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52 := by omega
    have hS : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb7000000000000 := by omega
    have hhiw : ¬ ExecFloat.Binary.toNatBits x < 1033 * 2 ^ 52 := by omega
    unfold crF64 crG
    simp only [word64_toNat, word64_abs_toNat, c53, cSm, c_hi, c_sign, c_inf, cN54, h53, hS, hhiw,
      ite_false]
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left hp, ite_eq_right (by omega), ite_eq_right (by
        rw [show (0x7ff0000000000001#64).toNat = 2047 * 2 ^ 52 + 1 from rfl]; omega)]
      decide
    · rw [ite_eq_right hp, ite_eq_right (by omega), ite_eq_right (by
        rw [show (0xfff0000000000000#64).toNat = 2 ^ 63 + 2047 * 2 ^ 52 from rfl]; omega),
        ite_eq_right (by rw [show (0xfff0000000000001#64).toNat = 2 ^ 63 + 2047 * 2 ^ 52 + 1 from rfl]; omega)]
      decide
  · unfold crF64 crG inf64; simp +decide only [ite_true, ite_false]
  · unfold crF64 crG ninf64 none64; simp +decide only [ite_true, ite_false]
  · unfold crF64 crG zero64; simp +decide only [ite_true]
  · unfold crF64 crG nzero64; simp +decide only [ite_true, ite_false]

/-- **`cr` is correctly rounded**, around any kernel, Horner scheme, product error and tiny path that
keep their promises. -/
theorem crF64_spec {ker : Ker64} (hK : E64KerGood ker) {hor : Binary64 → Binary64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64} (hH : HorGood hor) (hL : LoGood lo)
    {accT : BitVec 64 → Binary64} (hT : TinyGood accT) {D : A64Data} (hD : A64DataOK D = true)
    (hLn : A64LinOK D = true) :
    Exp2m1Spec64CR (crF64 ker hor lo accT accSF (accPF D) (accNF D)) :=
  ⟨fun _ hx hhi => crF64_fin hK hH hL hT hD hLn hx hhi, crF64_ends _ _ _ _ _ _ _⟩

/-- **`cr` as a program is correctly rounded**, with FMA, around a kernel program of `exp2`. -/
theorem crFn64_spec {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) (hK : E64KerGood ker)
    (hT : TinyGood accTF) {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true)
    (name : String) :
    Exp2m1Spec64CR (crFn64 kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) accTCall accSCall
      (accPCall D) (accNCall D) name).run := by
  rw [show (crFn64 kerIR (fun {_} => emHorIR emCs) (fun {_} => fmaLoIR) accTCall accSCall
      (accPCall D) (accNCall D) name).run =
      crF64 ker (fun x => emHor x emCs) fmaLo accTF accSF (accPF D) (accNF D) from
    funext (crFn64_run hk (fun x ρ => emHorIR_eval _ x ρ emCs) (fun x hx x2h ρ => fmaLoIR_eval x hx x2h ρ)
      accTCall_ir accSCall_ir (accPCall_ir D) (accNCall_ir D) name)]
  exact crF64_spec hK emHor_good fmaLo_good hT hD hLn

/-- **`cr` without FMA as a program is correctly rounded**, around a kernel program of `exp2`. -/
theorem crnFn_spec {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) (hK : E64KerGood ker)
    (hT : TinyGood accTF) {D : A64Data} (hD : A64DataOK D = true) (hLn : A64LinOK D = true)
    (name : String) :
    Exp2m1Spec64CR (crFn64 kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) accTCall accSCall
      (accPCall D) (accNCall D) name).run := by
  rw [show (crFn64 kerIR (fun {_} => emHorNIR emCs) (fun {_} => dkLoIR) accTCall accSCall
      (accPCall D) (accNCall D) name).run =
      crF64 ker (fun x => emHorN x emCs) dkP accTF accSF (accPF D) (accNF D) from
    funext (crFn64_run hk (fun x ρ => emHorNIR_eval _ x ρ emCs) (fun x hx x2h ρ => dkLoIR_eval x hx x2h ρ)
      accTCall_ir accSCall_ir (accPCall_ir D) (accNCall_ir D) name)]
  exact crF64_spec hK emHorN_good dkLo_good hT hD hLn

end Mathri.Exp2m1
