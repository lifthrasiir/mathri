/-
`mathri_trigammaf_p0_any` (`anyFn`): `trigammaf` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_trigammaf_p0` runs outside round-to-nearest: the sums of the `p0` program
in binary64 in the caller's mode (`ApM`: errors in units of `2^-51`), rounded to nearest on its words
(`rndNW` where the result is surely normal).
-/
module

public import Mathri.Special.Trigamma.Promise
public import Mathri.Special.Trigamma.F32.P0.Gen
public import Mathri.Special.F32.AnyRnd
public import Mathri.Registry.Base
public import Mathri.F64.Mode
public import Mathri.F64.ModeDiv
public import Mathri.Special.Trigamma.F32.P0.Ap
import Mathri.Special.Trigamma.Real
import Mathri.F32.Cmp
import Mathri.F32.Ends
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Trigamma.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Trigamma
open Mathri.Special.F32 (rndW_faithful_max)

/-! ## Rounding where the result is normal -/

/-- The word of the binary32 nearest to a positive binary64 of at least `2^-126`. -/
def nrmW (b : BitVec 64) : BitVec 32 :=
  (((b + ((b >>> 29) &&& 1#64)) + 0xc80000000fffffff#64) >>> 29).setWidth 32

def rndNW (y : Binary64) : Binary32 :=
  ExecFloat.Binary.ofNatBits (nrmW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).toNat

private theorem nrmW_eq {b : BitVec 64} (h1 : b.toNat < 2 ^ 63) (h2 : 897 * 2 ^ 52 ≤ b.toNat) :
    nrmW b = F32.rndWB b := by
  have m : b &&& 0x7fffffffffffffff#64 = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h1]
  have s0 : (b >>> 63) <<< 31 = 0#64 := by
    have : b >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1]
      rfl
    rw [this]; rfl
  have e : ¬(b >>> 52).toNat < (897#64).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (897#64).toNat = 897 from rfl]
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos 52)).2 h2
    omega
  have c : ∀ a : BitVec 64, (a + 0xfffffff#64 + ((b >>> 29) &&& 1#64)) - 0x3800000000000000#64 =
      (a + ((b >>> 29) &&& 1#64)) + 0xc80000000fffffff#64 := by
    intro a
    rw [show (0xc80000000fffffff#64) = 0xfffffff#64 + -0x3800000000000000#64 by decide,
      BitVec.sub_eq_add_neg]
    ac_rfl
  unfold nrmW F32.rndWB
  dsimp only
  rw [m, s0, ite_eq_right (by rwa [decide_eq_true_iff]), c, BitVec.add_zero]

private theorem rndNW_eq {y : Binary64} (fy : Fin64 y) (h : 1 / 2 ^ 126 ≤ val y) :
    rndNW y = F32.rndWF y := by
  have hb := toNatBits_lt64 y
  have pos : (0 : ℝ) < 1 / 2 ^ 126 := by positivity
  have h1 : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    by_contra c
    exact absurd ((val_word_sign y fy).2.1 (not_lt.1 c)) (not_le.2 (pos.trans_le h))
  have h2 : 897 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y := by
    by_contra c
    have c := not_le.1 c
    have : val y < 1 / 2 ^ 126 := by
      by_cases e : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 = 0
      · have n : ExecFloat.Binary.toNatBits y < 2 ^ 52 := by omega
        have v := (val_sub_word n).2
        rw [ExecFloat.Binary.ofNatBits_toNatBits] at v
        rw [v]
        have : ((ExecFloat.Binary.toNatBits y : ℕ) : ℝ) ≤ 2 ^ 52 := by exact_mod_cast n.le
        refine (mul_le_mul_of_nonneg_right this (two_zpow_pos _).le).trans_lt ?_
        norm_num
      · rw [val_of_word y fy e, ite_eq_right (by omega), one_mul]
        have E : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 896 := by omega
        have m : ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
          have : 2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 < 2 ^ 53 := by omega
          exact_mod_cast this
        have p : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) ≤
            2 ^ (-179 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        refine (mul_lt_mul_of_pos_right m (two_zpow_pos _)).trans_le
          ((mul_le_mul_of_nonneg_left p (by positivity)).trans ?_)
        norm_num
    exact absurd h (not_le.2 this)
  have n : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat = ExecFloat.Binary.toNatBits y := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  unfold rndNW F32.rndWF
  rw [nrmW_eq (by rw [n]; exact h1) (by rw [n]; exact h2)]

/-- `rndNW` of a sum whose value is at least `2^-125`. -/
private theorem rndNW_ap {y : Binary64} {Y : ℝ} (hy : ApM 185 y Y) (h : 1 / 2 ^ 125 ≤ Y) :
    rndNW y = F32.rndWF y := by
  refine rndNW_eq hy.fin ?_
  have he := (abs_le.1 hy.err).1
  push_cast at he
  have := mul_le_mul_of_nonneg_right (by norm_num : (185 : ℝ) / 2 ^ 51 ≤ 1 / 2) hy.pos.le
  linarith only [he, this, h, show (1 : ℝ) / 2 ^ 125 = 2 * (1 / 2 ^ 126) by norm_num]

/-- `nrmW` of the `f64` expression. -/
def nrmWIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f32 :=
  .note (.rem "The float nearest to a >= 2^-126, on the bits.") <|
  .let_ "b" (.bits64 a)
    (.ofBits (.trunc (.shr (.iadd (.iadd (v# 0) (.and (.shr (v# 0) 29) (.word 1#64)))
      (.word 0xc80000000fffffff#64)) 29)))

private theorem nrmWIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64)
    (ρ : Env Γ) : (nrmWIR a).evalM m pool ρ = rndNW (a.evalM m pool ρ) := by
  simp only [nrmWIR, Exp.evalM, Env.get]
  rfl

/-! ## The model in a mode -/

section
variable (m : Mode)

/-- The program in the mode `m`. -/
noncomputable def anyF (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then
    if ux.toNat < (0x1f800001#32).toNat then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux.toNat < (0x41000000#32).toNat then rndNW (sumM m (extM m x))
    else if ux.toNat < (0x7e000000#32).toNat then rndNW (asyM m (extM m x))
    else F32.rndWF (asyM m (extM m x))
  else if ux &&& 0x7fffffff#32 = 0#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The program -/

/-- The program: `fn` with the last rounding on the words. -/
def anyIR : Exp [.f32] .f32 :=
  .note (.rem "The sum of fn in binary64 in the current mode, rounded to nearest on its words.") <|
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.ult (v# 0) (.word 0x1f800001#32))
      (.flag .overflow (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32)))
      (.ite (.ult (v# 0) (.word 0x41000000#32))
        (.let_ "r" (.let_ "" (.ext (v# 1)) sumIR) (nrmWIR (v# 0)))
        (.let_ "r" (.let_ "" (.ext (v# 1)) asyIR)
          (.ite (.ult (v# 1) (.word 0x7e000000#32)) (nrmWIR (v# 0))
            (.note (.rem "From 2^125 on the float may be subnormal.") (F32.rndWIR (v# 0)))))))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.flag .divByZero (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0#32))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

def anyFn : Fn1 := ⟨"mathri_trigammaf_p0_any", anyIR⟩

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF sumM eightM quoM asyM polM
  simp only [sumIR, asyIR, quoIR, Exp.evalM, Env.get, F32.rndWIR_evalM, nrmWIR_evalM,
    decide_eq_true_eq]
  rfl

private theorem small600 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 300 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem big600 : (2 : ℝ) ^ 300 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-! ## The function -/

/-- The last rounding. -/
private theorem last {y : Binary64} {Y v : ℝ} (hy : ApM 185 y Y) (h1 : v ≤ Y)
    (h2 : Y ≤ v + 1 / 2 ^ 28 * v) (hv : 0 < v) (hm : v ≤ 2 ^ 128 - 2 ^ 105) :
    F32.Fin32 (F32.rndWF y) ∧ |F32.val (F32.rndWF y) - v| ≤ F32.ulp v := by
  have he := hy.err
  push_cast at he
  have hd2 : |val y - v| ≤ 1 / 2 ^ 26 * v := by
    have := abs_add_le (val y - Y) (Y - v)
    rw [show val y - Y + (Y - v) = val y - v by ring, abs_of_nonneg (sub_nonneg.2 h1)] at this
    linarith only [this, he, h2, hv]
  have hr : |val y| ≤ 16777215 * 2 ^ (104 : ℤ) := by
    rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]
    have := abs_sub_abs_le_abs_sub (val y) v
    rw [abs_of_pos hv] at this
    linarith only [this, hd2, hm, show (2 : ℝ) ^ 128 - 2 ^ 105 + 1 / 2 ^ 26 * (2 ^ 128 - 2 ^ 105) ≤
      16777215 * 2 ^ 104 by norm_num]
  refine rndW_faithful_max hy.fin hr (hd2.trans ?_)
  rw [abs_of_pos hv]
  exact mul_le_mul_of_nonneg_right (by norm_num) hv.le

private theorem word_nat (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
  F32.word32_toNat x

private theorem test_nat {w : ℕ} (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w - 1#32).toNat < (0x7f7fffff#32).toNat ↔ 1 ≤ w ∧ w < 0x7f800000 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (1 : ℕ) % 2 ^ 32 = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  omega

private theorem not_pos_nan (m : Mode) {x : Binary32} (h31 : 2 ^ 31 < ExecFloat.Binary.toNatBits x ∨
    2 ^ 31 - 2 ^ 23 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    ExecFloat.Binary.isNaN (anyF m x) = true := by
  have hw := F32.bits32_lt x
  unfold anyF
  dsimp only
  rw [ite_eq_right (fun h => by have := (test_nat hw).1 h; omega),
    ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [F32.word_abs_toNat _ hw] at this
      simp at this; omega),
    ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [word_nat] at this
      simp at this; omega)]
  decide

/-- **`trigammaf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : TrigammaSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  refine ⟨fun x hx h0 => ?_, by cases m <;> decide +kernel, by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    fun x hx h0 => ?_, by cases m <;> decide +kernel, fun x hx => ?_⟩
  · have hw := F32.bits32_lt x
    obtain ⟨w1, w2⟩ := F32.word_pos hx h0
    have hfw := (F32.fin_iff_word x).1 hx
    have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x := by omega
    have ha : |F32.val x| = F32.val x := abs_of_pos h0
    have hpsi := psi1_pos h0
    have hv0 : 0 < psi1 (F32.val x) := lt_trans (by positivity) hpsi
    have hmax : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    rw [abs_of_pos hv0, zpow_zero, one_mul]
    unfold anyF
    dsimp only
    rw [ite_eq_left ((test_nat hw).2 (by omega)), word_nat,
      show (0x1f800001#32).toNat = 0x1f800001 from rfl, show (0x41000000#32).toNat = 0x41000000 from rfl,
      show (0x7e000000#32).toNat = 0x7e000000 from rfl]
    by_cases hs : ExecFloat.Binary.toNatBits x < 0x1f800001
    · -- the overflow
      rw [ite_eq_left hs]
      have hle : F32.val x ≤ 1 / 2 ^ 64 := by
        have hc := F32.word_cmp32 hx (c := 0x1f800000) (by norm_num)
        rw [show F32.wordAbs32 0x1f800000 = 1 / 2 ^ 64 by unfold F32.wordAbs32; norm_num, hm, ha] at hc
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) 0x1f800000 with h | h
        · exact (hc.1 h).le
        · exact (hc.2.1 (by omega)).le
      have hbig : 2 ^ 128 ≤ 1 / F32.val x ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ h0.le hle 2
        have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 128)
        linarith only [h2, show (2 : ℝ) ^ 128 * (1 / 2 ^ 64) ^ 2 = 1 by norm_num]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · exfalso; rw [hmax] at h; linarith only [h, hpsi, hbig, show (0 : ℝ) < 2 ^ 104 by norm_num]
      · unfold Mathri.Tgamma.Ovf
        rw [ite_eq_left hv0]
        exact Or.inl (by decide +kernel)
    rw [ite_eq_right hs]
    have hlo : (1 + 1 / 2 ^ 23) / 2 ^ 64 ≤ F32.val x := by
      have hc := F32.word_cmp32 hx (c := 0x1f800001) (by norm_num)
      rw [show F32.wordAbs32 0x1f800001 = (1 + 1 / 2 ^ 23) / 2 ^ 64 by unfold F32.wordAbs32; norm_num,
        hm, ha] at hc
      rcases Nat.lt_or_ge 0x1f800001 (ExecFloat.Binary.toNatBits x) with h | h
      · exact (hc.2.2 h).le
      · exact (hc.2.1 (by omega)).ge
    obtain ⟨fx, vx⟩ := extM_spec m hx
    have hx128 : F32.val x ≤ 2 ^ 128 := by
      have := F32.abs_val_lt x hx; rw [ha] at this; exact_mod_cast this.le
    have hap : ApM 0 (extM m x) (F32.val x) := apm_exact fx vx
      (small600.trans (le_trans (by norm_num) hlo))
      (hx128.trans ((by norm_num : (2 : ℝ) ^ 128 ≤ 2 ^ 300).trans big600))
    -- no overflow
    have hno : psi1 (F32.val x) ≤ 2 ^ 128 - 2 ^ 105 := by
      have h1 : 1 / F32.val x ^ 2 ≤ 2 ^ 128 / (1 + 1 / 2 ^ 23) ^ 2 := by
        have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlo 2)
        refine this.trans (le_of_eq ?_)
        field_simp
      have h2 : (2 : ℝ) ^ 128 / (1 + 1 / 2 ^ 23) ^ 2 ≤ 2 ^ 128 - 2 ^ 105 - 1000 := by
        rw [div_le_iff₀ (by positivity)]; norm_num
      have h3 : psi1 (F32.val x + 1) ≤ 1000 := by
        have h4 : 1 ≤ F32.val x + 1 := by linarith only [h0]
        have hp : ∀ n : ℕ, 1 / (F32.val x + 1) ^ n ≤ 1 := fun n =>
          (div_le_one (by positivity)).2 (one_le_pow₀ h4)
        have hG := psi1_le (z := F32.val x + 1) (by linarith only [h4])
        have e : G (F32.val x + 1) = 1 / (F32.val x + 1) ^ 1 + 1 / 2 * (1 / (F32.val x + 1) ^ 2) +
            1 / 6 * (1 / (F32.val x + 1) ^ 3) - 1 / 30 * (1 / (F32.val x + 1) ^ 5) +
              1 / 42 * (1 / (F32.val x + 1) ^ 7) := by unfold G; field_simp
        have h5 : 0 ≤ 1 / (F32.val x + 1) ^ 5 := by positivity
        rw [e] at hG
        linarith only [hG, hp 1, hp 2, hp 3, hp 7, h5]
      rw [psi1_step h0]
      linarith only [h1, h2, h3]
    have key : F32.Fin32 (if ExecFloat.Binary.toNatBits x < 0x41000000 then rndNW (sumM m (extM m x))
          else if ExecFloat.Binary.toNatBits x < 0x7e000000 then rndNW (asyM m (extM m x))
          else F32.rndWF (asyM m (extM m x))) ∧
        |F32.val (if ExecFloat.Binary.toNatBits x < 0x41000000 then rndNW (sumM m (extM m x))
          else if ExecFloat.Binary.toNatBits x < 0x7e000000 then rndNW (asyM m (extM m x))
          else F32.rndWF (asyM m (extM m x))) - psi1 (F32.val x)| ≤ F32.ulp (psi1 (F32.val x)) := by
      have hc := F32.word_cmp32 hx (c := 0x41000000) (by norm_num)
      rw [show F32.wordAbs32 0x41000000 = 8 by unfold F32.wordAbs32; norm_num, hm, ha] at hc
      by_cases h8 : ExecFloat.Binary.toNatBits x < 0x41000000
      · rw [ite_eq_left h8]
        obtain ⟨Y, y1, y2, y3⟩ := sum_ap m hap (hc.1 h8).le (le_trans (by norm_num) hlo)
        have big : 1 / 2 ^ 125 ≤ Y := by
          refine le_trans ?_ (hpsi.le.trans y2)
          have := one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ h0.le (hc.1 h8).le 2)
          exact le_trans (by norm_num) this
        rw [rndNW_ap y1 big]
        exact last y1 y2 y3 hv0 hno
      · rw [ite_eq_right h8]
        have h8' : 8 ≤ F32.val x := by
          rcases (not_lt.1 h8).eq_or_lt with h | h
          · exact (hc.2.1 h.symm).ge
          · exact (hc.2.2 h).le
        obtain ⟨l1, l2, l3, -⟩ := psi1_large h8'
        have a := asy_ap m (hap.mono (by norm_num)) h8' (hx128.trans (by norm_num))
        have := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 28)
        have l := last (a.mono (by norm_num : 177 ≤ 185)) l2 (by linarith only [l3, this]) hv0 hno
        by_cases hb : ExecFloat.Binary.toNatBits x < 0x7e000000
        · rw [ite_eq_left hb]
          have c := F32.word_cmp32 hx (c := 0x7e000000) (by norm_num)
          rw [show F32.wordAbs32 0x7e000000 = 2 ^ 125 by unfold F32.wordAbs32; norm_num, hm, ha] at c
          have big : 1 / 2 ^ 125 ≤ G (F32.val x) :=
            (one_div_le_one_div_of_le h0 (c.1 hb).le).trans (l1.trans l2)
          rw [rndNW_ap (a.mono (by norm_num)) big]
          exact l
        · rw [ite_eq_right hb]; exact l
    exact ⟨fun _ => key, fun h => absurd h (not_lt.2 (by
      rw [hmax]; linarith only [hno, show (2 : ℝ) ^ 104 ≤ 2 ^ 105 by norm_num]))⟩
  · refine not_pos_nan m (Or.inl ?_)
    have h1 := F32.word_neg hx h0
    rcases h1.eq_or_lt with h | h
    · exact absurd ((F32.val_word_sign x hx).2.2.2 (by rw [← h]; rfl)) h0.ne
    · exact h
  · have hn := F32.nan_ax hx
    have hw := F32.bits32_lt x
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    exact not_pos_nan m (by omega)

/-! ## The registrations -/

def certified : CertifiedTrigammaf where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Trigamma.F32.P0.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := trigammaf
  onRun f a := match a with
    | .cr => False
    | .p n => TrigammaSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofTrigammaf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Trigamma.F32.P0.Any.anyFn_spec"

theorem trigammaf_alt_any (p : CertifiedTrigammaf) (hp : (0 : ℤ) = p.p) (m : Mode) :
    TrigammaSpec32 (p.fn.runAlt anyFn m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact anyFn_spec m

/-- The program of both ladders. -/
def altP0 : AltMode32 where
  F := trigammaf
  onRun := alt.onRun
  promise_iff := alt.promise_iff
  impl := ofTrigammaf Trigamma.F32.P0.Gen.certified
  alt := alt
  anyMode := trigammaf_alt_any Trigamma.F32.P0.Gen.certified rfl
  theorem_ := "Mathri.Special.Trigamma.F32.P0.Any.trigammaf_alt_any"

end Mathri.Special.Trigamma.F32.P0.Any
