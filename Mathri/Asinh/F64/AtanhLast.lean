/-
The last two binary64 numbers below `1` for `atanh` within 4 ulp (`lastFn`): constants, and another program
elsewhere. The half-angle kernel (`Mathri.Asinh.F64.HalfAtanhKer`) ends before them: there `1 + 2^k` is not a
binary64.
-/
module

public import Mathri.Asinh.F64.Near
public import Mathri.Asinh.F64.Tiny
import Mathri.Asinh.F64.Shell
import Mathri.Asinh.HalfReal
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `|x|` is one of the last two binary64 below `1`. -/
def lastDomIR : Exp [.f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3feffffffffffffe#64)) (.word 2#64)

/-- `atanh (1 - 2^-53)` and `atanh (1 - 2^-52)`. -/
def wLast1 : Nat := 0x4032b708872320e2
@[inherit_doc wLast1]
def wLast2 : Nat := 0x40325e4f7b2737fa

/-- `atanh` on the last two numbers below `1`, `g` elsewhere. -/
def lastFn (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite lastDomIR
    (knSgnIR (.ite (tinyIR 0x3fefffffffffffff#64) (.f64 wLast2) (.f64 wLast1)) (v# 0)) g.body⟩

def lastDom (x : Binary64) : Bool :=
  decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
    0x3feffffffffffffe#64).toNat < (2#64).toNat)

theorem lastFn_run (g : Fn1D) (name : String) (x : Binary64) : (lastFn g name).run x =
    if lastDom x = true then
      a64Sgn (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fefffffffffffff then d64 wLast2 else d64 wLast1) x
    else g.run x := by
  have hd : lastDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = lastDom x := by
    simp only [lastDomIR, Exp.evalP, Env.get]; rfl
  unfold lastFn Fn1D.run Exp.eval
  refine (ite_evalP hd).trans ?_
  rw [body_eval]
  by_cases h : lastDom x = true
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [knSgnIR, Exp.evalP, Env.get, tinyIR_eval, decide_eq_true_eq]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- `atanh` next to `1`, from a constant. -/
private theorem near_one {n : ℕ} {a : ℝ} {c : ℝ} (hn : 52 ≤ n) (ha : a = 1 - 1 / 2 ^ n)
    (h1 : c - 1 / 2 ^ 49 ≤ (n + 1) * Real.log 2 / 2) (h2 : (n + 1) * Real.log 2 / 2 ≤ c + 1 / 2 ^ 49) :
    |c - Real.artanh a| ≤ 2 ^ (2 : ℤ) * ulp (Real.artanh a) := by
  have p : (2 : ℝ) ^ 52 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  have t0 : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have t1 : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ 52 := one_div_le_one_div_of_le (by positivity) p
  have hA : Real.artanh a = (n + 1) * Real.log 2 / 2 + Real.log (1 - 1 / 2 ^ n / 2) / 2 := by
    rw [Real.artanh_eq_half_log ⟨by linarith only [ha, t1], by linarith only [ha, t0]⟩]
    have e : (1 + a) / (1 - a) = 2 ^ (n + 1) * (1 - 1 / 2 ^ n / 2) := by
      rw [ha, pow_succ]; field_simp; ring
    rw [e, Real.log_mul (by positivity) (by linarith only [t1] : (0 : ℝ) < 1 - 1 / 2 ^ n / 2).ne', Real.log_pow]
    push_cast; ring
  have g0 : (0 : ℝ) < 1 - 1 / 2 ^ n / 2 := by linarith only [t1]
  have l1 := (Mathri.Real.log_bounds g0).1
  have l2 := (Mathri.Real.log_bounds g0).2
  have l3 : -(1 / 2 ^ 51) ≤ Real.log (1 - 1 / 2 ^ n / 2) := by
    refine le_trans ?_ l1
    have : (1 : ℝ) / (1 - 1 / 2 ^ n / 2) ≤ 1 + 1 / 2 ^ n := by
      rw [div_le_iff₀ g0]
      have := mul_le_mul_of_nonneg_left t1 t0.le
      linarith only [this, t0]
    linarith only [this, t1]
  have hl := Real.log_two_gt_d9
  have hn' : (52 : ℝ) ≤ n := by exact_mod_cast hn
  have m := mul_le_mul_of_nonneg_right hn' (by linarith only [hl] : 0 ≤ Real.log 2)
  have hF : 18 ≤ Real.artanh a := by rw [hA]; linarith only [m, hl, l3]
  have hu := ulp_ge (Real.artanh a)
  rw [abs_of_nonneg (by linarith only [hF])] at hu
  have hu2 : 1 / 2 ^ 49 ≤ ulp (Real.artanh a) := by
    refine le_trans ?_ hu
    have := mul_le_mul_of_nonneg_left hF (two_zpow_pos (-53)).le
    exact le_trans (by norm_num) this
  rw [abs_le]
  constructor <;> norm_num <;> linarith only [hA, h1, h2, l2, l3, hu2, t0]

private theorem last1 : Fin64 (d64 wLast1) ∧
    |val (d64 wLast1) - Real.artanh (1 - 1 / 2 ^ 53)| ≤ 2 ^ (2 : ℤ) * ulp (Real.artanh (1 - 1 / 2 ^ 53)) := by
  obtain ⟨f, v⟩ := of_decodes (w := wLast1) (q := (2 ^ 52 + 0x2b708872320e2) / 2 ^ 48) (by decide +kernel)
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 v
  refine ⟨f, near_one (n := 53) (by norm_num) rfl ?_ ?_⟩ <;>
    (rw [v]; push_cast; linarith only [h1, h2])

private theorem last2 : Fin64 (d64 wLast2) ∧
    |val (d64 wLast2) - Real.artanh (1 - 1 / 2 ^ 52)| ≤ 2 ^ (2 : ℤ) * ulp (Real.artanh (1 - 1 / 2 ^ 52)) := by
  obtain ⟨f, v⟩ := of_decodes (w := wLast2) (q := (2 ^ 52 + 0x25e4f7b2737fa) / 2 ^ 48) (by decide +kernel)
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 v
  refine ⟨f, near_one (n := 52) (by norm_num) rfl ?_ ?_⟩ <;>
    (rw [v]; push_cast; linarith only [h1, h2])

private theorem lastDom_word {x : Binary64} (h : lastDom x = true) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3feffffffffffffe ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3fefffffffffffff := by
  have h1 := of_decide_eq_true h
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, ha, show (0x3feffffffffffffe#64).toNat = 0x3feffffffffffffe from rfl,
    show (2#64).toNat = 2 from rfl] at h1
  omega

/-- **`atanh` with the last numbers below `1`**, around a program within `2^p` ulp, `p ≥ 2`. -/
theorem lastFn_spec {p : ℤ} (hp : 2 ≤ p) {g : Fn1D} (hg : AtanhSpec64 g.run p) (name : String) :
    AtanhSpec64 (lastFn g name).run p := by
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have w1 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num
  have w2 : wordAbs 0x3feffffffffffffe = 1 - 1 / 2 ^ 52 := by unfold wordAbs; norm_num
  have off : ∀ x, ¬ lastDom x = true → (lastFn g name).run x = g.run x := fun x h => by
    rw [lastFn_run, ite_eq_right h]
  refine ⟨fun x hx h2 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : lastDom x = true
    · rw [lastFn_run, ite_eq_left hd]
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by have := lastDom_word hd; omega
      have up : ∀ F : ℝ, (2 : ℝ) ^ (2 : ℤ) * ulp F ≤ 2 ^ p * ulp F := fun F =>
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
          ((mul_nonneg (two_zpow_pos _).le (abs_nonneg F)).trans (ulp_ge F))
      rcases lastDom_word hd with h | h
      · rw [ite_eq_left (by omega)]
        refine sp64_oddP artanh_odd hx hn last2.1 ?_
        rw [h, w2]; exact last2.2.trans (up _)
      · rw [ite_eq_right (by omega)]
        refine sp64_oddP artanh_odd hx hn last1.1 ?_
        rw [h, w1]; exact last1.2.trans (up _)
    · rw [off x hd]; exact hs x hx h2
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => ?_)]
    · exact e3 x hx
    · have hf : Fin64 x := (fin_iff_word64 x).2 (by have := lastDom_word h; omega)
      refine hx ⟨hf, ((word_cmp hf (c := 0x3ff0000000000000) (by norm_num)).1
        (by have := lastDom_word h; omega)).le.trans_eq (by unfold wordAbs; norm_num)⟩
  · rw [off x (fun h => by have := lastDom_word h; have := sp64_zero hx h0; omega)]
    exact e4 x hx h0

end Mathri.Asinh
