/-
`mathri_rerf_p0` with FMA in the directed modes (`Mathri.Special.Rerf.F64.rerfAnyFn`, docs/rerf.md) is within an ulp
on every finite input: no axiom.
-/
module

public import Mathri.Special.Rerf.F64.AnyMode.Quot
public import Mathri.Special.Rerf.F64.AnyMode.Rc
public import Mathri.Special.Rerf.F64.Spec
public import Mathri.Erf.F64.AnyMode.Red
public import Mathri.Promise.Alt64
import Mathri.Special.Rerf.Real
import Mathri.Erf.F64.AnyMode.NoFma.Spec
import Mathri.F64.Ovf
import Mathri.F64.ModeDD
import Mathri.F64.ModeOut
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Abs
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.Special.F64.NearU

@[expose] public section

namespace Mathri.Special.Rerf.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_pos erf_lt_one)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The tiny and the huge arguments, `ax` the word of `|x|`. -/
def raTailM (m : Mode) (ax : BitVec 64) : Binary64 :=
  if raLo - 1 < ax.toNat then raQuotM m (f64w (if ax.toNat < wTiny64 then ax else BitVec.ofNat 64 wC).toNat)
  else ExecFloat.Binary.mul
    (raQuotM m (ExecFloat.Binary.mul (if raN0 < ax.toNat then f64w ax.toNat else f64w w1) (f64w wS) m))
    (f64w (if raN0 < ax.toNat then BitVec.ofNat 64 wS else 0x7ff0000000000000#64).toNat) m

/-- The program, as a function. -/
noncomputable def raM (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  a64Sgn (if (absW x - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64 then
    raRcM m (naRow m T (absW x)).1 (naRow m T (absW x)).2.1 else raTailM m (absW x)) x

theorem rerfAnyFn_runM (m : Mode) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (rerfAnyFn T name).runM m x = raM m T x := by
  have e1 : (BitVec.ofNat 64 (wBig64 - wTiny64)).toNat = wBig64 - wTiny64 := rfl
  have e2 : (BitVec.ofNat 64 (raLo - 1)).toNat = raLo - 1 := rfl
  have e3 : (BitVec.ofNat 64 raN0).toNat = raN0 := rfl
  have e4 : (BitVec.ofNat 64 wTiny64).toNat = wTiny64 := rfl
  unfold Fn1D.runM rerfAnyFn raM
  rw [sp64_sgn]
  simp only [Exp.evalM, Env.get, rowSgnIR, decide_eq_true_eq, e1]
  have hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat ↔
      ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    change (bits64 x).toNat < _ ↔ _
    rw [sp64_bits]; rfl
  simp only [hs]
  have key : ∀ A B : Binary64, A = B → (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then A else -A) =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then B else -B := fun A B h => by rw [h]
  refine key _ _ ?_
  by_cases h1 : (absW x - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64
  · simp only [h1, ite_true, raRowIR, naRowC, Exp.evalM, Env.get, rowKerMIR_evalM, decide_eq_true_eq, e1]
    rfl
  · simp only [h1, ite_false, raTailIR, Exp.evalM, Env.get, raQuotIR_evalM, decide_eq_true_eq, e2, e3, e4]
    unfold raTailM
    by_cases h2 : raLo - 1 < (absW x).toNat
    · simp only [h2, ite_true]
    · simp only [h2, ite_false]

/-! ## The tail -/

private theorem wS_val : Fin64 (f64w wS) ∧ val (f64w wS) = 2 ^ (64 : ℤ) := by
  have := of_decodes (w := wS) (q := 2 ^ 64) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem huge (m : Mode) : val (raQuotM m (f64w wC)) = 1 ∧ Fin64 (raQuotM m (f64w wC)) := by
  have h : raQuotM m (f64w wC) = f64w w1 := by cases m <;> decide +kernel
  rw [h]; exact ⟨w1_val.2, w1_val.1⟩

/-- The value of a word is no less than `w·2^-1074`, and that value for `w ≤ 2^52`. -/
private theorem small_val {x : Binary64} (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ raN0 →
        |val x| ≤ (raN0 : ℝ) * 2 ^ (-1074 : ℤ)) ∧
      (raN0 < ExecFloat.Binary.toNatBits x % 2 ^ 63 → ((raN0 : ℝ) + 1) * 2 ^ (-1074 : ℤ) ≤ |val x|) := by
  have p := two_zpow_pos (-1074)
  have sub : ∀ h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52,
      |val x| = ((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := fun h => by
    have hw := toNatBits_lt64 x
    rw [val_of_word_sub x (by omega), abs_mul, abs_mul, abs_of_pos p, Nat.abs_cast,
      show ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x % 2 ^ 52 by omega]
    split_ifs <;> norm_num
  constructor
  · intro h
    rw [sub (by unfold raN0 at h; omega)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) p.le
  · intro h
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · rw [sub h2]
      refine mul_le_mul_of_nonneg_right ?_ p.le
      exact_mod_cast h
    · have a := (le_abs_of_word hx (T := 1) le_rfl (by omega)).1
      refine le_trans ?_ a
      rw [show ((1 : ℕ) : ℤ) - 1023 = 52 + -1074 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_right (by unfold raN0; norm_num) p.le

/-- **The tail**: every `x` outside the rows. -/
private theorem raTail_ok {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h0 : val x ≠ 0) (hr : ¬ (absW x - BitVec.ofNat 64 wTiny64).toNat < wBig64 - wTiny64) :
    Close64 (raTailM m (absW x)) (rerf |val x|) 0 := by
  have hp := abs_pos.2 h0
  have hw := sp64_absW x
  have hf := sp64_fin_lt hx
  have hR := rerf_pos hp
  have hax : f64w (absW x).toNat = ExecFloat.Binary.abs x := Mathri.F64.absW_eq x
  have va := val_abs hx
  have fa := abs_fin hx
  have cases' : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64 ∨ wBig64 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat] at hr
    unfold wTiny64 wBig64 at *; omega
  have tiny : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64 → |val x| ≤ 1 / 2 ^ 30 := fun h =>
    ((word_cmp hx (c := wTiny64) (by unfold wTiny64; norm_num)).1 h).le.trans
      (le_of_eq (by unfold wordAbs wTiny64; norm_num))
  unfold raTailM
  rw [hw]
  by_cases h1 : raLo - 1 < ExecFloat.Binary.toNatBits x % 2 ^ 63
  · rw [ite_eq_left h1]
    rcases cases' with h2 | h2
    · rw [ite_eq_left h2, hax]
      have l : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x| := by
        have := word_ge hx (c := raLo) (by unfold raLo; norm_num) (by unfold raLo at *; omega)
        refine le_trans (le_of_eq ?_) this
        unfold wordAbs raLo; norm_num
      obtain ⟨fy, hy⟩ := raQuot_ok hm fa (by rw [va]; exact l)
        (by rw [va]; exact (tiny h2).trans (by norm_num)) hR (by rw [va]; exact rerf_small hp (tiny h2) rfl)
      exact .inl ⟨fy, by rw [zpow_zero, one_mul]; exact hy⟩
    · rw [ite_eq_right (not_lt.2 (le_trans (by unfold wTiny64 wBig64; norm_num) h2)),
        show (BitVec.ofNat 64 wC).toNat = wC from rfl]
      obtain ⟨v1, f1⟩ := huge m
      have ha : 95 / 16 ≤ |val x| := by
        have := word_ge hx (c := wBig64) (by unfold wBig64; norm_num) (not_lt.2 h2)
        refine le_trans (le_of_eq ?_) this
        unfold wordAbs wBig64; norm_num
      obtain ⟨b1, b2⟩ := rerf_large ha
      have hu := ulp_ge (rerf |val x|)
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos hR] at hu
      refine .inl ⟨f1, ?_⟩
      rw [v1, zpow_zero, one_mul, abs_le]
      constructor <;> linarith only [b1, b2, hu]
  rw [ite_eq_right h1]
  have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < raLo := by unfold raLo at *; omega
  have h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64 := h2.trans (by unfold raLo wTiny64; norm_num)
  have hs := rerf_small hp (tiny h3) rfl
  obtain ⟨s1, s2⟩ := small_val hx
  have e1074 : (2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (1074 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have e1024 : (2 : ℝ) ^ (1074 : ℤ) = 2 ^ 53 * 2 ^ (971 : ℤ) * 2 ^ 50 := by
    rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_cast, show (2 : ℝ) ^ 50 = 2 ^ (50 : ℤ) by norm_cast,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    norm_num
  have tp := two_zpow_pos 971
  have tp' := two_zpow_pos 1074
  obtain ⟨u1, u2⟩ := abs_le.1 hs
  by_cases h4 : raN0 < ExecFloat.Binary.toNatBits x % 2 ^ 63
  · simp only [h4, ite_true]
    rw [← hw, hax, show (BitVec.ofNat 64 wS).toNat = wS from rfl]
    obtain ⟨fS, vS⟩ := wS_val
    have l := s2 h4
    -- the argument, scaled exactly
    have gD : OnGrid (val (ExecFloat.Binary.abs x) * val (f64w wS)) := by
      obtain ⟨k, e, hv, hk, he⟩ := onGrid_val fa
      exact ⟨k, e + 64, by rw [hv, vS, zpow_add₀ (by norm_num)]; ring, hk, by omega⟩
    obtain ⟨fD, vD⟩ := mulM_exact m fa fS (by
      rw [va, vS, abs_of_pos (mul_pos hp (two_zpow_pos _))]
      have := mul_le_mul_of_nonneg_right (tiny h3) (two_zpow_pos 64).le
      refine this.trans (le_trans (le_of_eq ?_) (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (34 : ℤ) ≤ 1023)))
      norm_num) gD
    rw [va, vS] at vD
    set D := ExecFloat.Binary.mul (ExecFloat.Binary.abs x) (f64w wS) m
    set R := rerf |val x| with hRd
    have p64 := two_zpow_pos 64
    have hR' : 0 < R * 2 ^ (-64 : ℤ) := mul_pos hR (two_zpow_pos _)
    have e64 : (2 : ℝ) ^ (64 : ℤ) * 2 ^ (-64 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; norm_num
    have lx : |val x| < 2 ^ (-1020 : ℤ) := by
      have := (word_cmp hx (c := raLo) (by unfold raLo; norm_num)).1 h2
      refine this.trans_eq ?_
      unfold wordAbs raLo; norm_num
    obtain ⟨fy, hy⟩ := raQuot_ok hm fD (R := R * 2 ^ (-64 : ℤ)) (by
        rw [vD]
        have a := mul_le_mul_of_nonneg_right l p64.le
        refine le_trans ?_ a
        rw [mul_assoc, ← zpow_add₀ (by norm_num)]
        refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1020 : ℤ) ≤ -1074 + 64)) ?_
        exact le_mul_of_one_le_left (two_zpow_pos _).le (by unfold raN0; norm_num))
      (by
        rw [vD]
        have a := mul_le_mul_of_nonneg_right lx.le p64.le
        rw [← zpow_add₀ (by norm_num)] at a
        refine a.trans ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1020 : ℤ) + 64 ≤ -20)).trans ?_)
        norm_num) hR' (by
        rw [vD, show (7982422502469483 : ℝ) / 2 ^ 53 / (|val x| * 2 ^ (64 : ℤ)) - R * 2 ^ (-64 : ℤ) =
          (7982422502469483 / 2 ^ 53 / |val x| - R) * 2 ^ (-64 : ℤ) by
            rw [zpow_neg]; field_simp, abs_mul, abs_of_pos (two_zpow_pos (-64)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hs (two_zpow_pos _).le)
    -- `R` is well below the largest finite value
    have hCa : (7982422502469483 : ℝ) / 2 ^ 53 / |val x| ≤ 7982422502469483 / 2 ^ 53 / (raN0 + 1) * 2 ^ (1074 : ℤ) := by
      rw [div_le_iff₀ hp]
      have a := mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 7982422502469483 / 2 ^ 53 / (raN0 + 1) * 2 ^ (1074 : ℤ) by
        positivity)
      refine le_trans (le_of_eq ?_) a
      have n0 : ((raN0 : ℝ) + 1) ≠ 0 := by positivity
      calc (7982422502469483 : ℝ) / 2 ^ 53
          = 7982422502469483 / 2 ^ 53 * ((2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (1074 : ℤ)) := by rw [e1074, mul_one]
        _ = _ := by field_simp
    have hRu : R * (1 + 1 / 2 ^ 52) ≤ 9007199254740991 * 2 ^ (971 : ℤ) := by
      rw [e1024, show ((raN0 : ℝ)) = 997802812808685 by unfold raN0; norm_num] at hCa
      generalize (2 : ℝ) ^ (971 : ℤ) = T at hCa tp ⊢
      norm_num at hCa u1 ⊢
      linarith only [hCa, u1, hR, tp]
    have nR : (2 : ℝ) ^ (-1022 : ℤ) ≤ R * 2 ^ (-64 : ℤ) := by
      have : 1 < R := one_lt_rerf hp
      refine le_trans ?_ (le_mul_of_one_le_left (two_zpow_pos _).le this.le)
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have nR2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ R := by
      have : 1 < R := one_lt_rerf hp
      exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans this.le
    have eR : R * 2 ^ (-64 : ℤ) * 2 ^ (64 : ℤ) = R := by rw [mul_assoc, mul_comm (2 ^ (-64 : ℤ) : ℝ), e64, mul_one]
    have hul := ulp_mul_two_zpow (v := R * 2 ^ (-64 : ℤ)) 64 (by rw [abs_of_pos hR']; exact nR)
      (by rw [eR, abs_of_pos hR]; exact nR2)
    rw [eR] at hul
    have uR : ulp R ≤ R * (1 / 2 ^ 52) := by
      obtain ⟨E, E1, E2⟩ := exists_mem_Ico_zpow hR (one_lt_two : (1 : ℝ) < 2)
      have := ulp_le_of_lt (v := R) (E := E + 1) hR.ne' (by
        by_contra hc
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show E + 1 ≤ 0 by omega)
        rw [zpow_zero] at this
        linarith only [this, E2, one_lt_rerf hp, hRd]) (by rw [abs_of_pos hR]; exact E2)
      refine this.trans ?_
      rw [show E + 1 - 53 = E + -52 by ring, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
      exact mul_le_mul_of_nonneg_right E1 (by positivity)
    have hd : |val (raQuotM m D) * val (f64w wS) - R| ≤ ulp R := by
      rw [hul, vS, show val (raQuotM m D) * 2 ^ (64 : ℤ) - R =
        (val (raQuotM m D) - R * 2 ^ (-64 : ℤ)) * 2 ^ (64 : ℤ) by rw [sub_mul, eR], abs_mul, abs_of_pos p64]
      exact mul_le_mul_of_nonneg_right hy p64.le
    have gY : OnGrid (val (raQuotM m D) * val (f64w wS)) := by
      obtain ⟨k, e, hv, hk, he⟩ := onGrid_val fy
      exact ⟨k, e + 64, by rw [hv, vS, zpow_add₀ (by norm_num)]; ring, hk, by omega⟩
    have bY : |val (raQuotM m D) * val (f64w wS)| ≤ (Model.posMaxFinite fmt).toReal := by
      have a := abs_le_of_sub hd
      rw [abs_of_pos hR] at a
      rw [posMax_eq]; refine a.trans (le_trans ?_ hRu); linarith only [uR]
    have key : Fin64 (ExecFloat.Binary.mul (raQuotM m D) (f64w wS) m) ∧
        val (ExecFloat.Binary.mul (raQuotM m D) (f64w wS) m) =
          Model.roundAt fmt (val (raQuotM m D) * val (f64w wS)) m := by
      unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
      rw [ExecFloat.Binary.toModel_mul]
      exact Model.mul_finite_roundAt fmt_ieee fy fS bY
    rw [roundAtM_of_onGrid m gY] at key
    refine .inl ⟨key.1, ?_⟩
    rw [key.2, zpow_zero, one_mul]; exact hd
  · simp only [h4, ite_false]
    have e : ExecFloat.Binary.mul (raQuotM m (ExecFloat.Binary.mul (f64w w1) (f64w wS) m))
        (f64w (0x7ff0000000000000#64).toNat) m = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 := by
      rcases hm with rfl | rfl | rfl <;> decide +kernel
    rw [e]
    refine .inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 hR.le)]
    have l := s1 (not_lt.1 h4)
    have hCa : (7982422502469483 : ℝ) / 2 ^ 53 / raN0 * 2 ^ (1074 : ℤ) ≤ 7982422502469483 / 2 ^ 53 / |val x| := by
      rw [le_div_iff₀ hp]
      have a := mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 7982422502469483 / 2 ^ 53 / raN0 * 2 ^ (1074 : ℤ) by
        positivity)
      refine a.trans (le_of_eq ?_)
      have n0 : (raN0 : ℝ) ≠ 0 := by unfold raN0; norm_num
      calc (7982422502469483 : ℝ) / 2 ^ 53 / raN0 * 2 ^ (1074 : ℤ) * (raN0 * 2 ^ (-1074 : ℤ))
          = 7982422502469483 / 2 ^ 53 * ((2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (1074 : ℤ)) := by field_simp
        _ = _ := by rw [e1074, mul_one]
    have hm64 : max64 = 9007199254740991 * 2 ^ (971 : ℤ) := by
      rw [max64_def, show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast,
        show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ 971 by rw [← pow_add]]
      ring
    have hu := ulp_ge (rerf |val x|)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos hR] at hu
    rw [hm64, zpow_zero, one_mul, abs_of_pos hR]
    rw [e1024, show ((raN0 : ℝ)) = 997802812808685 by unfold raN0; norm_num] at hCa
    generalize (2 : ℝ) ^ (971 : ℤ) = T at hCa tp ⊢
    norm_num at hCa u2 hu ⊢
    linarith only [hCa, u2, hu, hR, tp]

/-! ## The program -/

/-- **Every finite nonzero input.** -/
theorem raM_fin {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {T : List (BitVec 64)}
    (hT : NfRowsOK true T) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    Close64 (raM m T x) (rerf (val x)) 0 := by
  have hp := abs_pos.2 h0
  unfold raM
  refine sgn_close hx ?_ hp
  split_ifs with hr
  · have hw := sp64_absW x
    have r : wTiny64 ≤ (absW x).toNat ∧ (absW x).toNat < wBig64 := by
      rw [BitVec.toNat_sub, show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl] at hr
      have := (absW x).isLt
      unfold wTiny64 wBig64 at *
      omega
    obtain ⟨e, B, hB, hl, H⟩ := naRow_near m hT r.1 r.2
    have av : |val x| = wordAbs (absW x).toNat := by
      rw [hw]; exact abs_word hx (by rw [← hw]; exact le_trans (by unfold wTiny64; norm_num) r.1)
    rw [← av] at H hl
    have lo : 1 / 2 ^ 30 ≤ erf |val x| := erf_low (by
      rw [av]
      refine le_trans (le_of_eq ?_) (sp64_le (by unfold wTiny64; norm_num) r.1)
      unfold wordAbs wTiny64; norm_num)
    have vp := erf_pos hp
    have hv := H.hv
    rw [abs_of_pos vp] at hv hl
    obtain ⟨fy, hy⟩ := rc_ok hm H.fh H.fl lo (erf_lt_one _)
      (hv.trans (mul_le_mul_of_nonneg_right hB vp.le)) hl
    exact .inl ⟨fy, by rw [zpow_zero, one_mul]; exact hy⟩
  · exact raTail_ok hm hx h0 hr

private theorem raM_zero {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (T : List (BitVec 64)) :
    raM m T (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
      raM m T (ExecFloat.Binary.ofNatBits 0x8000000000000000) = ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by
  unfold raM
  rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
  rcases hm with rfl | rfl | rfl <;> constructor <;> decide +kernel

/-- **Faithful in every mode of C**: `f`, faithful in round-to-nearest, with this program for the finite inputs in the
other modes. -/
theorem rerfAny_spec {f : Fn1D} (hf : Spec64 f.run 0) {T : List (BitVec 64)} (hT : NfRowsOK true T) (name : String)
    {m : Mode} (hm : m.InC) : Spec64 (f.runAlt64 (rerfAnyFn T name) 0x7ff0000000000000#64 m) 0 := by
  by_cases h : m = .nearest
  · have : f.runAlt64 (rerfAnyFn T name) 0x7ff0000000000000#64 m = f.run := by
      funext x; exact ite_eq_right fun c => c.1 h
    rw [this]; exact hf
  have hd : m = .down ∨ m = .up ∨ m = .towardZero := hm.resolve_left h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  have run : ∀ x : Binary64, alt64Cond 0x7ff0000000000000#64 x →
      f.runAlt64 (rerfAnyFn T name) 0x7ff0000000000000#64 m x = raM m T x := fun x c =>
    (ite_eq_left (show m ≠ .nearest ∧ _ from ⟨h, c⟩)).trans (rerfAnyFn_runM m T name x)
  have off : ∀ x : Binary64, ¬ alt64Cond 0x7ff0000000000000#64 x →
      f.runAlt64 (rerfAnyFn T name) 0x7ff0000000000000#64 m x = f.run x := fun x c => ite_eq_right fun k => c k.2
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [run x (by
      unfold alt64Cond; rw [word64_abs_toNat]
      have := sp64_fin_lt hx
      exact this)]
    exact raM_fin hd hT hx h0
  · rw [off x (by
      unfold alt64Cond; rw [word64_abs_toNat]
      have := sp64_nan_word hx
      exact not_lt.2 (le_trans (by norm_num) this))]
    exact h2 x hx
  · rw [run _ (by decide +kernel)]; exact (raM_zero hd T).1
  · rw [run _ (by decide +kernel)]; exact (raM_zero hd T).2
  · rw [off _ (by decide +kernel)]; exact h5
  · rw [off _ (by decide +kernel)]; exact h6

end Mathri.Special.Rerf.F64
