/-
`mathri_atan2pi_in` without FMA in every rounding mode (`Mathri.AnyModeIn`). When the magnitudes are far
apart, angles next to a half-turn, a quarter-turn or zero have known ends. Otherwise the double-double of the
FMA-free `atan2` (`Mathri.Atan2.F64.AnyMode.nfHL`) is multiplied by `1/π` (`ivMulN`) and by the factor
of the scaling, and the rounding test of `Mathri.F64.endsDDIR` takes the ends from it. Where the test
does not decide, and where the double-double is not taken, the slow path
(`Mathri.Atanpi.F64.AnyMode.NoFma.Atan2InSlow`) runs.
-/
module

public import Mathri.Atan2.F64.AnyMode.NoFma.Fn
public import Mathri.Atanpi.F64.AnyMode.NoFma.Mul
public import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2InSlow
public import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2InFar
public import Mathri.Atanpi.Promise
public import Mathri.Promise.AnyModeIn
public import Mathri.IR.LinMode
import Mathri.Atan2.F64.AnyMode.NoFma.Spec
import Mathri.Atan2.F64.AnyMode.Spec
public import Mathri.Atan2.F64.AnyMode.NoFma.Deep
import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Spec
import Mathri.Atanpi.F64.AnyMode.Mul
import Mathri.F64.ModeZiv
import Mathri.F64.Special
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma

open Mathri.IR Mathri.Atanpi Mathri.F64 Mathri.Atan2.F64.AnyMode Mathri.Atanpi.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Atan (a64Pool)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The double-double of `atan2pi`: that of `atan2` times `1/π` and times the factor. -/
noncomputable def inDD (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.mul (ivMulN m (nfHL m y x).1 (nfHL m y x).2).1 (nfSc y x) m,
    ExecFloat.Binary.mul (ivMulN m (nfHL m y x).1 (nfHL m y x).2).2 (nfSc y x) m)

/-- The slow path, or the ends by the rounding test. -/
noncomputable def inF (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  if nfTny y x = true then (d64 (nfTnyLoW y).toNat, d64 (nfTnyHiW y).toNat)
  else if aoOk x = true ∧ aoOk y = true ∧ a2FarC y x = true then farEnds y x
  else if (nfBad y x).toNat < (1#64).toNat then
    if (0x0850000000000000#64).toNat < (bits64 (nfSc y x)).toNat then
      endsDD m (ExecFloat.Binary.ofNatBits wIvE) (inDD m y x).1 (inDD m y x).2 (inSlowF m y x)
    else inSlowF m y x
  else inSlowF m y x

/-- The slow path by a call. -/
def inSlowCall {Γ : List Ty} (y x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["y", "x"]) "atan2pi_in_slow_any_nf" .cold inSlowIR
    (.tcons y (.tcons x .tnil))

private theorem inSlowCall_evalM (m : Mode) {Γ : List Ty} (y x : Exp Γ .f64) (ρ : Env Γ) :
    (inSlowCall y x).evalM m a64Pool ρ =
      ((inSlowF m (y.evalM m a64Pool ρ) (x.evalM m a64Pool ρ)).1,
        (inSlowF m (y.evalM m a64Pool ρ) (x.evalM m a64Pool ρ)).2, ()) :=
  inSlow_evalM m _ _

/-- Test for all three cheap cases before computing the kernel. -/
def inShortcutIR : Exp [.f64, .f64] .bool :=
  .let_ "wx" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
  (.let_ "gap" (.ult (.word 0x07a0000000000000#64)
       (.iadd (.isub (v# 1) (v# 0)) (.word 0x03d0000000000000#64)))
  (.let_ "side" (.ult (.word 0x7fffffffffffffff#64)
       (.or (.bits64 (v# 3)) (.isub (v# 2) (v# 1))))
  (.let_ "okX" (.ult (.isub (v# 3) (.word 1#64)) (.word 0x7fefffffffffffff#64))
  (.let_ "okY" (.ult (.isub (v# 3) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    (.ite (v# 3) (.ite (.ite (v# 1) (v# 0) (.bconst false))
      (.ite (v# 2) (.bconst true)
        (.ult (.iadd (v# 4) (.word 0x4350000000000000#64)) (v# 5)))
      (.bconst false)) (.bconst false)))))))

/-- The ends next to zero, a half or one in magnitude. The sign of `y` selects their order. -/
def inFarIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "wx" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
  (.let_ "sw" (.ult (v# 1) (v# 0))
  (.let_ "neg" (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 3)))
  (.let_ "bot" (.ite (v# 1) (.ite (v# 0) (.word 0x3fe0000000000000#64)
      (.word 0x3fdfffffffffffff#64)) (.ite (v# 0) (.word 0x3fefffffffffffff#64) (.word 0#64)))
  (.let_ "sy" (.and (.bits64 (v# 6)) (.word 0x8000000000000000#64))
  (.let_ "low" (.xor (v# 1) (v# 0))
  (.let_ "high" (.iadd (v# 0) (.word 1#64))
  (.let_ "pos" (.ult (v# 2) (.word 1#64))
    (.tcons (.ofBits64 (.ite (v# 0) (v# 2) (v# 1)))
      (.tcons (.ofBits64 (.ite (v# 0) (v# 1) (v# 2))) .tnil))))))))))

private theorem inShortcutIR_evalM (m : Mode) (y x : Binary64) :
    inShortcutIR.evalM m a64Pool (.cons x (.cons y .nil)) = inShortcut y x := by
  have ha (p q : Bool) : (p && q) = (if p then q else false) := by cases p <;> rfl
  have ho (p q : Bool) : (p || q) = (if p then true else q) := by cases p <;> rfl
  simp only [inShortcutIR, inShortcut, Exp.evalM, Env.get, absW, bits64, ha, ho]

private theorem inFarIR_evalM (m : Mode) (y x : Binary64) :
    inFarIR.evalM m a64Pool (.cons x (.cons y .nil)) =
      ((farEnds y x).1, (farEnds y x).2, ()) := by
  simp only [inFarIR, Exp.evalM, Env.get, farEnds, farPair, farLow, aoSw, aoNeg, absW, bits64,
    decide_eq_true_eq, show (1#64).toNat = 1 from rfl]
  rfl

/-- The rounding test on the double-double, on `[x, y]`. -/
def inMainIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In the caller's rounding mode, without FMA: the ends by the rounding test on h + l,") <|
  .note (.rem "or by the slow path (integer accurate path) where that does not decide.") <|
  nfCall (v# 1) (v# 0)
    -- [l, h, sc, bad, x, y]
    (.unpack (ts := [.f64, .f64]) (names := ["p", "s"]) ivMulNIR
    -- [s, p, l, h, sc, bad, x, y]
      (.ite (.expect (.ite (.ult (v# 5) (.word 1#64))
          (.ult (.word 0x0850000000000000#64) (.bits64 (v# 4))) (.bconst false)) true)
        (.let_ "ph" (.mul64 (v# 1) (v# 4))
        (.let_ "pl" (.mul64 (v# 1) (v# 5))
          (endsDDIR wIvE (inSlowCall (v# 13) (v# 12)))))
        (inSlowCall (v# 7) (v# 6))))

/-- The program, on `[x, y]`. -/
def inIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.expect inShortcutIR false) inFarIR inMainIR

/-- The interval program. -/
def inFn : Fn2DI := ⟨"mathri_atan2pi_in", inIR⟩

theorem inFn_runM (m : Mode) (y x : Binary64) : inFn.runM m y x = inF m y x := by
  have key : inIR.evalM m a64Pool (.cons x (.cons y .nil)) = ((inF m y x).1, (inF m y x).2, ()) := by
    change (if inShortcutIR.evalM m a64Pool (.cons x (.cons y .nil)) then
      inFarIR.evalM m a64Pool (.cons x (.cons y .nil))
      else inMainIR.evalM m a64Pool (.cons x (.cons y .nil))) = _
    rw [inShortcutIR_evalM, inFarIR_evalM]
    unfold inF
    by_cases ht : nfTny y x = true
    · rw [ite_eq_left ((inShortcut_iff x y).mpr (.inl ht)), inTiny_ends ht, ite_eq_left ht]
    rw [ite_eq_right ht]
    by_cases hf : aoOk x = true ∧ aoOk y = true ∧ a2FarC y x = true
    · rw [ite_eq_left ((inShortcut_iff x y).mpr (.inr hf)), ite_eq_left hf]
    have no : ¬ inShortcut y x = true := fun h => hf (((inShortcut_iff x y).mp h).resolve_left ht)
    rw [ite_eq_right no, ite_eq_right hf]
    simp only [inMainIR, Exp.evalM, Env.get, nfCall_evalM, ivMulNIR_evalM, Env.pushT, List.reverseAux,
      decide_eq_true_eq]
    by_cases hb : (nfBad y x).toNat < (1#64).toNat
    swap
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact inSlowCall_evalM m _ _ _
    simp only [hb, ↓reduceIte, decide_eq_true_eq]
    by_cases hs : (0x0850000000000000#64).toNat < (bits64 (nfSc y x)).toNat
    swap
    · have hs' : ¬ (0x0850000000000000#64).toNat <
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (nfSc y x))).toNat := hs
      simp only [hs', ↓reduceIte]
      exact inSlowCall_evalM m _ _ _
    have hs' : (0x0850000000000000#64).toNat <
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (nfSc y x))).toNat := hs
    simp only [hs', ↓reduceIte]
    refine endsDDIR_evalM m wIvE _ _ _ _ (inSlowF m y x) fun d ub lb w => ?_
    rw [show (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32) = a64Pool from rfl,
      inSlowCall_evalM]
    rfl
  have hp : (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32) = a64Pool := rfl
  unfold Fn2DI.runM inFn
  dsimp only
  rw [hp, key]

/-- The double-double with its factor is what the rounding test needs. -/
private theorem in_near (m : Mode) {y x : Binary64} (hb : (nfBad y x).toNat < (1#64).toNat)
    (hs : (0x0850000000000000#64).toNat < (bits64 (nfSc y x)).toNat) :
    Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
      NearDD (ExecFloat.Binary.ofNatBits wIvE) (inDD m y x).1 (inDD m y x).2
        (atan2piR (val y) (val x)) (5 / 2 ^ 64) (123 / 2 ^ 69) := by
  obtain ⟨fy, fx, y0, x0, K, -, K1, fs, vs, v, ev, v4, v4', vlo, el, H⟩ := nf_hl m hb
  refine ⟨fy, fx, y0, x0, ?_⟩
  -- the factor is above `2^-890`
  have K0 : -889 ≤ K := by
    have pos : 0 < val (nfSc y x) := vs ▸ two_zpow_pos K
    obtain ⟨-, s1, -, -⟩ := val_word_sign _ fs
    have s63 : ExecFloat.Binary.toNatBits (nfSc y x) < 2 ^ 63 := by
      by_contra c; push Not at c
      linarith only [s1 c, pos]
    have mono := wordVal_lt (show 0x0850000000000000 < ExecFloat.Binary.toNatBits (nfSc y x) by
      rwa [sp64_bits, show (0x0850000000000000#64).toNat = 0x0850000000000000 by decide] at hs)
    rw [← val_eq_wordVal fs s63, vs] at mono
    have e : wordVal 0x0850000000000000 = (2 : ℝ) ^ (-890 : ℤ) := by
      unfold wordVal wordAbs; norm_num
    rw [e, zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at mono
    omega
  obtain ⟨p1, p2, e, el', lo, hi⟩ := ivMulN_spec m H.fh H.fl H.hv el vlo v4'
  unfold inDD
  generalize (ivMulN m (nfHL m y x).1 (nfHL m y x).2).1 = p at p1 p2 e el' ⊢
  generalize (ivMulN m (nfHL m y x).1 (nfHL m y x).2).2 = s at p1 p2 e el' ⊢
  set r := v / Real.pi with hr
  have R : atan2piR (val y) (val x) = r * 2 ^ K := by
    rw [hr]; unfold atan2piR; rw [ev]; ring
  have r900 : 1 / 2 ^ 894 ≤ |r| := lo
  have rpos : 0 < |r| := lt_of_lt_of_le (by positivity) lo
  have rbig : K ≠ 0 → 1 / 16 ≤ |r| := by
    intro hK
    have h := v4 hK
    have p4 := Real.pi_lt_d2
    rw [hr, abs_div, abs_of_pos Real.pi_pos, le_div_iff₀ Real.pi_pos]
    linarith only [h, p4]
  have pk := two_zpow_pos K
  have k1 : (2 : ℝ) ^ K ≤ 1 := by
    rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) K1
  have k890 : (2 : ℝ) ^ (-889 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) K0
  -- the high word
  have pr : |val p| ≤ |r| * 2 ∧ |r| / 2 ≤ |val p| := by
    have a := abs_sub_abs_le_abs_sub (val p + val s) r
    have b := abs_sub_abs_le_abs_sub r (val p + val s)
    rw [abs_sub_comm] at b
    have c := abs_add_le (val p) (val s)
    have d := abs_sub_abs_le_abs_sub (val p) (-val s)
    rw [abs_neg, sub_neg_eq_add] at d
    constructor
    · linarith only [a, d, e, el', rpos]
    · linarith only [b, c, e, el', rpos]
  have p0 : K ≠ 0 → 1 / 32 ≤ |val p| := fun hK => by linarith only [rbig hK, pr.2]
  have p8 : |val p| ≤ 8 := by linarith only [pr.1, hi]
  obtain ⟨fP, vP⟩ := a2n_scale m p1 fs (K := K) (by omega) K1 vs p0 p8
  -- the low word: exact unless it is tiny
  have s8 : |val s| ≤ 1 := by
    have : |r| / 2 ^ 12 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith only [hi]
    exact el'.trans this
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have size : |val s * val (nfSc y x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, vs, abs_of_pos pk]
    exact ((mul_le_of_le_one_right (abs_nonneg _) k1).trans s8).trans big
  obtain ⟨fS, eS⟩ : Fin64 (ExecFloat.Binary.mul s (nfSc y x) m) ∧
      |val (ExecFloat.Binary.mul s (nfSc y x) m) - val s * 2 ^ K| ≤ |r| * 2 ^ K / 2 ^ 80 := by
    have exact : OnGrid (val s * 2 ^ K) → Fin64 (ExecFloat.Binary.mul s (nfSc y x) m) ∧
        |val (ExecFloat.Binary.mul s (nfSc y x) m) - val s * 2 ^ K| ≤ |r| * 2 ^ K / 2 ^ 80 := by
      intro grid
      obtain ⟨f, w⟩ := mulM_exact m p2 fs size (by rwa [vs])
      refine ⟨f, ?_⟩
      rw [w, vs, sub_self, abs_zero]
      positivity
    by_cases hK : K = 0
    · exact exact (by rw [hK, zpow_zero, mul_one]; exact onGrid_val p2)
    by_cases t : (2 : ℝ) ^ (-100 : ℤ) ≤ |val s|
    · refine exact ?_
      obtain ⟨k, j, ea, hk, -⟩ := onGrid_val p2
      have j0 : -154 < j := by
        have h1 : (2 : ℝ) ^ (-100 : ℤ) < 2 ^ (j + 53) := by
          calc (2 : ℝ) ^ (-100 : ℤ) ≤ |(k : ℝ) * 2 ^ j| := by rw [← ea]; exact t
            _ = |(k : ℝ)| * 2 ^ j := by rw [abs_mul, abs_of_pos (two_zpow_pos j)]
            _ < 2 ^ 53 * 2 ^ j := by
                apply mul_lt_mul_of_pos_right _ (two_zpow_pos j)
                exact_mod_cast hk
            _ = 2 ^ (j + 53) := by rw [zpow_add₀ (by norm_num)]; ring
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
        omega
      have := onGrid_of_int k (j + K) hk (by omega)
      rwa [zpow_add₀ (by norm_num), ← mul_assoc, ← ea] at this
    obtain ⟨f, w⟩ := mulM_err m p2 fs size
    refine ⟨f, ?_⟩
    rw [vs] at w
    refine w.trans ?_
    have u53 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    have t' : |val s| ≤ 1 / 2 ^ 100 := (not_le.1 t).le.trans (by norm_num)
    have h1 : |val s * 2 ^ K| ≤ 1 / 2 ^ 100 * 2 ^ K := by
      rw [abs_mul, abs_of_pos pk]
      exact mul_le_mul_of_nonneg_right t' pk.le
    have h2 : 2 * u * |val s * 2 ^ K| ≤ 2 ^ K / 2 ^ 152 := by
      rw [u53]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq (by ring))
    have h3 : 2 * η ≤ 2 ^ K / 2 ^ 152 := by
      have a : 2 * η ≤ (2 : ℝ) ^ (-889 : ℤ) / 2 ^ 152 := by unfold η; norm_num
      exact a.trans (by gcongr)
    have h4 : 1 / 16 * 2 ^ K ≤ |r| * 2 ^ K := mul_le_mul_of_nonneg_right (rbig hK) pk.le
    have h5 : (2 : ℝ) ^ K / 2 ^ 152 ≤ 1 / 16 * 2 ^ K / 2 ^ 80 * (1 / 2) := by
      have a : (1 : ℝ) / 2 ^ 152 ≤ 1 / 16 / 2 ^ 80 * (1 / 2) * (1 / 2) := by norm_num
      have := mul_le_mul_of_nonneg_left a pk.le
      linarith only [this]
    linarith only [h2, h3, h4, h5]
  generalize ExecFloat.Binary.mul p (nfSc y x) m = P at fP vP ⊢
  generalize ExecFloat.Binary.mul s (nfSc y x) m = S at fS eS ⊢
  obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wIvE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wIvE : Binary64) = 5 / 2 ^ 64 := by
    have := of_decodes (w := wIvE) (q := 5 / 2 ^ 64) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have aR : |atan2piR (val y) (val x)| = |r| * 2 ^ K := by rw [R, abs_mul, abs_of_pos pk]
  have RK : 0 < |r| * 2 ^ K := mul_pos rpos pk
  refine ⟨fP, fS, fE, vE, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · have h1 : |val P + val s * 2 ^ K - atan2piR (val y) (val x)| ≤ 122 / 2 ^ 69 * (|r| * 2 ^ K) := by
      rw [vP, R, ← add_mul, ← sub_mul, abs_mul, abs_of_pos pk, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right e pk.le
    rw [aR]
    have t := abs_add_le (val P + val s * 2 ^ K - atan2piR (val y) (val x)) (val S - val s * 2 ^ K)
    rw [show val P + val s * 2 ^ K - atan2piR (val y) (val x) + (val S - val s * 2 ^ K) =
      val P + val S - atan2piR (val y) (val x) by ring] at t
    linarith only [t, h1, eS, RK]
  · rw [aR]
    have h1 : |val s * 2 ^ K| ≤ |r| * 2 ^ K / 2 ^ 12 := by
      rw [abs_mul, abs_of_pos pk]
      exact (mul_le_mul_of_nonneg_right el' pk.le).trans (le_of_eq (by ring))
    have t := abs_sub_abs_le_abs_sub (val S) (val s * 2 ^ K)
    linarith only [t, h1, eS, RK]
  · rw [aR]
    by_cases hK : K = 0
    · rw [hK, zpow_zero, mul_one]; exact le_trans (by norm_num) r900
    refine le_trans ?_ (mul_le_mul (rbig hK) k890 (two_zpow_pos _).le (abs_nonneg _))
    norm_num
  · rw [aR]
    refine ((mul_le_of_le_one_right (abs_nonneg _) k1).trans hi).trans ?_
    exact (show (2 : ℝ) ≤ 2 ^ (1 : ℤ) by norm_num).trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- **`atan2pi_in` without FMA keeps its promise in every rounding mode.** -/
theorem inFn_spec (m : Mode) : Atan2piSpec64In (inFn.runM m) := by
  have g := inSlow_spec m
  have key : ∀ y x, inFn.runM m y x = inSlowF m y x ∨ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
      EnclX (inFn.runM m y x).1 (inFn.runM m y x).2 (atan2piR (val y) (val x))) := by
    intro y x
    rw [inFn_runM]
    unfold inF
    split_ifs with ht hf hb hs
    · obtain ⟨fy, fx, y0, x0, -⟩ := nfTny_spec ht
      obtain ⟨a, b, c⟩ := nfTny_angle ht
      refine .inr ⟨fy, fx, y0, x0.ne', nfTny_enclX fy y0 (v := atan2piR (val y) (val x)) ?_ ?_ ?_⟩
      · unfold atan2piR
        rw [div_lt_iff₀ Real.pi_pos, zero_mul]; exact a
      · exact div_ne_zero b Real.pi_ne_zero
      · unfold atan2piR
        rw [abs_div, abs_of_pos Real.pi_pos]
        refine (div_le_self (abs_nonneg _) ?_).trans_lt c
        have := Real.pi_gt_three
        linarith only [this]
    · obtain ⟨ox, oy, far⟩ := hf
      obtain ⟨fx, x0, -⟩ := ao_ok ox
      obtain ⟨fy, y0, -⟩ := ao_ok oy
      exact .inl (farEnds_eq ox oy far (g.1 y x fy fx y0 x0))
    · obtain ⟨fy, fx, y0, x0, H⟩ := in_near m hb hs
      exact .inr ⟨fy, fx, y0, x0, endsDD_enclX m H (g.1 y x fy fx y0 x0)⟩
    · exact .inl rfl
    · exact .inl rfl
  have other : ∀ y x, ¬ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0) →
      inFn.runM m y x = inSlowF m y x := fun y x h =>
    (key y x).resolve_right fun c => h ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩
  have nf : ∀ z : Binary64, ExecFloat.Binary.isFinite z = false → ¬ Fin64 z := fun z hz h => by
    unfold Fin64 at h
    rw [hz] at h
    cases h
  have ends : ∀ F G : Binary64 → Binary64 → Binary64,
      (∀ y x, ¬ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0) → F y x = G y x) →
      Atan2piEnds64 G → Atan2piEnds64 F := by
    intro F G h hG
    obtain ⟨g1, g2, g3, g4, g5⟩ := hG
    refine ⟨fun y x hh => ?_, fun y x a b c => ?_, fun y x a b c d => ?_,
      fun y x a b c => ?_, fun y x a c => ?_⟩
    · rw [h y x (fun k => hh.elim (fun n => sp64_nan_not_fin n k.1) (fun n => sp64_nan_not_fin n k.2.1))]
      exact g1 y x hh
    · rw [h y x (fun k => k.2.2.1 b)]; exact g2 y x a b c
    · rw [h y x (fun k => k.2.2.2 d)]; exact g3 y x a b c d
    · rw [h y x (fun k => nf x c.1 k.2.1)]; exact g4 y x a b c
    · rw [h y x (fun k => nf y a.1 k.1)]; exact g5 y x a c
  refine ⟨fun y x fy fx y0 x0 => ?_,
    ends _ _ (fun y x h => by rw [other y x h]) g.2.1, ends _ _ (fun y x h => by rw [other y x h]) g.2.2⟩
  rcases key y x with h | ⟨-, -, -, -, h⟩
  · rw [h]; exact g.1 y x fy fx y0 x0
  · exact h

/-- `mathri_atan2pi_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := atan2piIn
  onRun f := Atan2piSpec64In f
  promise_iff f := by
    show Atan2piSpec64In f.run ↔ Atan2piSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Atanpi.F64.AnyMode.NoFma.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Atanpi.F64.AnyMode.NoFma.inFn_spec"

end Mathri.Atanpi.F64.AnyMode.NoFma
