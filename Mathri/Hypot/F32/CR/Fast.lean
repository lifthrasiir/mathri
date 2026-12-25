/-
`mathri_hypotf_cr` with FMA: the kernel of `Mathri.Hypot.F32.CR.Kernel` with the sum fused, no
absolute values, and one test on the root in place of the tests on the arguments:

    X = x, Y = y in binary64     exact
    r = √fma(X, X, Y·Y)          fma(X, X, Y²) and X² + Y² round the same real: `X²`, `Y²` are exact
    t = bits(r), 2^-126 ≤ r < 2^128 - 2^103 (one comparison of words), otherwise the program without
        FMA, called cold: infinities, NaN, overflow, results below `2^-126`
    t mod 2^29 within 2 of 2^28  → the cold path `hkSlow` of the kernel
    otherwise                    → rnd(r)

The program computes the same function as the one without FMA, bit for bit (`hfFast_eq`), whose
theorem it inherits.
-/
module

public import Mathri.Hypot.F32.CR.Fn
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Bits
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Operations.Proof

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(x² + y²)`, fused. -/
def fsF (x y : Binary32) : Binary64 := ExecFloat.Binary.fma (extF x) (extF x) (extF y * extF y)

/-- The word of the root. -/
def ftW (x y : Binary32) : BitVec 64 := bits64 (ExecFloat.Binary.sqrt (fsF x y))

/-- The word of `2^128 - 2^103` less that of `2^-126`. -/
def wWin : BitVec 64 := 0x0fdffffff0000000#64

/-- The model. -/
def hfFast (x y : Binary32) : Binary32 :=
  if (ftW x y - wSub).toNat < wWin.toNat then
    if ((ftW x y + wNear) &&& 0x1fffffff#64).toNat < (5#64).toNat then
      rndF (hkSlow (sqF x) (sqF y) (fsF x y) (ftW x y))
    else rndF (ExecFloat.Binary.ofNatBits (ftW x y).toNat)
  else hypotfCR x y

/-- `|x|²`, for the cold path. -/
def sqIR {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .f64 := .mul64 (.ext (.abs x)) (.ext (.abs x))

/-- The program. -/
def hfFastIR : Exp [.f32, .f32] .f32 :=
  -- [y, x]; X: [X, y, x]
  .note (.rem "hypotf with FMA: r = sqrt(fma(X, X, Y*Y)) rounds to float like the true") <|
  .note (.rem "root unless it is near a midpoint. t: the bits of r.") <|
  .let_ "X" (.ext (v# 1))
  -- Y: [Y, X, y, x]
  (.let_ "Y" (.ext (v# 1))
  -- s: [s, Y, X, y, x]
  (.let_ "s" (.fma64 (v# 1) (v# 1) (.mul64 (v# 0) (v# 0)))
  -- t: [t, s, Y, X, y, x]
  (.let_ "t" (.bits64 (.sqrt64 (v# 0)))
  (.note (.rem "One test for 2^-126 <= r < 2^128 - 2^103; infinities, NaN, overflow and tiny") <|
   .note (.rem "results go to the program without FMA (cold).") <|
   .ite (.expect (.ult (.isub (v# 0) (.word wSub)) (.word wWin)) true)
    (.note (.rem "Low 29 bits of t within 2 of 2^28: the exact midpoint test (cold).") <|
     .ite (.expect (.ult (.and (.iadd (v# 0) (.word wNear)) (.word 0x1fffffff#64)) (.word 5#64))
          false)
      (.rnd (.call (ps := [.f64, .f64, .f64, .u64]) (params := ["P", "Q", "s", "t"])
        "hypotf_mid" .cold hkSlowIR
        (.tcons (sqIR (v# 5)) (.tcons (sqIR (v# 4)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))
      (.rnd (.ofBits64 (v# 0))))
    (.call (ps := [.f32, .f32]) (params := ["x", "y"]) "hypotf_cr_slow" .cold (hShellIR crKerIR)
      (.tcons (v# 5) (.tcons (v# 4) .tnil)))))))

/-- The program. -/
def hfFastFn : Fn2 := ⟨"mathri_hypotf_cr", hfFastIR⟩

private theorem slow_eval (x y : Binary32) :
    (hShellIR crKerIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      hypotfCR x y := hShellIR_run crKerIR_eval x y

/-- **The program is its model.** -/
theorem hfFastFn_run (x y : Binary32) : hfFastFn.run x y = hfFast x y := by
  unfold hfFastFn Fn2.run Exp.eval hfFastIR sqIR hfFast
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  exact if_congr Iff.rfl (if_congr Iff.rfl (congrArg rndF (hkSlowIR_eval _ _ _ _)) rfl)
    (slow_eval x y)

/-! ## The two programs agree -/

/-- A finite square root has a finite argument. -/
private theorem fin_of_modelSqrt {F : FloatFormat} (hF : F.isIEEE = true) {m : Model F}
    (h : Model.isFinite (Model.sqrt m) = true) : Model.isFinite m = true := by
  have hinv := Model.isFinite_invalidResult hF
  have hovf := Model.isFinite_nativeOverflow hF false
  rw [Model.Proof.sqrt_eq_spec, Model.Spec.sqrt] at h
  split at h
  · next nan hnan =>
    rw [Model.isFinite_eq_false_of_isNaN (Model.isNaN_of_chooseNaN1_eq_some hnan)] at h
    exact absurd h (by decide)
  · split_ifs at h with h1 h2 h3 h4
    · rw [hinv] at h; exact absurd h (by decide)
    · rw [hovf] at h; exact absurd h (by decide)
    · exact h
    · rw [hinv] at h; exact absurd h (by decide)
    · split at h
      · next d hd => exact Model.isFinite_eq_true_of_toDyadic?_some hd
      · rw [hinv] at h; exact absurd h (by decide)

private theorem fin_of_sqrt {a : Binary64} (h : Fin64 (ExecFloat.Binary.sqrt a)) : Fin64 a := by
  unfold Fin64 ExecFloat.Binary.isFinite at h ⊢
  rw [ExecFloat.Binary.toModel_sqrt] at h
  exact fin_of_modelSqrt fmt_ieee h

/-- A finite conversion to binary64 has a finite argument. -/
private theorem fin_of_ext {x : Binary32} (h : Fin64 (extF x)) : F32.Fin32 x := by
  unfold Fin64 ExecFloat.Binary.isFinite extF at h
  exact Model.isFinite_of_isFinite_cast (by decide)
    ((congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).symm.trans h)

/-- Two positive normal binary64 of one value are the same. -/
private theorem eq_of_val {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b) (hv : val a = val b) : a = b := by
  obtain ⟨-, a2, a3⟩ := pos_word fa (hv ▸ hb)
  obtain ⟨-, b2, b3⟩ := pos_word fb hb
  have hw : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) with h | h | h
    · have := wordAbs_lt a2 h; rw [← a3, ← b3, hv] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := wordAbs_lt b2 h; rw [← a3, ← b3, hv] at this; exact absurd this (lt_irrefl _)
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, hw, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The fused sum is `RN(x² + y²)`**, the sum of the squares. -/
private theorem fsF_eq {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : 0 < F32.val x ^ 2 + F32.val y ^ 2) : fsF x y = sF x y := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨fY, vY⟩ := ext_spec hy
  obtain ⟨fs, vs⟩ := sF_spec hx hy
  obtain ⟨f2, v2⟩ := sqF_spec hy
  have big : ∀ {v : ℝ}, 0 ≤ v → v ≤ F32.val x ^ 2 + F32.val y ^ 2 → |v| ≤ 2 ^ (1023 : ℤ) := by
    intro v v0 hv
    rw [abs_of_nonneg v0]
    have h1 := sq_le hx
    have h2 := sq_le hy
    have h3 : 2 * ((2 : ℝ) ^ (128 : ℤ)) ^ 2 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_one_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    generalize ((2 : ℝ) ^ (128 : ℤ)) ^ 2 = B at h1 h2 h3
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at h3 ⊢
    linarith only [hv, h1, h2, h3]
  have eY : val (extF y) * val (extF y) = F32.val y ^ 2 := by rw [vY]; ring
  have fQ : Fin64 (extF y * extF y) := mul_fin fY fY (by
    rw [eY]; exact big (sq_nonneg _) (by linarith only [sq_nonneg (F32.val x)]))
  have vQ : val (extF y * extF y) = F32.val y ^ 2 := by
    rw [mul_exact fQ (by rw [eY, ← v2]; exact onGrid_val f2), eY]
  have eS : val (extF x) * val (extF x) + val (extF y * extF y) = F32.val x ^ 2 + F32.val y ^ 2 := by
    rw [vX, vQ]; ring
  have fS : Fin64 (fsF x y) := fma_fin fX fX fQ (by rw [eS]; exact big h0.le le_rfl)
  have vS : val (fsF x y) = val (sF x y) := by rw [fsF, fma_val fS, eS, vs]
  refine eq_of_val fS fs ?_ vS
  have g : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := ⟨1, -298, by norm_num, by norm_num, by norm_num⟩
  have h1 : (2 : ℝ) ^ (-298 : ℤ) ≤ val (sF x y) := by
    rw [vs, ← roundAt_of_onGrid g]; exact Model.roundAt_mono fmt (norm2_ge hx hy h0)
  exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1

/-- In the window the arguments are finite, not both zero. -/
private theorem win_fin {x y : Binary32} (h : (ftW x y - wSub).toNat < wWin.toNat) :
    F32.Fin32 x ∧ F32.Fin32 y ∧ 0 < F32.val x ^ 2 + F32.val y ^ 2 := by
  have hW : wSub.toNat ≤ (ftW x y).toNat ∧ (ftW x y).toNat < 0x7ff0000000000000 := by
    have := (ftW x y).isLt
    rw [BitVec.toNat_sub] at h
    rw [show wSub.toNat = 0x3810000000000000 from rfl] at h ⊢
    rw [show wWin.toNat = 0x0fdffffff0000000 from rfl] at h
    omega
  rw [ftW, toNat_ofNat_bits] at hW
  have fr : Fin64 (ExecFloat.Binary.sqrt (fsF x y)) := (fin_iff_word64 _).2 (by omega)
  have fs := fin_of_sqrt fr
  have hf : Fin64 (extF x) ∧ Fin64 (extF y * extF y) := by
    unfold Fin64 ExecFloat.Binary.isFinite fsF at fs
    rw [ExecFloat.Binary.toModel_fma] at fs
    have := Model.isFinite_of_isFinite_fma fmt_ieee fs
    exact ⟨this.1, this.2.2⟩
  have hx := fin_of_ext hf.1
  have hy : F32.Fin32 y := fin_of_ext (by
    have h2 := hf.2
    unfold Fin64 ExecFloat.Binary.isFinite at h2
    rw [ExecFloat.Binary.toModel_hMul] at h2
    exact (Model.isFinite_of_isFinite_mul fmt_ieee h2).1)
  refine ⟨hx, hy, ?_⟩
  by_contra hc
  have hx0 : F32.val x = 0 := by nlinarith only [hc, sq_nonneg (F32.val x), sq_nonneg (F32.val y)]
  have hy0 : F32.val y = 0 := by nlinarith only [hc, sq_nonneg (F32.val x), sq_nonneg (F32.val y)]
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨fY, vY⟩ := ext_spec hy
  have vQ : val (extF y * extF y) = 0 := by
    have e : val (extF y) * val (extF y) = 0 := by rw [vY, hy0, mul_zero]
    rw [mul_exact hf.2 (by rw [e]; exact ⟨0, 0, by norm_num, by norm_num, by norm_num⟩), e]
  have vS : val (fsF x y) = 0 := by
    have e : val (extF x) * val (extF x) + val (extF y * extF y) = 0 := by rw [vX, vQ, hx0]; ring
    rw [fsF, fma_exact fs (by rw [e]; exact ⟨0, 0, by norm_num, by norm_num, by norm_num⟩), e]
  have vr : val (ExecFloat.Binary.sqrt (fsF x y)) = 0 := by
    rw [sqrt_val fs vS.ge, vS, Real.sqrt_zero]
    exact roundAt_of_onGrid ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
  have h1 := word_cmp fr (c := 2 ^ 52) le_rfl
  rw [vr, abs_zero] at h1
  have h2 := wordAbs_pos (2 ^ 52)
  have h3 : wSub.toNat = 0x3810000000000000 := rfl
  rcases lt_or_ge (2 ^ 52) (ExecFloat.Binary.toNatBits (ExecFloat.Binary.sqrt (fsF x y)) % 2 ^ 63) with h | h
  · linarith only [h1.2.2 h, h2]
  · omega

/-- **The two programs compute the same function.** -/
theorem hfFast_eq (x y : Binary32) : hfFast x y = hypotfCR x y := by
  unfold hfFast
  split_ifs with hw hn
  all_goals first
    | rfl
    | (obtain ⟨hx, hy, h0⟩ := win_fin hw
       have ht : ftW x y = bits64 (rF x y) := by rw [ftW, fsF_eq hx hy h0]; rfl
       rw [hypotfCR, hShell_fin _ hx hy, crKer]
       have e : hkF (X64 x) (X64 y) =
           if ((bits64 (rF x y) + wNear) &&& 0x1fffffff#64).toNat < (5#64).toNat then
             hkSlow (sqF x) (sqF y) (sF x y) (bits64 (rF x y))
           else ExecFloat.Binary.ofNatBits (bits64 (rF x y)).toNat := rfl
       rw [e, ← ht]
       first
         | rw [ite_eq_left hn, fsF_eq hx hy h0]
         | rw [ite_eq_right hn])

/-- **`mathri_hypotf_cr` with FMA is correctly rounded.** -/
theorem hfFastFn_spec : HypotSpec32CR hfFastFn.run := by
  rw [show hfFastFn.run = hypotfCR from funext₂ fun x y => (hfFastFn_run x y).trans (hfFast_eq x y)]
  exact hypotfCR_spec

end Mathri.Hypot.F32
