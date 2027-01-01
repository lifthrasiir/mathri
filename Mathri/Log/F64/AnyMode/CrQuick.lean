/-
The `cr` fast path of the binary64 `log`, `log2` and `log10` in the caller's rounding mode
(`Mathri.Log.lcrFn`) with fewer operations, as `Mathri.Log.F64.CR.Quick` in round-to-nearest: the two ends of
the test are compared as numbers, and base 2 has the front of `Mathri.Log.F64.CR.Base2`. NaN or the result
rounded in the mode, on every `x` (`lcrQF_spec`).
-/
module

public import Mathri.Log.F64.CR.Base2
import Mathri.Log2.F64.P1.Spec
import Mathri.Log.F64.CR.FastSpec
import Mathri.F64.ModeZiv
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- The test: `h + (l - e)` if it is not below `h + (l + e)`, else NaN. -/
noncomputable def lcrTestQ (m : Mode) (h l e : Binary64) : Binary64 :=
  let lb := ExecFloat.Binary.add h (ExecFloat.Binary.sub l e m) m
  let ub := ExecFloat.Binary.add h (ExecFloat.Binary.add l e m) m
  if lb < ub then altNaN64 else lb

/-- The kernel and the test. -/
noncomputable def lcrMainQ (m : Mode) (two e : Bool) (P : LFWords) (cE : Nat) (x : Binary64) : Binary64 :=
  let v := lcrV m P x
  let s := lcrSQ m two P x
  let t := lcrT m e P v
  lcrTestQ m (lcrH m s t) (lcrL m P v s t (lcrA m e P v (lcrLoQ m two P x) t)) (lcrE m cE v (lcrH m s t))

/-- The whole program: `two` for `log2`, whose powers of two are exact. -/
noncomputable def lcrQF (m : Mode) (two e : Bool) (P : LFWords) (cE : Nat) (x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  if (ix - wMinN).toNat < wNormW.toNat then
    if ix = 0x3ff0000000000000#64 then d64 0
    else if two = true ∧ ix &&& 0x000fffffffffffff#64 = 0#64 then
      ExecFloat.Binary.sub (cvt64M m (ix >>> 52)) (d64 0x408ff80000000000) m
    else lcrMainQ m two e P cE x
  else altNaN64

/-! ## The program -/

/-- The kernel and the test on `[a, t, s, v]`. -/
def lcrEndQIR (P : LFWords) (cE : Nat) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  -- l0: [h, a, t, s, v]
  (.let_ "l0" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
  -- v2: [l0, h, a, t, s, v]
  (.let_ "v2" (.mul64 (v# 5) (v# 5))
  -- l: [v2, l0, h, a, t, s, v]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 6) (.f64 P.p5) (.f64 P.p4))
          (.fma64 (v# 6) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 6) (.f64 P.p1) (.f64 P.p0)))
      (v# 1))
  -- e: [l, v2, l0, h, a, t, s, v]
  (.let_ "e" (.fma64 (v# 1) (.f64 cE) (.mul64 (.ofBits64 (.and (.bits64 (v# 3))
      (.word 0x7fffffffffffffff#64))) (.f64 lcrW69)))
  -- [e, l, v2, l0, h, a, t, s, v]
  (.note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error. If \
      they differ, return NaN (undecided).") <|
   .let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
    (.ite (.lt64 (v# 1) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64)) (v# 1))))))))

theorem lcrEndQIR_evalM (P : LFWords) (cE : Nat) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (v s t a : Binary64) (ρ : Env Γ) :
    (lcrEndQIR P cE).evalM m pool (.cons a (.cons t (.cons s (.cons v ρ)))) =
      lcrTestQ m (lcrH m s t) (lcrL m P v s t a) (lcrE m cE v (lcrH m s t)) := by
  simp only [lcrEndQIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- The main path on `x`. -/
def lcrMainQIR (two e : Bool) (P : LFWords) (cE : Nat) : Exp [.f64] .f64 :=
  lfFrontQIR two P
    -- [lo, s, kf, v, …, x]
    (.note (.rem "\nt + a = v times the slope of the log at 1") <|
     .let_ "t" (if e then v# 3 else .mul64 (v# 3) (.f64 P.c0h))
    -- [t, lo, s, kf, v, …]
    (.let_ "a" (if e then v# 1 else .add64 (.fma64 (v# 4) (.f64 P.c0h) (.neg64 (v# 0)))
        (.fma64 (v# 4) (.f64 P.c0l) (v# 1)))
    -- [a, t, lo, s, kf, v, …]
    (.let_ "v" (v# 5) (.let_ "s" (v# 4)
    -- [s, v, a, t, …]
    (.let_ "t'" (v# 3) (.let_ "a'" (v# 3)
      (lcrEndQIR P cE)))))))

private theorem lcrMainQIR_evalM (two e : Bool) (P : LFWords) (cE : Nat) (m : Mode)
    (pool : Nat → Binary32) (x : Binary64) :
    (lcrMainQIR two e P cE).evalM m pool (.cons x .nil) = lcrMainQ m two e P cE x := by
  unfold lcrMainQIR lcrMainQ
  rw [lfFrontQIR_evalM]
  cases e <;>
    simp only [Exp.evalM, Env.get, lcrEndQIR_evalM, lcrT, lcrA, d64, Bool.false_eq_true, ↓reduceIte]

/-- The program. -/
def lcrQFn (two e : Bool) (P : LFWords) (cE : Nat) (name : String) : Fn1D :=
  ⟨name, .note (.rem "Positive normal x only; NaN (undecided) on all other inputs.") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
      (.ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.f64 0)
        (if two then
          .ite (.eq (.and (.bits64 (v# 0)) (.word 0x000fffffffffffff#64)) (.word 0#64))
            (.sub64 (.cvt64 (.shr (.bits64 (v# 0)) 52)) (.f64 0x408ff80000000000))
            (lcrMainQIR two e P cE)
        else lcrMainQIR two e P cE))
      (.ofBits64 (.word 0x7ff8000000000000#64))⟩

theorem lcrQFn_runM (two e : Bool) (P : LFWords) (cE : Nat) (name : String) (m : Mode)
    (x : Binary64) : (lcrQFn two e P cE name).runM m x = lcrQF m two e P cE x := by
  unfold lcrQFn Fn1D.runM lcrQF
  cases two <;>
    simp only [Exp.evalM, Env.get, lcrMainQIR_evalM, decide_eq_true_eq, Bool.false_eq_true,
      ↓reduceIte, false_and, true_and] <;> rfl

/-! ## The error -/

/-- **The test**: NaN or `Y` rounded in the mode (`lcrTest_spec`). -/
theorem lcrTestQ_spec (m : Mode) {h l e : Binary64} {Y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (fe : Fin64 e) (hy : |val h + val l - Y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 1)
    (hl : |val l| ≤ 1) (hH : |val h| ≤ 2 ^ 11)
    (hm : δ + (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 ≤ val e)
    (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Y|) (h2 : |Y| ≤ 2 ^ (900 : ℤ)) :
    lcrTestQ m h l e = altNaN64 ∨ IsRound m Y (lcrTestQ m h l e) := by
  unfold lcrTestQ
  dsimp only
  split_ifs with hc
  · exact .inl rfl
  right
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 13 → |x| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hsb : |val l - val e| ≤ 2 := by
    have := abs_sub (val l) (val e); rw [abs_of_nonneg he0] at this; linarith only [this, hl, he1]
  have hab : |val l + val e| ≤ 2 := by
    have := abs_add_le (val l) (val e); rw [abs_of_nonneg he0] at this
    linarith only [this, hl, he1]
  obtain ⟨fs, vs⟩ := subM_spec m fl fe (big (hsb.trans (by norm_num)))
  obtain ⟨fa, va⟩ := addM_spec m fl fe (big (hab.trans (by norm_num)))
  have rs := lcr_rnd m (val l - val e)
  have ra := lcr_rnd m (val l + val e)
  rw [← vs] at rs
  rw [← va] at ra
  set s := ExecFloat.Binary.sub l e m
  set a := ExecFloat.Binary.add l e m
  have hb : ∀ z : ℝ, |z| ≤ |val l| + val e → (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 ≥
      |z| / 2 ^ 52 + 1 / 2 ^ 199 := fun z hz => by
    have := div_le_div_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    linarith only [this]
  have ds : |val s - (val l - val e)| ≤ (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 :=
    rs.trans (hb _ (by
      have := abs_sub (val l) (val e); rwa [abs_of_nonneg he0] at this))
  have da : |val a - (val l + val e)| ≤ (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 :=
    ra.trans (hb _ (by
      have := abs_add_le (val l) (val e); rwa [abs_of_nonneg he0] at this))
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨s1, s2⟩ := abs_le.1 ds
  obtain ⟨a1, a2⟩ := abs_le.1 da
  have hlo : val h + val s ≤ Y := by linarith only [y2, s2, hm]
  have hhi : Y ≤ val h + val a := by linarith only [y1, a1, hm]
  have l1 := abs_le.1 hl
  have h1' := abs_le.1 hH
  have q : (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 ≤ 1 := by linarith only [hl, he1]
  obtain ⟨f1, v1⟩ := addM_spec m fh fs (big (abs_le.2
    ⟨by linarith only [h1'.1, s1, l1.1, he1, q], by linarith only [h1'.2, s2, l1.2, he0, q]⟩))
  obtain ⟨f2, v2⟩ := addM_spec m fh fa (big (abs_le.2
    ⟨by linarith only [h1'.1, a1, l1.1, he0, q], by linarith only [h1'.2, a2, l1.2, he1, q]⟩))
  have heq : val (ExecFloat.Binary.add h s m) = val (ExecFloat.Binary.add h a m) := by
    rw [lt_iff f1 f2, not_lt] at hc
    refine le_antisymm ?_ hc
    rw [v1, v2, vs, va]
    exact Model.roundAt_mono fmt (by
      have := Model.roundAt_mono fmt (show val l - val e ≤ val l + val e by linarith only [he0]) m
      linarith only [this]) m
  refine isRound_mid f1 ?_ h1 h2
  rw [v1, v2] at heq
  rw [v1]
  exact (roundAtM_squeeze m hlo hhi heq).symm

/-- **The kernel and the test**: NaN or `Y` rounded in the mode (`lcrEnd_spec`). -/
theorem lcrEndQ_spec (m : Mode) {P : LFWords} {L : ℝ} {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5) {cE2 : Nat}
    (hcE : decodes cE2 (2 * cE / 2 ^ 53) = true)
    {v s t a : Binary64} {Y : ℝ} (F : LCRFront L v s t a Y) :
    lcrTestQ m (lcrH m s t) (lcrL m P v s t a) (lcrE m cE2 v (lcrH m s t)) = altNaN64 ∨
      IsRound m Y (lcrTestQ m (lcrH m s t) (lcrL m P v s t a) (lcrE m cE2 v (lcrH m s t))) := by
  obtain ⟨⟨fh, fl, hH, eh, c1, c2⟩, -⟩ := lcrKer_spec m hP (cE2 := cE2) F
  have hM0 := F.hM0
  have hvM := F.hvM
  have hst1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [F.hsb, F.htb])
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, -⟩, hc1⟩, hc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1
  replace hφ := cast hφ; replace hc1 := cast hc1; replace hc := cast hc
  push_cast at hB0 hB1 hφ hc1 hc
  obtain ⟨f69, w69⟩ := of_decodes (w := lcrW69) (q := 1 / 2 ^ 69) (by decide +kernel)
  push_cast at w69
  obtain ⟨fE, wE⟩ := of_decodes hcE
  push_cast at wE
  have hcE0 : 0 ≤ (cE : ℝ) := by linarith only [hc, hB0, hφ]
  have hv' : |val v| ≤ 3 / 512 := F.hv.trans (by norm_num)
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lcr_mul m F.fv F.fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  have hv2 : |val (ExecFloat.Binary.mul v v m)| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  obtain ⟨-, rh⟩ := lcr_add m F.fs F.ft (hst1.trans (by norm_num))
  change RndM (val (lcrH m s t)) _ at rh
  have hw1 : |(|val (lcrH m s t)|) * (1 / 2 ^ 69)| ≤ 1102 * (1 / 2 ^ 69) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hH (by positivity)
  obtain ⟨fab, vab⟩ := lfAbs_spec fh
  obtain ⟨fw, rw'⟩ := lcr_mul m fab f69 (by rw [vab, w69]; exact hw1.trans (by norm_num))
  rw [vab, w69] at rw'
  have bw : |val (ExecFloat.Binary.mul (lfAbs (lcrH m s t)) (d64 lcrW69) m)| ≤ 1 :=
    (rw'.abs_le hw1).2.trans (by norm_num)
  have bE : |val (d64 cE2)| ≤ 1 := by
    rw [wE, abs_of_nonneg (by positivity)]; linarith only [hc1]
  obtain ⟨fe, re⟩ := lcr_fma m fv2 fE fw hv2 bE bw (by norm_num)
  rw [wE] at re
  change Fin64 (lcrE m cE2 v (lcrH m s t)) at fe
  change RndM (val (lcrE m cE2 v (lcrH m s t))) _ at re
  have hM1 : |val s + val t| ≤ 2 ^ 11 := hst1.trans (by norm_num)
  obtain ⟨e0, e1, em⟩ := lf_widthM (le_trans (by norm_num) hB0 : (0 : ℝ) ≤ B) hφ (by simpa using hc) hc1 hW0 hW1 rfl hM0
    hM1 rv2 rh rw' re c1 c2
  generalize lcrL m P v s t a = l at *
  generalize lcrH m s t = h at *
  obtain ⟨M, hMst⟩ : ∃ M, |val s + val t| = M := ⟨_, rfl⟩
  rw [hMst] at hM0 hvM hM1 c1 c2 eh
  have hMn : 0 ≤ M := le_trans (by norm_num) hM0
  have hBW : (B : ℝ) * (val v * val v) ≤ 3 / 4 * (1 / 2 ^ 14) := mul_le_mul hB1 hW1 hW0 (by norm_num)
  have hBM : (B : ℝ) * (val v * val v) ≤ 3 / 4 * (M / 24) := mul_le_mul hB1 hvM hW0 (by norm_num)
  have hφB : (φ : ℝ) ≤ 16 := by linarith only [hc, hB0, hc1]
  have hφM : (83 / 10 * (B : ℝ) + φ) * (val v * val v) ≤ 23 * (M / 24) :=
    mul_le_mul (by linarith only [hB1, hφB]) hvM hW0 (by norm_num)
  have bl : |val l| ≤ 1 := by linarith only [c2, hBW, hM1]
  have hδb : |val h + val l - Y| ≤ M / 2 ^ 40 := by linarith only [c1, hφM, hMn]
  have hYh : |val h - Y| ≤ M / 20 := by
    have := abs_sub (val h + val l - Y) (val l)
    rw [show val h + val l - Y - val l = val h - Y by ring] at this
    linarith only [this, hδb, c2, hBM, hMn]
  have hhl : M - M / 10 ≤ |val h| := by
    have := abs_sub_abs_le_abs_sub (val s + val t) (val h)
    rw [abs_sub_comm] at this
    linarith only [this.trans eh, hMst, hM0]
  have hY1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Y| := by
    have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 61 := by
      rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := abs_sub_abs_le_abs_sub (val h) Y
    exact h900.trans (by linarith only [this, hYh, hhl, hM0])
  have hY2 : |Y| ≤ 2 ^ (900 : ℤ) := by
    have h1 : |Y| ≤ 2 ^ 13 := by
      have := abs_sub_abs_le_abs_sub Y (val h)
      rw [abs_sub_comm] at this
      linarith only [this, hYh, hH, hM1]
    refine h1.trans ?_
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact lcrTestQ_spec m fh fl fe le_rfl e0 e1 bl (hH.trans (by norm_num)) em hY1 hY2

/-- **NaN or rounded in the mode**, on every `x`; `two` only for `L = log 2`. -/
theorem lcrQF_spec (m : Mode) {two e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L)
    (he : e = true → L = 1) (h2 : two = true → L = Real.log 2) (hb : two = true → LFBase2 P)
    {B φ cE q0 q1 q2 q3 q4 q5 : ℚ}
    (hQ : LFPoly P (lfG L) 0 B φ cE q0 q1 q2 q3 q4 q5) {cE2 : Nat}
    (hcE : decodes cE2 (2 * cE / 2 ^ 53) = true) (x : Binary64) :
    lcrQF m two e P cE2 x = altNaN64 ∨ IsRound m (Real.log (val x) / L) (lcrQF m two e P cE2 x) := by
  -- off the main path the program is `lcrF`
  have h0 := lcrF_spec m hP he h2 hQ hcE x
  unfold lcrQF
  unfold lcrF at h0
  dsimp only at h0 ⊢
  split_ifs at h0 ⊢ with hc h1 h3
  · exact h0
  · exact h0
  · obtain ⟨hx, hn⟩ := lq64_cond hc
    have hx1 : val x ≠ 1 := by
      intro h
      apply h1
      rw [lf_eq_one hx h]
      decide +kernel
    exact lcrEndQ_spec m hQ hcE (lcrFrontQ m hP he hb hx hn hx1).1
  · exact h0

end Mathri.Log
