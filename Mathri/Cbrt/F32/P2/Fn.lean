/-
`mathri_cbrtf_p2` in every rounding mode, with FMA or without: on a normal `x`, the reduction of
`mathri_cbrtf_cr` with FMA (`Mathri.Cbrt.F32.u_red`), `∛x = g·(1 + W)`, and a polynomial of degree 2
(`Mathri.Cbrt.TabPoly.cube2`), in binary64:

    t = M·R[j] - 1;    (float)(g + g·(t·(c2·t + c1)))

within `2^-29` of `∛x` before the last rounding, which in a directed mode may add two units across a
power of two. The integer program of `mathri_cbrtf_cr_d5` serves the other `x`, called cold.
-/
module

public import Mathri.Cbrt.F32.Red
public import Mathri.Cbrt.Spec
public import Mathri.Cbrt.TabPoly
public import Mathri.F64.MulAddM
public import Mathri.IR.Cold
import Mathri.Cbrt.F32.CR.Spec
import Mathri.Cbrt.F32.Magic
import Mathri.F32.Cmp
import Mathri.F32.RoundUlp
import Mathri.F32.CellIn

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real

set_option exponentiation.threshold 2000

/-- `t`. -/
def q2T (m : Mode) (b : Bool) (u : BitVec 32) : Binary64 := maM m b (uSig u) (uR u) (f64w wNeg1)

/-- The result in binary64. -/
def q2Y (m : Mode) (b : Bool) (g t : Binary64) : Binary64 :=
  maM m b g (ExecFloat.Binary.mul t (maM m b (f64w TabPoly.w2_2) t (f64w TabPoly.w2_1)) m) g

/-- The model. -/
noncomputable def q2F (m : Mode) (b : Bool) (x : Binary32) : Binary32 :=
  if uNormal (bits32 x) then rndM m (q2Y m b (uG (bits32 x)) (q2T m b (bits32 x))) else fn.runM m x

/-- The program. -/
def q2Fn (b : Bool) (slowName name : String) : Fn1 := ⟨name,
  uGLetsIR
    -- t: [t, g, k, N, j, a, u, x]
    (.let_ "t" (.note (.rem "t = M*R[j] - 1, |t| <= 299/65536.") (maIR b uSigIR uRIR (.f64 wNeg1)))
      (.note (.rem "g*cbrt(1 + t), by a quadratic.") <| .rnd (maIR b (v# 1)
        (.mul64 (v# 0) (maIR b (.f64 TabPoly.w2_2) (v# 0) (.f64 TabPoly.w2_1))) (v# 1))))
    (.note (.rem "\nSubnormals, zero, infinities and NaN.") (fn.cold slowName (v# 2)))⟩

theorem q2Fn_runM (m : Mode) (b : Bool) (slowName name : String) (x : Binary32) :
    (q2Fn b slowName name).runM m x = q2F m b x := by
  unfold q2Fn uGLetsIR q2F Fn1.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  refine if_congr Iff.rfl ?_ rfl
  cases b <;> rfl

private theorem self (a : ℝ) : |a - a| ≤ 0 := by rw [sub_self, abs_zero]

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (f64w w) ∧ |val (f64w w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  refine ⟨f, by rw [show val (f64w w) = _ from v, sub_self, abs_zero], ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this

/-- **Before the last rounding.** -/
private theorem q2Y_err (m : Mode) (b : Bool) {x : Binary32} (hn : uNormal (bits32 x)) :
    Fin64 (q2Y m b (uG (bits32 x)) (q2T m b (bits32 x))) ∧
      |val (q2Y m b (uG (bits32 x)) (q2T m b (bits32 x))) - cbrt (Mathri.F32.val x)| ≤
        1 / 2 ^ 28 * |cbrt (Mathri.F32.val x)| := by
  obtain ⟨W, fg, fs, fr, g1, g2, hv, hW, s1, s2, r1, r2, -, -, ht, hc⟩ := u_red hn
  have hg0 := abs_nonneg (val (uG (bits32 x)))
  have hW' := abs_le.1 hW
  -- `t`
  have fo : Fin64 (f64w wNeg1) := (of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)).1
  have vo : val (f64w wNeg1) = -1 :=
    (show _ = _ from (of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)).2).trans
      (by norm_num)
  obtain ⟨ft, et⟩ := maME m b fs fr fo (self _) (self _) (self _)
    (abs_le.2 ⟨by linarith only [s1], s2⟩) (abs_le.2 ⟨by linarith only [r1], r2⟩)
    (show |val (f64w wNeg1)| ≤ 1 by rw [vo]; norm_num) (by norm_num)
  replace et := et.trans (show _ ≤ (1 : ℝ) / 2 ^ 48 by norm_num)
  rw [vo] at et
  change Fin64 (q2T m b (bits32 x)) at ft
  change |val (q2T m b (bits32 x)) - _| ≤ _ at et
  generalize q2T m b (bits32 x) = t at *
  generalize val (uSig (bits32 x)) * val (uR (bits32 x)) = X at *
  have ht1 : |val t| ≤ 29901 / 6553600 := by
    have h := (abs_le_of_sub et).trans (add_le_add_left ht _)
    exact h.trans (by norm_num)
  have ht' : |val t| ≤ 1 / 200 := ht1.trans (by norm_num)
  -- the polynomial
  have hp := near_of_cube (A := 1 + TabPoly.poly2 (val t)) (B := 1 + W)
    (by rwa [add_sub_cancel_left]) (e := 11 / 2 ^ 31) (by
      rw [show (1 + TabPoly.poly2 (val t)) ^ 3 - (1 + W) ^ 3 =
        ((1 + TabPoly.poly2 (val t)) ^ 3 - (1 + val t)) + (val t - (X + -1)) +
          -((1 + W) ^ 3 - X) by ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg]
      exact (add_le_add (add_le_add (TabPoly.cube2 ht1) et) hc).trans (by norm_num)) (by norm_num)
  rw [show 1 + TabPoly.poly2 (val t) - (1 + W) = TabPoly.poly2 (val t) - W by ring] at hp
  obtain ⟨f1, q1, b1⟩ := coef TabPoly.q2_1_ok (1 / 2) (by unfold TabPoly.q2_1; norm_num [abs_le])
  obtain ⟨f2, q2, b2⟩ := coef TabPoly.q2_2_ok (1 / 8) (by unfold TabPoly.q2_2; norm_num [abs_le])
  push_cast at b1 b2
  obtain ⟨fc, ec⟩ := maME m b f2 ft f1 q2 (self _) q1 b2 ht' b1 (by norm_num)
  replace ec := ec.trans (show _ ≤ (1 : ℝ) / 2 ^ 51 by norm_num)
  have kc : |(TabPoly.q2_2 : ℝ) * val t + TabPoly.q2_1| ≤ 1 :=
    (abs_add_le _ _).trans ((add_le_add (pm b2 ht') b1).trans (by norm_num))
  unfold q2Y
  generalize maM m b (f64w TabPoly.w2_2) t (f64w TabPoly.w2_1) = c at *
  generalize uG (bits32 x) = g at *
  -- `P`
  have kc' : |val c| ≤ 2 := (abs_le_of_sub ec).trans ((add_le_add_left kc _).trans (by norm_num))
  obtain ⟨fP, eP, -⟩ := rm_mul m ft fc ht' kc' (by norm_num)
  have eP' : |val (ExecFloat.Binary.mul t c m) - TabPoly.poly2 (val t)| ≤ 1 / 2 ^ 51 := by
    rw [show val (ExecFloat.Binary.mul t c m) - TabPoly.poly2 (val t) =
      (val (ExecFloat.Binary.mul t c m) - val t * val c) +
        val t * (val c - ((TabPoly.q2_2 : ℝ) * val t + TabPoly.q2_1)) by unfold TabPoly.poly2; ring]
    refine (abs_add_le _ _).trans ?_
    have k1 := mul_le_mul_of_nonneg_left (pm ht' kc') (by norm_num [u] : (0 : ℝ) ≤ 2 * u)
    refine (add_le_add (eP.trans (add_le_add_left k1 _)) (pm ht' ec)).trans (by norm_num [u, η])
  have hPs : |TabPoly.poly2 (val t)| ≤ 1 / 100 := by
    refine (abs_le_of_sub hp).trans ((add_le_add_left hW _).trans (by norm_num))
  have hm : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 * |val g| := by
    have : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-52 : ℤ) := by norm_num
    generalize (2 : ℝ) ^ (-52 : ℤ) = q at *
    generalize (1 : ℝ) / 2 ^ 998 = n at *
    linarith only [this, g1]
  obtain ⟨fy, ey⟩ := maME m b fg fP fg (self _) eP' (self _) le_rfl hPs le_rfl (by
    have : (2 : ℝ) ^ 43 * 2 ≤ 2 ^ 60 := by norm_num
    linarith only [this, g2])
  refine ⟨fy, ?_⟩
  have h1 : 998 / 1000 * |val g| ≤ |cbrt (Mathri.F32.val x)| := by
    rw [hv, abs_mul, abs_of_pos (show 0 < 1 + W by linarith only [hW'.1])]
    have := mul_le_mul_of_nonneg_left hW'.1 hg0
    linarith only [this, hg0]
  have h2 : |val g * TabPoly.poly2 (val t) + val g -
      cbrt (Mathri.F32.val x)| ≤ |val g| * (11 / 2 ^ 31 / (298 / 100)) := by
    rw [hv, show val g * TabPoly.poly2 (val t) + val g - val g * (1 + W) =
      val g * (TabPoly.poly2 (val t) - W) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hp hg0
  refine (abs_sub_le _ _ _).trans ((add_le_add ey h2).trans ?_)
  generalize (1 : ℝ) / 2 ^ 998 = n at *
  linarith only [h1, hm, hg0]

/-- The slow path, correctly rounded in the mode, is within one unit. -/
private theorem slow_err (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x) :
    Mathri.F32.Fin32 (fn.runM m x) ∧ |Mathri.F32.val (fn.runM m x) - cbrt (Mathri.F32.val x)| ≤
      2 ^ (2 : ℤ) * Mathri.F32.ulp (cbrt (Mathri.F32.val x)) := by
  have hu : 0 ≤ Mathri.F32.ulp (cbrt (Mathri.F32.val x)) := by
    obtain ⟨c, -, hc, -⟩ := Mathri.F32.ulp_spec (cbrt (Mathri.F32.val x))
    rw [hc]; positivity
  by_cases h0 : Mathri.F32.val x = 0
  · rw [(fn_spec m).2.2.2.2 x hx h0, h0, cbrt_zero, sub_zero, abs_zero]
    rw [h0, cbrt_zero] at hu
    exact ⟨hx, mul_nonneg (by positivity) hu⟩
  obtain ⟨hT1, hT⟩ := cbrt_range hx h0
  have h := (fn_spec m).1 x hx h0
  have ge : (2 : ℝ) ^ 43 = 2 ^ (43 : ℤ) := by norm_num
  rw [ge] at hT
  obtain ⟨v1, v2⟩ := abs_le.1 hT
  have p1 : Model.roundAt Mathri.F32.fmt ((2 : ℝ) ^ (43 : ℤ)) m = 2 ^ (43 : ℤ) :=
    Model.roundAt_of_genericFormat Mathri.F32.fmt
      ((Mathri.F32.onGrid_iff _).2 ⟨1, 43, by norm_num, by norm_num, by norm_num⟩) m
  have p2 : Model.roundAt Mathri.F32.fmt (-(2 : ℝ) ^ (43 : ℤ)) m = -2 ^ (43 : ℤ) :=
    Model.roundAt_of_genericFormat Mathri.F32.fmt
      ((Mathri.F32.onGrid_iff _).2 ⟨-1, 43, by norm_num, by norm_num, by norm_num⟩) m
  have hr : |Model.roundAt Mathri.F32.fmt (cbrt (Mathri.F32.val x)) m| ≤ Mathri.F32.maxR := by
    refine (abs_le.2 ⟨p2 ▸ Model.roundAt_mono Mathri.F32.fmt v1 m,
      p1 ▸ Model.roundAt_mono Mathri.F32.fmt v2 m⟩).trans ?_
    rw [Mathri.F32.maxR, Mathri.F32.posMax_eq]; norm_num
  unfold Mathri.F32.IsRound at h
  rw [ite_eq_left hr] at h
  obtain ⟨hf, hy, -⟩ := h
  refine ⟨hf, ?_⟩
  rw [hy]
  refine (Mathri.F32.roundAt_err_ulp m _).trans ?_
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  linarith only [hu]

/-- **The program keeps its promise in every rounding mode.** -/
theorem q2Fn_specM (m : Mode) (b : Bool) (slowName name : String) :
    CbrtSpec32 ((q2Fn b slowName name).runM m) 2 := by
  rw [show (q2Fn b slowName name).runM m = q2F m b from funext (q2Fn_runM m b slowName name)]
  have hslow : ∀ {x : Binary32}, ¬ uNormal (bits32 x) → q2F m b x = fn.runM m x := fun h => by
    unfold q2F; rw [ite_eq_right h]
  obtain ⟨-, e1, e2, e3, e4⟩ := fn_spec m
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases h : uNormal (bits32 x)
    · unfold q2F
      rw [ite_eq_left h]
      obtain ⟨-, -, h0⟩ := uNormal_spec h
      obtain ⟨fy, ey⟩ := q2Y_err m b h
      obtain ⟨hT1, hT2⟩ := cbrt_range hx h0
      have hyb : |val (q2Y m b (uG (bits32 x)) (q2T m b (bits32 x)))| ≤ 2 ^ 44 := by
        have := abs_le_of_sub ey
        norm_num at hT2 this ⊢
        linarith only [this, hT2]
      obtain ⟨f32, v32⟩ := Mathri.F32.rndM_roundAt m fy (hyb.trans (by
        rw [Mathri.F32.posMax_eq]; norm_num))
      refine ⟨f32, ?_⟩
      rw [v32]
      refine (round_close m hT1 (by norm_num) (by norm_num) ey).trans ?_
      refine mul_le_mul_of_nonneg_right (by norm_num) ?_
      obtain ⟨c, -, hc, -⟩ := Mathri.F32.ulp_spec (cbrt (Mathri.F32.val x))
      rw [hc]; positivity
    · rw [hslow h]; exact slow_err m hx
  · rw [hslow (by decide)]; exact e1
  · rw [hslow (by decide)]; exact e2
  · rw [hslow (fun h => ?_)]
    · exact e3 x hx
    · have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (h1.symm.trans (uNormal_spec h).2.1)
  · rw [hslow (fun h => (uNormal_spec h).2.2 h0)]; exact e4 x hx h0

/-- **The program keeps its promise.** -/
theorem q2Fn_spec (b : Bool) (slowName name : String) : CbrtSpec32 (q2Fn b slowName name).run 2 := by
  rw [show (q2Fn b slowName name).run = (q2Fn b slowName name).runM .nearest from
    funext fun x => (Fn1.runM_nearest _ x).symm]
  exact q2Fn_specM .nearest b slowName name

end Mathri.Cbrt.F32
