/-
The binary64 `cot` with FMA in one path for every finite `|x| ≥ 2^-27` (`cotWFn`): `cot x = -tan(x + π/2)`, so it is
the reduction of `tan` in the directed modes (`Mathri.Sin.wRedM`) and its kernel (`Mathri.Tan.tqKerM`) a quarter turn
on, `64` rows of the table, rounded once. Any other input goes to another program of `cot`.
-/
module

public import Mathri.Tan.F64.AnyMode.Wide
public import Mathri.Special.Cot.Spec
public import Mathri.Sin.F64.TableData
import Mathri.Tan.F64.AnyMode.WideSpec
import Mathri.Tan.F64.TableRot
import Mathri.Sin.F64.CR.FastTable
import Mathri.Cos.F64.Fn
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `(q0, rr, inv)`: `-cot x ≈ q0 + rr·inv`. -/
noncomputable def cotWQ (vec : Bool) (ws : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  tqKerM ws .nearest ((wRedM vec .nearest x).1 + 64#32) (wRedM vec .nearest x).2.1 (wRedM vec .nearest x).2.2
    (ExecFloat.Binary.add (wRedM vec .nearest x).2.1 (wRedM vec .nearest x).2.2 .nearest)

/-- The words of `2^-27 ≤ |x| < 2^1024`. -/
def cotWCond (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 0x3e40000000000000#64).toNat <
    (0x41b0000000000000#64).toNat

instance (x : Binary64) : Decidable (cotWCond x) := by unfold cotWCond; infer_instance

/-- The program, `slow` called `sname` where the path does not reach. -/
def cotWFn (vec : Bool) (ws : List (BitVec 64)) (name sname : String) (slow : Fn1D) : Fn1D := ⟨name,
  .note (.rem "cot x = -tan(x + pi/2) for 2^-27 <= |x| < 2^1024, and another program for the rest.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (.isub (v# 0) (.word (0x3e40000000000000#64))) (.word (0x41b0000000000000#64))) true)
      (.unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
        (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) (wRedName vec) .hot (wRedIR vec)
          (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
        (.note (.rem "pi/2 is 64 rows.") <|
         .let_ "i1" (.iadd (v# 2) (.word 64#32))
        (.let_ "r" (.add64 (v# 2) (v# 1))
        (unpack3 (tqCall ws (v# 1) (v# 3) (v# 2) (v# 0))
          (.neg64 (.fma64 (v# 1) (v# 0) (v# 2)))))))
      (.call (ps := [.f64]) sname .dontCare slow.body (.tcons (v# 2) .tnil) (params := ["x"]))))⟩

theorem cotWFn_run (vec : Bool) (ws : List (BitVec 64)) (name sname : String) (slow : Fn1D) (x : Binary64) :
    (cotWFn vec ws name sname slow).run x =
      if cotWCond x then -ExecFloat.Binary.fma (cotWQ vec ws x).2.1 (cotWQ vec ws x).2.2 (cotWQ vec ws x).1 .nearest
      else slow.run x := by
  have h := wRedIR_evalM vec .nearest x
  have hs : slow.body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = slow.run x := by
    rw [← Fn1D.runM_nearest]; rfl
  rw [← Fn1D.runM_nearest]
  unfold cotWFn Fn1D.runM cotWCond unpack3 tqCall
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs with h1
  · rw [h]
    simp only [tqKerIR_evalM, cotWQ]
  · exact hs

private theorem cotW_cond {x : Binary64} (h : cotWCond x) : Fin64 x ∧ 1 / 2 ^ 27 ≤ |val x| := by
  unfold cotWCond at h
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, word64_abs_toNat, show (0x3e40000000000000#64).toNat = 996 * 2 ^ 52 from rfl,
    show (0x41b0000000000000#64).toNat = 1051 * 2 ^ 52 from rfl] at h
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
  exact ⟨hx, by rwa [show (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 by norm_num] at this⟩

/-- **Within one ulp** on the path. -/
private theorem cotW_near (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 (-ExecFloat.Binary.fma (cotWQ vec T.ws x).2.1 (cotWQ vec T.ws x).2.2 (cotWQ vec T.ws x).1 .nearest) ∧
      |val (-ExecFloat.Binary.fma (cotWQ vec T.ws x).2.1 (cotWQ vec T.ws x).2.2 (cotWQ vec T.ws x).1 .nearest) -
        Real.cot (val x)| ≤ ulp (Real.cot (val x)) := by
  obtain ⟨K, hidx, frh, frl, hr, hh, hrh0, hρ1, hrel⟩ := wRedM_ok vec .nearest hx hlo
  have hs1 := tnSin_low hx hlo
  have hc1 := Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have rel := tw_rel (onGrid_val hx) hlo
  have le70 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61 := by norm_num
  have gS := qk_sin_ge K hr
  rw [show K * Real.pi / 128 + (val x - K * Real.pi / 128) = val x by ring] at gS
  have gC := qk_sin_ge (K + 64) hr
  rw [show ((K + 64 : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128) = val x + Real.pi / 2 by push_cast; ring,
    Real.sin_add_pi_div_two] at gC
  obtain ⟨sR, sL⟩ := hrel _ gS (le70.trans hs1) (fun h => (rel h).1) (fun _ => hs1)
  obtain ⟨cR, cL⟩ := hrel _ gC (le70.trans hc1) (fun h => (rel h).2) (fun _ => hc1)
  have es : |Real.sin (val x + Real.pi / 2)| = |Real.cos (val x)| := by rw [Real.sin_add_pi_div_two]
  have ec : |Real.cos (val x + Real.pi / 2)| = |Real.sin (val x)| := by rw [Real.cos_add_pi_div_two, abs_neg]
  have er : val x + Real.pi / 2 - ((K + 64 : ℤ) : ℝ) * Real.pi / 128 = val x - K * Real.pi / 128 := by
    push_cast; ring
  have et : Real.tan (val x + Real.pi / 2) = -Real.cot (val x) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.cot_eq_cos_div_sin, div_neg]
  obtain ⟨fq, -, -, -, fr, fi, e1, -⟩ :=
    tqKerM_near_of hok hcr hw .nearest (R := ((wRedM vec .nearest x).1 + 64#32, (wRedM vec .nearest x).2))
      (X := val x + Real.pi / 2) (Mathri.Cos.idx_add64 hidx) frh frl (by rw [er]; exact hr) hh hrh0 hρ1
      (by rw [es]; exact hc1) (by rw [ec]; exact hs1) (by rw [er, es]; exact cR) (by rw [es]; exact cL)
      (by rw [er, ec]; exact sR) (by rw [ec]; exact sL)
  have y2 : |Real.tan (val x + Real.pi / 2)| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, es, ec, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hs1)]
    linarith only [hs1, Real.abs_cos_le_one (val x)]
  unfold cotWQ
  dsimp only at fq fr fi e1
  generalize tqKerM T.ws .nearest ((wRedM vec .nearest x).1 + 64#32) (wRedM vec .nearest x).2.1
    (wRedM vec .nearest x).2.2 (ExecFloat.Binary.add (wRedM vec .nearest x).2.1 (wRedM vec .nearest x).2.2 .nearest) =
    q at fq fr fi e1 ⊢
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hy0 := abs_nonneg (Real.tan (val x + Real.pi / 2))
  have b := abs_le_of_sub e1
  rw [add_comm] at b
  obtain ⟨f, v⟩ := fmaM_val .nearest fr fi fq (by linarith only [b, y2, big])
  refine ⟨neg_fin f, ?_⟩
  rw [val_neg f, ← neg_neg (Real.cot (val x)), ← et, ulp_neg, show
    -val (ExecFloat.Binary.fma q.2.1 q.2.2 q.1 .nearest) - -Real.tan (val x + Real.pi / 2) =
      -(val (ExecFloat.Binary.fma q.2.1 q.2.2 q.1 .nearest) - Real.tan (val x + Real.pi / 2)) by ring, abs_neg, v, add_comm]
  refine faithful (e1.trans ?_)
  have h2 := ulp_ge (Real.tan (val x + Real.pi / 2))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h2
  linarith only [h2, hy0]

/-- **`cot` within one ulp**, for a `slow` that is so. -/
theorem cotWFn_pole (vec : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) {slow : Fn1D}
    (hs : PoleSpec64 Real.cot slow.run 0) (name sname : String) :
    PoleSpec64 Real.cot (cotWFn vec T.ws name sname slow).run 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have out : ∀ x, ¬ cotWCond x → (cotWFn vec T.ws name sname slow).run x = slow.run x := fun x h => by
    rw [cotWFn_run, ite_eq_right h]
  have z : ∀ w : Nat, w = 0 ∨ w = 0x8000000000000000 → ¬ cotWCond (ExecFloat.Binary.ofNatBits w) := by
    rintro w (rfl | rfl) <;> decide +kernel
  refine ⟨fun x hx h0 => ?_, by rw [out _ (z _ (.inl rfl))]; exact h2, by rw [out _ (z _ (.inr rfl))]; exact h3,
    fun x hx => by rw [out x (fun h => hx (cotW_cond h).1)]; exact h4 x hx⟩
  by_cases h : cotWCond x
  · rw [cotWFn_run, ite_eq_left h]
    obtain ⟨f, e⟩ := cotW_near vec hok hcr hw hx (cotW_cond h).2
    exact Or.inl ⟨f, by rw [zpow_zero, one_mul]; exact e⟩
  · rw [out x h]; exact h1 x hx h0

end Mathri.Special.Cot
