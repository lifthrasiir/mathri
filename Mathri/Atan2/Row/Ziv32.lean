/-
`atan2` correctly rounded to binary32 in any rounding mode on the rows of `Mathri.Atan2.Row`
(`zivFn`), with no test of the mode: the shell of `rowIR32W` around the kernel `kerM`, whose `v` is
within `2^-46` of `F = κ·atan2(y, x)`, and a test that holds for every mode and every size of the result:

    v·(1 - 2^-45) and v·(1 + 2^-45) round to one binary32, in the caller's mode  →  rnd(v)

`F` and `v` lie between the two, and rounding is monotone. Where they differ, or outside the range of
the rows, `slow` (`zivFn_cases`).
-/
module

public import Mathri.Atan2.Row.Shell32W
public import Mathri.Atan2.Row.KerM
public import Mathri.IR.Cold
public import Mathri.F32.Directed
import Mathri.F64.ModeRound
import Mathri.F32.CellNeg
import Mathri.F32.Word
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

/-- `1 - 2^-45` and `1 + 2^-45`. -/
def wZlo : ℕ := 0x3fefffffffffff00
def wZhi : ℕ := 0x3ff0000000000080

/-- `v` rounded, if both ends of its interval round to one value; else `s`. -/
def zivF (m : Mode) (v : Binary64) (s : Binary32) : Binary32 :=
  if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m (mul64M m v (f64w wZlo)))) =
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m (mul64M m v (f64w wZhi)))) then rndM m v else s

/-! ## The program -/

/-- The kernel and the test, in a context `[g, C, t, c, b, a, …]`. -/
def zivIR (K : Tab) (slow : Exp (.f64 :: Ctx32) .f32) : Exp Ctx32 .f32 :=
  .let_ "v" (kerIR K true)
  (.note (.rem "\nRounding test, for every rounding mode: v is within 2^-46 of the result, relatively, so") <|
   .note (.rem "that where both ends round to one value the result does too; else the slow path.") <|
  .ite (.expect (.eq (.bits (.rnd (.mul64 (v# 0) (.f64 wZlo)))) (.bits (.rnd (.mul64 (v# 0) (.f64 wZhi))))) true)
    (.rnd (v# 0)) slow)

/-- The program; `slow` is called cold, as `cold`. `cl` is the clamp of `rowIR32W`. -/
def zivFn (K : Tab) (cl : Bool) (slow : Fn2) (cold name : String) : Fn2 :=
  ⟨name, rowIR32W K cl (zivIR K (slow.cold cold (v# 17) (v# 16))) (slow.cold cold)⟩

private theorem kerIR_evalM (m : Mode) (K : Tab) {Γ : List Ty} (a b c t C g : Binary64) (ρ : Env Γ) :
    (kerIR K true).evalM m consts (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) =
      kerM m K a b c t C g := rfl

/-! ## The test -/

private theorem bits_inj {a b : Binary32} (h : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a) =
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits b)) : a = b := by
  have h' := congrArg BitVec.toNat h
  rw [F32.word32_toNat, F32.word32_toNat] at h'
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, h']

private theorem rndM_val (m : Mode) {a : Binary64} (ha : Fin64 a) (h : |val a| ≤ F32.maxR) :
    F32.val (rndM m a) = Model.roundAt F32.fmt (val a) m := by
  obtain ⟨-, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha h
  unfold rndM F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

private theorem z_spec : (Fin64 (f64w wZlo) ∧ val (f64w wZlo) = 1 - 1 / 2 ^ 45) ∧
    (Fin64 (f64w wZhi) ∧ val (f64w wZhi) = 1 + 1 / 2 ^ 45) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wZlo) (q := 1 - 1 / 2 ^ 45) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wZhi) (q := 1 + 1 / 2 ^ 45) (by decide +kernel)
  exact ⟨⟨f1, by rw [show f64w wZlo = ExecFloat.Binary.ofNatBits wZlo from rfl, v1]; push_cast; ring⟩,
    ⟨f2, by rw [show f64w wZhi = ExecFloat.Binary.ofNatBits wZhi from rfl, v2]; push_cast; ring⟩⟩

/-- **The test.** -/
theorem zivF_spec (m : Mode) {v : Binary64} {X : ℝ} (fv : Fin64 v) (h : |val v - X| ≤ 1 / 2 ^ 46 * |X|)
    (h0 : 1 / 2 ^ 300 ≤ |X|) (h4 : |X| ≤ 7) (s : Binary32) :
    zivF m v s = s ∨ F32.IsRound m X (zivF m v s) := by
  unfold zivF
  split_ifs with same
  swap
  · exact .inl rfl
  right
  have hM : (16 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨⟨f1, v1⟩, f2, v2⟩ := z_spec
  have X0 : 0 < |X| := lt_of_lt_of_le (by positivity) h0
  have n1 := abs_sub_abs_le_abs_sub (val v) X
  have n2 := abs_sub_abs_le_abs_sub X (val v)
  rw [abs_sub_comm] at n2
  have n3 : 1 / 2 ^ 46 * |X| ≤ 1 / 1000 * |X| := mul_le_mul_of_nonneg_right (by norm_num) X0.le
  have V8 : |val v| ≤ 8 := by linarith only [n1, h, n3, h4]
  have V0 : 1 / 2 ^ 301 ≤ |val v| := by
    have : (1 : ℝ) / 2 ^ 301 ≤ 999 / 1000 * (1 / 2 ^ 300) := by norm_num
    linarith only [n2, h, n3, h0, this]
  have Vp : 0 < |val v| := lt_of_lt_of_le (by positivity) V0
  -- the two products
  have pr : ∀ {c : Binary64} {κ : ℝ}, Fin64 c → val c = κ → 1 / 2 ≤ κ → κ ≤ 3 / 2 →
      Fin64 (mul64M m v c) ∧ |val (mul64M m v c) - val v * κ| ≤ 1 / 2 ^ 50 * |val v| ∧
        |val (mul64M m v c)| ≤ F32.maxR := by
    intro c κ fc vc k1 k2
    have e : |val v * val c| = |val v| * κ := by
      rw [abs_mul, vc, abs_of_pos (show 0 < κ by linarith only [k1])]
    have l1 : |val v| * κ ≤ |val v| * (3 / 2) := mul_le_mul_of_nonneg_left k2 Vp.le
    have l2 : |val v| * (1 / 2) ≤ |val v| * κ := mul_le_mul_of_nonneg_left k1 Vp.le
    obtain ⟨f, w⟩ := mulM_spec m fv fc (by
      rw [e]
      calc |val v| * κ ≤ 2 ^ (4 : ℤ) := by norm_num; linarith only [l1, V8]
        _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have r := roundAtM_relErr m (z := val v * val c) (by
      rw [e]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-302 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1 / 2 ^ 301 * (1 / 2) := by
            rw [show (-302 : ℤ) = -((302 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]; norm_num
        _ ≤ _ := by linarith only [l2, V0])
    rw [← w, e, show 2 * u = 1 / 2 ^ 52 by norm_num [u], vc] at r
    have r' : |val (mul64M m v c) - val v * κ| ≤ 1 / 2 ^ 50 * |val v| := by
      refine r.trans ?_
      have := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [this, Vp]
    refine ⟨f, r', ?_⟩
    have t := abs_sub_abs_le_abs_sub (val (mul64M m v c)) (val v * κ)
    rw [← vc, e, vc] at t
    have t2 : 1 / 2 ^ 50 * |val v| ≤ |val v| := mul_le_of_le_one_left Vp.le (by norm_num)
    linarith only [t, r', t2, l1, V8, hM]
  obtain ⟨g1, e1, m1⟩ := pr f1 v1 (by norm_num) (by norm_num)
  obtain ⟨g2, e2, m2⟩ := pr f2 v2 (by norm_num) (by norm_num)
  have eq : Model.roundAt F32.fmt (val (mul64M m v (f64w wZlo))) m =
      Model.roundAt F32.fmt (val (mul64M m v (f64w wZhi))) m := by
    rw [← rndM_val m g1 m1, ← rndM_val m g2 m2, bits_inj same]
  have mono : ∀ {a b : ℝ}, a ≤ b → Model.roundAt F32.fmt a m ≤ Model.roundAt F32.fmt b m :=
    fun h => Model.roundAt_mono F32.fmt h m
  have vM : |val v| ≤ F32.maxR := by linarith only [V8, hM]
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have a3 := abs_le.1 (h.trans (show 1 / 2 ^ 46 * |X| ≤ 1.01 / 2 ^ 46 * |val v| by
    linarith only [n2, h, n3, X0]))
  generalize val (mul64M m v (f64w wZlo)) = L at *
  generalize val (mul64M m v (f64w wZhi)) = U at *
  rcases lt_trichotomy (val v) 0 with hs | hs | hs
  · rw [abs_of_neg hs] at a1 a2 a3
    have c1 := mono (show U ≤ val v by linarith only [a2.2, hs])
    have c2 := mono (show val v ≤ L by linarith only [a1.1, hs])
    have c3 := mono (show U ≤ X by linarith only [a2.2, a3.2, hs])
    have c4 := mono (show X ≤ L by linarith only [a1.1, a3.1, hs])
    have X1 : X < 0 := by linarith only [a3.1, hs]
    refine rndM_isRound_neg m fv hs (by rw [abs_of_neg hs] at vM; linarith only [vM]) X1 ?_
    exact le_antisymm (by linarith only [c2, c3, eq]) (by linarith only [c1, c4, eq])
  · rw [hs, abs_zero] at Vp; exact absurd Vp (lt_irrefl _)
  · rw [abs_of_pos hs] at a1 a2 a3
    have c1 := mono (show L ≤ val v by linarith only [a1.2, hs])
    have c2 := mono (show val v ≤ U by linarith only [a2.1, hs])
    have c3 := mono (show L ≤ X by linarith only [a1.2, a3.2, hs])
    have c4 := mono (show X ≤ U by linarith only [a2.1, a3.1, hs])
    have X1 : 0 < X := by linarith only [a3.2, hs]
    refine rndM_isRound m fv hs (by rwa [abs_of_pos hs] at vM) X1 ?_
    exact le_antisymm (by linarith only [c2, c3, eq]) (by linarith only [c1, c4, eq])

/-! ## The result -/

/-- **The program**: the slow path's result, or `κ·atan2` of the moved operands rounded in `m`. -/
theorem zivFn_moved (m : Mode) {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) (cl : Bool) (slow : Fn2) (cold name : String) (y x : Binary32) :
    (zivFn K cl slow cold name).runM m y x = slow.runM m y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ ∃ y' x' : Binary32,
        Moved cl (F32.val y) (F32.val x) (F32.val y') (F32.val x') ∧
        F32.IsRound m (κ * atan2R (F32.val y') (F32.val x')) ((zivFn K cl slow cold name).runM m y x) ∧
        |κ * atan2R (F32.val y') (F32.val x')| ≤ 7) := by
  rcases rowIR32W_movedM m hK hz hT hO cl (zivIR K (slow.cold cold (v# 17) (v# 16))) (slow.cold cold)
    (f := slow.runM m) (fun a b ρ => rfl) y x with h | ⟨fy, fx, y0, x0, y', x', hm, H, A₀, C₀, i, j, h, l, ax,
      ay, ux, uy, inv, A, e⟩
  · exact .inl h
  have e2 : (zivFn K cl slow cold name).runM m y x = zivF m (kerM m K (F32.ofW l) (F32.ofW h) (at2 K.T i 0)
      (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1)) (slow.runM m y x) := by
    refine Eq.trans e ?_
    simp only [zivIR, Exp.evalM, kerIR_evalM, Env.get, decide_eq_true_eq]
    rfl
  rw [e2]
  obtain ⟨f, v⟩ := kerM_close m hK.poly A
  rcases zivF_spec m f v A.F0 A.F4 (slow.runM m y x) with h | h
  · exact .inl h
  · exact .inr ⟨fy, fx, y0, x0, y', x', hm, h, A.F4⟩

/-- Without the clamp. -/
theorem zivFn_cases (m : Mode) {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) (slow : Fn2) (cold name : String) (y x : Binary32) :
    (zivFn K false slow cold name).runM m y x = slow.runM m y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.IsRound m (κ * atan2R (F32.val y) (F32.val x)) ((zivFn K false slow cold name).runM m y x) ∧
        |κ * atan2R (F32.val y) (F32.val x)| ≤ 7) := by
  refine (zivFn_moved m hK hz hT hO false slow cold name y x).imp_right ?_
  rintro ⟨a, b, c, d, y', x', ⟨e1, e2⟩ | ⟨e, -⟩, r⟩
  · rw [e1, e2] at r; exact ⟨a, b, c, d, r⟩
  · exact Bool.noConfusion e

/-- Round-to-nearest, as the promise of `_cr` states it. -/
theorem isRound_rn {X : ℝ} {y : Binary32} (h : F32.IsRound .nearest X y) (h7 : |X| ≤ 7) :
    F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt X := by
  have hM : (8 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have g : ∀ s : ℤ, |s| = 1 → Model.roundAt F32.fmt ((s : ℝ) * 2 ^ (3 : ℤ)) .nearest = s * 2 ^ (3 : ℤ) := fun s hs =>
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨s, 3, rfl, by rw [hs]; norm_num, by norm_num⟩) _
  obtain ⟨a, b⟩ := abs_le.1 h7
  have r1 := Model.roundAt_mono F32.fmt (show X ≤ ((1 : ℤ) : ℝ) * 2 ^ (3 : ℤ) by norm_num; linarith only [b]) .nearest
  have r2 := Model.roundAt_mono F32.fmt (show ((-1 : ℤ) : ℝ) * 2 ^ (3 : ℤ) ≤ X by norm_num; linarith only [a]) .nearest
  rw [g 1 (by norm_num)] at r1
  rw [g (-1) (by norm_num)] at r2
  norm_num at r1 r2
  unfold F32.IsRound at h
  rw [ite_eq_left (abs_le.2 ⟨by linarith only [r2, hM], by linarith only [r1, hM]⟩)] at h
  exact ⟨h.1, h.2.1⟩

end Mathri.Atan2.Row
