/-
The correctly rounded `atan2pif` with FMA in round-to-nearest (`gateFn`; `atan2f` needs no such care next to
a binary32, `Mathri.Atan2.Row.cellFn`): the shell of
`Mathri.Atan2.Row.rowIR32W`, which takes subnormal operands and any quotient, and for the kernel's `v`

    the 29 bits of v below the binary32 result are far from the midpoint, |v| ≥ 2^-126  →  rnd(v)   (`gateN`)
    both ends of the interval of v round to one value (`zivF`, of any size)            →  rnd(v)
    otherwise                                                                          →  the slow path

The first test is a few integer operations and decides nearly all but the results below `2^-126`, which are
common when the operands are of every magnitude; the second one decides those.
-/
module

public import Mathri.Atan2.Row.Ziv32
import Mathri.Atan2.Row.Cell32
import Mathri.Real.Atan
import Mathri.Atan2.F32.CR.Row.Gate
import Mathri.Atan2.F32.CR.Row.Ker
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- The kernel and the two tests, in a context `[g, C, t, c, b, a, …]`. -/
def gateIR (K : Tab) (slow : Exp (.f64 :: Ctx32) .f32) : Exp Ctx32 .f32 :=
  .let_ "v" (kerIR K true)
  (.note (.rem "\nRounding test: the 29 bits of v below the binary32 result are farther than 96") <|
   .note (.rem "ulps from the midpoint, and the result is normal.") <|
  .ite (.expect (.ult (.word 192#64)
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3810000000000000#64))
        (.word 0#64) (.and (.iadd (.bits64 (v# 0)) (.word 0x10000060#64)) (.word 0x1fffffff#64)))) true)
    (.rnd (v# 0))
    (.note (.rem "A subnormal result: where both ends of the interval of v round to one value the") <|
     .note (.rem "result does too; else the slow path.") <|
    .ite (.expect (.eq (.bits (.rnd (.mul64 (v# 0) (.f64 wZlo)))) (.bits (.rnd (.mul64 (v# 0) (.f64 wZhi))))) true)
      (.rnd (v# 0)) slow))

/-- The program; `slow` is called cold, as `cold`. -/
def gateFn (K : Tab) (slow : Fn2) (cold name : String) : Fn2 :=
  ⟨name, rowIR32W K false (gateIR K (slow.cold cold (v# 17) (v# 16))) (slow.cold cold)⟩

private theorem kerIR_eval (K : Tab) {Γ : List Ty} (a b c t C g : Binary64) (ρ : Env Γ) :
    (kerIR K true).eval (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) =
      kerF K a b c t C g := rfl

/-- The bound of `ker_spec` on the arguments of a row. -/
private theorem kerF_close {K : Tab} {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (hK : PolyOK K κ)
    (A : RowArg κ F H A₀ C₀ a b c t C g) :
    Fin64 (kerF K a b c t C g) ∧ |val (kerF K a b c t C g) - F| ≤ 90 / 2 ^ 53 * |F| := by
  have hκ : 0 < κ := by linarith only [A.κ0]
  have f0 := abs_nonneg F
  have c12 : κ * |H| ≤ 1.001 * |F| ∧ 2 * val t + |C₀| ≤ 4.02 * |F| := by
    rcases A.cases with ⟨-, t0, c0, -, h⟩ | ⟨h1, h2⟩
    · exact ⟨h, by rw [t0, c0, abs_zero]; linarith only [f0]⟩
    · exact ⟨by linarith only [h1, f0], h2⟩
  have e : κ * (|F| / κ) = |F| := by field_simp
  have hA0 : 0 ≤ A₀ := by rw [A.eA]; exact Real.arctan_nonneg.2 A.c0
  have hA4 : A₀ ≤ Real.pi / 4 := by
    rw [A.eA, ← Real.arctan_one]; exact Real.arctan_strictMono.monotone A.c1
  refine ker_spec true hK A.fa A.fb A.fc A.ft A.fC A.fg A.a0 A.ab A.b0 A.b1 A.c0 A.c1 A.g1 (A := |F| / κ)
    A.eH A.H0 A.eF e.le ?_ A.F0 ?_ ?_ A.t0 A.t1 A.et A.C4 A.eC A.eA
  · -- `|C₀| ≤ 2.2·|F|`
    obtain ⟨n, hn⟩ := A.nC
    by_cases h0 : n = 0
    · rw [hn, h0, Int.cast_zero, zero_mul, abs_zero]; positivity
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 : κ * (Real.pi / 2) ≤ |C₀| := by
      rw [hn, abs_mul, abs_of_pos (mul_pos hκ (by positivity) : 0 < κ * (Real.pi / 2))]
      exact le_mul_of_one_le_left (by positivity) h1
    have h3 : |C₀| - |F| ≤ κ * (A₀ + |H|) := by
      have e1 : C₀ - F = -(val g * (κ * (A₀ + Real.arctan H))) := by rw [A.eF]; ring
      refine (abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [e1, abs_neg, abs_mul, A.g1, one_mul, abs_mul, abs_of_pos hκ]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hκ.le
      rw [abs_of_nonneg hA0]
      linarith only [Mathri.Real.abs_arctan_le H]
    have h4 : κ * (A₀ + |H|) ≤ κ * (Real.pi / 2) * 0.53 := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      linarith only [hA4, A.H0, Real.pi_gt_three]
    linarith only [h2, h3, h4, f0]
  · rw [mul_div_assoc', le_div_iff₀ hκ]; linarith only [c12.1]
  · rw [mul_div_assoc', le_div_iff₀ hκ]
    have h1 := (abs_le.1 A.et).1
    have h2 : val t / 2 ^ 52 ≤ 0.001 * val t := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) A.t0
    linarith only [h1, h2, c12.2, abs_nonneg C₀, A.t0, f0]

/-- The magnitude from the word. -/
private theorem big_of_word {v : Binary64} (fv : Fin64 v) (h : 0x3810000000000000 ≤
    (bits64 v &&& 0x7fffffffffffffff#64).toNat) : (2 : ℝ) ^ (-126 : ℤ) ≤ |val v| := by
  rw [word64_abs_toNat] at h
  rw [(word_cmp fv (by omega)).2.1 rfl]
  exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (wordAbs_bounds _).1

/-- **The program**: the slow path's result, or `κ·atan2(y, x)` rounded to nearest. -/
theorem gateFn_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) (slow : Fn2) (cold name : String) (y x : Binary32) :
    (gateFn K slow cold name).run y x = slow.run y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ F32.Fin32 ((gateFn K slow cold name).run y x) ∧
        F32.val ((gateFn K slow cold name).run y x) =
          Model.roundAt F32.fmt (κ * atan2R (F32.val y) (F32.val x))) := by
  rcases rowIR32W_cases hK hz hT hO (gateIR K (slow.cold cold (v# 17) (v# 16))) (slow.cold cold)
    (f := slow.run) (fun a b ρ => slow.cold_eval cold a b ρ) y x with h | ⟨fy, fx, y0, x0, H, A₀, C₀, i, j, h, l,
      ax, ay, ux, uy, inv, A, e⟩
  · exact .inl h
  obtain ⟨v, hv⟩ : ∃ v, kerF K (F32.ofW l) (F32.ofW h) (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) = v :=
    ⟨_, rfl⟩
  have e2 : (gateFn K slow cold name).run y x = if gateN v then rndF v else zivF .nearest v (slow.run y x) := by
    refine Eq.trans e ?_
    rw [← hv]
    unfold gateIR Exp.eval
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    rfl
  obtain ⟨f, b⟩ := kerF_close hK.poly A
  rw [hv] at f b
  rw [e2]
  have b' : |val v - κ * atan2R (F32.val y) (F32.val x)| ≤ 1 / 2 ^ 46 * |κ * atan2R (F32.val y) (F32.val x)| :=
    b.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  split_ifs with g
  · obtain ⟨g1, g2⟩ := gateN_spec g
    have n2 := abs_sub_abs_le_abs_sub (κ * atan2R (F32.val y) (F32.val x)) (val v)
    have n1 := abs_sub_abs_le_abs_sub (val v) (κ * atan2R (F32.val y) (F32.val x))
    rw [abs_sub_comm] at n2
    have r := gate_spec f (big_of_word f g1) (R := κ * atan2R (F32.val y) (F32.val x)) (by
      linarith only [b, n2, abs_nonneg (κ * atan2R (F32.val y) (F32.val x)), abs_nonneg (val v),
        mul_le_mul_of_nonneg_right (by norm_num : (90 : ℝ) / 2 ^ 53 ≤ 1 / 100) (abs_nonneg (κ * atan2R (F32.val y) (F32.val x)))]) g2
    have hb : |val v| ≤ 2 ^ (127 : ℤ) := by
      have h8 : (16 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
      have h9 := mul_le_mul_of_nonneg_left A.F4 (by positivity : (0 : ℝ) ≤ 90 / 2 ^ 53)
      have h10 : (90 : ℝ) / 2 ^ 53 * 7 ≤ 1 := by norm_num
      linarith only [n1, b, A.F4, h8, h9, h10]
    obtain ⟨w1, w2⟩ := rnd_spec f hb
    exact .inr ⟨fy, fx, y0, x0, w1, by rw [w2, r]⟩
  · rcases zivF_spec .nearest f b' A.F0 A.F4 (slow.run y x) with h | h
    · exact .inl h
    · exact .inr ⟨fy, fx, y0, x0, isRound_rn h A.F4⟩

end Mathri.Atan2.Row
