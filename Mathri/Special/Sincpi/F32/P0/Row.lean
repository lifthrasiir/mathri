/-
`mathri_sincpif_p0` with FMA: `sincpif` within an ulp in every rounding mode, with no axiom.

    2^-16 <= |x| < 2^16:  x = K/64 + r, exactly (`Mathri.Pi.F32.AnyRow.Fn`);  s(r)/(π·x), s the kernel of
                          `mathri_sinpif_cr` from row K mod 128, in binary64
    |x| < 2^-16:          1
    |x| >= 2^24:          0, at infinity too

In round-to-nearest the sum `x + C` finds `K` and the conversion rounds; in the other modes the reduction rounds to
nearest whatever the mode, and the quotient is rounded to 24 bits before the conversion. `r = 0`,
`2^16 <= |x| < 2^24` and NaN go to the program `mathri_sincpif_p0_any`.
-/
module

public import Mathri.Special.Sincpi.F32.P0.Any
public import Mathri.Pi.F32.AnyRow.Shell
import Mathri.Pi.F32.AnyRow.P0Spec
import Mathri.Pi.F32.CR.CellPoly.Common
import Mathri.Special.Real.RelErr
import Mathri.F64.ModeDiv
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Class
import Mathri.Real.PiBounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F32.P0.Row

open Mathri.IR Mathri.Pi Mathri.Pi.AnyRow Mathri.F64 FloatLib.Floats
open Mathri.F32 (near24 near24P)
open Mathri.Special.Sincpi

/-! ## The program -/

/-- The word of `π`. -/
def wP : Nat := 0x400921fb54442d18

def cold {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .f32 := Any.anyFn.cold "sincpif_p0_slow" x

/-- The fast path over a reduction; `e`, the quotient before the conversion from the one computed. -/
def armIR (d : Rd) (e : {Γ : List Ty} → Exp Γ .f64 → Exp Γ .f64) : Exp [.u32, .f32] .f32 :=
  .let_ "kf" d.kf
  (.let_ "rf" d.rf
    (.ite (.expect (.lt (.f32 0) (.abs (v# 0))) true)
      (.let_ "r" (.ext (v# 0))
      (.let_ "i" d.ix
      (.let_ "s" Mathri.Sin.Row.ksinIR
        (.rnd (e (.div64 (v# 0) (.mul64 (.ext (v# 6)) (.f64 wP))))))))
      (cold (v# 3))))

def e24 {Γ : List Ty} (q : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "Rounded to 24 bits to nearest on its word: the conversion is then exact.") <|
    .prim near24P (.tcons q .tnil)

def outIR : Exp [.u32, .f32] .f32 :=
  .ite (.expect (.ult (v# 0) (.word 0x7f800001#32)) true)
    (.ite (.expect (.ult (.isub (v# 0) (.word 0x47800000#32)) (.word (0x4b800000#32 - 0x47800000#32))) false)
      (cold (v# 1))
      (.note (.rem "1 for a tiny x; 0 from 2^24 on, where x is an integer, and at infinity.") <|
       .let_ "one" (.f32 0x3f800000)
       (.let_ "zero" (.f32 0) (.ite (.ult (v# 2) (.word 0x37800000#32)) (v# 1) (v# 0)))))
    (cold (v# 1))

/-- The program over a fast path. -/
def wholeIR (arm : Exp [.u32, .f32] .f32) : Exp [.f32] .f32 :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x37800000#32)) (.word (0x47800000#32 - 0x37800000#32))) true)
    arm outIR)

/-- The test of the mode is the first: on lanes its mask would stay in the way of all that follows. -/
def rowIR : Exp [.f32] .f32 :=
  .ite (.expect .isRn true) (wholeIR (armIR (.rn 0x48400000 3) (fun q => q))) (wholeIR (armIR (.any 6 3) e24))

def rowFn : Fn1 := ⟨"mathri_sincpif_p0", rowIR⟩

/-! ## The model -/

/-- The quotient. -/
def quot (d : Rd) (m : Mode) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.div (ksinM m (d.i m x) (extM m (d.r m x)))
    (mul64M m (extM m x) (ExecFloat.Binary.ofNatBits wP)) m

/-- The fast path in a mode. -/
def mainF (m : Mode) (x : Binary32) : Binary32 :=
  if m = .nearest then rndM m (quot (.rn 0x48400000 3) m x) else rndM m (near24 (quot (.any 6 3) m x))

def dOf (m : Mode) : Rd := if m = .nearest then .rn 0x48400000 3 else .any 6 3

private theorem armIR_evalM (m : Mode) (d : Rd) (e : {Γ : List Ty} → Exp Γ .f64 → Exp Γ .f64)
    (f : Binary64 → Binary64) (he : ∀ {Γ : List Ty} (q : Exp Γ .f64) (ρ : Env Γ),
      (e q).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        f (q.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)) (x : Binary32) :
    (armIR d e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (axW x) (.cons x .nil)) =
      if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (d.r m x) then rndM m (f (quot d m x)) else Any.anyFn.runM m x := by
  unfold armIR cold quot
  simp only [Exp.evalM, Env.get, Fn1.cold, Env.pushT, he, d.okk, d.okr, d.oki, decide_eq_true_eq, ksinIR_evalM]
  rfl

/-- Every input is one of `anyFn`, or on the fast path. -/
private theorem rowFn_cases (m : Mode) (x : Binary32) :
    rowFn.runM m x = Any.anyFn.runM m x ∨
      (0x37800000 ≤ aw x ∧ aw x < 0x47800000 ∧ RNe (dOf m) m x ∧ rowFn.runM m x = mainF m x) := by
  have h1 := armIR_evalM m (.rn 0x48400000 3) (fun q => q) id (fun _ _ => rfl) x
  have h2 := armIR_evalM m (.any 6 3) e24 near24 (fun _ _ => rfl) x
  have hax : (axW x).toNat = aw x := F32.ax_toNat x
  have hw : aw x < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  have ha : Any.anyFn.runM m x = Any.anyF m x := Any.anyFn_runM m x
  have e : rowFn.runM m x =
      if (axW x - 0x37800000#32).toNat < (0x47800000#32 - 0x37800000#32).toNat then
        if m = .nearest then
          if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs ((Rd.rn 0x48400000 3).r m x) then rndM m (id (quot (.rn 0x48400000 3) m x)) else Any.anyFn.runM m x
        else if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs ((Rd.any 6 3).r m x) then rndM m (near24 (quot (.any 6 3) m x)) else Any.anyFn.runM m x
      else if (axW x).toNat < (0x7f800001#32).toNat then
        if (axW x - 0x47800000#32).toNat < (0x4b800000#32 - 0x47800000#32).toNat then Any.anyFn.runM m x
        else if (axW x).toNat < (0x37800000#32).toNat then ExecFloat.Binary.ofNatBits 0x3f800000
        else ExecFloat.Binary.ofNatBits 0
      else Any.anyFn.runM m x := by
    rw [← h1, ← h2]
    unfold Fn1.runM rowFn rowIR wholeIR outIR cold
    by_cases hm : m = .nearest
    · simp only [Exp.evalM, Env.get, Fn1.cold, Env.pushT, decide_eq_true_eq, hm, ite_true]
      rfl
    · simp only [Exp.evalM, Env.get, Fn1.cold, Env.pushT, decide_eq_true_eq, hm, ite_false]
      rfl
  rw [e]
  have n1 : (axW x - 0x37800000#32).toNat < (0x47800000#32 - 0x37800000#32).toNat ↔
      0x37800000 ≤ aw x ∧ aw x < 0x47800000 := by
    rw [BitVec.toNat_sub, hax, show (0x47800000#32 - 0x37800000#32).toNat = 0x10000000 from rfl,
      show (0x37800000#32).toNat = 0x37800000 from rfl]; omega
  have n2 : (axW x - 0x47800000#32).toNat < (0x4b800000#32 - 0x47800000#32).toNat ↔
      0x47800000 ≤ aw x ∧ aw x < 0x4b800000 := by
    rw [BitVec.toNat_sub, hax, show (0x4b800000#32 - 0x47800000#32).toNat = 0x4000000 from rfl,
      show (0x47800000#32).toNat = 0x47800000 from rfl]; omega
  simp only [n1, n2, hax, show (0x7f800001#32).toNat = 0x7f800001 from rfl,
    show (0x37800000#32).toNat = 0x37800000 from rfl]
  have hax' : (F32.wordOf x &&& 0x7fffffff#32).toNat = aw x := F32.ax_toNat x
  have any1 : aw x < 0x37800000 → Any.anyF m x = ExecFloat.Binary.ofNatBits 0x3f800000 := fun h => by
    unfold Any.anyF
    rw [hax', ite_eq_left (show aw x < (0x4b800000#32).toNat from h.trans (by decide)),
      ite_eq_left (show aw x < (0x37800000#32).toNat from h)]
  have any0 : 0x4b800000 ≤ aw x → aw x < 0x7f800001 → Any.anyF m x = ExecFloat.Binary.ofNatBits 0 := fun h h' => by
    unfold Any.anyF
    rw [hax', ite_eq_right (show ¬ aw x < (0x4b800000#32).toNat from not_lt.2 h),
      ite_eq_left (show aw x < (0x7f800001#32).toNat from h')]
    rfl
  unfold mainF dOf
  by_cases hm : m = .nearest
  · simp only [hm, ite_true]
    split_ifs with c1 c2 c3 c4 c5
    · exact .inr ⟨c1.1, c1.2, c2, rfl⟩
    · exact .inl rfl
    · exact .inl rfl
    · rw [← hm, ha]; exact .inl (any1 c5).symm
    · rw [← hm, ha]; exact .inl (any0 (by omega) c3).symm
    · exact .inl rfl
  · simp only [hm, ite_false]
    split_ifs with c1 c2 c3 c4 c5
    · exact .inr ⟨c1.1, c1.2, c2, rfl⟩
    · exact .inl rfl
    · exact .inl rfl
    · rw [ha]; exact .inl (any1 c5).symm
    · rw [ha]; exact .inl (any0 (by omega) c3).symm
    · exact .inl rfl

/-! ## The promise -/

private theorem dOf_red (m : Mode) : SRed .sin ((dOf m).r m) ((dOf m).i m) := by
  unfold dOf
  split_ifs with h
  · rw [h]; exact rn_sRed_sin
  · exact any_sRed_sin m

private theorem η_small : η ≤ 1 / 2 ^ 200 := by
  unfold η
  exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -200)).trans (by norm_num)

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

/-- `RM(x·π)`. -/
private theorem den_err (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 16 ≤ |F32.val x|)
    (hhi : |F32.val x| < 65536) :
    Fin64 (mul64M m (extM m x) (ExecFloat.Binary.ofNatBits wP)) ∧
      |val (mul64M m (extM m x) (ExecFloat.Binary.ofNatBits wP)) - Real.pi * F32.val x| ≤
        1 / 2 ^ 48 * |Real.pi * F32.val x| := by
  obtain ⟨fX, eX⟩ := extM_spec m hx
  obtain ⟨fp, ep⟩ := of_decodes (w := wP) (q := 884279719003555 / 281474976710656) (by decide +kernel)
  push_cast at ep
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hp3 := Real.pi_gt_three
  have hP : |val (ExecFloat.Binary.ofNatBits wP : Binary64) - Real.pi| ≤ 1 / 2 ^ 50 := by
    rw [ep, abs_le]; constructor <;> norm_num at p1 p2 ⊢ <;> linarith only [p1, p2]
  have hP4 : |val (ExecFloat.Binary.ofNatBits wP : Binary64)| ≤ 4 := by rw [ep]; norm_num [abs_le]
  obtain ⟨fD, hD, -⟩ := rm_mul (A := 65536) (B := 4) m fX fp (by rw [eX]; exact hhi.le) hP4 (by norm_num)
  refine ⟨fD, ?_⟩
  change |val (mul64M m (extM m x) (ExecFloat.Binary.ofNatBits wP)) - _| ≤ _ at hD
  rw [eX, two_u] at hD
  set P := val (ExecFloat.Binary.ofNatBits wP : Binary64)
  set v := F32.val x
  have h0 := abs_nonneg v
  have h1 : |v * P - Real.pi * v| ≤ |v| * (1 / 2 ^ 50) := by
    rw [show v * P - Real.pi * v = v * (P - Real.pi) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hP h0
  have h2 : |v * P| ≤ |v| * 4 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP4 h0
  have h3 : 3 * |v| ≤ |Real.pi * v| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_right hp3.le h0
  have h5 : 2 * η ≤ 1 / 2 ^ 60 * |v| := by
    have := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    have e : 2 * (1 / 2 ^ 200 : ℝ) ≤ 1 / 2 ^ 60 * (1 / 2 ^ 16) := by norm_num
    linarith only [this, η_small, e]
  have h6 := abs_sub_le (val (mul64M m (extM m x) (ExecFloat.Binary.ofNatBits wP))) (v * P) (Real.pi * v)
  linarith only [h1, h2, h3, h5, h6, hD, h0]

/-- The quotient, and where its value is. -/
private theorem quot_spec (m : Mode) {x : Binary32} (h1 : 0x37800000 ≤ aw x) (h2 : aw x < 0x47800000)
    (h3 : RNe (dOf m) m x) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ (∀ n : ℤ, F32.val x ≠ n) ∧ Fin64 (quot (dOf m) m x) ∧
      |sincpiR (F32.val x)| ≤ 1 ∧ 1 / 2 ^ 72 ≤ |sincpiR (F32.val x)| ∧
      |val (quot (dOf m) m x) - sincpiR (F32.val x)| ≤ 1 / 2 ^ 40 * |sincpiR (F32.val x)| := by
  obtain ⟨hx, hb, j, hi, hj, ef, eb, e, hmin⟩ := sMain (by decide) (dOf_red m) (le_trans (by decide) h1) h2 h3
  simp only [reduceCtorEq, ite_false, add_zero] at e hmin
  have hlo : 1 / 2 ^ 16 ≤ |F32.val x| := by
    have := pc_ge_word hx (by norm_num) h1
    norm_num [F32.wordAbs32] at this ⊢; exact this
  have hx0 : F32.val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  have hni : ∀ n : ℤ, F32.val x ≠ n := fun n hn => by
    rw [hn, mul_comm, Real.sin_int_mul_pi, abs_zero] at hmin; norm_num at hmin
  refine ⟨hx, hx0, hni, ?_⟩
  obtain ⟨fS, hS⟩ := ksinM_err m hi hj ef (eb.trans (by norm_num))
  rw [e] at hS
  obtain ⟨fD, hD⟩ := den_err m hx hlo hb
  have hdef : sincpiR (F32.val x) = Real.sin (Real.pi * F32.val x) / (Real.pi * F32.val x) :=
    Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx0)
  have hv1 : |sincpiR (F32.val x)| ≤ 1 := Real.abs_sinc_le_one _
  have hS' : |val (ksinM m ((dOf m).i m x) (extM m ((dOf m).r m x))) - Real.sin (Real.pi * F32.val x)| ≤
      1 / 2 ^ 48 * |Real.sin (Real.pi * F32.val x)| + 0 := by
    have a := mul_le_mul_of_nonneg_left hmin (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    have b : 200 * (1 / 2 ^ 200 : ℝ) ≤ 1 / 2 ^ 60 * (1 / 2 ^ 53) := by norm_num
    linarith only [hS, a, b, η_small, abs_nonneg (Real.sin (Real.pi * F32.val x))]
  have hd1 : 1 / 2 ^ 16 ≤ |Real.pi * F32.val x| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg (F32.val x))
    linarith only [this, hlo]
  have hd2 : |Real.pi * F32.val x| ≤ 2 ^ 18 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul Real.pi_le_four hb.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨hD0, hq⟩ := Mathri.Real.quot_err (by positivity) (by norm_num) le_rfl (by positivity) hd1 hS' hD
  rw [← hdef, mul_zero, zero_div, add_zero] at hq
  have hF : 1 / 2 ^ 72 ≤ |sincpiR (F32.val x)| := by
    rw [hdef, abs_div, le_div_iff₀ (lt_of_lt_of_le (by positivity) hd1)]
    exact (mul_le_mul_of_nonneg_left hd2 (by positivity)).trans (le_trans (by norm_num) hmin)
  set F := sincpiR (F32.val x)
  set N := ksinM m ((dOf m).i m x) (extM m ((dOf m).r m x))
  set D := mul64M m (extM m x) (ExecFloat.Binary.ofNatBits wP)
  have hq2 : |val N / val D| ≤ 2 * |F| := by
    have := abs_sub_abs_le_abs_sub (val N / val D) F
    linarith only [this, hq, abs_nonneg F]
  obtain ⟨fq, hfq⟩ := divM_err m fS fD hD0 (by
    have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, hq2, hv1])
  refine ⟨fq, hv1, hF, ?_⟩
  rw [two_u] at hfq
  have h3 := abs_sub_le (val (ExecFloat.Binary.div N D m)) (val N / val D) F
  have a := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
  have b : 2 * (1 / 2 ^ 200 : ℝ) ≤ 1 / 2 ^ 60 * (1 / 2 ^ 72) := by norm_num
  change |val (ExecFloat.Binary.div N D m) - F| ≤ _
  linarith only [h3, hq, hfq, hq2, a, b, η_small, abs_nonneg F]

/-- **The fast path is faithful.** -/
private theorem main_spec (m : Mode) {x : Binary32} (h1 : 0x37800000 ≤ aw x) (h2 : aw x < 0x47800000)
    (h3 : RNe (dOf m) m x) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ (∀ n : ℤ, F32.val x ≠ n) ∧ F32.Fin32 (mainF m x) ∧
      |F32.val (mainF m x) - sincpiR (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (sincpiR (F32.val x)) := by
  obtain ⟨hx, hx0, hni, fq, hv1, hF, he⟩ := quot_spec m h1 h2 h3
  refine ⟨hx, hx0, hni, ?_⟩
  have hh := half_ulp (v := sincpiR (F32.val x))
  have h0 := abs_nonneg (sincpiR (F32.val x))
  have a1 := abs_sub_abs_le_abs_sub (val (quot (dOf m) m x)) (sincpiR (F32.val x))
  have a2 := abs_sub_abs_le_abs_sub (sincpiR (F32.val x)) (val (quot (dOf m) m x))
  rw [abs_sub_comm (sincpiR _)] at a2
  have he' : |val (quot (dOf m) m x) - sincpiR (F32.val x)| ≤ F32.ulp (sincpiR (F32.val x)) / 2 := by
    linarith only [he, hh, h0]
  unfold mainF
  by_cases hm : m = .nearest
  · rw [ite_eq_left hm]
    have hd : dOf m = .rn 0x48400000 3 := ite_eq_left hm
    rw [hd] at fq he' a1 he
    subst hm
    obtain ⟨f, w⟩ := rnd_spec fq (by
      have : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
      linarith only [a1, he, hv1, h0, this])
    refine ⟨f, ?_⟩
    change |F32.val (rndF _) - _| ≤ _
    rw [w, zpow_zero, one_mul]
    exact F32.faithful he'
  · rw [ite_eq_right hm]
    have hd : dOf m = .any 6 3 := ite_eq_right hm
    rw [hd] at fq he' a1 a2 he
    have e126 : (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 73 := by norm_num
    exact q0_of (m := m) fq (by linarith only [a2, he, hF, e126, h0]) (by linarith only [a1, he, hv1, h0]) he'

/-- **`mathri_sincpif_p0` is within an ulp in every rounding mode.** -/
theorem rowFn_spec (m : Mode) : SincpiSpec32 (rowFn.runM m) 0 := by
  have g := Any.anyFn_spec m
  -- an input that is not finite, 0 or an integer is one of `anyFn`
  have toAny : ∀ x : Binary32, (¬ F32.Fin32 x ∨ F32.val x = 0 ∨ ∃ n : ℤ, F32.val x = n) →
      rowFn.runM m x = Any.anyFn.runM m x := fun x h => by
    rcases rowFn_cases m x with e | ⟨a, b, c, -⟩
    · exact e
    · obtain ⟨p, q, r, -⟩ := main_spec m a b c
      rcases h with h | h | ⟨n, h⟩
      · exact absurd p h
      · exact absurd h q
      · exact absurd h (r n)
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx n hn hv => ?_, fun x hx => ?_⟩
  · rcases rowFn_cases m x with e | ⟨a, b, c, e⟩
    · rw [e]; exact g.1 x hx
    · rw [e]; exact (main_spec m a b c).2.2.2
  · rw [toAny x (.inr (.inl h0))]; exact g.2.1 x hx h0
  · rw [toAny _ (.inl (by decide))]; exact g.2.2.1
  · rw [toAny _ (.inl (by decide))]; exact g.2.2.2.1
  · rw [toAny x (.inr (.inr ⟨n, hv⟩))]; exact g.2.2.2.2.1 x hx n hn hv
  · rw [toAny x (.inl (F32.nan_not_fin hx))]; exact g.2.2.2.2.2 x hx

/-! ## The registrations -/

def certified : CertifiedSincpi32 where
  fn := rowFn
  p := 0
  theorem_ := "Mathri.Special.Sincpi.F32.P0.Row.certified"
  sound := (funext rowFn.runM_nearest : rowFn.runM .nearest = rowFn.run) ▸ rowFn_spec .nearest

def any : AnyMode32 where
  F := sincpif
  onRun := Any.alt.onRun
  promise_iff := Any.alt.promise_iff
  impl := ofSincpif certified
  anyMode := rowFn_spec
  theorem_ := "Mathri.Special.Sincpi.F32.P0.Row.rowFn_spec"

end Mathri.Special.Sincpi.F32.P0.Row
