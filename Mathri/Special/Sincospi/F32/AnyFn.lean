/-
The faithful binary32 `sincospif` with FMA in every rounding mode: the program of `mathri_sinpif_p0`
(`Mathri.Pi.F32.AnyRow.Fn`), its cubic run on two rows, `j` for the sine and `j + 32` for the cosine.

    2^-29 <= |x| < 2^16:  x = K/64 + r, exactly; the cubic in r from row K, and from row K + 32
    |x| < 2^-29:          RM32(x·π), 1
    x = 0, |x| >= 2^24:   the zero with the sign of x, 1

In round-to-nearest the sum `x + C` finds `K` and the conversion rounds. In the other modes the reduction
rounds to nearest whatever the mode, and the values are rounded to 24 bits before the conversion. A remainder of
zero, a subnormal `x`, `2^16 <= |x| < 2^24`, the infinities and NaN go to a `sinpif` and a `cospif` of every mode.
-/
module

public import Mathri.Special.Sincospi.Spec
public import Mathri.Pi.F32.AnyRow.Shell
public import Mathri.Pi.F32.AnyRow.LowKer
public import Mathri.IR.ModeIn
import Mathri.Pi.F32.AnyRow.P0Spec
import Mathri.Pi.F32.CR.CellPoly.Common
import Mathri.Pi.F32.CR.CellPoly.TanSpec
import Mathri.Sin.F32.CR.Row
import Mathri.Real.PiBounds
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.Sincospi

open Mathri.IR Mathri.Pi Mathri.Pi.AnyRow Mathri.F64 FloatLib.Floats
open Mathri.F32 (near24 near24P)

/-! ## The program -/

/-- The slow path. -/
def scCold {Γ : List Ty} (gs gc : Fn1) (x : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .tcons (gs.cold "sinpif_p0_any_slow" x) (.tcons (gc.cold "cospif_p0_any_slow" x) .tnil)

/-- The fast path, over a reduction and a kernel. -/
def scArm (d : Rd) (k : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) (gs gc : Fn1) :
    Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .let_ "kf" d.kf
  (.let_ "rf" d.rf
    (.ite (.expect (.lt (.f32 0) (.abs (v# 0))) true)
      (.let_ "r" (.ext (v# 0))
      (.let_ "i" d.ix
      (.let_ "sinx" (.rnd k)
      (.note (.rem "The cosine: a quarter turn on, 32 rows of eight words.") <|
       .let_ "cosx" (.rnd (.let_ "rc" (v# 2) (.let_ "j" (.and (.iadd (v# 2) (.word 256#32)) (.word 1016#32)) k)))
        (.tcons (v# 1) (.tcons (v# 0) .tnil))))))
      (scCold gs gc (v# 3))))

/-- The cubic rounded to 24 bits to nearest. -/
def k3n {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounded to 24 bits to nearest on its word: the conversion is then exact.") <|
    .prim near24P (.tcons k3IR .tnil)

/-- Outside the fast range, on `[ax, x]`. -/
def scOut (gs gc : Fn1) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
    (.ite (.expect (.ult (.isub (v# 0) (.word 0x47800000#32)) (.word (0x4b800000#32 - 0x47800000#32))) false)
      (scCold gs gc (v# 1))
      (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7fffff#32)) false)
        (scCold gs gc (v# 1))
        (.note (.rem "A tiny x: x*pi and 1. 0, and |x| >= 2^24, an even integer: the zero with the sign of x and 1.") <|
         .let_ "tiny" (.rnd (.prim near24P (.tcons (.mul64 (.ext (v# 1)) (.f64 wPCPi)) .tnil)))
        (.let_ "big" (.ofBits (.and (.bits (v# 2)) (.word 0x80000000#32)))
          (.tcons (.ite (.ult (.isub (v# 2) (.word 1#32)) (.word (0x31000000#32 - 1#32))) (v# 1) (v# 0))
            (.tcons (.f32 0x3f800000) .tnil))))))
    (scCold gs gc (v# 1))

/-- The program over a fast path. -/
def scWhole (arm : Exp [.u32, .f32] (.tup [.f32, .f32])) (gs gc : Fn1) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x31000000#32)) (.word (0x47800000#32 - 0x31000000#32))) true)
    arm (scOut gs gc))

/-- The test of the mode is the first: on lanes its mask would stay in the way of all that follows. -/
def scAnyIR (gs gc : Fn1) : Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.expect .isRn true) (scWhole (scArm (.rn 0x48400000 3) k3IR gs gc) gs gc)
    (scWhole (scArm (.any 6 3) k3n gs gc) gs gc)

def scAnyFn (gs gc : Fn1) (name : String) : Fn1I := ⟨name, scAnyIR gs gc⟩

/-! ## The model -/

/-- The reduction and the kernel of a mode. -/
def scD (m : Mode) : Rd := if m = .nearest then .rn 0x48400000 3 else .any 6 3
def scK (m : Mode) : Ker := if m = .nearest then kSin3 else kSin0

/-- The first entry of the cosine's row. -/
def scJ (m : Mode) (x : Binary32) : BitVec 32 := ((scD m).i m x + 256#32) &&& 1016#32

/-- The cosine on the reduction of the sine, over the program `g` elsewhere. -/
def scCos (m : Mode) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (axW x - 0x31000000#32).toNat < (0x47800000#32 - 0x31000000#32).toNat then
    if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs ((scD m).r m x) then
      rndM m ((scK m).val m (scJ m x) (extM m ((scD m).r m x)))
    else g x
  else if (axW x).toNat < (0x7f800000#32).toNat then
    if (axW x - 0x47800000#32).toNat < (0x4b800000#32 - 0x47800000#32).toNat then g x
    else if (axW x - 1#32).toNat < (0x7fffff#32).toNat then g x
    else ExecFloat.Binary.ofNatBits 0x3f800000
  else g x

section
variable (m : Mode) (gs gc : Fn1) (x : Binary32)

/-- `arG` and `scCos` on one fast path. -/
private def scP (d : Rd) (k : Ker) : Binary32 × Binary32 :=
  if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (d.r m x) then
    (rndM m (k.val m (d.i m x) (extM m (d.r m x))),
      rndM m (k.val m ((d.i m x + 256#32) &&& 1016#32) (extM m (d.r m x))))
  else (gs.runM m x, gc.runM m x)

private theorem scArm_evalM (d : Rd) (k : Ker) (e : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64)
    (he : ∀ {Γ : List Ty} (i : BitVec 32) (r : Binary64) (ρ : Env Γ),
      (e (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons r ρ)) = k.val m i r) :
    (scArm d e gs gc).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (axW x) (.cons x .nil)) =
      ((scP m gs gc x d k).1, (scP m gs gc x d k).2, ()) := by
  unfold scArm scCold scP
  simp only [Exp.evalM, Env.get, Fn1.cold, Env.pushT, he, d.okk, d.okr, d.oki, decide_eq_true_eq]
  split_ifs <;> rfl

theorem scAnyFn_runM (name : String) :
    (scAnyFn gs gc name).runM m x =
      (arG .sin (scD m) (scK m) true none (hiOf .sin) m (gs.runM m) x, scCos m (gc.runM m) x) := by
  have h1 := scArm_evalM m gs gc x (.rn 0x48400000 3) kSin3 k3IR (fun _ _ _ => rfl)
  have h2 := scArm_evalM m gs gc x (.any 6 3) kSin0 k3n (fun _ _ _ => rfl)
  have h3 : (scOut gs gc).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (axW x) (.cons x .nil)) =
      (arOut .sin m true (hiOf .sin) (gs.runM m) x,
        if (axW x).toNat < (0x7f800000#32).toNat then
          if (axW x - 0x47800000#32).toNat < (0x4b800000#32 - 0x47800000#32).toNat then gc.runM m x
          else if (axW x - 1#32).toNat < (0x7fffff#32).toNat then gc.runM m x
          else ExecFloat.Binary.ofNatBits 0x3f800000
        else gc.runM m x, ()) := by
    unfold scOut scCold arOut
    simp only [Exp.evalM, Env.get, Fn1.cold, Env.pushT, decide_eq_true_eq, Bool.true_and, ite_true, hiOf, arLo]
    split_ifs <;> rfl
  have w : ∀ arm : Exp [.u32, .f32] (.tup [.f32, .f32]),
      (scWhole arm gs gc).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        if (axW x - 0x31000000#32).toNat < (0x47800000#32 - 0x31000000#32).toNat then
          arm.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (axW x) (.cons x .nil))
        else (scOut gs gc).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (axW x) (.cons x .nil)) := by
    intro arm
    unfold scWhole
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  unfold Fn1I.runM scAnyFn scAnyIR arG scCos scJ
  simp only [Exp.evalM, w, h1, h2, h3, decide_eq_true_eq, scD, scK, scP, arF, inExc, Bool.false_eq_true, ite_false,
    hiOf, arLo]
  by_cases hm : m = .nearest
  · simp only [hm, ite_true]
    split_ifs <;> rfl
  · simp only [hm, ite_false]
    split_ifs <;> rfl

end

/-! ## The promise -/

theorem scD_red (m : Mode) : SRed .sin ((scD m).r m) ((scD m).i m) := by
  unfold scD
  split_ifs with h
  · rw [h]; exact rn_sRed_sin
  · exact any_sRed_sin m

/-- The kernel of a mode, rounded, is faithful. -/
private theorem scK_q0 (m : Mode) {i : BitVec 32} {j : ℕ} (hi : i.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (fr : Fin64 r) (hr : |val r| ≤ 1 / 2 ^ 7) {v : ℝ} (hv : v = Real.sin (Real.pi * (j / 64 + val r)))
    (hlo : 1 / 2 ^ 53 ≤ |v|) : Q0 (rndM m ((scK m).val m i r)) v := by
  unfold scK
  split_ifs with h
  · subst h
    exact k3_low hi hj fr hr hv (le_trans (by norm_num) hlo)
  · obtain ⟨fy, he⟩ := k3M_acc m hi hj fr hr hv (le_trans (by norm_num) hlo)
    have hv1 : |v| ≤ 1 := by rw [hv]; exact Real.abs_sin_le_one _
    have hu := ulp_le_self hlo
    have a1 := abs_sub_abs_le_abs_sub v (val (k3M m i r))
    have a2 := abs_sub_abs_le_abs_sub (val (k3M m i r)) v
    rw [abs_sub_comm v] at a1
    have : (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 54 := by norm_num
    exact q0_of (m := m) fy (by linarith only [a1, he, hu, hlo, this]) (by linarith only [a2, he, hu, hv1]) he

/-- **The sine.** -/
theorem scSin_spec (m : Mode) {g : Binary32 → Binary32} (hg : SinPiSpec32 g (some 0)) :
    SinPiSpec32 (arG .sin (scD m) (scK m) true none (hiOf .sin) m g) (some 0) := by
  refine sinG (Q := Q0) (scD_red m) hg ?_ (sin_tiny_p0 m)
  intro x h1 h2 h3 _ _
  obtain ⟨-, -, j, hi, hj, ef, eb, e, hmin⟩ := sMain (by decide) (scD_red m) h1 h2 h3
  simp only [reduceCtorEq, ite_false, add_zero] at e hmin
  exact scK_q0 m hi hj ef (eb.trans (by norm_num)) e.symm hmin

private theorem ax_eq (x : Binary32) : (axW x).toNat = aw x := F32.ax_toNat x

private theorem rot_row : ∀ j < 128, (8 * j + (256#32).toNat) % 2 ^ 32 &&& (1016#32).toNat = 8 * ((j + 32) % 128) := by
  decide +kernel

/-- The remainder, and the cosine on it. -/
private theorem scCos_main (m : Mode) {x : Binary32} (h1 : 0x31000000 ≤ aw x) (h2 : aw x < 0x47800000)
    (h3 : RNe (scD m) m x) :
    (∀ n : ℤ, F32.val x ≠ n + 1 / 2) ∧
      Q0 (rndM m ((scK m).val m (scJ m x) (extM m ((scD m).r m x)))) (Real.cos (Real.pi * F32.val x)) := by
  have hx : F32.Fin32 x := (pc_fin_word x).2 (h2.trans (by norm_num))
  have hb : |F32.val x| < 65536 := by
    have := pc_lt_word hx (by norm_num) h2
    norm_num [F32.wordAbs32] at this; exact this
  obtain ⟨K, j, rf, rv, rb, hK, hi, hj, hjK⟩ := scD_red m x hx (by simpa using hb)
  simp only [reduceCtorEq, ite_false, add_zero] at hjK
  have hr0 : F32.val ((scD m).r m x) ≠ 0 := by
    obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    unfold RNe at h3
    rw [F32.lt_iff zf (F32.abs_fin rf), zv, F32.val_abs rf] at h3
    push_cast at h3
    exact abs_pos.1 h3
  refine ⟨fun n hn => hr0 ?_, ?_⟩
  · have a : |((n * 64 + 32 - K : ℤ) : ℝ)| ≤ 1 / 2 := by
      push_cast
      rw [show (n : ℝ) * 64 + 32 - K = F32.val x * 64 - K by rw [hn]; ring]; exact hK
    have b : ((|n * 64 + 32 - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith only [a]
    have c : |n * 64 + 32 - K| < 1 := by exact_mod_cast b
    have e : K = n * 64 + 32 := by have := abs_lt.1 c; omega
    rw [rv, hn, e]; push_cast; ring
  obtain ⟨ef, ev⟩ := extM_spec m rf
  have hi' : (scJ m x).toNat = 8 * ((j + 32) % 128) := by
    rw [scJ, BitVec.toNat_and, BitVec.toNat_add, hi]
    exact rot_row j hj
  have hj' : (j + 32) % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have e : Real.cos (Real.pi * F32.val x) =
      Real.sin (Real.pi * (((j + 32) % 128 : ℕ) / 64 + val (extM m ((scD m).r m x)))) := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (((j + 32) % 128 : ℕ) : ℤ) = K + 32 - 128 * t := ⟨(K + 32) / 128, by omega⟩
    have hjr : (((j + 32) % 128 : ℕ) : ℝ) = K + 32 - 128 * t := by
      rw [← Int.cast_natCast, ht]; push_cast; ring
    rw [ev, rv, hjr, ← Real.sin_add_pi_div_two, ← Real.sin_sub_int_mul_two_pi (Real.pi * F32.val x + _) t]
    congr 1; ring
  refine scK_q0 m hi' hj' ef (by rw [ev]; exact rb.trans (by norm_num)) e ?_
  -- the remainder is a multiple of `2^-52`
  have hlo : (2 : ℝ) ^ (-29 : ℤ) ≤ |F32.val x| := by
    rw [← wordAbs_29]; exact pc_ge_word hx (by norm_num) h1
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-29) hlo
  have hrg : 1 / 2 ^ 52 ≤ |F32.val ((scD m).r m x)| := by
    have er : F32.val ((scD m).r m x) = ((n - K * 2 ^ 46 : ℤ) : ℝ) * (1 / 2 ^ 52) := by
      rw [rv, hn]; push_cast; norm_num; ring
    rw [er] at hr0 ⊢
    have hz : n - K * 2 ^ 46 ≠ 0 := by intro h; rw [h] at hr0; simp at hr0
    have : (1 : ℝ) ≤ |((n - K * 2 ^ 46 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 52)]
    exact le_mul_of_one_le_left (by norm_num) this
  have hp := Mathri.Sin.Row.phi_le_sin hj' (r := val (extM m ((scD m).r m x)))
    (by rw [ev]; exact rb.trans (by norm_num))
  rw [← e, ev] at hp
  have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg (F32.val ((scD m).r m x)))
  linarith only [this, hp, hrg]

/-- 1 for a tiny `x`, and at the even integers. -/
private theorem one_case {x : Binary32} (h1 : aw x < 0x7f800000) (h2 : aw x < 0x31000000 ∨ 0x4b800000 ≤ aw x) :
    F32.Fin32 x ∧ (∀ n : ℤ, F32.val x ≠ n + 1 / 2) ∧
      Q0 (ExecFloat.Binary.ofNatBits 0x3f800000) (Real.cos (Real.pi * F32.val x)) := by
  have hx : F32.Fin32 x := (pc_fin_word x).2 h1
  refine ⟨hx, ?_⟩
  rcases h2 with h | h
  · have hb := pc_lt_word hx (by norm_num) h
    rw [wordAbs_29, show (2 : ℝ) ^ (-29 : ℤ) = 1 / 2 ^ 29 by norm_num] at hb
    refine ⟨fun n hn => ?_, ?_⟩
    · have b := abs_lt.1 hb
      have n1 : n < 0 := by
        exact_mod_cast (show (n : ℝ) < 0 by linarith only [b.2, hn, show (1 : ℝ) / 2 ^ 29 < 1 / 2 by norm_num])
      have n2 : -1 < n := by
        exact_mod_cast (show (-1 : ℝ) < n by linarith only [b.1, hn, show (1 : ℝ) / 2 ^ 29 < 1 / 2 by norm_num])
      omega
    · obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      refine ⟨f1, ?_⟩
      have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi * F32.val x)
      have hc1 := Real.cos_le_one (Real.pi * F32.val x)
      have hq : (Real.pi * F32.val x) ^ 2 ≤ 10 / 2 ^ 58 := by
        rw [← sq_abs, abs_mul, abs_of_pos Real.pi_pos]
        have : Real.pi * |F32.val x| ≤ 3.15 * (1 / 2 ^ 29) :=
          mul_le_mul Real.pi_lt_d2.le hb.le (abs_nonneg _) (by norm_num)
        exact (pow_le_pow_left₀ (by positivity) this 2).trans (by norm_num)
      have hh := half_ulp (v := Real.cos (Real.pi * F32.val x))
      rw [abs_of_nonneg (by linarith only [hc, hq])] at hh
      change |F32.val _ - _| ≤ (2 : ℝ) ^ (0 : ℤ) * _
      rw [v1, zpow_zero, one_mul, abs_of_nonneg (by push_cast; linarith only [hc1])]
      push_cast
      linarith only [hc, hq, hh]
  · obtain ⟨k, hk⟩ := pt_big_even hx (by rw [← wordAbs_24]; exact pc_ge_word hx (by norm_num) h)
    refine ⟨fun n hn => ?_, ?_⟩
    · have : ((4 * k : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith only [hk, hn]
      have : 4 * k = 2 * n + 1 := by exact_mod_cast this
      omega
    · rw [hk, show Real.pi * (2 * (k : ℝ)) = k * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]
      exact acc_one _ rfl

private theorem sub_lt {w l h : BitVec 32} (hw : w.toNat < 2 ^ 31) (hl : l.toNat ≤ h.toNat)
    (hh : h.toNat < 2 ^ 31) : (w - l).toNat < (h - l).toNat ↔ l.toNat ≤ w.toNat ∧ w.toNat < h.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]; omega

/-- Every input is one of `g`, or finite with the cosine not zero and the result faithful. -/
private theorem scCos_cases (m : Mode) (g : Binary32 → Binary32) (x : Binary32) :
    scCos m g x = g x ∨ (F32.Fin32 x ∧ (∀ n : ℤ, F32.val x ≠ n + 1 / 2) ∧
      Q0 (scCos m g x) (Real.cos (Real.pi * F32.val x))) := by
  have hw : (axW x).toNat < 2 ^ 31 := by rw [ax_eq]; exact Nat.mod_lt _ (by norm_num)
  unfold scCos
  simp only [sub_lt hw (show (0x31000000#32).toNat ≤ (0x47800000#32).toNat by decide) (by decide),
    sub_lt hw (show (0x47800000#32).toNat ≤ (0x4b800000#32).toNat by decide) (by decide), ax_eq]
  split_ifs with c1 c2 c3 c4 c5
  · obtain ⟨a, b⟩ := scCos_main m c1.1 c1.2 c2
    exact .inr ⟨(pc_fin_word x).2 (c1.2.trans (by decide)), a, b⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · refine .inr (one_case c3 ?_)
    simp only [show (0x31000000#32).toNat = 0x31000000 from rfl, show (0x47800000#32).toNat = 0x47800000 from rfl,
      show (0x4b800000#32).toNat = 0x4b800000 from rfl] at c1 c4
    omega
  · exact .inl rfl

/-- **The cosine.** -/
theorem scCos_spec (m : Mode) {g : Binary32 → Binary32} (hg : CosPiSpec32 g (some 0)) :
    CosPiSpec32 (scCos m g) (some 0) := by
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;>
    rcases scCos_cases m g x with h | ⟨a, b, c⟩
  · rw [h]; exact hg.1 x hx hn
  · exact c
  · rw [h]; exact hg.2.1 x hx n hn
  · exact absurd hn (b n)
  · rw [h]; exact hg.2.2 x hx
  · exact absurd a hx

/-- **The program is faithful in every rounding mode.** -/
theorem scAnyFn_spec {gs gc : Fn1} (hs : ∀ m, SinPiSpec32 (gs.runM m) (some 0))
    (hc : ∀ m, CosPiSpec32 (gc.runM m) (some 0)) (name : String) (m : Mode) :
    Spec32 ((scAnyFn gs gc name).runM m) 0 := by
  rw [funext (scAnyFn_runM m gs gc · name)]
  exact ⟨scSin_spec m (hs m), scCos_spec m (hc m)⟩

end Mathri.Special.Sincospi
