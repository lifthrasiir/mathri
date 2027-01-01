/-
`mathri_erff_cr` in scalar code: the ends before the cells (docs/erff.md), in every mode,

    2^-25 ≤ |x| < 2009/512:    the program `p`, by one comparison of words
    other finite x ≠ 0:        (float)(|x| < 2 ? (2/√π)·x : ±(1 - 2^-40)), a select and no branch
    0, infinite, NaN:          the program `g`

On inputs of every magnitude one branch is hard to predict, that of a fifth of them, in place of two or
three. Below `2^-25` the product is within `2^-50·|erf x|` of `erf x`, and the axiom `Mathri.TMD.erff_cell`
lists no input (`rimLow_isRound`).
-/
module

public import Mathri.Erf.F32.CR.Estrin.DirSpec
public import Mathri.Erf.F32.Row.Shell
import Mathri.Erf.F32.CR.Spec
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F64.ModeRound
import Mathri.F64.Ops
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

/-- The word of `2/√π`. -/
def wK0 : ℕ := 0x3ff20dd750429b6d

/-- `2^-25 ≤ |x| < 2009/512`, on the word of `|x|`. -/
def rimMid (ax : BitVec 32) : Prop := (ax - 0x33000000#32).toNat < (0x0d7b2000#32 : BitVec 32).toNat

instance (ax : BitVec 32) : Decidable (rimMid ax) := by unfold rimMid; infer_instance

/-- Finite and not zero, on the word of `|x|`. -/
def rimFin (ax : BitVec 32) : Prop := (ax - 1#32).toNat < (0x7f7fffff#32 : BitVec 32).toNat

instance (ax : BitVec 32) : Decidable (rimFin ax) := by unfold rimFin; infer_instance

/-- The word of `|x|`. -/
def absW (x : Binary32) : BitVec 32 := w32 x &&& 0x7fffffff#32

/-- The value at the ends. -/
def rimV (m : IR.Mode) (x : Binary32) : Binary64 :=
  if (absW x).toNat < (0x40000000#32 : BitVec 32).toNat then ExecFloat.Binary.mul (extM m x) (f64w wK0) m
  else if ExecFloat.Binary.toNatBits x < 0x80000000 then f64w wOneM else f64w wMOneM

/-- The program. -/
def erffRimFn (p g : Fn1) (main slow name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <|
    .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
    -- [ax, ux, x]
    .note (.rem "2^-25 <= |x| < 2009/512: the cells.") <|
    .ite (.expect (.ult (.isub (v# 0) (.word 0x33000000#32)) (.word 0x0d7b2000#32)) true)
      (.call (ps := [.f32]) (params := ["x"]) main .hot p.body (.tcons (v# 2) .tnil)) <|
    .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
      (.note (.rem "Nearer to 0, erf(x) rounds as 2/sqrt(pi)*x does; farther, as +-(1 - 2^-40).") <|
      .let_ "low" (.mul64 (.ext (v# 2)) (.f64 wK0)) <|
      .let_ "high" (.ite (.ult (v# 2) (.word 0x80000000#32)) (.f64 wOneM) (.f64 wMOneM)) <|
      -- [high, low, ax, ux, x]
      .rnd (.opq64 (.ite (.ult (v# 2) (.word 0x40000000#32)) (v# 1) (v# 0))))
      (.call (ps := [.f32]) (params := ["x"]) slow .dontCare g.body (.tcons (v# 2) .tnil))⟩

/-- **The program is its model.** -/
theorem erffRimFn_runM (p g : Fn1) (main slow name : String) (m : IR.Mode) (x : Binary32) :
    (erffRimFn p g main slow name).runM m x =
      if rimMid (absW x) then p.runM m x else if rimFin (absW x) then rndM m (rimV m x) else g.runM m x := by
  unfold Fn1.runM erffRimFn
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.word32_toNat]
  rfl

theorem absW_toNat (x : Binary32) : (absW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have hb := F32.bits32_lt x
  unfold absW w32
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    show (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- What the two tests leave. -/
theorem rim_spec {x : Binary32} (h1 : ¬ rimMid (absW x)) (h2 : rimFin (absW x)) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧
      ((absW x).toNat < 0x33000000 ∧ |F32.val x| < 1 / 2 ^ 25 ∨
        0x407b2000 ≤ (absW x).toNat ∧ 2009 / 512 ≤ |F32.val x|) := by
  have hb := F32.bits32_lt x
  have e := absW_toNat x
  unfold rimMid at h1
  unfold rimFin at h2
  have a1 : (0x0d7b2000#32 : BitVec 32).toNat = 0x0d7b2000 := rfl
  have a2 : (0x7f7fffff#32 : BitVec 32).toNat = 0x7f7fffff := rfl
  have a3 : (0x33000000#32 : BitVec 32).toNat = 0x33000000 := rfl
  have a4 : (1#32 : BitVec 32).toNat = 1 := rfl
  rw [BitVec.toNat_sub, a1, a3] at h1
  rw [BitVec.toNat_sub, a2, a4] at h2
  generalize (absW x).toNat = a at e h1 h2 ⊢
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  refine ⟨hx, (F32.val_word_sign x hx).2.2.1 (by omega), ?_⟩
  rcases (by omega : a < 0x33000000 ∨ 0x407b2000 ≤ a) with h | h
  · left
    have c := (F32.word_cmp32 hx (c := 0x33000000) (by norm_num)).1 (by omega)
    rw [show F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 by unfold F32.wordAbs32; norm_num] at c
    exact ⟨h, c⟩
  · right
    have c := F32.word_cmp32 hx (c := 0x407b2000) (by norm_num)
    rw [show F32.wordAbs32 0x407b2000 = 2009 / 512 by unfold F32.wordAbs32; norm_num] at c
    rcases h.eq_or_lt with h' | h'
    · exact ⟨h, (c.2.1 (by omega)).ge⟩
    · exact ⟨h, (c.2.2 (by omega)).le⟩

set_option maxRecDepth 100000 in
private theorem k0_ok : isFinW wK0 = true ∧ 1 ≤ dq wK0 ∧ dq wK0 ≤ 5 / 4 ∧
    Mathri.Real.erfSmallErr [dq wK0] (1 / 2 ^ 50) 4 80 1 ≤ 19 / 10 / 2 ^ 52 := by decide +kernel

/-- `(2/√π)·x` is within `2^-50·|erf x|` of `erf x` for `|x| < 2^-25`, in any mode. -/
private theorem low_err (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h : |F32.val x| < 1 / 2 ^ 25) :
    Fin64 (ExecFloat.Binary.mul (extM m x) (f64w wK0) m) ∧
      |val (ExecFloat.Binary.mul (extM m x) (f64w wK0) m) - erf (F32.val x)| ≤
        erfB * |erf (F32.val x)| := by
  obtain ⟨k1, k2, k3, k4⟩ := k0_ok
  obtain ⟨kf, kv⟩ := of_decodes (decodes_dq k1)
  have kv' : val (f64w wK0) = dq wK0 := kv
  have k2r : (1 : ℝ) ≤ dq wK0 := by exact_mod_cast k2
  have k3r : ((dq wK0 : ℚ) : ℝ) ≤ 5 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 k3; push_cast at this; exact this
  obtain ⟨xf, xv⟩ := extM_spec m hx
  set X := F32.val x with hX
  have hmin : 1 / 2 ^ 149 ≤ |X| := by
    have := F32.min_le_abs_val hx h0
    refine le_trans (le_of_eq ?_) this
    rw [zpow_neg]; norm_cast; rw [one_div]
  obtain ⟨yf, ye, -⟩ := rm_mul m xf kf (A := 1) (B := 2)
    (by rw [xv]; exact h.le.trans (by norm_num))
    (by rw [kv', abs_of_nonneg (by linarith only [k2r])]; linarith only [k3r]) (by norm_num)
  rw [xv, kv'] at ye
  refine ⟨yf, ?_⟩
  have key := erf_quot (N := 4) (n := 80) (qs := [dq wK0]) (W := 1 / 2 ^ 50) one_pos h0
    (by push_cast; rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h.le 2).trans (by norm_num))
  have hpv : Mathri.Real.pv [dq wK0] (X ^ 2) = dq wK0 := by simp [Mathri.Real.pv_cons, Mathri.Real.pv_nil]
  rw [hpv] at key
  have k4r : ((Mathri.Real.erfSmallErr [dq wK0] (1 / 2 ^ 50) 4 80 1 : ℚ) : ℝ) ≤ 19 / 10 / 2 ^ 52 := by
    have := (Rat.cast_le (K := ℝ)).2 k4; push_cast at this ⊢; exact this
  have key' := key.trans (mul_le_mul_of_nonneg_right k4r (abs_nonneg X))
  have hp : |X * (dq wK0 : ℝ)| ≤ 5 / 4 * |X| := by
    rw [abs_mul, abs_of_nonneg (by linarith only [k2r] : (0 : ℝ) ≤ dq wK0), mul_comm]
    exact mul_le_mul_of_nonneg_right k3r (abs_nonneg _)
  have hp' : |X| ≤ |X * (dq wK0 : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (by linarith only [k2r] : (0 : ℝ) ≤ dq wK0)]
    exact le_mul_of_one_le_right (abs_nonneg _) k2r
  have hη : 2 * η ≤ 1 / 2 ^ 90 * |X| := by
    have h1 : (1 : ℝ) / 2 ^ 90 * (1 / 2 ^ 149) ≤ 1 / 2 ^ 90 * |X| :=
      mul_le_mul_of_nonneg_left hmin (by norm_num)
    refine le_trans ?_ h1
    rw [show (1 : ℝ) / 2 ^ 90 * (1 / 2 ^ 149) = 2 * (2 ^ 240)⁻¹ by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    unfold η
    rw [show (2 : ℝ) ^ (-1075 : ℤ) = (2 ^ 1075)⁻¹ by rw [zpow_neg]; norm_cast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  rw [hu] at ye
  have h3 := abs_sub_le (val (ExecFloat.Binary.mul (extM m x) (f64w wK0) m)) (X * (dq wK0 : ℝ)) (erf X)
  have h4 := abs_sub_abs_le_abs_sub (X * (dq wK0 : ℝ)) (erf X)
  have hB : (erfB : ℝ) = 4 / 2 ^ 52 := by unfold erfB; push_cast; norm_num
  rw [hB]
  have h5 : (1 : ℝ) / 2 ^ 52 * |X * (dq wK0 : ℝ)| ≤ 1 / 2 ^ 52 * (5 / 4 * |X|) :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  have hX0 := abs_nonneg X
  linarith only [h3, h4, h5, ye, key', hη, hp', hX0]

private theorem near_ge : (Mathri.TMD.erffCellNear.all fun p => decide (0x33000000 ≤ p.1)) = true := by
  decide +kernel

/-- **Below `2^-25`** the product rounds as `erf x`, in every mode. -/
private theorem rimLow_isRound (m : IR.Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000) (h : |F32.val x| < 1 / 2 ^ 25) :
    F32.IsRound m (erf (F32.val x)) (rndM m (ExecFloat.Binary.mul (extM m x) (f64w wK0) m)) := by
  obtain ⟨yf, ye⟩ := low_err m hx h0 h
  obtain ⟨hF0, hF1, -, hc⟩ := erf_cell_facts Mathri.TMD.erff_cell hx h0 (by unfold wBig; omega)
  have hl : Mathri.TMD.erffCellNear.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = none := by
    cases hl : Mathri.TMD.erffCellNear.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | none => rfl
    | some n =>
      have := of_decide_eq_true (List.all_eq_true.1 near_ge _ (Mathri.CellPoly.mem_of_lookup hl))
      dsimp only at this; omega
  rw [hl] at hc
  obtain ⟨n, c1, c2⟩ := hc
  exact isRound_rel m hF0 hF1 c1 c2 yf ye

/-- **The program** keeps in every mode what `p` and `g` do. -/
theorem erffRimFn_spec {p g : Fn1} {m : IR.Mode} (hp : ErfSpec32RM m (p.runM m))
    (hg : ErfSpec32RM m (g.runM m)) (main slow name : String) :
    ErfSpec32RM m ((erffRimFn p g main slow name).runM m) := by
  have cs : ∀ x : Binary32, (erffRimFn p g main slow name).runM m x = p.runM m x ∨
      (erffRimFn p g main slow name).runM m x = g.runM m x ∨ (F32.Fin32 x ∧ F32.val x ≠ 0 ∧
        F32.IsRound m (erf (F32.val x)) ((erffRimFn p g main slow name).runM m x)) := fun x => by
    rw [erffRimFn_runM]
    split_ifs with h1 h2
    · exact .inl rfl
    · obtain ⟨hx, h0, h | h⟩ := rim_spec h1 h2
      · have e : rimV m x = ExecFloat.Binary.mul (extM m x) (f64w wK0) m :=
          ite_eq_left (lt_trans h.1 (by decide))
        rw [e]
        exact .inr (.inr ⟨hx, h0, rimLow_isRound m hx h0 (absW_toNat x ▸ h.1) h.2⟩)
      · have e : rimV m x = if ExecFloat.Binary.toNatBits x < 0x80000000 then f64w wOneM else f64w wMOneM :=
          ite_eq_right (not_lt.2 (le_trans (by decide) h.1))
        rw [e]
        exact .inr (.inr ⟨hx, h0, erf_big_isRound m hx h0 h.2⟩)
    · exact .inr (.inl rfl)
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases cs x with e | e | e
    · rw [e]; exact p1 x hx h0
    · rw [e]; exact g1 x hx h0
    · exact e.2.2
  · rcases cs x with e | e | e
    · rw [e]; exact p2 x hx
    · rw [e]; exact g2 x hx
    · exact absurd e.1 (F32.nan_not_fin hx)
  · rcases cs _ with e | e | e
    · exact e.trans p3
    · exact e.trans g3
    · exact absurd e.1 (by decide)
  · rcases cs _ with e | e | e
    · exact e.trans p4
    · exact e.trans g4
    · exact absurd e.1 (by decide)
  · rcases cs x with e | e | e
    · exact e.trans (p5 x hx h0)
    · exact e.trans (g5 x hx h0)
    · exact absurd h0 e.2.1

end Mathri.Erf
