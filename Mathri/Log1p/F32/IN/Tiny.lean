/-
`mathri_log1pf_in` for `0 < |x| < 2^-25`, with no call: `x - log(1 + x)` is positive and less than the
distance from `x` to the binary32 below it, so the ends are that one and `x` (`tinyNb_spec`). By the words:
`ux - 1` for `x > 0`, `ux + 1` for `x < 0`.

`tinyNbFn f` runs this in front of an interval program `f` (`tinyNbFn_runM`).
-/
module

public import Mathri.F32.Directed
public import Mathri.F32.EndsEx
public import Mathri.IR.ModeIn
public import Mathri.Log1p.Spec
public import Mathri.F32.Word
import Mathri.Log1p.F32.CR.Tiny
import Mathri.Log1p.F32.Word
import Mathri.Log1p.Real
import Mathri.F32.CellIn
import Mathri.F32.Ends
import Mathri.F32.EndsX
import Mathri.F32.InTiny
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The word of the binary32 below `x`, from the word of a nonzero `x`. -/
def dnW (u : BitVec 32) : BitVec 32 := (u - 1#32) + ((u >>> 31) <<< 1)

/-- `0 < |x| < 2^-25`. -/
def tinyNb (x : Binary32) : Prop :=
  ((wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x32ffffff#32).toNat

instance (x : Binary32) : Decidable (tinyNb x) := by unfold tinyNb; infer_instance

/-- The ends. -/
def tinyNbF (x : Binary32) : Binary32 × Binary32 := (ExecFloat.Binary.ofNatBits (dnW (wordOf x)).toNat, x)

theorem tinyNb_iff {x : Binary32} : tinyNb x ↔
    0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000 := by
  have h := ax_toNat x
  unfold tinyNb
  rw [BitVec.toNat_sub, h, show (0x32ffffff#32).toNat = 0x32ffffff from rfl,
    show (1#32).toNat = 1 from rfl]
  omega

private theorem dnW_toNat (x : Binary32) (h : tinyNb x) : (dnW (wordOf x)).toNat =
    if ExecFloat.Binary.toNatBits x < 2 ^ 31 then ExecFloat.Binary.toNatBits x - 1 else
      ExecFloat.Binary.toNatBits x + 1 := by
  have h := tinyNb_iff.1 h
  have hw := bits32_lt x
  have hu := wordOf_toNat x
  unfold dnW
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hu,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (1#32).toNat = 1 from rfl]
  split_ifs <;> omega

/-- `log(1 + x)` is below `x`, by less than `2^-25` of it. -/
private theorem log_tiny {a : ℝ} (h0 : a ≠ 0) (h1 : |a| < 1 / 2 ^ 25) :
    Real.log (1 + a) < a ∧ a - |a| / 2 ^ 25 < Real.log (1 + a) := by
  have hp := abs_pos.2 h0
  have hs := (abs_le.1 (log1p_ser (x := a) (by linarith only [h1]))).1
  refine ⟨?_, ?_⟩
  · have := Real.log_lt_sub_one_of_pos (x := 1 + a) (by linarith only [(abs_lt.1 h1).1])
      (fun h => h0 (by linarith only [h]))
    linarith only [this]
  · have e2 : a ^ 2 ≤ |a| * (1 / 2 ^ 25) := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left h1.le hp.le
    have e3 : |a ^ 3| ≤ |a| * (1 / 2 ^ 50) := by
      rw [abs_pow, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hp.le h1.le 2).trans (by norm_num)) hp.le
    have e4 : |a| ^ 4 ≤ |a| * (1 / 2 ^ 75) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hp.le h1.le 3).trans (by norm_num)) hp.le
    linarith only [hs, e2, (abs_le.1 e3).1, e4, hp]

/-- **The ends of a tiny `x`.** -/
theorem tinyNb_spec {x : Binary32} (h : tinyNb x) : Fin32 x ∧ -1 < val x ∧ val x ≠ 0 ∧
    EnclX (tinyNbF x).1 (tinyNbF x).2 (Real.log (1 + val x)) := by
  have hw := dnW_toNat x h
  obtain ⟨t0, t1⟩ := tinyNb_iff.1 h
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  obtain ⟨s1, s2, s3, -⟩ := val_word_sign x hx
  have h0 := s3 (by omega)
  have h25 : |val x| < 1 / 2 ^ 25 := by
    rw [← show wordAbs32 0x33000000 = 1 / 2 ^ 25 by unfold wordAbs32; norm_num]
    exact (ax_lt_iff hx (by norm_num)).1 t1
  obtain ⟨b1, b2⟩ := log_tiny h0 h25
  refine ⟨hx, by linarith only [(abs_lt.1 h25).1], h0, ?_⟩
  unfold tinyNbF
  dsimp only
  rw [hw]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_left hs]
    have xp : 0 < val x := lt_of_le_of_ne (s1 hs) (Ne.symm h0)
    obtain ⟨fP, nP, lP, aP⟩ := prev_spec (.inl ⟨hx, xp⟩)
    obtain ⟨n, g1, g2⟩ := cp_cell_down hx h0
    rw [abs_of_pos xp] at g1 g2 b2
    have hlo : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x - 1) : Binary32) <
        Real.log (1 + val x) := by
      by_contra hle
      exact no_float_in_cell fP (n := n) (by linarith only [g1, b2, not_lt.1 hle]) (g2 ▸ lP hx)
    refine enclX_of (encl_prev hx xp b1.le hlo.le) (fun z hz e => ?_) (fun _ _ _ => ?_)
      (fun hn => absurd hn (by linarith only [hlo, nP]))
    · have := aP z hz (.inr (e ▸ b1)); linarith only [this, e, hlo]
    · rw [signBit_word _ (by omega)]; simp only [decide_eq_false_iff_not]; omega
  · rw [ite_eq_right hs]
    have xn : val x < 0 := lt_of_le_of_ne (s2 (by omega)) h0
    obtain ⟨p1, aP⟩ := prev_neg hx xn
    obtain ⟨m1, m2⟩ := mone32_spec
    obtain ⟨fP, -⟩ := aP _ m1 (by rw [m2]; linarith only [(abs_lt.1 h25).1])
    have hPc : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x + 1) : Binary32) < val x := by
      rcases p1 with h | ⟨-, h⟩
      · rw [h] at fP; exact absurd fP (by decide)
      · exact h
    obtain ⟨n, g1, g2⟩ := cp_cell_up hx h0
    rw [abs_of_neg xn] at g1 g2 b2
    have hlo : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x + 1) : Binary32) <
        Real.log (1 + val x) := by
      by_contra hle
      have hle := not_lt.1 hle
      refine no_float_in_cell (y := -(ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x + 1)))
        (neg_fin fP) (n := n) ?_ ?_
      · rw [val_neg fP, g1]; linarith only [hPc]
      · rw [val_neg fP]; linarith only [hle, b2, g2]
    refine enclX_of (encl_dn hx (.inr ⟨fP, hPc⟩) (fun z hz hzc => ⟨fP, (aP z hz hzc).2⟩) b1.le
      (fun z hz hzc => ((aP z hz hzc).2).trans hlo.le)) (fun z hz e => ?_)
      (fun hp => absurd hp (by linarith only [xn, b1])) (fun _ _ h0 => absurd h0 (by linarith only [xn]))
    have := (aP z hz (e ▸ b1)).2; linarith only [this, e, hlo]

/-! ## The program -/

/-- `f`, on the inputs that are not tiny. -/
def tinyNbFn (f : Fn1I) : Fn1I :=
  ⟨f.name, .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 1#32))
      (.word 0x32ffffff#32)) false)
    (.tcons (.ofBits (.iadd (.isub (.bits (v# 0)) (.word 1#32)) (.shl (.shr (.bits (v# 0)) 31) 1)))
      (.tcons (.flag .underflow (v# 0) (v# 0)) .tnil)) f.body⟩

theorem tinyNbFn_runM (m : IR.Mode) (f : Fn1I) (x : Binary32) :
    (tinyNbFn f).runM m x = if tinyNb x then tinyNbF x else f.runM m x := by
  have e : ∀ z : Binary32 × Binary32, z = (z.1, z.2) := fun _ => rfl
  unfold Fn1I.runM tinyNbFn
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  by_cases h : tinyNb x
  · rw [ite_eq_left h, ite_eq_left (by exact h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by exact h)]

/-- **It keeps the promise of `f`.** -/
theorem tinyNbFn_spec (m : IR.Mode) {f : Fn1I} (hf : Log1pSpec32In (f.runM m)) :
    Log1pSpec32In ((tinyNbFn f).runM m) := by
  have off : ∀ x, ¬ (Fin32 x ∧ -1 < val x ∧ val x ≠ 0) → (tinyNbFn f).runM m x = f.runM m x := fun x h => by
    rw [tinyNbFn_runM, ite_eq_right fun ht => h ⟨(tinyNb_spec ht).1, (tinyNb_spec ht).2.1, (tinyNb_spec ht).2.2.1⟩]
  obtain ⟨m1, m2⟩ := mone32_spec
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨fun x hx hd => ?_, (off _ fun h => absurd h.1 (by decide)).trans h2,
    (off _ fun h => absurd h.2.1 (by rw [m2]; exact lt_irrefl _)).trans h3, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · rw [tinyNbFn_runM]
    split_ifs with h
    · exact (tinyNb_spec h).2.2.2
    · exact h1 x hx hd
  · rw [off x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx hi
  · rw [off x fun h => h.2.2 h0]; exact h5 x hx h0

end Mathri.Log1p
