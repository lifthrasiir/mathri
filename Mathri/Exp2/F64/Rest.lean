/-
What the binary64 `exp2`, `exp` and `exp10` with a fast path run outside its range: the program `slow`
through a call that is not cold (`restD`, `restDI`), so that the SPMD versions run its vector code
once instead of its scalar code lane by lane; and, for `_cr` and `_in`, the result at once for a
tiny `x` (`tinyCR`, `tinyIn`), which the fast paths leave out: `b^x` rounds to `1` there, and
lies between `1` and its neighbour on the side of `x` (up to the length of that step).
-/
module

public import Mathri.Exp2.F64.IN.Fn
public import Mathri.F64.EndsX
import Mathri.Exp2.F64.Scaled
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `slow` on `x`, as a function `nm`. -/
def restD (slow : Fn1D) (nm : String) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) nm .dontCare slow.body (.tcons x .tnil)

/-- `slow` on `x`, as a function `nm`. -/
def restDI (slow : Fn1DI) (nm : String) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) nm .dontCare slow.body (.tcons x .tnil)

/-- `x` is below the value of the word `lo` in magnitude. -/
def tinyT (lo : BitVec 64) (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < lo.toNat

instance (lo : BitVec 64) (x : Binary64) : Decidable (tinyT lo x) := by unfold tinyT; infer_instance

/-- `1` for a tiny `x`, else `slow`. -/
def tinyCR (lo : BitVec 64) (slow : Fn1D) (nm : String) : Fn1D :=
  ⟨slow.name, .note (.rem "Tiny |x|: the result is next to 1.") <|
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.f64 wOne64) (restD slow nm (v# 0))⟩

/-- The ends around `1` for a tiny `x`, else `slow`. -/
def tinyIn (lo : BitVec 64) (slow : Fn1DI) (nm : String) : Fn1DI :=
  ⟨slow.name, .note (.rem "Tiny |x|: the result is next to 1.") <|
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.let_ "c" (.f64 wOne64) (.let_ "e" (.bits64 (v# 1)) endsIR64)) (restDI slow nm (v# 0))⟩

theorem tinyCR_run (lo : BitVec 64) (slow : Fn1D) (nm : String) (x : Binary64) :
    (tinyCR lo slow nm).run x = if tinyT lo x then d64 wOne64 else slow.run x := by
  unfold tinyCR restD tinyT Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem tinyIn_run (lo : BitVec 64) (slow : Fn1DI) (nm : String) (x : Binary64) :
    (tinyIn lo slow nm).run x =
      if tinyT lo x then endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
      else slow.run x := by
  unfold tinyIn restDI tinyT Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [endsIR64_eval]
  · rfl

/-! ## The value -/

/-- `RN(Y) = 1` from just above `1 - 2^-54` to just below `1 + 2^-53`. -/
theorem round_one {Y : ℝ} (h1 : -(1 / 2 ^ 54) < Y - 1) (h2 : Y - 1 < 1 / 2 ^ 53) :
    Model.roundAt fmt Y = 1 := by
  by_contra h
  have hn := round_nearest (by simpa using onGrid_int 1 (by norm_num) : OnGrid (1 : ℝ)) Y
  have ha : |1 - Y| < 1 / 2 ^ 53 := by
    rw [abs_lt]; constructor <;> linarith only [h1, h2]
  rcases grid_near_one (onGrid_roundAt Y) h with h3 | h3
  · rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num] at h3
    have := (le_abs_self _).trans hn
    linarith only [this, h3, h2, ha]
  · rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h3
    have h4 := (neg_le_abs _).trans hn
    rcases le_total Y 1 with h5 | h5
    · rw [abs_of_nonneg (by linarith only [h5])] at h4
      linarith only [h4, h3, h1]
    · rw [abs_of_nonpos (by linarith only [h5])] at h4
      linarith only [h4, h3, h5, h2]

private theorem one_bits : ExecFloat.Binary.toNatBits (d64 wOne64) = 0x3ff0000000000000 :=
  toNatBits_ofNatBits_lt _ (by norm_num [wOne64])

private theorem endsF_one {e : BitVec 64} (h0 : e.toNat % 2 ^ 63 ≠ 0) :
    endsF (d64 wOne64) e = if e.toNat < 2 ^ 63 then
      (ExecFloat.Binary.ofNatBits 0x3ff0000000000000, ExecFloat.Binary.ofNatBits 0x3ff0000000000001)
    else (ExecFloat.Binary.ofNatBits 0x3fefffffffffffff, ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
  have ha := and_mask e
  obtain ⟨-, h1, h2⟩ := steps e (e &&& 0x7fffffffffffffff#64) ha
  have hz : (e &&& 0x7fffffffffffffff#64) ≠ 0 := fun h => h0 (by rw [← ha, h]; rfl)
  unfold endsF
  rw [one_bits, ite_eq_left (by decide)]
  split_ifs with h
  · obtain ⟨a, b⟩ := h1 hz h
    rw [b, a]; rfl
  · obtain ⟨a, b⟩ := h2 hz h
    rw [b, a]; rfl

/-- **The ends for a tiny `x`**: the binary64 numbers around `Y` between the neighbours of `1`, on the side
of the sign of `x`. -/
theorem tinyEnds {x : Binary64} (hx : Fin64 x) {Y : ℝ} (h1 : -(1 / 2 ^ 53) < Y - 1)
    (h2 : Y - 1 < 1 / 2 ^ 52) (h0 : val x = 0 → Y = 1) (hp : 0 < val x → 1 < Y)
    (hn : val x < 0 → Y < 1) :
    EnclX (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1
      (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2 Y := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  by_cases hx0 : val x = 0
  · have hY := h0 hx0
    subst hY
    refine enclX_rn f1 (by rw [v1]; norm_num) (by rw [v1, round_one (by norm_num) (by norm_num)]) ?_ ?_
    · rw [v1, sub_self]
      exact signW_bits hx (fun _ => rfl) (fun h => absurd hx0 h.ne') (fun h => absurd hx0 h.ne)
    · rw [abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hs := val_word_sign x hx
  have hw := toNatBits_lt64 x
  have ew : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  have f1' : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) := f1
  have v1' : val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := v1
  have b1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) =
    0x3ff0000000000000 := one_bits
  rw [endsF_one (by rw [ew]; intro h; exact hx0 (hs.2.2.2 h)), ew]
  split_ifs with h
  · obtain ⟨f2, v2⟩ := of_decodes (w := 0x3ff0000000000001) (q := 1 + 1 / 2 ^ 52) (by decide +kernel)
    push_cast at v2
    have hY := hp (lt_of_le_of_ne (hs.1 h) (Ne.symm hx0))
    refine enclX_next f1' f2 ?_ (by rw [v1']; norm_num) (by rw [v1']; exact hY)
      (lt_of_lt_of_eq (by linarith only [h2]) v2.symm)
    rw [b1]; exact toNatBits_ofNatBits_lt _ (by norm_num)
  · obtain ⟨f2, v2⟩ := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
    push_cast at v2
    have hY := hn (lt_of_le_of_ne (hs.2.1 (by omega)) hx0)
    have e2 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3fefffffffffffff : Binary64) =
      0x3fefffffffffffff := toNatBits_ofNatBits_lt _ (by norm_num)
    refine enclX_next f2 f1' (by rw [b1, e2]) (lt_of_lt_of_eq (by norm_num) v2.symm)
      (lt_of_eq_of_lt v2 (by linarith only [h1])) (by rw [v1']; exact hY)

/-- A tiny `x`, and what it is not. -/
theorem tinyT_lt {lo : BitVec 64} {H : ℝ} (h1 : 2 ^ 52 ≤ lo.toNat) (h3 : lo.toNat < 2047 * 2 ^ 52)
    (hH : wordAbs lo.toNat = H) {x : Binary64} (h : tinyT lo x) : Fin64 x ∧ |val x| < H := by
  unfold tinyT at h
  rw [word64_abs_toNat] at h
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf h1).1 h
  rwa [hH] at this

/-- `e^t` for `|t| < 2^-54`. -/
theorem exp_near_one {t : ℝ} (h : |t| < 1 / 2 ^ 54) :
    -(1 / 2 ^ 54) < Real.exp t - 1 ∧ Real.exp t - 1 < 1 / 2 ^ 53 := by
  have h1 := Real.add_one_le_exp t
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := t) (h.le.trans (by norm_num)))).2
  exact ⟨by linarith only [h1, (abs_lt.1 h).1], by linarith only [h2, h]⟩

/-- The ends of `e^(x·L)`, `L > 0`, for a tiny `x`. -/
theorem tinyEnds_exp {x : Binary64} (hx : Fin64 x) {L : ℝ} (hL : 0 < L) (h : |val x * L| < 1 / 2 ^ 53) :
    EnclX (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1
      (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2 (Real.exp (val x * L)) := by
  have h1 := Real.add_one_le_exp (val x * L)
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := val x * L) (h.le.trans (by norm_num)))).2
  exact tinyEnds hx (by linarith only [h1, (abs_lt.1 h).1]) (by linarith only [h2, h]) (fun h => by rw [h, zero_mul, Real.exp_zero])
    (fun h => Real.one_lt_exp_iff.2 (mul_pos h hL)) (fun h => by have := Real.exp_lt_exp.2 (mul_neg_of_neg_of_pos h hL); rwa [Real.exp_zero] at this)

/-- `RN(e^(x·L))` for a tiny `x`. -/
theorem tinyCR_exp {X : ℝ} (h : |X| < 1 / 2 ^ 54) :
    Fin64 (d64 wOne64) ∧ val (d64 wOne64) = Model.roundAt fmt (Real.exp X) := by
  obtain ⟨h1, h2⟩ := exp_near_one h
  exact ⟨wOne64_spec.1, by rw [wOne64_spec.2, round_one h1 h2]⟩

/-- A NaN is not finite. -/
theorem nan_not_fin {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) : ¬ Fin64 x := fun h => by
  have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
  exact Bool.false_ne_true (this.symm.trans h)

/-- `2^-54`, the least `|x|` of the fast paths of `exp2` and `exp`. -/
theorem wordAbs_54 : wordAbs (0x3c90000000000000#64).toNat = 1 / 2 ^ 54 := by
  change wordAbs 0x3c90000000000000 = _
  unfold wordAbs; norm_num

/-- `2^-56`, that of `exp10`. -/
theorem wordAbs_56 : wordAbs (0x3c70000000000000#64).toNat = 1 / 2 ^ 56 := by
  change wordAbs 0x3c70000000000000 = _
  unfold wordAbs; norm_num

end Mathri.Exp2
