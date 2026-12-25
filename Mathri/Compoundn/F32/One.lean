/-
`(1 + x)^n` for `n = 0` and `n = 1` in binary32, as `Mathri.Compoundn.F64.One` in binary64: `X = 1` or `1 + x`, exact
in binary64 for `2^-20 ≤ |x| < 2^20`, and its rounding or its strict ends, without a branch.

* `cnfGz`: the guard `cnfG` without `n ≠ 0`;
* `cnfQ`: `n = 0`, or `n = 1` and `2^-20 ≤ |x| < 2^20` (the kernels take the other `x`);
* `cnfOne`, `cnfOne2`: the value and the ends.
-/
module

public import Mathri.Compoundn.F32.FastRed
public import Mathri.Pow.F32.FastFns
import Mathri.Pow.F32.IN.Ends
import Mathri.F32.Interval
import Mathri.F32.EndsX
import Mathri.F32.Bits
import Mathri.F32.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Compoundn.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf wordAbs32)
open Mathri.Pow Mathri.Pow.F32.Fast

/-- `cnfG` without `n ≠ 0`. -/
def cnfGz : Exp [.u64, .f32] .bool :=
  .eq (.or (.ite (.ult (.isub (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 1#32))
      (.word 0x7f7fffff#32)) (.word 0#32) (.word 1#32))
    (.ite (.ult (.bits (v# 1)) (.word 0xbf800000#32)) (.word 0#32) (.word 1#32))) (.word 0#32)

theorem cnfGz_of {x : Binary32} {n : BitVec 64} (h : cnfGz.evalP P0 (.cons n (.cons x .nil)) = true)
    (hn : n ≠ 0#64) : cnfG.evalP P0 (.cons n (.cons x .nil)) = true := by
  have e : (if decide (n = 0#64) then 1#32 else 0#32 : BitVec 32) = 0#32 :=
    ite_eq_right (by rw [decide_eq_true_iff]; exact hn)
  refine decide_eq_true ?_
  refine (congrArg₂ (· ||| ·) (of_decide_eq_true h) e).trans ?_
  change (0#32 ||| 0#32 : BitVec 32) = 0#32
  decide

theorem cnfGz_dom {x : Binary32} {n : BitVec 64} (h : cnfGz.evalP P0 (.cons n (.cons x .nil)) = true) :
    Mathri.F32.Fin32 x ∧ Mathri.F32.val x ≠ 0 ∧ -1 < Mathri.F32.val x := by
  have h' : cnfGz.evalP P0 (.cons 1#64 (.cons x .nil)) = true := h
  obtain ⟨a, b, c, -⟩ := cnfG_dom (cnfGz_of h' (by decide))
  exact ⟨a, b, c⟩

/-- `X`: `1` for `n = 0`, `1 + x` elsewhere. -/
def cnfX : Exp [.u64, .f32] .f64 :=
  .ite (.eq (v# 0) (.word 0#64)) (.f64 0x3ff0000000000000) (.add64 (.f64 0x3ff0000000000000) (.ext (v# 1)))

def cnfQ : Exp [.u64, .f32] .bool :=
  .eq (.or (.ite (.ult (v# 0) (.word 2#64)) (.word 0#32) (.word 1#32))
    (.ite (.ult (.isub (.ite (.eq (v# 0) (.word 0#64)) (.word 0x35800000#32)
        (.and (.bits (v# 1)) (.word 0x7fffffff#32))) (.word 0x35800000#32)) (.word 0x14000000#32))
      (.word 0#32) (.word 1#32))) (.word 0#32)

/-- `RN(X)`. -/
def cnfOne : Exp [.u64, .f32] .f32 := .rnd cnfX

/-- The ends of `X`. -/
def cnfOne2 : Exp [.u64, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "The binary32 numbers around X") <|
  .let_ "X" cnfX (.let_ "r" (.rnd (v# 0)) (.let_ "rd" (.ext (v# 0))
    (.tcons (.ofBits (.isub (.bits (v# 1)) (.ite (.lt64 (v# 2) (v# 0)) (.word 1#32) (.word 0#32))))
      (.tcons (.ofBits (.iadd (.bits (v# 1)) (.ite (.lt64 (v# 0) (v# 2)) (.word 1#32) (.word 0#32)))) .tnil))))

/-- `X`. -/
def cX (x : Binary32) (n : BitVec 64) : Binary64 :=
  if decide (n = 0#64) then d64 0x3ff0000000000000 else d64 0x3ff0000000000000 + extF x

private theorem one64 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `1 + x` is a multiple of `2^-149`. -/
private theorem one_add_ge {x : Binary32} (fx : Mathri.F32.Fin32 x) (h : -1 < Mathri.F32.val x) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ 1 + Mathri.F32.val x := by
  obtain ⟨m, e, hm, -, he⟩ := Mathri.F32.onGrid_val fx
  have p := Mathri.F32.two_zpow_pos (-149)
  have k : 1 + Mathri.F32.val x = ((2 ^ 149 + m * 2 ^ (e + 149).toNat : ℤ) : ℝ) * 2 ^ (-149 : ℤ) := by
    have a : (2 : ℝ) ^ e = 2 ^ (e + 149).toNat * 2 ^ (-149 : ℤ) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]; congr 1; ring
    have b : (2 : ℝ) ^ 149 * 2 ^ (-149 : ℤ) = 1 := by norm_num
    rw [hm, a]; push_cast
    linear_combination -b
  have h0 : 0 < 1 + Mathri.F32.val x := by linarith only [h]
  rw [k] at h0 ⊢
  have h1 : (1 : ℤ) ≤ 2 ^ 149 + m * 2 ^ (e + 149).toNat := by
    have := (mul_pos_iff_of_pos_right p).1 h0
    exact_mod_cast this
  exact le_mul_of_one_le_left p.le (by exact_mod_cast h1)

/-- What `cnfQ` gives. -/
theorem cnfQ_dom {x : Binary32} {n : BitVec 64} (hW : cnfGz.evalP P0 (.cons n (.cons x .nil)) = true)
    (h : cnfQ.evalP P0 (.cons n (.cons x .nil)) = true) :
    Fin64 (cX x n) ∧ (2 : ℝ) ^ (-149 : ℤ) ≤ val (cX x n) ∧ val (cX x n) ≤ 2 ^ 21 ∧ (1 + Mathri.F32.val x) ^ n.toInt = val (cX x n) := by
  obtain ⟨fx, -, x1⟩ := cnfGz_dom hW
  obtain ⟨h1, h2⟩ := or2 h
  have h1 : n.toNat < (2#64).toNat := of_decide_eq_true h1
  by_cases hn : n = 0#64
  · have e : cX x n = d64 0x3ff0000000000000 := ite_eq_left (decide_eq_true hn)
    rw [e, hn, show (0#64).toInt = 0 from rfl, zpow_zero, one64.2]
    exact ⟨one64.1, by norm_num, by norm_num, rfl⟩
  have e : cX x n = d64 0x3ff0000000000000 + extF x := ite_eq_right (by rw [decide_eq_true_iff]; exact hn)
  have h2 := of_decide_eq_true h2
  change ((if decide (n = 0#64) then 0x35800000#32 else wordOf x &&& 0x7fffffff#32) - 0x35800000#32).toNat <
    (0x14000000#32).toNat at h2
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn)] at h2
  have hb := Mathri.F32.bits32_lt x
  have ha : wordOf x &&& 0x7fffffff#32 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [Mathri.F32.ax_toNat, BitVec.toNat_ofNat]; omega
  rw [ha] at h2
  obtain ⟨a1, a2⟩ := sub_lt (c := 0x35800000) (d := 0x14000000) (by omega) (by norm_num) h2
  have b1 : (2 : ℝ) ^ (-20 : ℤ) ≤ |Mathri.F32.val x| := by
    have c := Mathri.F32.word_cmp32 fx (c := 0x35800000) (by norm_num)
    rw [show wordAbs32 0x35800000 = 2 ^ (-20 : ℤ) by unfold wordAbs32; norm_num] at c
    rcases Nat.lt_or_eq_of_le a1 with g | g
    · exact (c.2.2 g).le
    · exact (c.2.1 g.symm).ge
  have b2 : |Mathri.F32.val x| < 2 ^ 20 := by
    have c := (Mathri.F32.word_cmp32 fx (c := 0x49800000) (by norm_num)).1 (by omega)
    rwa [show wordAbs32 0x49800000 = 2 ^ 20 by unfold wordAbs32; norm_num] at c
  obtain ⟨f, -, -, -, v⟩ := add_one fx x1
  have v := v b1 (b2.le.trans (by norm_num))
  have n1 : n = 1#64 := BitVec.eq_of_toNat_eq (by
    change n.toNat < 2 at h1
    have : n.toNat ≠ 0 := fun g => hn (BitVec.eq_of_toNat_eq g)
    change n.toNat = 1; omega)
  rw [e, v, n1, show (1#64).toInt = 1 from rfl, zpow_one]
  exact ⟨f, one_add_ge fx x1, by linarith only [(abs_lt.1 b2).2], rfl⟩

private theorem rndX {X : Binary64} (fX : Fin64 X) (X0 : 0 < val X) (X1 : val X ≤ 2 ^ 21) :
    Mathri.F32.Fin32 (rndF X) ∧ Mathri.F32.val (rndF X) = Model.roundAt Mathri.F32.fmt (val X) :=
  rnd_spec fX (by rw [abs_of_pos X0]; exact X1.trans (by norm_num))

theorem cnfOne_spec {X : Binary64} (fX : Fin64 X) (X0 : 0 < val X) (X1 : val X ≤ 2 ^ 21) :
    RN32 (rndF X) (val X) :=
  ⟨fun _ => rndX fX X0 X1, fun g => absurd g (not_le.2 (by
    rw [abs_of_pos X0, ovf32_def]; exact X1.trans_lt (by norm_num)))⟩

/-- The ends of a binary64. -/
theorem ends32_of {X : Binary64} (fX : Fin64 X) (X0 : (2 : ℝ) ^ (-149 : ℤ) ≤ val X) (X1 : val X ≤ 2 ^ 21) :
    Mathri.F32.EnclX (ExecFloat.Binary.ofNatBits (wordOf (rndF X) - if decide (X < extF (rndF X)) then 1#32 else 0#32).toNat)
      (ExecFloat.Binary.ofNatBits (wordOf (rndF X) + if decide (extF (rndF X) < X) then 1#32 else 0#32).toNat)
      (val X) := by
  have Xp : 0 < val X := (Mathri.F32.two_zpow_pos _).trans_le X0
  obtain ⟨fs, hr⟩ := rndX fX Xp X1
  generalize rndF X = s at *
  have s0 : 0 < Mathri.F32.val s := by
    have g : Mathri.F32.OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
      simpa using Mathri.F32.onGrid_of_int 1 (-149) (by norm_num) (by norm_num)
    have m := Model.roundAt_mono Mathri.F32.fmt X0
    rw [Mathri.F32.roundAt_of_onGrid g, ← hr] at m
    exact (Mathri.F32.two_zpow_pos _).trans_le m
  obtain ⟨fe, ve⟩ := ext_spec fs
  obtain ⟨w0, w1⟩ := Mathri.F32.word_pos fs s0
  have ws : (wordOf s).toNat = ExecFloat.Binary.toNatBits s := Mathri.F32.wordOf_toNat s
  have es : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits s) : Binary32) = s :=
    ExecFloat.Binary.ofNatBits_toNatBits s
  have l1 : X < extF s ↔ val X < Mathri.F32.val s := by rw [lt_iff fX fe, ve]
  have l2 : extF s < X ↔ Mathri.F32.val s < val X := by rw [lt_iff fe fX, ve]
  have n0 : (wordOf s - 0#32).toNat = ExecFloat.Binary.toNatBits s := by rw [BitVec.sub_zero, ws]
  have p0 : (wordOf s + 0#32).toNat = ExecFloat.Binary.toNatBits s := by rw [BitVec.add_zero, ws]
  rcases lt_trichotomy (val X) (Mathri.F32.val s) with h | h | h
  · rw [ite_eq_left (decide_eq_true (l1.2 h)), ite_eq_right (by rw [decide_eq_true_iff, l2]; exact not_lt.2 h.le), p0]
    have m1 : (wordOf s - 1#32).toNat = ExecFloat.Binary.toNatBits s - 1 := by
      rw [BitVec.toNat_sub, ws, show (1#32).toNat = 1 from rfl]
      have := Mathri.F32.bits32_lt s; omega
    rw [m1]
    obtain ⟨fp, -, lp, -⟩ := Mathri.F32.prev_spec (.inl ⟨fs, s0⟩)
    have E := enclX_step (L := ExecFloat.Binary.toNatBits s - 1) (by omega) (v := val X) ?_ ?_
    · rwa [Nat.sub_add_cancel (by omega)] at E
    · by_contra g
      have m := Model.roundAt_mono Mathri.F32.fmt (not_lt.1 g)
      rw [Mathri.F32.roundAt_of_onGrid (Mathri.F32.onGrid_val fp), ← hr] at m
      linarith only [lp fs, m]
    · right; rw [Nat.sub_add_cancel (by omega), es]; exact h
  · rw [ite_eq_right (by rw [decide_eq_true_iff, l1, h]; exact lt_irrefl _),
      ite_eq_right (by rw [decide_eq_true_iff, l2, h]; exact lt_irrefl _), n0, p0, es, h]
    exact Mathri.F32.enclX_self fs
  · rw [ite_eq_right (by rw [decide_eq_true_iff, l1]; exact not_lt.2 h.le), ite_eq_left (decide_eq_true (l2.2 h)), n0]
    have m1 : (wordOf s + 1#32).toNat = ExecFloat.Binary.toNatBits s + 1 := by
      rw [BitVec.toNat_add, ws, show (1#32).toNat = 1 from rfl]; omega
    rw [m1]
    refine enclX_step w1 (by rw [es]; exact h) ?_
    rcases (Mathri.F32.next_spec fs s0).1 with q | ⟨f, q⟩
    · left
      have := congrArg ExecFloat.Binary.toNatBits q
      rwa [show ExecFloat.Binary.toNatBits Mathri.F32.pinf = 0x7f800000 by decide +kernel, Mathri.F32.bits_lt32 _ (by omega)] at this
    · right
      by_contra g
      have m := Model.roundAt_mono Mathri.F32.fmt (not_lt.1 g)
      rw [Mathri.F32.roundAt_of_onGrid (Mathri.F32.onGrid_val f), ← hr] at m
      linarith only [q, m]

/-- `cnfOne2` on `X`. -/
def oneF2 (X : Binary64) : Binary32 × Binary32 × Unit :=
  (ExecFloat.Binary.ofNatBits (wordOf (rndF X) - if decide (X < extF (rndF X)) then 1#32 else 0#32).toNat,
    ExecFloat.Binary.ofNatBits (wordOf (rndF X) + if decide (extF (rndF X) < X) then 1#32 else 0#32).toNat, ())

theorem cnfOne2_eval (x : Binary32) (n : BitVec 64) :
    cnfOne2.evalP P0 (.cons n (.cons x .nil)) = oneF2 (cX x n) := rfl

theorem cnfOne2_spec {x : Binary32} {n : BitVec 64} (hW : cnfGz.evalP P0 (.cons n (.cons x .nil)) = true)
    (h : cnfQ.evalP P0 (.cons n (.cons x .nil)) = true) :
    Mathri.F32.EnclX (cnfOne2.evalP P0 (.cons n (.cons x .nil))).1 (cnfOne2.evalP P0 (.cons n (.cons x .nil))).2.1
      ((1 + Mathri.F32.val x) ^ n.toInt) := by
  obtain ⟨fX, X0, X1, e⟩ := cnfQ_dom hW h
  rw [e, cnfOne2_eval]
  exact ends32_of fX X0 X1

/-! ## `n = 0` -/

theorem cnfQ_zero {x : Binary32} {n : BitVec 64} (h : n = 0#64) : cnfQ.evalP P0 (.cons n (.cons x .nil)) = true := by
  subst h
  change decide (((if decide ((0#64 : BitVec 64).toNat < (2#64).toNat) then 0#32 else 1#32) |||
    (if decide (((if decide ((0#64 : BitVec 64) = 0#64) then 0x35800000#32 else wordOf x &&& 0x7fffffff#32) -
      0x35800000#32).toNat < (0x14000000#32).toNat) then 0#32 else 1#32)) = 0#32) = true
  rw [show (if decide ((0#64 : BitVec 64) = 0#64) then 0x35800000#32 else wordOf x &&& 0x7fffffff#32) = 0x35800000#32
    from ite_eq_left (by decide)]
  decide

theorem cX_zero {x : Binary32} {n : BitVec 64} (h : n = 0#64) : cX x n = d64 0x3ff0000000000000 :=
  ite_eq_left (decide_eq_true h)

theorem cnfOne_zero {x : Binary32} {n : BitVec 64} (h : n = 0#64) :
    cnfOne.evalP P0 (.cons n (.cons x .nil)) = ExecFloat.Binary.ofNatBits pw32.one := by
  change rndF (cX x n) = _
  rw [cX_zero h]
  decide +kernel

theorem cnfOne2_zero {x : Binary32} {n : BitVec 64} (h : n = 0#64) :
    cnfOne2.evalP P0 (.cons n (.cons x .nil)) =
      (ExecFloat.Binary.ofNatBits pw32.one, ExecFloat.Binary.ofNatBits pw32.one, ()) := by
  rw [cnfOne2_eval, cX_zero h]
  decide +kernel

end Mathri.Compoundn.F32
