/-
`atanf` on cells of `x²` (`Mathri.Atan.Geo32.fn`) with its tiny and its huge arguments in one path:
`x` for `|x| < 2^-12` and `±RN(π/2)` for `2^26 ≤ |x| < ∞`, one of the two selected, as a branch on them would be
unpredictable (docs/atanf.md). The program for `|x| ≥ 255` is called for the rest. `tail_spec` takes the
promise over from `fn`.
-/
module

public import Mathri.Atan.F32.Geo.Tier
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.Atan.F32.Spec
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan.Geo32

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- `x`, or `±RN(π/2)`, on the words. -/
def tailW (u : BitVec 32) : BitVec 32 :=
  if (u &&& 0x7fffffff#32).toNat < wLo.toNat then u else (u &&& 0x80000000#32) ||| 0x3fc90fdb#32

/-- `fn` for `atanf`, but for the tiny and the huge arguments. -/
def fnTail (T : List (BitVec 32)) (U : Hi) (slow : Fn1) (cold name : String) : Fn1 :=
  ⟨name, .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word wLo))
      (.word (wHiT - wLo))) true) (kerIR false T U .odd)
    (.let_ "ux" (.bits (v# 0))
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.note (.rem "Neither tiny nor huge, or not finite: the slow path.") <|
    .ite (.expect (.ult (.isub (v# 0) (.word wLo)) (.word (0x4c800000#32 - wLo))) false)
      (slow.cold cold (v# 2))
    (.ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
      (.note (.rem "x for a tiny x, +-pi/2 for a huge one, selected: a branch on them would be
          unpredictable.") <|
      .let_ "huge" (.or (.and (v# 1) (.word 0x80000000#32)) (.word 0x3fc90fdb#32))
      (.ofBits (.ite (.ult (v# 1) (.word wLo)) (v# 2) (v# 0))))
      (slow.cold cold (v# 2))))))⟩

theorem fnTail_run (T : List (BitVec 32)) (U : Hi) (slow : Fn1) (cold name : String) (x : Binary32) :
    (fnTail T U slow cold name).run x =
      if ((wordOf x &&& 0x7fffffff#32) - wLo).toNat < (wHiT - wLo).toNat then ker false T U .odd x
      else if ((wordOf x &&& 0x7fffffff#32) - wLo).toNat < (0x4c800000#32 - wLo).toNat then slow.run x
      else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
        ExecFloat.Binary.ofNatBits (tailW (wordOf x)).toNat
      else slow.run x := by
  unfold fnTail Fn1.run Exp.eval tailW
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · exact kerIR_eval false T U .odd x
  · exact slow.cold_eval cold (v# 2) _
  · rfl
  · rfl
  · exact slow.cold_eval cold (v# 2) _

private theorem sign_bit (u : BitVec 32) :
    u &&& 0x80000000#32 = if u.toNat < 2 ^ 31 then 0#32 else 0x80000000#32 := by
  have e : 0x80000000#32 = BitVec.twoPow 32 31 := by decide
  rw [e, BitVec.and_twoPow]
  have h : u.getLsbD 31 = decide (2 ^ 31 ≤ u.toNat) := by
    have := BitVec.msb_eq_decide u
    rw [BitVec.msb_eq_getLsbD_last] at this
    simpa using this
  rw [h]
  by_cases c : u.toNat < 2 ^ 31
  · rw [ite_eq_left c, ite_eq_right (by simpa using c)]
  · rw [ite_eq_right c, ite_eq_left (by simpa using c)]

/-- `±RN(π/2)` is faithful from `2^26` on. -/
private theorem huge {x : Binary32} (fx : Fin32 x) (h : 0x4c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    Fin32 (ExecFloat.Binary.ofNatBits (tailW (wordOf x)).toNat : Binary32) ∧
      |val (ExecFloat.Binary.ofNatBits (tailW (wordOf x)).toNat : Binary32) - Real.arctan (val x)| ≤
        ulp (Real.arctan (val x)) := by
  have hA : (2 : ℝ) ^ 26 ≤ |val x| := by
    have c := word_cmp32 fx (c := 0x4c800000) (by norm_num)
    have cv : wordAbs32 0x4c800000 = 2 ^ 26 := by unfold wordAbs32; norm_num
    rw [cv] at c
    rcases Nat.lt_or_ge 0x4c800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (c.2.2 h').le
    · exact (c.2.1 (by omega)).ge
  have ha0 : 0 < |val x| := lt_of_lt_of_le (by norm_num) hA
  have e := Real.arctan_inv_of_pos ha0
  have hi : Real.arctan |val x|⁻¹ ≤ 1 / 2 ^ 26 := by
    have h1 := Mathri.Real.abs_arctan_le |val x|⁻¹
    rw [abs_of_pos (inv_pos.2 ha0)] at h1
    refine ((le_abs_self _).trans h1).trans ?_
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hA
  have h1 := Real.arctan_lt_pi_div_two |val x|
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3fc90fdb) (q := 13176795 / 2 ^ 23) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0xbfc90fdb) (q := -13176795 / 2 ^ 23) (by decide +kernel)
  have hl : ¬ (wordOf x &&& 0x7fffffff#32).toNat < wLo.toNat := by
    rw [ax_toNat]; exact not_lt.2 (le_trans (by decide) h)
  have g := ulp_ge (Real.arctan (val x))
  have b32 := bits32_lt x
  have hsg := val_word_sign x fx
  have hwx : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := word32_toNat x
  have ew : tailW (wordOf x) = if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0x3fc90fdb#32 else 0xbfc90fdb#32 := by
    unfold tailW
    rw [ite_eq_right hl, ← hwx]
    generalize wordOf x = u
    split_ifs with hs
    · rw [sign_bit, ite_eq_left hs]; rfl
    · rw [sign_bit, ite_eq_right hs]; rfl
  rw [ew]
  norm_num at hi p1 p2 v1 v2
  split_ifs with hs
  · have h0 := hsg.1 hs
    rw [abs_of_nonneg h0] at e hi h1
    have a0 : 0 ≤ Real.arctan (val x) := Real.arctan_nonneg.2 h0
    rw [abs_of_nonneg a0] at g
    refine ⟨f1, le_trans ?_ g⟩
    rw [show val (ExecFloat.Binary.ofNatBits (0x3fc90fdb#32).toNat : Binary32) = _ from v1, abs_le]
    constructor <;> linarith only [e, hi, h1, p1, p2]
  · have h0 := hsg.2.1 (by omega)
    rw [abs_of_nonpos h0, Real.arctan_neg] at h1
    rw [abs_of_nonpos h0] at e hi
    rw [Real.arctan_neg (val x)] at e
    have a0 : Real.arctan (val x) ≤ 0 := not_lt.1 fun h => absurd (Real.arctan_pos.1 h) (not_lt.2 h0)
    rw [abs_of_nonpos a0] at g
    refine ⟨f2, le_trans ?_ g⟩
    rw [show val (ExecFloat.Binary.ofNatBits (0xbfc90fdb#32).toNat : Binary32) = _ from v2, abs_le]
    constructor <;> linarith only [e, hi, h1, p1, p2]

/-- **`atanf` with the two tails in one path** keeps the promise of `fn`. -/
theorem tail_spec {T : List (BitVec 32)} {U : Hi} {slow : Fn1} {c n cold name : String} {p : ℤ} (hp : 0 ≤ p)
    (h : AtanSpec32 (fn wLo wHiT false T U .odd (v# 0) slow c n).run p) :
    AtanSpec32 (fnTail T U slow cold name).run p := by
  have h0 := fn_run wLo wHiT false T U .odd (v# 0) slow c n
  -- off the huge arguments the two are equal
  have key : ∀ x : Binary32, ¬ (0x4c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) →
      (fnTail T U slow cold name).run x = (fn wLo wHiT false T U .odd (v# 0) slow c n).run x := fun x hx => by
    rw [h0, fnTail_run]
    have m2 := shell (lo := wLo) (hi := 0x4c800000#32) (by decide) x
    rw [show (0x4c800000#32).toNat = 0x4c800000 from rfl, show wLo.toNat = 0x39800000 from rfl] at m2
    by_cases c1 : ((wordOf x &&& 0x7fffffff#32) - wLo).toNat < (wHiT - wLo).toNat
    · rw [ite_eq_left c1, ite_eq_left c1]
    rw [ite_eq_right c1, ite_eq_right c1]
    unfold restF tailW
    rw [ax_toNat, show wLo.toNat = 0x39800000 from rfl, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
    by_cases c2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
    · rw [ite_eq_right (fun k => by have := (m2.1 k).1; omega), ite_eq_left (by omega), ite_eq_left c2,
        ite_eq_left c2, show (wordOf x).toNat = _ from word32_toNat x, ExecFloat.Binary.ofNatBits_toNatBits]
      rfl
    · by_cases c3 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c800000
      · rw [ite_eq_left (m2.2 ⟨by omega, c3⟩), ite_eq_right c2]
      · rw [ite_eq_right (fun k => c3 (m2.1 k).2), ite_eq_right (by omega), ite_eq_right c2]
  obtain ⟨s1, s2, s3, s4, s5⟩ := h
  refine ⟨fun x fx => ?_, fun x hx => ?_, ?_, ?_, fun x fx hz => ?_⟩
  · by_cases hh : 0x4c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31
    · have hw := word_fin fx
      obtain ⟨f, e⟩ := huge fx hh
      have m1 := shell (lo := wLo) (hi := wHiT) (by decide) x
      have m2 := shell (lo := wLo) (hi := 0x4c800000#32) (by decide) x
      rw [show wHiT.toNat = 0x437f0000 from rfl] at m1
      rw [show (0x4c800000#32).toNat = 0x4c800000 from rfl] at m2
      rw [fnTail_run, ite_eq_right (fun k => by have := (m1.1 k).2; omega),
        ite_eq_right (fun k => by have := (m2.1 k).2; omega), ite_eq_left (by rw [ax_toNat]; change _ < 0x7f800000; omega)]
      exact ⟨f, ulp_weaken hp (by rw [zpow_zero, one_mul]; exact e)⟩
    · rw [key x (fun k => hh k.1)]; exact s1 x fx
  · have hn := nan_ax hx
    rw [ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [key x (by omega)]; exact s2 x hx
  · rw [key _ (by decide)]; exact s3
  · rw [key _ (by decide)]; exact s4
  · rw [key x (by have := word_zero fx hz; omega)]; exact s5 x fx hz

end Mathri.Atan.Geo32
