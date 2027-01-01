/-
The model of the binary64 `jincpi` on every binary64 (`jM`): below `255/16` the row nearest to `8|x|` (and 1 below `2^-28`), from
there on the asymptotic form, next to a zero in a longer path, and with FMA from `2^55` on, where `πx` is a multiple of `2π`, in a
shorter one; and the ends.
-/
module

public import Mathri.Special.Jincpi.F64.RowOut
public import Mathri.Special.Jincpi.F64.Cold
public import Mathri.Special.Jincpi.F64.Big
public import Mathri.Special.Jincpi.F64.Data
public import Mathri.Special.Jincpi.F64.Spec
public import Mathri.Special.F64.Pair
import Mathri.Special.Jincpi.F64.RowBig
import Mathri.Special.Jincpi.F64.Cert.Row
import Mathri.Special.Jincpi.F64.Cert.Low
import Mathri.Special.Jincpi.Real
import Mathri.Special.BesselJ.Small
import Mathri.Real.PiBounds
import Mathri.Real.ListPoly
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.F64.Pair Mathri.Poly Mathri.Special.BesselJ Mathri.Special.BesselJ.F64

set_option exponentiation.threshold 2000

/-- `2^-28`, `255/16`, `2^55` and `∞` as words. -/
def w28 : BitVec 64 := 0x3e30000000000000#64
def wFar : BitVec 64 := 0x402fe00000000000#64
def wBig : BitVec 64 := 0x4360000000000000#64
def wInfJ : BitVec 64 := 0x7ff0000000000000#64

/-- `1.5·2^49`: a sum with it has steps of `1/8`. -/
def wIx : ℕ := 0x4308000000000000

/-- The row for `a`, modulo 128. -/
def ixR (a : Binary64) : BitVec 32 := BitVec.setWidth 32 (Pair.wd (a + ExecFloat.Binary.ofNatBits wIx))

/-- `jincpi a` by a row. -/
def rowJ (b : Bool) (a : Binary64) : Binary64 := outJ b a (rowV b Data.T ((ixR a).toNat % 128) a)

/-- `jincpi a` from `255/16` on. -/
def farA (b : Bool) (a : Binary64) : Binary64 := if (redJ a).1.toNat % 128 = 0 then coldJ b a else farJ b a

/-- `jincpi x`. -/
def jM (b : Bool) (x : Binary64) : Binary64 :=
  if (wAbs x).toNat < wFar.toNat then
    if (wAbs x).toNat < w28.toNat then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else rowJ b (ExecFloat.Binary.abs x)
  else if (wAbs x).toNat < wInfJ.toNat then
    if b = true ∧ ¬ (wAbs x).toNat < wBig.toNat then bigR (ExecFloat.Binary.abs x) else farA b (ExecFloat.Binary.abs x)
  else if wInfJ.toNat < (wAbs x).toNat then ExecFloat.Binary.ofNatBits 0x7ff8000000000000 else ExecFloat.Binary.ofNatBits 0

/-! ## The row -/

private theorem wIx_spec : Fin64 (ExecFloat.Binary.ofNatBits wIx : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wIx : Binary64) = 844424930131968 := by
  have := of_decodes (w := wIx) (q := 844424930131968) (by decide +kernel); push_cast at this; exact this

/-- **The index**: the multiple of `1/8` nearest to `a`. -/
theorem ixR_spec {v : Binary64} (fv : Fin64 v) (h1 : 0 ≤ val v) (h2 : val v < 255 / 16) :
    (ixR v).toNat % 128 < 128 ∧ |val v - ((ixR v).toNat % 128 : ℕ) / 8| ≤ 1 / 16 := by
  obtain ⟨fC, vC⟩ := wIx_spec
  obtain ⟨fk, vk⟩ := add_ok fv fC (by rw [vC, abs_of_nonneg (by linarith only [h1])]; norm_num; linarith only [h2])
  unfold ixR
  set k := v + ExecFloat.Binary.ofNatBits wIx
  set k0 : ℤ := round (val v * 8) with hk0
  have r1 : |val v * 8 - k0| ≤ 1 / 2 := abs_sub_round _
  obtain ⟨r2, r3⟩ := abs_le.1 r1
  have b0 : (0 : ℤ) ≤ k0 := by
    have : (-1 : ℝ) < k0 := by linarith only [r3, h1]
    have : (-1 : ℤ) < k0 := by exact_mod_cast this
    omega
  have b1 : k0 ≤ 128 := by
    have : (k0 : ℝ) < 129 := by linarith only [r2, h2]
    have : k0 < 129 := by exact_mod_cast this
    omega
  have gk : OnGrid (((6755399441055744 + k0 : ℤ) : ℝ) * 2 ^ (-3 : ℤ)) := onGrid_of_int _ _ (by rw [abs_lt]; omega) (by omega)
  have hn : |val k - (val v + val (ExecFloat.Binary.ofNatBits wIx : Binary64))| ≤ 1 / 16 := by
    rw [vk]
    refine (round_nearest gk _).trans ?_
    rw [vC, show ((6755399441055744 + k0 : ℤ) : ℝ) * 2 ^ (-3 : ℤ) - (val v + 844424930131968) = -(val v * 8 - k0) / 8 by
      push_cast; norm_num; ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith only [r1]
  rw [vC] at hn
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨n, hN⟩ := exists_int_of_le (onGrid_val fk) 49 (by
    rw [abs_of_nonneg (by linarith only [n1, h1])]; norm_num; linarith only [n1, h1])
  norm_num at hN
  have c1 : (6755399441055744 : ℤ) ≤ n := by
    have : (6755399441055743 : ℝ) < n := by linarith only [hN, n1, h1]
    have : (6755399441055743 : ℤ) < n := by exact_mod_cast this
    omega
  have c2 : n < 6755399441055744 + 128 := by
    have : (n : ℝ) < 6755399441055744 + 128 := by linarith only [hN, n2, h2]
    exact_mod_cast this
  have hw := toNatBits_mod_normal k fk n (-3) (by rw [hN]; norm_num) (by omega) (by omega) (by omega)
  have ej : (BitVec.setWidth 32 (Pair.wd k)).toNat % 128 = (n - 6755399441055744).toNat := by
    rw [BitVec.toNat_setWidth, wd_toNat]; omega
  rw [ej]
  refine ⟨by omega, ?_⟩
  have e : (((n - 6755399441055744).toNat : ℕ) : ℝ) = n - 6755399441055744 := by
    have : (((n - 6755399441055744).toNat : ℕ) : ℤ) = n - 6755399441055744 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [e, abs_le]; constructor <;> linarith only [hN, n1, n2]

/-- **The rows.** -/
theorem rowJ_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 28 ≤ val a) (h1 : val a < 255 / 16) :
    Fin64 (rowJ b a) ∧ |val (rowJ b a) - jincpiR (val a)| ≤ ulp (jincpiR (val a)) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨i1, i2⟩ := ixR_spec fa a0.le h1
  unfold rowJ
  generalize (ixR a).toNat % 128 = i at *
  obtain ⟨l, u⟩ := abs_le.1 i2
  have l' : ((bP i).1 : ℝ) ≤ val a := by unfold bP; push_cast; linarith only [l]
  have u' : val a ≤ (bP i).2 := by unfold bP; push_cast; linarith only [u]
  have big := rowV_big smallJ b i fa (by rw [abs_of_pos a0]; linarith only [h1])
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain ⟨p1, p2, p3, p4⟩ := chkP0_ok Cert.Row0.r0 fa h0 u' b
    exact outJ_spec b fa h0 h1 p1 p2 p3 p4 (Cert.Low.low0 h0 u') big
  · obtain ⟨p1, p2, p3, p4⟩ := Cert.Row.ok i hi i1 fa l' u' b
    exact outJ_spec b fa h0 h1 p1 p2 p3 p4 (Cert.Low.low i hi i1 fa l' u') big

/-- Below `2^-28` the value is 1. -/
theorem tiny_spec {v : ℝ} (h : |v| ≤ 1 / 2 ^ 28) : |1 - jincpiR v| ≤ ulp (jincpiR v) := by
  have key : |jincpiR v - 1| ≤ 6 / 2 ^ 56 := by
    rcases eq_or_ne v 0 with rfl | h0
    · rw [jincpiR, ite_eq_left rfl, sub_self, abs_zero]; positivity
    have a0 := abs_pos.2 h0
    have X0 : 0 < Real.pi * |v| := by positivity
    have X1 : Real.pi * |v| ≤ 316 / 100 / 2 ^ 28 := by
      refine (mul_le_mul Real.pi_lt_d2.le h a0.le (by norm_num)).trans (by norm_num)
    rw [jincpiR_abs h0, jR_div X0]
    generalize Real.pi * |v| = X at *
    have s0 := sq_nonneg X
    have s1 : X ^ 2 ≤ 10 / 2 ^ 56 := (pow_le_pow_left₀ X0.le X1 2).trans (by norm_num)
    have a := n1_ok s0 (s1.trans (by norm_num))
    have e : n1 = 1 :: n1.tail := by decide +kernel
    have t := Mathri.Real.abs_pv_le (r := 1 / 4) (s := X ^ 2) (by rw [abs_of_nonneg s0]; push_cast; exact s1.trans (by norm_num)) n1.tail
    have b : Mathri.Real.pabs n1.tail (1 / 4) ≤ 1 / 2 := by decide +kernel
    have b' := (Rat.cast_le (K := ℝ)).2 b
    push_cast at b'
    rw [e, Mathri.Real.pv_cons] at a
    have c := mul_le_mul s1 (t.trans b') (abs_nonneg _) (by norm_num)
    rw [← abs_of_nonneg s0, ← abs_mul, abs_of_nonneg s0] at c
    have k := abs_sub_le (BesselI.E (BesselI.ic 1) (-(X ^ 2 / 4))) (((1 : ℚ) : ℝ) + X ^ 2 * Mathri.Real.pv n1.tail (X ^ 2)) 1
    rw [show ((1 : ℚ) : ℝ) + X ^ 2 * Mathri.Real.pv n1.tail (X ^ 2) - 1 = X ^ 2 * Mathri.Real.pv n1.tail (X ^ 2) by push_cast; ring] at k
    linarith only [a, c, k]
  have u := ulp_ge (jincpiR v)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  have w := abs_sub_abs_le_abs_sub 1 (jincpiR v)
  rw [abs_one, abs_sub_comm] at w
  rw [abs_sub_comm]
  linarith only [key, u, w]

/-! ## All arguments -/

theorem farA_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h : 255 / 16 ≤ val a) :
    Fin64 (farA b a) ∧ |val (farA b a) - jincpiR (val a)| ≤ ulp (jincpiR (val a)) := by
  unfold farA
  by_cases hk : (redJ a).1.toNat % 128 = 0
  · rw [ite_eq_left hk]; exact coldJ_spec b fa h hk
  · rw [ite_eq_right hk]; exact farJ_spec b fa h hk

private theorem even (v : ℝ) : jincpiR |v| = jincpiR v := by
  rcases eq_or_ne v 0 with rfl | h
  · rw [abs_zero]
  · rw [jincpiR_abs h, jincpiR_abs (abs_ne_zero.2 h), abs_abs]

private theorem e28 : wordAbs w28.toNat = 1 / 2 ^ 28 := by unfold wordAbs w28; norm_num
private theorem eBig : wordAbs wBig.toNat = 2 ^ 55 := by unfold wordAbs wBig; norm_num
private theorem eFar : wordAbs wFar.toNat = 255 / 16 := by unfold wordAbs wFar; norm_num

theorem jM_spec (b : Bool) {x : Binary64} (fx : Fin64 x) : Fin64 (jM b x) ∧ |val (jM b x) - jincpiR (val x)| ≤ ulp (jincpiR (val x)) := by
  have fa := abs_fin fx
  have va := val_abs fx
  have hi := (fin_iff_wAbs x).1 fx
  have w := wAbs_toNat x
  unfold jM
  by_cases h1 : (wAbs x).toNat < wFar.toNat
  · rw [ite_eq_left h1]
    have x1 := (word_cmp fx (by decide)).1 (w ▸ h1)
    rw [eFar] at x1
    by_cases h2 : (wAbs x).toNat < w28.toNat
    · rw [ite_eq_left h2]
      have x2 := (word_cmp fx (by decide)).1 (w ▸ h2)
      rw [e28] at x2
      obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      refine ⟨f, ?_⟩
      rw [v, Rat.cast_one]; exact tiny_spec x2.le
    · rw [ite_eq_right h2]
      have x2 := word_ge fx (by decide) (w ▸ h2)
      rw [e28, ← va] at x2
      rw [← va] at x1
      have := rowJ_spec b fa x2 x1
      rwa [va, even] at this
  · rw [ite_eq_right h1, ite_eq_left (show _ < wInfJ.toNat from hi)]
    have x1 := word_ge fx (by decide) (w ▸ h1)
    rw [eFar, ← va] at x1
    split_ifs with hb
    · have x3 := word_ge fx (by decide) (w ▸ hb.2)
      rw [eBig, ← va] at x3
      have := bigR_spec fa x3
      rwa [va, even] at this
    · have := farA_spec b fa x1
      rwa [va, even] at this

theorem jM_ends (b : Bool) : Ends64 (jM b) := by
  refine ⟨fun x fx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · have z : (wAbs x).toNat = 0 := by rw [wAbs_toNat]; exact sp64_zero fx h0
    unfold jM
    rw [z, ite_eq_left (by decide), ite_eq_left (by decide)]
  · have e : (wAbs inf64).toNat = wInfJ.toNat := by decide +kernel
    unfold jM
    rw [e, ite_eq_right (by decide), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]; rfl
  · have e : (wAbs ninf64).toNat = wInfJ.toNat := by decide +kernel
    unfold jM
    rw [e, ite_eq_right (by decide), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]; rfl
  · have h : wInfJ.toNat < (wAbs x).toNat := (nan_iff_wAbs x).1 hx
    have h1 : wFar.toNat < wInfJ.toNat := by decide
    unfold jM
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    exact sp64_isNaN_nan

theorem j_sound (b : Bool) : Spec64 (jM b) 0 :=
  ⟨fun _ fx => ⟨(jM_spec b fx).1, by rw [zpow_zero, one_mul]; exact (jM_spec b fx).2⟩, jM_ends b⟩

end Mathri.Special.Jincpi.F64
