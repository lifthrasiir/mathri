/-
The rows of the binary32 Bessel functions by `x < 49/2`: for `J` the integer nearest to `x` (`ixJ`), for `Y` four rows a binade
from `2^-7` to 8 and the nearest integer from there on (`ixY`). `nrM` is the nearest integer in any rounding mode, and `ixJM`, `ixYM` the
rows by it.
-/
module

public import Mathri.Special.BesselI.F32.Row
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.EndsZ
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `2^52`. -/
def wK : ℕ := 0x4330000000000000

/-- The nearest integer. -/
def nrV (a : Binary64) : BitVec 32 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a + (ExecFloat.Binary.ofNatBits wK : Binary64)))).setWidth 32

def nrIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .u32 := .trunc (.bits64 (.add64 a (.f64 wK)))

/-- The start of the row of `J`, and on `[a, …]`. -/
def ixJ (a : Binary64) : BitVec 32 := nrV a * 13#32
def ixJIR {Γ : List Ty} : Exp (.f64 :: Γ) .u32 := .imul (nrIR (v# 0)) (.word 13#32)

/-- The start of the row of `Y`, and on `[a, ux, …]`. -/
def ixY (ux : BitVec 32) (a : Binary64) : BitVec 32 :=
  (if ux.toNat < (0x41000000#32).toNat then ux >>> 21 - 0x1e0#32 else nrV a + 32#32) * 13#32
def ixYIR {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .u32 :=
  .let_ "lo" (.isub (.shr (v# 1) 21) (.word 0x1e0#32)) <|
  .let_ "hi" (.iadd (nrIR (v# 1)) (.word 32#32)) <|
  .imul (.ite (.ult (v# 3) (.word 0x41000000#32)) (v# 1) (v# 0)) (.word 13#32)

theorem ixJIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    ixJIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = ixJ a := by
  simp only [ixJIR, nrIR, Exp.evalM, Env.get]; rfl

theorem ixYIR_eval {Γ : List Ty} (ux : BitVec 32) (a : Binary64) (ρ : Env Γ) :
    ixYIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = ixY ux a := by
  unfold ixY
  simp only [ixYIR, nrIR, Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

theorem nrV_spec {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) {N : ℕ} (hN : N ≤ 1000) (h1 : val a < N + 1 / 2) :
    ∃ j ≤ N, (nrV a).toNat = j ∧ (j : ℝ) - 1 / 2 ≤ val a ∧ val a ≤ j + 1 / 2 := by
  obtain ⟨fC, vC⟩ := of_decodes (w := wK) (q := 4503599627370496) (by decide +kernel)
  push_cast at vC
  have hNR : (N : ℝ) ≤ 1000 := by exact_mod_cast hN
  obtain ⟨fk, vk⟩ := add_ok fa fC (by rw [vC, abs_of_nonneg (by linarith only [h0])]; norm_num; linarith only [h1, hNR])
  set k := a + (ExecFloat.Binary.ofNatBits wK : Binary64) with hk
  have g1 : ∀ z : ℤ, 0 ≤ z → z ≤ 2000 → OnGrid (4503599627370496 + (z : ℝ)) := fun z z0 z1 => by
    have := onGrid_int (4503599627370496 + z) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this; exact this
  rw [vC, add_comm] at vk
  have k0 : 4503599627370496 ≤ val k := by
    rw [vk]; exact rn_ge (by simpa using g1 0 le_rfl (by norm_num)) (by linarith only [h0])
  have k1 : val k ≤ 4503599627370496 + (N + 1 : ℕ) := by
    rw [vk]; exact rn_le (by simpa using g1 (N + 1 : ℕ) (by omega) (by omega)) (by push_cast; linarith only [h1])
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fk) 52 (by rw [abs_of_nonneg (by linarith only [k0])]; norm_num; exact k0)
  norm_num at hn
  have n0 : (4503599627370496 : ℤ) ≤ n := by rw [hn] at k0; exact_mod_cast k0
  have n1 : n ≤ 4503599627370496 + (N + 1 : ℕ) := by rw [hn] at k1; exact_mod_cast k1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = 4503599627370496 + j := ⟨(n - 4503599627370496).toNat, by omega⟩
  have hw := toNatBits_int k fk n hn n0 (by omega)
  have near : |val k - (4503599627370496 + val a)| ≤ 1 / 2 := by
    have r1 := abs_sub_round (val a)
    have r2 : (0 : ℤ) ≤ round (val a) := by
      have : (-1 : ℝ) < round (val a) := by linarith only [(abs_le.1 r1).2, h0]
      have : (-1 : ℤ) < round (val a) := by exact_mod_cast this
      omega
    have r3 : round (val a) ≤ 2000 := by
      have : (round (val a) : ℝ) ≤ 2000 := by linarith only [(abs_le.1 r1).1, h1, hNR]
      exact_mod_cast this
    rw [vk]
    refine (round_nearest (g1 _ r2 r3) _).trans (le_trans (le_of_eq ?_) r1)
    rw [abs_sub_comm]; congr 1; ring
  rw [hn, hj] at near
  push_cast at near
  obtain ⟨n2, n3⟩ := abs_le.1 near
  refine ⟨j, ?_, ?_, by linarith only [n3], by linarith only [n2]⟩
  · have : (j : ℝ) < N + 1 := by linarith only [n3, h1]
    have : j < N + 1 := by exact_mod_cast this
    omega
  · unfold nrV
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← hk]
    omega

theorem ixJ_spec {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a < 49 / 2) :
    ∃ i < 25, (ixJ a).toNat = 13 * i ∧ (i : ℝ) - 1 / 2 ≤ val a ∧ val a ≤ i + 1 / 2 := by
  obtain ⟨j, hj, e, l, u⟩ := nrV_spec fa h0 (N := 24) (by norm_num) (by push_cast; linarith only [h1])
  refine ⟨j, by omega, ?_, l, u⟩
  rw [ixJ, BitVec.toNat_mul, e, show (13#32).toNat = 13 from rfl]; omega

/-- The ends of a row of `Y`, as `lo`, `hi`, `g`. -/
def endY (i : ℕ) : ℕ × ℕ × ℕ :=
  if i < 40 then ((4 + i % 4) * 2 ^ (i / 4), (4 + i % 4) * 2 ^ (i / 4) + 2 ^ (i / 4), 9) else (2 * (i - 32) - 1, 2 * (i - 32) + 1, 1)

private theorem ends40 : ∀ i < 40, F32.wordAbs32 ((0x1e0 + i) * 2 ^ 21) = ((endY i).1 : ℝ) / 2 ^ (endY i).2.2 ∧
    F32.wordAbs32 ((0x1e0 + i + 1) * 2 ^ 21) = ((endY i).2.1 : ℝ) / 2 ^ (endY i).2.2 := by
  intro i hi
  unfold F32.wordAbs32 endY
  interval_cases i <;> norm_num

/-- The row of `Y`, from the integer `q` nearest to `x`. -/
private theorem ixY_core {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 128 ≤ F32.val x)
    {a : Binary64} (va : val a = F32.val x) (hs : ExecFloat.Binary.toNatBits x < 2 ^ 31) {q : BitVec 32}
    (hq : ∃ j ≤ 24, q.toNat = j ∧ (j : ℝ) - 1 / 2 ≤ val a ∧ val a ≤ j + 1 / 2) :
    ∃ i < 57, ((if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x41000000#32).toNat then
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 21 - 0x1e0#32 else q + 32#32) * 13#32).toNat = 13 * i ∧
      ((endY i).1 : ℝ) / 2 ^ (endY i).2.2 ≤ val a ∧ val a ≤ ((endY i).2.1 : ℝ) / 2 ^ (endY i).2.2 := by
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have x0 : 0 < F32.val x := by linarith only [h0]
  have wc := fun c hc => F32.word_cmp32 hx (c := c) hc
  simp only [Nat.mod_eq_of_lt hs, abs_of_pos x0] at wc
  have wh : F32.wordAbs32 0x3c000000 = 1 / 128 := by unfold F32.wordAbs32; norm_num
  have w8 : F32.wordAbs32 0x41000000 = 8 := by unfold F32.wordAbs32; norm_num
  set w := ExecFloat.Binary.toNatBits x
  have hw : 0x3c000000 ≤ w := by
    by_contra h
    have := (wc 0x3c000000 (by norm_num)).1 (not_le.1 h); rw [wh] at this; linarith only [this, h0]
  rw [hU, show (0x41000000#32).toNat = 0x41000000 from rfl]
  by_cases h8 : w < 0x41000000
  · rw [ite_eq_left h8]
    refine ⟨w / 2 ^ 21 - 0x1e0, by omega, ?_, ?_⟩
    · rw [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ushiftRight, hU, Nat.shiftRight_eq_div_pow,
        show (13#32).toNat = 13 from rfl, show (0x1e0#32).toNat = 0x1e0 from rfl]; omega
    · obtain ⟨e1, e2⟩ := ends40 (w / 2 ^ 21 - 0x1e0) (by omega)
      rw [← e1, ← e2, va]
      have le : ∀ c, 2 ^ 23 ≤ c → c ≤ w → F32.wordAbs32 c ≤ F32.val x := fun c hc h => by
        rcases h.eq_or_lt with h | h
        · exact ((wc c hc).2.1 h.symm).ge
        · exact ((wc c hc).2.2 h).le
      exact ⟨le _ (by omega) (by omega), ((wc _ (by omega)).1 (by omega)).le⟩
  · rw [ite_eq_right h8]
    have h8' : 8 ≤ F32.val x := by
      rw [← w8]
      rcases (not_lt.1 h8).eq_or_lt with h | h
      · exact ((wc _ (by norm_num)).2.1 h.symm).ge
      · exact ((wc _ (by norm_num)).2.2 h).le
    obtain ⟨j, hj, e, l, u⟩ := hq
    have j8 : 8 ≤ j := by
      have : (7 : ℝ) < j := by rw [va] at u; linarith only [u, h8']
      have : 7 < j := by exact_mod_cast this
      omega
    refine ⟨j + 32, by omega, ?_, ?_⟩
    · rw [BitVec.toNat_mul, BitVec.toNat_add, e, show (13#32).toNat = 13 from rfl, show (32#32).toNat = 32 from rfl]; omega
    · rw [show endY (j + 32) = (2 * j - 1, 2 * j + 1, 1) by unfold endY; rw [ite_eq_right (by omega), Nat.add_sub_cancel]]
      dsimp only
      rw [Nat.cast_sub (by omega)]; push_cast
      constructor <;> linarith only [l, u]

theorem ixY_spec {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 128 ≤ F32.val x) (h1 : F32.val x < 49 / 2)
    {a : Binary64} (fa : Fin64 a) (va : val a = F32.val x) (hs : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    ∃ i < 57, (ixY (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) a).toNat = 13 * i ∧
      ((endY i).1 : ℝ) / 2 ^ (endY i).2.2 ≤ val a ∧ val a ≤ ((endY i).2.1 : ℝ) / 2 ^ (endY i).2.2 :=
  ixY_core hx h0 va hs (nrV_spec fa (by rw [va]; linarith only [h0]) (by norm_num) (by rw [va]; push_cast; linarith only [h1]))

/-- A binary32 from `1/2` on is a multiple of `2^-24`. -/
theorem grid24 {x : Binary32} (hx : F32.Fin32 x) (h : 1 / 2 ≤ |F32.val x|) : ∃ n : ℤ, 2 ^ 24 * F32.val x = n := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-1) (by norm_num at h ⊢; exact h)
  exact ⟨n, by rw [hn]; norm_num; ring⟩

/-! ## In any rounding mode -/

/-- `2^10 + 1/2`. -/
def wK10 : ℕ := 0x4090020000000000

/-- The integer part of `a + 1/2`, `a < 1023`, the sum rounded in the mode `m` to a multiple of `2^-42`. -/
def nrM (m : Mode) (a : Binary64) : BitVec 32 :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m a (ExecFloat.Binary.ofNatBits wK10)))) >>> 42).setWidth 32 &&& 0x3ff#32

def nrMIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .u32 :=
  .and (.trunc (.shr (.bits64 (.add64 a (.f64 wK10))) 42)) (.word 0x3ff#32)

/-- `ixJ` by `nrM`, and on `[a, …]`. -/
def ixJM (m : Mode) (a : Binary64) : BitVec 32 := nrM m a * 13#32
def ixJMIR {Γ : List Ty} : Exp (.f64 :: Γ) .u32 := .imul (nrMIR (v# 0)) (.word 13#32)

/-- `ixY` by `nrM`, and on `[a, ux, …]`. -/
def ixYM (m : Mode) (ux : BitVec 32) (a : Binary64) : BitVec 32 :=
  (if ux.toNat < (0x41000000#32).toNat then ux >>> 21 - 0x1e0#32 else nrM m a + 32#32) * 13#32
def ixYMIR {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .u32 :=
  .let_ "lo" (.isub (.shr (v# 1) 21) (.word 0x1e0#32)) <|
  .let_ "hi" (.iadd (nrMIR (v# 1)) (.word 32#32)) <|
  .imul (.ite (.ult (v# 3) (.word 0x41000000#32)) (v# 1) (v# 0)) (.word 13#32)

theorem ixJMIR_eval (m : Mode) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    ixJMIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = ixJM m a := by
  simp only [ixJMIR, nrMIR, Exp.evalM, Env.get]; rfl

theorem ixYMIR_eval (m : Mode) {Γ : List Ty} (ux : BitVec 32) (a : Binary64) (ρ : Env Γ) :
    ixYMIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = ixYM m ux a := by
  unfold ixYM
  simp only [ixYMIR, nrMIR, Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem word_arith {w t : ℕ} (h : w % 4503599627370496 = t) : w / 4398046511104 % 4294967296 % 1024 = t / 4398046511104 := by
  omega

private theorem int_arith {n : ℤ} {N : ℕ} (hN : N ≤ 1000) (b0 : 4503599627370496 ≤ n)
    (b1 : n < 4503599627370496 + (N + 1) * 4398046511104) :
    ∃ t : ℕ, n = 4503599627370496 + t ∧ t / 4398046511104 ≤ N ∧ n < 9007199254740992 := by
  refine ⟨(n - 4503599627370496).toNat, ?_, ?_, ?_⟩ <;> omega

theorem nrM_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) {N : ℕ} (hN : N ≤ 1000) (h1 : val a ≤ N + 1 / 2 - 1 / 2 ^ 40) :
    ∃ j ≤ N, (nrM m a).toNat = j ∧ (j : ℝ) - 1 / 2 - 1 / 2 ^ 41 ≤ val a ∧ val a ≤ j + 1 / 2 + 1 / 2 ^ 41 := by
  obtain ⟨fC, vC⟩ := of_decodes (w := wK10) (q := 2049 / 2) (by decide +kernel)
  push_cast at vC
  have hNR : (N : ℝ) ≤ 1000 := by exact_mod_cast hN
  have s0 : |val a + val (ExecFloat.Binary.ofNatBits wK10 : Binary64)| ≤ 2030 := by
    rw [vC, abs_of_nonneg (by linarith only [h0])]; linarith only [h1, hNR]
  obtain ⟨fk, vk⟩ := addM_spec m fa fC (s0.trans (by norm_num))
  have ek := roundAtM_err m (val a + val (ExecFloat.Binary.ofNatBits wK10 : Binary64))
  rw [← vk, u_val] at ek
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  have near : |val (add64M m a (ExecFloat.Binary.ofNatBits wK10)) - (val a + 2049 / 2)| ≤ 1 / 2 ^ 41 := by
    rw [vC] at s0 ek
    change |val (add64M m a (ExecFloat.Binary.ofNatBits wK10)) - _| ≤ _ at ek
    norm_num at s0 ek hη ⊢; linarith only [s0, ek, hη]
  change Fin64 (add64M m a (ExecFloat.Binary.ofNatBits wK10)) at fk
  unfold nrM
  set k := add64M m a (ExecFloat.Binary.ofNatBits wK10)
  obtain ⟨n1, n2⟩ := abs_le.1 near
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fk) 10 (by
    rw [abs_of_nonneg (by norm_num at n1; linarith only [n1, h0])]; norm_num at n1 ⊢; linarith only [n1, h0])
  norm_num at hn
  have hn' : val k * 2 ^ 42 = n := by rw [hn]; ring
  have b0 : (4503599627370496 : ℤ) ≤ n := by
    have : ((4503599627370496 : ℤ) : ℝ) ≤ n := by rw [← hn']; push_cast; norm_num at n1 ⊢; linarith only [n1, h0]
    exact_mod_cast this
  have b1 : n < 4503599627370496 + (N + 1) * 4398046511104 := by
    have : (n : ℝ) < ((4503599627370496 + (N + 1) * 4398046511104 : ℤ) : ℝ) := by
      rw [← hn']; push_cast; norm_num at n2 h1 ⊢; linarith only [n2, h1]
    exact_mod_cast this
  obtain ⟨t, ht, tN, b2⟩ := int_arith hN b0 b1
  have hw := toNatBits_mod_normal k fk n (-42) (by rw [hn]; norm_num) b0 b2 (by norm_num)
  have hb := (ExecFloat.Binary.toModel k).toNatBits_lt_two_pow
  change ExecFloat.Binary.toNatBits k < 2 ^ 64 at hb
  have hw' : ExecFloat.Binary.toNatBits k % 4503599627370496 = t := by
    rw [ht, add_sub_cancel_left] at hw; exact_mod_cast hw
  have e : (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k)) >>> 42).setWidth 32 &&& 0x3ff#32).toNat = t / 4398046511104 := by
    rw [BitVec.toNat_and, show (0x3ff#32).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hb]
    exact word_arith hw'
  refine ⟨t / 4398046511104, tN, e, ?_, ?_⟩
  · have a1 : ((t / 4398046511104 : ℕ) : ℝ) * (4398046511104 : ℕ) ≤ t := by exact_mod_cast Nat.div_mul_le_self t 4398046511104
    rw [ht] at hn'; push_cast at hn' a1
    norm_num at n2 hn' ⊢; linarith only [n2, hn', a1]
  · have a1 : (t : ℝ) ≤ (((t / 4398046511104 : ℕ) : ℝ) + 1) * (4398046511104 : ℕ) := by
      exact_mod_cast (Nat.lt_div_mul_add (a := t) (b := 4398046511104) (by norm_num)).le.trans (by rw [Nat.add_mul, one_mul])
    rw [ht] at hn'; push_cast at hn' a1
    norm_num at n1 hn' ⊢; linarith only [n1, hn', a1]

private theorem grid_arith {n : ℤ} {j : ℕ} (h1 : (j : ℤ) * 33554432 - 16777216 - 1 < n) (h2 : n < (j : ℤ) * 33554432 + 16777216 + 1) :
    (j : ℤ) * 33554432 - 16777216 ≤ n ∧ n ≤ (j : ℤ) * 33554432 + 16777216 := by
  constructor <;> omega

/-- On a binary32 the integer is the nearest. -/
theorem nrM_ok (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {a : Binary64} (fa : Fin64 a) (va : val a = |F32.val x|) (h1 : val a < 49 / 2) :
    ∃ j ≤ 24, (nrM m a).toNat = j ∧ (j : ℝ) - 1 / 2 ≤ val a ∧ val a ≤ j + 1 / 2 := by
  -- a multiple of `2^-25`, or below `1/4`
  have g : val a < 1 / 4 ∨ ∃ n : ℤ, val a = n / 2 ^ 25 := by
    rcases lt_or_ge (val a) (1 / 4) with h | h
    · exact .inl h
    · obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-2) (by rw [← va]; norm_num; norm_num at h; exact h)
      refine .inr ⟨|n|, ?_⟩
      rw [va, hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((-2 : ℤ) - 23)), Int.cast_abs]; norm_num; ring
  have h1' : val a ≤ (24 : ℕ) + 1 / 2 - 1 / 2 ^ 40 := by
    rcases g with g | ⟨n, hn⟩
    · norm_num at g ⊢; linarith only [g]
    · rw [hn] at h1 ⊢
      have h2 : (n : ℝ) < ((822083584 : ℤ) : ℝ) := by norm_num at h1 ⊢; linarith only [h1]
      have h3 : n ≤ 822083583 := Int.le_of_lt_add_one (Int.cast_lt.1 h2)
      have h4 : (n : ℝ) ≤ 822083583 := by exact_mod_cast h3
      norm_num at h4 ⊢; linarith only [h4]
  obtain ⟨j, hj, e, l, u⟩ := nrM_spec m fa (by rw [va]; exact abs_nonneg _) (by norm_num) h1'
  refine ⟨j, hj, e, ?_⟩
  rcases g with g | ⟨n, hn⟩
  · have a0 : 0 ≤ val a := by rw [va]; exact abs_nonneg _
    have : (j : ℝ) < ((1 : ℕ) : ℝ) := by rw [Nat.cast_one]; norm_num at l g; linarith only [l, g]
    have j0 : j = 0 := Nat.lt_one_iff.1 (Nat.cast_lt.1 this)
    subst j0
    constructor <;> norm_num <;> linarith only [a0, g]
  · rw [hn] at l u ⊢
    have k1 : (((j : ℤ) * 33554432 - 16777216 - 1 : ℤ) : ℝ) < n := by push_cast; norm_num at l ⊢; linarith only [l]
    have k2 : (n : ℝ) < (((j : ℤ) * 33554432 + 16777216 + 1 : ℤ) : ℝ) := by push_cast; norm_num at u ⊢; linarith only [u]
    obtain ⟨k1', k2'⟩ := grid_arith (Int.cast_lt.1 k1) (Int.cast_lt.1 k2)
    have k3 : (((j : ℤ) * 33554432 - 16777216 : ℤ) : ℝ) ≤ n := by exact_mod_cast k1'
    have k4 : (n : ℝ) ≤ (((j : ℤ) * 33554432 + 16777216 : ℤ) : ℝ) := by exact_mod_cast k2'
    push_cast at k3 k4
    constructor
    · rw [le_div_iff₀ (by positivity)]; norm_num; linarith only [k3]
    · rw [div_le_iff₀ (by positivity)]; norm_num; linarith only [k4]

theorem ixJM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {a : Binary64} (fa : Fin64 a) (va : val a = |F32.val x|) (h1 : val a < 49 / 2) :
    ∃ i < 25, (ixJM m a).toNat = 13 * i ∧ (i : ℝ) - 1 / 2 ≤ val a ∧ val a ≤ i + 1 / 2 := by
  obtain ⟨j, hj, e, l, u⟩ := nrM_ok m hx fa va h1
  refine ⟨j, by omega, ?_, l, u⟩
  rw [ixJM, BitVec.toNat_mul, e, show (13#32).toNat = 13 from rfl]; omega

theorem ixYM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : 1 / 128 ≤ F32.val x) (h1 : F32.val x < 49 / 2)
    {a : Binary64} (fa : Fin64 a) (va : val a = F32.val x) (hs : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    ∃ i < 57, (ixYM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) a).toNat = 13 * i ∧
      ((endY i).1 : ℝ) / 2 ^ (endY i).2.2 ≤ val a ∧ val a ≤ ((endY i).2.1 : ℝ) / 2 ^ (endY i).2.2 :=
  ixY_core hx h0 va hs (nrM_ok m hx fa (by rw [va, abs_of_nonneg (by linarith only [h0])]) (va ▸ h1))

end Mathri.Special.BesselJ.F32
