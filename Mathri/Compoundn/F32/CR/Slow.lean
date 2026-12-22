/-
The slow path of `compoundnf_cr` (`cmSlow`), on the word `B` of `x` and `a = B mod 2^31`:

    n = 1                  → RN(1 + x)                          (`cmOne`)
    x ≥ 2^53               → rnd(cmBig n x) for n ∈ {-1, -2}, or n = 2 below `2^64`;
                             +∞ otherwise                       (`cmBig_cell`)
    |x| < 2^-89            → 1                                  (`cm_tiny`)
    |x| < 2^-29            → arm (b) on `|x|·2^128`             (`cmAccB_spec`)
    otherwise              → arm (a) on `X = 1 + x`, exact in binary64 (`cmAccA_spec`)

Where the fast path hands over, `-152 ≤ n·log2 (1 + x) ≤ 128.9` (`Mathri.Compoundn.cmCR_spec`):
for `x ≥ 2^53` that leaves `n ∈ {2, -1, -2}`, and `n = 2` from `2^64` up gives `(1 + x)^2 ≥ 2^128`.
`cmSlow_spec` proves the word of `RN((1 + x)^n)` on all of it.
-/
module

public import Mathri.Compoundn.F32.CR.Acc
public import Mathri.Compoundn.F32.CR.One
public import Mathri.Compoundn.F32.CR.Big
public import Mathri.Log2.F64.CR.AccKernel
public import Mathri.Pow.F64.CR.AccCheck
import Mathri.Compoundn.F32.CR.BigSpec
import Mathri.Pow.F32.CR.SpecN
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Cvt
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Log2
open Mathri.F32 (wordOf wordAbs32 word_cmp32 val_word_sign)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `|x|·2^128` from `a`, the word of `|x|` (normal, `2^-89 ≤ |x|`). -/
def cmA (a : ℕ) : ℕ := (2 ^ 23 + a % 2 ^ 23) * 2 ^ (a / 2 ^ 23 - 22)

/-- The slow path. -/
noncomputable def cmSlow (D : PAccData) (x : Binary32) (n : BitVec 64) : BitVec 32 :=
  let B := ExecFloat.Binary.toNatBits x
  let a := B % 2 ^ 31
  if n = 1#64 then cmOne x
  else if 0x5a000000 ≤ B ∧ B < 2 ^ 31 then
    (if n.toInt = -1 ∨ n.toInt = -2 ∨ B < 0x5f800000 then wordOf (rndF (cmBig n.toInt x))
    else 0x7f800000#32)
  else if a < 0x13000000 then 0x3f800000#32
  else if a < 0x31000000 then
    BitVec.ofNat 32 (cmAccB D (cmA a) (decide (2 ^ 31 ≤ B)) n.toInt.natAbs (decide (n.toInt < 0)))
  else
    BitVec.ofNat 32
      (cmAccA D (l64AccW (f64w wOne64 + extF x)) n.toInt.natAbs (decide (n.toInt < 0)))

/-- `Toff` of arms (a) and (b), on which `cmAccA` and `cmAccB` round. -/
def cmToff (D : PAccData) (x : Binary32) (n : BitVec 64) : ℕ :=
  let B := ExecFloat.Binary.toNatBits x
  let a := B % 2 ^ 31
  let wneg := decide (2 ^ 31 ≤ B)
  if a < 0x31000000 then
    paToff (if wneg then 0 else cmM D (cmA a) wneg) (if wneg then cmM D (cmA a) wneg else 0)
      n.toInt.natAbs (cmEN (decide (n.toInt < 0)))
  else paT D (l64AccW (f64w wOne64 + extF x)) n.toInt.natAbs (cmEN (decide (n.toInt < 0)))

/-! ## The words -/

/-- `a < c` for the word `a` of `|x|`: `|x|` below `c`'s value. -/
private theorem cm_lt {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |F32.val x| < wordAbs32 c :=
  (word_cmp32 hx hc).1 h

/-- `c ≤ a` for the word `a` of `|x|`: `|x|` from `c`'s value up. -/
private theorem cm_ge {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : wordAbs32 c ≤ |F32.val x| := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact ((word_cmp32 hx hc).2.2 h).le
  · exact ((word_cmp32 hx hc).2.1 h.symm).ge

private theorem wa53 : wordAbs32 0x5a000000 = 2 ^ 53 := by unfold wordAbs32; norm_num
private theorem wa64 : wordAbs32 0x5f800000 = 2 ^ 64 := by unfold wordAbs32; norm_num
private theorem wa89 : wordAbs32 0x13000000 = 1 / 2 ^ 89 := by unfold wordAbs32; norm_num
private theorem wa29 : wordAbs32 0x31000000 = 1 / 2 ^ 29 := by unfold wordAbs32; norm_num

/-- **`|x|·2^128`** from the word, for `2^-89 ≤ |x|`. -/
theorem cmA_val {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x13000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    (cmA (ExecFloat.Binary.toNatBits x % 2 ^ 31) : ℝ) = |F32.val x| * 2 ^ 128 := by
  set B := ExecFloat.Binary.toNatBits x with hB
  have hBl := F32.bits32_lt x
  have hE : B / 2 ^ 23 % 256 = B % 2 ^ 31 / 2 ^ 23 := by omega
  have hE0 : B / 2 ^ 23 % 256 ≠ 0 := by omega
  have hf : B % 2 ^ 23 = B % 2 ^ 31 % 2 ^ 23 := by omega
  have hv := F32.val_of_word x hx hE0
  rw [← hB, hE, hf] at hv
  set a := B % 2 ^ 31
  have ha22 : 22 ≤ a / 2 ^ 23 := by omega
  have hs : |((if B / 2 ^ 31 = 1 then -1 else 1) : ℝ)| = 1 := by split_ifs <;> norm_num
  rw [hv, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have hk : (2 : ℝ) ^ (((a / 2 ^ 23 : ℕ) : ℤ) - 150) * 2 ^ 128 =
      ((2 ^ (a / 2 ^ 23 - 22) : ℕ) : ℝ) := by
    rw [← zpow_natCast (2 : ℝ) 128, ← zpow_add₀ (by norm_num),
      show ((a / 2 ^ 23 : ℕ) : ℤ) - 150 + ((128 : ℕ) : ℤ) = ((a / 2 ^ 23 - 22 : ℕ) : ℤ) by omega,
      zpow_natCast]
    push_cast; rfl
  unfold cmA
  rw [mul_assoc, hk]
  push_cast; ring

/-- **`1 + x` is exact in binary64** for `2^-29 ≤ |x|`, `-1 < x < 2^53`. -/
theorem cm_onePlus {x : Binary32} (hx : F32.Fin32 x) (hx1 : -1 < F32.val x)
    (h29 : 1 / 2 ^ 29 ≤ |F32.val x|) (h53 : F32.val x < 2 ^ 53) :
    Fin64 (f64w wOne64 + extF x) ∧ val (f64w wOne64 + extF x) = 1 + F32.val x := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fx, vx⟩ := ext_spec hx
  set B := ExecFloat.Binary.toNatBits x with hB
  have hBl := F32.bits32_lt x
  -- the exponent field is at least `98`
  have hE98 : 98 * 2 ^ 23 ≤ B % 2 ^ 31 := by
    by_contra hc
    have := cm_lt hx (c := 0x31000000) (by norm_num) (by omega)
    rw [wa29] at this; linarith only [this, h29]
  have hE0 : B / 2 ^ 23 % 256 ≠ 0 := by omega
  have hv := F32.val_of_word x hx hE0
  rw [← hB] at hv
  set E := B / 2 ^ 23 % 256 with hEd
  set M := 2 ^ 23 + B % 2 ^ 23 with hMd
  have hM : M < 2 ^ 24 := by omega
  have hE1 : 98 ≤ E := by omega
  set s : ℤ := if B / 2 ^ 31 = 1 then -1 else 1 with hsd
  have hs : ((if B / 2 ^ 31 = 1 then -1 else 1 : ℝ)) = (s : ℝ) := by
    rw [hsd]; split_ifs <;> norm_num
  have hs1 : |s| = 1 := by rw [hsd]; split_ifs <;> norm_num
  rw [hs] at hv
  have hg : OnGrid (val (f64w wOne64) + val (extF x)) := by
    rw [v1, vx, hv]
    by_cases he : 150 ≤ E
    · -- an integer
      have hk : (2 : ℝ) ^ ((E : ℤ) - 150) = ((2 ^ (E - 150) : ℕ) : ℝ) := by
        rw [show ((E : ℤ) - 150) = ((E - 150 : ℕ) : ℤ) by omega, zpow_natCast]; push_cast; rfl
      rw [show 1 + (s : ℝ) * (M : ℕ) * 2 ^ ((E : ℤ) - 150) =
          ((1 + s * M * 2 ^ (E - 150) : ℤ) : ℝ) * 2 ^ (0 : ℤ) by rw [hk]; push_cast; ring]
      refine onGrid_of_int_le _ 0 ?_ (by norm_num)
      · rw [abs_le]
        have hreal : ((1 + s * M * 2 ^ (E - 150) : ℤ) : ℝ) = 1 + F32.val x := by
          rw [hv, hk]; push_cast; ring
        constructor
        · have : (-(2 : ℝ) ^ 53) ≤ ((1 + s * M * 2 ^ (E - 150) : ℤ) : ℝ) := by
            rw [hreal]; linarith only [hx1]
          exact_mod_cast this
        · have : ((1 + s * M * 2 ^ (E - 150) : ℤ) : ℝ) < 2 ^ 53 + 1 := by
            rw [hreal]; linarith only [h53]
          have : (1 + s * M * 2 ^ (E - 150) : ℤ) < 2 ^ 53 + 1 := by exact_mod_cast this
          omega
    · -- a multiple of `2^(E - 150)`, with `E - 150 ≥ -52`
      have hk : (1 : ℝ) = ((2 ^ (150 - E) : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) := by
        rw [Nat.cast_pow, Nat.cast_two, ← zpow_natCast, ← zpow_add₀ (by norm_num),
          show ((150 - E : ℕ) : ℤ) + ((E : ℤ) - 150) = 0 by omega, zpow_zero]
      rw [show 1 + (s : ℝ) * (M : ℕ) * 2 ^ ((E : ℤ) - 150) =
          ((2 ^ (150 - E) + s * M : ℤ) : ℝ) * 2 ^ ((E : ℤ) - 150) by
        rw [hk]; push_cast; ring]
      refine onGrid_of_int_le _ _ ?_ (by omega)
      · have h1 : (2 : ℤ) ^ (150 - E) ≤ 2 ^ 52 := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : |s * (M : ℤ)| ≤ 2 ^ 24 := by
          rw [abs_mul, hs1, one_mul, abs_of_nonneg (by positivity)]; exact_mod_cast hM.le
        have h3 := abs_add_le ((2 : ℤ) ^ (150 - E)) (s * M)
        rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ (150 - E))] at h3
        have h4 : (2 : ℤ) ^ 52 + 2 ^ 24 ≤ 2 ^ 53 := by norm_num
        linarith only [h1, h2, h3, h4]
  have hb : |val (f64w wOne64) + val (extF x)| ≤ 2 ^ 64 := by
    rw [v1, vx, abs_le]; constructor <;> linarith only [hx1, h53]
  obtain ⟨f, v⟩ := add_ex f1 fx hg hb
  exact ⟨f, by rw [v, v1, vx]⟩

/-- `rnd(z)` of a `z` in the cell of a positive `v`: the word of `RN(v)`, below `2^31`. -/
theorem cm_rn_cell {v : ℝ} {z : Binary64} (hv : 0 < v) (h : Mathri.Cbrt.F32.CellOf v z) :
    (wordOf (rndF z)).toNat < 2 ^ 31 ∧ RN32 (ofW32 (wordOf (rndF z))) v := by
  have hr := h.isRound .nearest
  obtain ⟨fz, hz0, hzs, -⟩ := h
  have hzp : 0 < val z := by
    rcases lt_or_gt_of_ne hz0 with hn | hp
    · exact absurd (hzs.1 hn) (not_lt.2 hv.le)
    · exact hp
  have hw : (wordOf (rndF z)).toNat = ExecFloat.Binary.toNatBits (rndF z) := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt _)
  have hofw : ofW32 (wordOf (rndF z)) = rndF z := by
    show ExecFloat.Binary.ofNatBits (wordOf (rndF z)).toNat = _
    rw [hw]; exact ExecFloat.Binary.ofNatBits_toNatBits _
  rw [hw, hofw]
  refine ⟨rnd_bits_pos fz hzp, fun hr' => ?_, fun hr' => ?_⟩
  · rw [abs_of_pos hv, ovf32_eq] at hr'
    have hle := round32_le_max hv.le hr'
    unfold F32.IsRound at hr
    rw [ite_eq_left (by rw [F32.maxR]; exact hle)] at hr
    exact ⟨hr.1, hr.2.1⟩
  · rw [abs_of_pos hv, ovf32_eq] at hr'
    have hgt := round32_gt_max hr'
    have h0 : 0 < Model.roundAt F32.fmt v .nearest := by
      have hm : (0 : ℝ) ≤ (Model.posMaxFinite F32.fmt).toReal := by
        rw [← F32.maxR, F32.maxR, F32.posMax_eq]; norm_num
      linarith only [not_le.1 hgt, hm]
    unfold F32.IsRound at hr
    rw [ite_eq_right (by
        rw [F32.maxR, abs_of_pos h0]; exact hgt), ite_eq_left h0,
      ite_eq_right (by decide)] at hr
    unfold infOf32; rw [ite_eq_right (not_lt.2 hv.le)]
    exact hr

end Mathri.Compoundn
