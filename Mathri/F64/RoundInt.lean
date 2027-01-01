/-
`x` rounded to an integer, ties to even, whatever the rounding mode (`rneD`): the instruction that names its
rounding (`frintn`, `roundsd`), as a primitive (`rnePrim`). A program proved in every mode reduces its
argument by it as one in round-to-nearest does by the sum with a large constant, which in the other modes
rounds to the wrong side (`Mathri.F64.ModeNear`).
-/
module

public import Mathri.IR
public import Mathri.IR.Mode
public import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of `|x|`. -/
def rneA (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64

/-- `|x| + 2^52 - 2^52` in round-to-nearest. -/
def rneM (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (rneA x).toNat + ExecFloat.Binary.ofNatBits 0x4330000000000000 -
    ExecFloat.Binary.ofNatBits 0x4330000000000000

/-- `x` rounded to an integer, ties to even, with the sign of `x`; from `2^52` on, `x` itself. -/
def rneD (x : Binary64) : Binary64 :=
  if (rneA x).toNat < (0x4330000000000000#64).toNat then
    if ExecFloat.Binary.toNatBits x < 2 ^ 63 then rneM x else -rneM x
  else x

/-- `mathri_rne64(x)`, `mv_rne64_xL(x)`: `rneD`. -/
def rnePrim : Prim [.f64] .f64 where
  name := "rne64"
  cheap := true
  sem := fun (x, _) => rneD x

/-- `rneD` of a value. -/
def rneIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 := .prim rnePrim (.tcons x .tnil)

theorem rneIR_evalM {Γ : List Ty} (x : Exp Γ .f64) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (rneIR x).evalM m pool ρ = rneD (x.evalM m pool ρ) := rfl

set_option exponentiation.threshold 2000

private theorem two52 : Fin64 (ExecFloat.Binary.ofNatBits 0x4330000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x4330000000000000 : Binary64) = 2 ^ 52 := by
  have := of_decodes (w := 0x4330000000000000) (q := 2 ^ 52) (by decide +kernel)
  push_cast at this; exact this

/-- `rneM x` is an integer nearest to `|x|`, for `|x| < 2^52`. -/
private theorem rneM_spec {x : Binary64} (hx : Fin64 x) (h : |val x| < 2 ^ 52) :
    Fin64 (rneM x) ∧ ∃ n : ℤ, val (rneM x) = n ∧ 0 ≤ n ∧ |(|val x|) - (n : ℝ)| ≤ 1 / 2 := by
  have ea : (ExecFloat.Binary.ofNatBits (rneA x).toNat : Binary64) = ExecFloat.Binary.abs x := by
    unfold rneA; rw [word64_abs_toNat, abs_eq_word]
  obtain ⟨fC, vC⟩ := two52
  have fa := abs_fin hx
  have va := val_abs hx
  unfold rneM
  rw [ea]
  generalize ExecFloat.Binary.abs x = a at *
  generalize (ExecFloat.Binary.ofNatBits 0x4330000000000000 : Binary64) = C at *
  have a0 := abs_nonneg (val x)
  generalize |val x| = X at *
  have big : (2 : ℝ) ^ 54 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 54 = 2 ^ (54 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fs : Fin64 (a + C) := add_fin fa fC (by
    rw [va, vC, abs_of_nonneg (by linarith only [a0])]; linarith only [h, big])
  have vs := add_val fs
  rw [va, vC] at vs
  have g52 : OnGrid ((2 : ℝ) ^ 52) := by
    have := onGrid_of_int 1 52 (by norm_num) (by norm_num); simpa using this
  have lo : (2 : ℝ) ^ 52 ≤ val (a + C) := by rw [vs]; exact rn_ge g52 (by linarith only [a0])
  obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fs) 52 (by
    rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]; exact lo.trans (le_abs_self _))
  rw [show (52 - 52 : ℤ) = 0 by norm_num, zpow_zero, mul_one] at hk
  have hr := abs_le.1 (abs_sub_round X)
  have r0 : (0 : ℤ) ≤ round X := by
    have : (-1 : ℝ) < round X := by linarith only [hr.2, a0]
    have : (-1 : ℤ) < round X := by exact_mod_cast this
    omega
  have r1 : round X ≤ 2 ^ 52 := by
    have : (round X : ℝ) < 2 ^ 52 + 1 := by linarith only [hr.1, h]
    have : round X < 2 ^ 52 + 1 := by exact_mod_cast this
    omega
  have gr : OnGrid (((round X + 2 ^ 52 : ℤ) : ℝ) * 2 ^ (0 : ℤ)) :=
    onGrid_of_int_le _ _ (by rw [abs_le]; omega) (by norm_num)
  rw [zpow_zero, mul_one] at gr
  have near := (round_nearest gr (X + 2 ^ 52)).trans (by
    rw [show ((round X + 2 ^ 52 : ℤ) : ℝ) - (X + 2 ^ 52) = -(X - round X) by push_cast; ring, abs_neg]
    exact abs_sub_round X : _ ≤ (1 : ℝ) / 2)
  rw [← vs, hk] at near
  rw [hk] at lo
  have k0 : (2 : ℤ) ^ 52 ≤ k := by exact_mod_cast lo
  have n1 := abs_le.1 near
  have k1 : k ≤ 2 ^ 53 := by
    have : (k : ℝ) < 2 ^ 53 + 1 := by linarith only [n1.2, h]
    have : k < 2 ^ 53 + 1 := by exact_mod_cast this
    omega
  have e : val (a + C) - val C = ((k - 2 ^ 52 : ℤ) : ℝ) * 2 ^ (0 : ℤ) := by
    rw [hk, vC, zpow_zero, mul_one]; push_cast; ring
  have gk := onGrid_of_int_le (k - 2 ^ 52) 0 (by rw [abs_le]; omega) (by norm_num)
  have bk : |((k - 2 ^ 52 : ℤ) : ℝ) * 2 ^ (0 : ℤ)| ≤ 2 ^ 54 := by
    rw [zpow_zero, mul_one, ← Int.cast_abs]
    have : |k - 2 ^ 52| ≤ 2 ^ 54 := by rw [abs_le]; omega
    exact_mod_cast this
  have fd : Fin64 (a + C - C) := sub_fin fs fC (by rw [e]; exact bk.trans big)
  refine ⟨fd, k - 2 ^ 52, ?_, by omega, ?_⟩
  · rw [sub_exact fd (by rw [e]; exact gk), e, zpow_zero, mul_one]
  · rw [show X - ((k - 2 ^ 52 : ℤ) : ℝ) = -((k : ℝ) - (X + 2 ^ 52)) by push_cast; ring, abs_neg]; exact near

/-- **`rneD`** is an integer within 1/2, for `|x| < 2^52`. -/
theorem rneD_spec {x : Binary64} (hx : Fin64 x) (h : |val x| < 2 ^ 52) :
    Fin64 (rneD x) ∧ ∃ n : ℤ, val (rneD x) = n ∧ |val x - n| ≤ 1 / 2 := by
  obtain ⟨fm, n, vn, n0, near⟩ := rneM_spec hx h
  have hc : (rneA x).toNat < (0x4330000000000000#64).toNat := by
    unfold rneA
    rw [word64_abs_toNat, show (0x4330000000000000#64).toNat = 0x4330000000000000 from rfl]
    by_contra hc
    have := word_ge hx (c := 0x4330000000000000) (by norm_num) hc
    rw [show wordAbs 0x4330000000000000 = 2 ^ 52 by unfold wordAbs; norm_num] at this
    linarith only [this, h]
  unfold rneD
  rw [ite_eq_left hc]
  have hv := val_word_sign x hx
  split_ifs with hs
  · refine ⟨fm, n, vn, ?_⟩
    rw [abs_of_nonneg (hv.1 hs)] at near; exact near
  · refine ⟨neg_fin fm, -n, by rw [val_neg fm, vn]; push_cast; rfl, ?_⟩
    rw [abs_of_nonpos (hv.2.1 (not_lt.1 hs))] at near
    rw [show val x - ((-n : ℤ) : ℝ) = -(-val x - n) by push_cast; ring, abs_neg]; exact near

end Mathri.F64
