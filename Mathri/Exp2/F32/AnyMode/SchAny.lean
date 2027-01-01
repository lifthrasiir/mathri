/-
Schraudolph's trick in binary32 (`Mathri.Exp2.e2sWord`) in any rounding mode: `t = fma(x, A, 1.5·2^23)` is
`1.5·2^23 + N` with `N` within one of `x·A`, whichever way the mode rounds (`Mathri.FastM.big_round`), and
`Mathri.Exp2.e2sWord_spec` allows two.
-/
module

public import Mathri.Exp2.F32.P20.Fn
public import Mathri.Exp2.F32.CR.RedM
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The fast path in the mode `m`. -/
noncomputable def schM (m : Mode) (wa : ℕ) (x : Binary32) : Binary32 :=
  e2sWord (ExecFloat.Binary.fma x (f32w wa) (f32w 0x4b400000) m)

/-- The fast path as a program, `x` in `v# 1`. -/
def schIR (wa : ℕ) : Exp [.u32, .f32] .f32 :=
  .note (.rem "t = 1.5*2^23 + N, N/256 within 1/256 of log2 of the result; the word") <|
  .note (.rem "N*2^15 + const is the float 2^(N/256), its exponent and a chord for the rest.") <|
  .let_ "t" (.fma (v# 1) (.f32 wa) (.f32 0x4b400000)) <|
    .ofBits (.iadd (.shl (.bits (v# 0)) 15) (.word wSchC))

theorem schIR_evalM (m : Mode) (wa : ℕ) (ux : BitVec 32) (x : Binary32) :
    (schIR wa).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = schM m wa x := rfl

/-- **The fast path**: within `1/16` of `2^z`, for `x·A/256` within `1/512` of `z`. -/
theorem schM_spec (m : Mode) {wa : ℕ} (hA : F32.Fin32 (f32w wa)) {x : Binary32} (hx : F32.Fin32 x)
    (hX : |F32.val x * F32.val (f32w wa)| ≤ 32200) {z : ℝ}
    (hz : |F32.val x * F32.val (f32w wa) / 256 - z| ≤ 1 / 512) :
    F32.Fin32 (schM m wa x) ∧ |F32.val (schM m wa x) - (2 : ℝ) ^ z| ≤ 1 / 16 * (2 : ℝ) ^ z := by
  obtain ⟨hBf, hBv⟩ := big_spec (b := 0) (by norm_num)
  have hw : f32w (wBig 0) = f32w 0x4b400000 := rfl
  rw [hw] at hBf hBv
  obtain ⟨tf, tv⟩ := fmaM32_spec m hx hA hBf (by
    rw [hBv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 12582912 * 2 ^ (-((0 : ℕ) : ℤ)))]
    have : (32200 : ℝ) + 12582912 * 2 ^ (-((0 : ℕ) : ℤ)) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [hX, this])
  rw [hBv] at tv
  obtain ⟨N, -, hN, -, hs, -⟩ := big_round m (b := 0) (by norm_num)
    (z := F32.val x * F32.val (f32w wa)) (by rw [pow_zero, mul_one]; linarith only [hX]) tv
  rw [pow_zero, mul_one] at hN
  obtain ⟨a, b⟩ := abs_le.1 hN
  obtain ⟨c, d⟩ := abs_le.1 hX
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have n1 : (N : ℝ) ≤ 32240 := by linarith only [a, d]
  have n2 : (-32240 : ℝ) ≤ N := by linarith only [b, c]
  refine e2sWord_spec tf (abs_le.2 ⟨by exact_mod_cast n2, by exact_mod_cast n1⟩) ?_ ?_
  · rw [hs]; norm_num
  · rw [abs_le]; constructor <;> linarith only [a, b, z1, z2]

end Mathri.Exp2
