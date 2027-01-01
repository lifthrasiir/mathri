/-
The row kernel of `tanf` (`Mathri.Tan.Row`) in the caller's rounding mode: `tan(π(j/128 + r))`, `|r| ≤ 2^-8`, as the
quotient of two cubics, within `23.2·2^-53` of the tangent, relative (`ktanM_err`).
-/
module

public import Mathri.Tan.F32.CR.Row
public import Mathri.Tan.F32.AnyMode.RowErr
public import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Tan.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin.Row (εc)

/-! ## The program -/

/-- `c0 + c1·r + c2·r² + c3·r³`. -/
def cubM (m : Mode) (c0 c1 c2 c3 r r2 : Binary64) : Binary64 :=
  fma64M m (fma64M m c3 r c2) r2 (fma64M m c1 r c0)

/-- The kernel in the mode `m`. -/
def ktanM (m : Mode) (i4 : BitVec 32) (r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  div64M m (cubM m (ct i4 0#32) (ct i4 1#32) (ct i4 2#32) (ct i4 3#32) r r2)
    (cubM m (ct i4 256#32) (ct i4 257#32) (ct i4 258#32) (ct i4 259#32) r r2)

theorem ktanIR_evalM (m : Mode) {Γ : List Ty} (pool : Nat → Binary32) (i4 : BitVec 32) (r : Binary64)
    (ρ : Env Γ) : ktanIR.evalM m pool (.cons i4 (.cons r ρ)) = ktanM m i4 r := rfl

/-! ## The error -/

private theorem wk {a b : ℝ} (h : |a - b| ≤ 2 * u * |b| + 2 * η) : |a - b| ≤ 1 / 2 ^ 52 * |b| + 2 * η := by
  have e : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rwa [e] at h

/-- One cubic. -/
private theorem cubM_spec (m : Mode) {j : ℕ} (hj : j < 192) {c0 c1 c2 c3 r : Binary64}
    (h0 : c0 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 0) 0).toNat)
    (h1 : c1 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 1) 0).toNat)
    (h2 : c2 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 2) 0).toNat)
    (h3 : c3 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 3) 0).toNat)
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) :
    Fin64 (cubM m c0 c1 c2 c3 r (mul64M m r r)) ∧
      |val (cubM m c0 c1 c2 c3 r (mul64M m r r)) - lam (val r) * Real.sin (Real.pi * (j / 128 + val r))| ≤
        8.5 / 2 ^ 53 * |Real.sin (Real.pi * (j / 128 + val r))| + 200 * η := by
  obtain ⟨hS, hT⟩ := row_spec hj
  have hc : ∀ i < 4, |val (ExecFloat.Binary.ofNatBits (TT.getD (4 * j + i) 0).toNat : Binary64)| ≤
      2 ^ 3 := by
    intro i hi
    have m' := coef_le (Real.pi * (j / 128)) hi
    have hε : ((εc : ℚ) : ℝ) ≤ 1 / 10 := by norm_num [εc]
    have a := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.ofNatBits
      (TT.getD (4 * j + i) 0).toNat : Binary64)) (coef (Real.sin (Real.pi * (j / 128)))
        (Real.cos (Real.pi * (j / 128))) i)
    have b := mul_le_mul hε m' (abs_nonneg _) (by norm_num)
    linarith only [a, b, (hT i hi).2, m']
  have hr1 : |val r| ≤ 1 := hrb.trans (by norm_num)
  obtain ⟨fr2, er2, mr2⟩ := rm_mul m hr hr hr1 hr1 (by norm_num)
  have m0 := hc 0 (by norm_num)
  have m1 := hc 1 (by norm_num)
  have m2 := hc 2 (by norm_num)
  have m3 := hc 3 (by norm_num)
  have f0 := (hT 0 (by norm_num)).1
  have f1 := (hT 1 (by norm_num)).1
  have f2 := (hT 2 (by norm_num)).1
  have f3 := (hT 3 (by norm_num)).1
  obtain ⟨g01, e01, n01⟩ := rm_fma m f1 hr f0 m1 hr1 m0 (by norm_num)
  obtain ⟨g23, e23, n23⟩ := rm_fma m f3 hr f2 m3 hr1 m2 (by norm_num)
  obtain ⟨gy, ey, -⟩ := rm_fma m g23 fr2 g01 n23 mr2 n01 (by norm_num)
  rw [h0, h1, h2, h3, cubM]
  refine ⟨gy, ?_⟩
  rw [mul_add, Real.sin_add, show 200 * η = 100 * (2 * η) by ring]
  exact cub_errM (Real.sin_sq_add_cos_sq _) hS hrb (by positivity) (by have := η_le; linarith only [this])
    (c := fun i => val (ExecFloat.Binary.ofNatBits (TT.getD (4 * j + i) 0).toNat : Binary64))
    (fun i hi => (hT i hi).2) (wk er2) (wk e01) (wk e23) (wk ey)

/-- **The kernel** at `T = tan(π(j/128 + r))`, away from its poles and with `|T| ≤ 2^64`. -/
theorem ktanM_err (m : Mode) {i4 : BitVec 32} {j : ℕ} (hi4 : i4.toNat = 4 * j) (hj : j < 128) {r : Binary64}
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) {T c : ℝ}
    (hT : T = Real.tan (Real.pi * (j / 128 + val r)))
    (hc : c = Real.cos (Real.pi * (j / 128 + val r)))
    (hc0 : 1 / 2 ^ 180 ≤ |c|) (hT1 : |T| ≤ 2 ^ 62) :
    Fin64 (ktanM m i4 r) ∧
      |val (ktanM m i4 r) - T| ≤ 23.2 / 2 ^ 53 * |T| + 1 / 2 ^ 199 * ((1 + |T|) / |c|) := by
  obtain ⟨fn, en⟩ := cubM_spec m (by omega : j < 192)
    (ct_eq hi4 (i := 0#32) rfl rfl (by omega)) (ct_eq hi4 (i := 1#32) rfl rfl (by omega))
    (ct_eq hi4 (i := 2#32) rfl rfl (by omega)) (ct_eq hi4 (i := 3#32) rfl rfl (by omega)) hr hrb
  obtain ⟨fm, em⟩ := cubM_spec m (by omega : j + 64 < 192)
    (ct_eq hi4 (i := 256#32) (n := 256) rfl (by omega) (by omega))
    (ct_eq hi4 (i := 257#32) (n := 257) rfl (by omega) (by omega))
    (ct_eq hi4 (i := 258#32) (n := 258) rfl (by omega) (by omega))
    (ct_eq hi4 (i := 259#32) (n := 259) rfl (by omega) (by omega)) hr hrb
  rw [sin_row64, ← hc] at em
  have hTq : T = Real.sin (Real.pi * (j / 128 + val r)) / c := by
    rw [hT, hc, Real.tan_eq_sin_div_cos]
  have hη : η ≤ 1 / 2 ^ 230 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -230)).trans (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  have hcp : 0 < |c| := lt_of_lt_of_le (by positivity) hc0
  have hc1 : |c| ≤ 1 := by rw [hc]; exact Real.abs_cos_le_one _
  obtain ⟨hL0, hL1⟩ := lam_mem hrb
  have hs0 := abs_nonneg (Real.sin (Real.pi * (j / 128 + val r)))
  obtain ⟨hm, hq⟩ := quot_err (δ := 200 * η) hL0 (abs_pos.1 hcp) (by linarith only [hη0])
    (by linarith only [hη, hc0]) (en.trans (by linarith only [hs0])) (em.trans (by linarith only [hcp]))
  rw [← hTq] at hq
  have hm0 : val (cubM m (ct i4 256#32) (ct i4 257#32) (ct i4 258#32) (ct i4 259#32) r (mul64M m r r)) ≠ 0 :=
    abs_pos.1 (by linarith only [hm, hcp])
  have hT0 := abs_nonneg T
  have hW : 1 + |T| ≤ (1 + |T|) / |c| := by
    rw [le_div_iff₀ hcp]; exact mul_le_of_le_one_right (by positivity) hc1
  have hWs : (1 + |T|) / |c| ≤ 2 ^ 243 := by
    rw [div_le_iff₀ hcp]; linarith only [hT1, hc0]
  have hq' : 1.1 * (200 * η * (1 + |T|) / |c|) = 220 * η * ((1 + |T|) / |c|) := by ring
  rw [hq'] at hq
  generalize (1 + |T|) / |c| = W at *
  have hηW := mul_le_mul_of_nonneg_right hη (by linarith only [hW, hT0] : 0 ≤ W)
  generalize ha : val (cubM m (ct i4 0#32) (ct i4 1#32) (ct i4 2#32) (ct i4 3#32) r (mul64M m r r)) = a at *
  generalize hb : val (cubM m (ct i4 256#32) (ct i4 257#32) (ct i4 258#32) (ct i4 259#32) r (mul64M m r r)) = b at *
  have hab := abs_sub_abs_le_abs_sub (a / b) T
  have hsz : |a / b| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (100 : ℤ) ≤ 1023))
    rw [show (2 : ℝ) ^ (100 : ℤ) = 2 ^ 100 by norm_num]
    linarith only [hab, hq, hηW, hWs, hT1, hT0]
  obtain ⟨hf, he⟩ := divM_err m fn fm (by rw [hb]; exact hm0) (by rw [ha, hb]; exact hsz)
  rw [ha, hb] at he
  have he := wk he
  refine ⟨hf, ?_⟩
  have t := abs_sub_le (val (ktanM m i4 r)) (a / b) T
  change |val (ktanM m i4 r) - a / b| ≤ _ at he
  linarith only [t, he, hq, hab, hηW, hW, hT0, hη]

end Mathri.Tan.Row
