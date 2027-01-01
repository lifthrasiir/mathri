/-
The row kernels of `sinpif`, `cospif` and `tanpif` in a rounding mode `m`: the programs of
`Mathri.Sin.Row`, `Mathri.Tan.Row` and `Mathri.Pi.RowLow` (`ksinM`, `ktanM`, `k3M`, `k0TM`; the terms are
theirs) with every operation rounded in `m`, and their errors, from the bounds on real numbers in
`Mathri.Pi.F32.AnyRow.Real`:

* `ksinM_err`: `10·2^-53` relative (`7·2^-53` to nearest), inside the `16·2^-53` of `Mathri.TMD.PifCell`;
* `ktanM_err`: `40·2^-53` relative (`22.1·2^-53`), inside the `64·2^-53` of `Mathri.TMD.PifCellT`;
* `k3M_acc`, `k0TM_acc`: half an ulp of binary32, and `2^-26` relative, as to nearest.
-/
module

public import Mathri.Pi.F32.RowLow
public import Mathri.F64.Mode
import Mathri.Pi.F32.AnyRow.Real
import Mathri.F64.ModeDiv
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F64.Err
import Mathri.Pi.F32.Red
import Mathri.Pi.F32.Wide
import Mathri.Sin.F32.CR.Table
import Mathri.Tan.F64.CR.QuickReal

@[expose] public section

namespace Mathri.Pi.AnyRow

open Mathri.IR Mathri.F64 Mathri.Pi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin.Row (cf ksinIR εc)
open Mathri.Tan.Row (ct ktanIR)

/-! ## The programs -/

section
variable (m : Mode)

/-- `Mathri.Sin.Row.ksin`. -/
def ksinM (i8 : BitVec 32) (r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  let r4 := mul64M m r2 r2
  let p01 := fma64M m (cf i8 1#32) r (cf i8 0#32)
  let p23 := fma64M m (cf i8 3#32) r (cf i8 2#32)
  let p45 := fma64M m (cf i8 5#32) r (cf i8 4#32)
  let p67 := fma64M m (cf i8 7#32) r (cf i8 6#32)
  let lo := fma64M m p23 r2 p01
  let hi := fma64M m p67 r2 p45
  fma64M m hi r4 lo

/-- `Mathri.Tan.Row.cub`. -/
def cubM (c0 c1 c2 c3 r r2 : Binary64) : Binary64 :=
  fma64M m (fma64M m c3 r c2) r2 (fma64M m c1 r c0)

/-- `Mathri.Tan.Row.ktan`. -/
def ktanM (i4 : BitVec 32) (r : Binary64) : Binary64 :=
  div64M m (cubM m (ct i4 0#32) (ct i4 1#32) (ct i4 2#32) (ct i4 3#32) r (mul64M m r r))
    (cubM m (ct i4 256#32) (ct i4 257#32) (ct i4 258#32) (ct i4 259#32) r (mul64M m r r))

/-- `Mathri.Pi.k3`. -/
def k3M (i : BitVec 32) (r : Binary64) : Binary64 :=
  fma64M m (fma64M m (cf i 3#32) r (cf i 2#32)) (mul64M m r r) (fma64M m (cf i 1#32) r (cf i 0#32))

/-- `Mathri.Pi.rhoT`. -/
def rhoM (r : Binary64) : Binary64 :=
  fma64M m (mul64M m r (ExecFloat.Binary.ofNatBits 0x400a51a6625307d3)) (mul64M m r r) r

/-- `Mathri.Pi.k0T`. -/
def k0TM (i : BitVec 32) (r : Binary64) : Binary64 :=
  div64M m (fma64M m (ct i 1#32) (rhoM m r) (ct i 0#32)) (fma64M m (ct i 257#32) (rhoM m r) (ct i 256#32))

variable {Γ : List Ty} (pool : Nat → Binary32) (i : BitVec 32) (r : Binary64) (ρ : Env Γ)

theorem ksinIR_evalM : ksinIR.evalM m pool (.cons i (.cons r ρ)) = ksinM m i r := rfl
theorem ktanIR_evalM : ktanIR.evalM m pool (.cons i (.cons r ρ)) = ktanM m i r := rfl
theorem k3IR_evalM : k3IR.evalM m pool (.cons i (.cons r ρ)) = k3M m i r := rfl
theorem k0TIR_evalM : k0TIR.evalM m pool (.cons i (.cons r ρ)) = k0TM m i r := rfl

end

/-! ## One operation -/

private theorem two_η_le : 2 * η ≤ 1 := by
  have : η ≤ 1 / 1024 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -10)).trans (by norm_num)
  linarith only [this]

private theorem weakM {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) :
    |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
  have hη : η ≤ 1 / 2 ^ 230 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -230)).trans (by norm_num)
  rw [u_eq] at h; linarith only [h, hη]

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num

private theorem fma_stepM (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    {k : ℕ} (hk : k ≤ 60) (ma : |val a| ≤ 2 ^ k) (mb : |val b| ≤ 1) (mc : |val c| ≤ 2 ^ k) :
    Fin64 (fma64M m a b c) ∧ |val (fma64M m a b c)| ≤ 2 ^ (k + 3) ∧
      |val (fma64M m a b c) - (val a * val b + val c)| ≤ 1 / 2 ^ 52 * |val a * val b + val c| + 2 * η := by
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) hk
  obtain ⟨f, e, b⟩ := rm_fma m ha hb hc ma mb mc (by linarith only [h2])
  rw [two_u] at e
  exact ⟨f, b.trans (by rw [pow_add]; linarith only [h1]), e⟩

private theorem mul_stepM (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (ma : |val a| ≤ 1 / 100)
    (mb : |val b| ≤ 1 / 100) :
    Fin64 (mul64M m a b) ∧ |val (mul64M m a b)| ≤ 1 / 100 ∧
      |val (mul64M m a b) - val a * val b| ≤ 1 / 2 ^ 52 * |val a * val b| + 2 * η := by
  obtain ⟨f, e, -⟩ := rm_mul m ha hb ma mb (by norm_num)
  rw [two_u] at e
  refine ⟨f, ?_, e⟩
  have h1 := abs_le_of_sub e
  have h2 := pm ma mb
  have : η ≤ 1 / 1024 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -10)).trans (by norm_num)
  linarith only [h1, h2, this]

/-! ## `_cr` -/

section
open Mathri.Sin.Row hiding ksinIR_eval

/-- **The kernel**: finite, and within `10·2^-53` relative (and `200η`) of `sin(π(j/64 + r))`. -/
theorem ksinM_err (m : Mode) {i8 : BitVec 32} {j : ℕ} (hi8 : i8.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16) :
    Fin64 (ksinM m i8 r) ∧ |val (ksinM m i8 r) - Real.sin (Real.pi * (j / 64 + val r))| ≤
      10 / 2 ^ 53 * |Real.sin (Real.pi * (j / 64 + val r))| + 200 * η := by
  obtain ⟨hS, hT⟩ := row_spec hj
  have hc : ∀ (b : BitVec 32) (i : ℕ), b.toNat = i → i < 8 → Fin64 (cf i8 b) ∧
      |val (cf i8 b)| ≤ 2 ^ 10 ∧ val (cf i8 b) =
        val (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64) := by
    intro b i hb hi
    obtain ⟨f, e⟩ := hT i hi
    rw [cf_eq hi8 hb hj hi]
    refine ⟨f, ?_, rfl⟩
    have m := coef_le (Real.pi * (j / 64)) hi
    have hε : ((εc : ℚ) : ℝ) ≤ 1 / 10 := by norm_num [εc]
    have a := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.ofNatBits
      (TS.getD (8 * j + i) 0).toNat : Binary64)) (coef (Real.sin (Real.pi * (j / 64)))
        (Real.cos (Real.pi * (j / 64))) i)
    have b := mul_le_mul hε m (abs_nonneg _) (by norm_num)
    linarith only [a, b, e, m]
  obtain ⟨f0, m0, v0⟩ := hc 0#32 0 rfl (by norm_num)
  obtain ⟨f1, m1, v1⟩ := hc 1#32 1 rfl (by norm_num)
  obtain ⟨f2, m2, v2⟩ := hc 2#32 2 rfl (by norm_num)
  obtain ⟨f3, m3, v3⟩ := hc 3#32 3 rfl (by norm_num)
  obtain ⟨f4, m4, v4⟩ := hc 4#32 4 rfl (by norm_num)
  obtain ⟨f5, m5, v5⟩ := hc 5#32 5 rfl (by norm_num)
  obtain ⟨f6, m6, v6⟩ := hc 6#32 6 rfl (by norm_num)
  obtain ⟨f7, m7, v7⟩ := hc 7#32 7 rfl (by norm_num)
  have hr1 : |val r| ≤ 1 / 100 := hrb.trans (by norm_num)
  have hr1' : |val r| ≤ 1 := hr1.trans (by norm_num)
  obtain ⟨fr2, mr2, er2⟩ := mul_stepM m hr hr hr1 hr1
  obtain ⟨fr4, mr4, er4⟩ := mul_stepM m fr2 fr2 mr2 mr2
  obtain ⟨g01, n01, e01⟩ := fma_stepM m f1 hr f0 (k := 10) (by norm_num) m1 hr1' m0
  obtain ⟨g23, n23, e23⟩ := fma_stepM m f3 hr f2 (k := 10) (by norm_num) m3 hr1' m2
  obtain ⟨g45, n45, e45⟩ := fma_stepM m f5 hr f4 (k := 10) (by norm_num) m5 hr1' m4
  obtain ⟨g67, n67, e67⟩ := fma_stepM m f7 hr f6 (k := 10) (by norm_num) m7 hr1' m6
  obtain ⟨glo, nlo, elo⟩ := fma_stepM m g23 fr2 g01 (k := 13) (by norm_num) n23 (mr2.trans (by norm_num)) n01
  obtain ⟨ghi, nhi, ehi⟩ := fma_stepM m g67 fr2 g45 (k := 13) (by norm_num) n67 (mr2.trans (by norm_num)) n45
  obtain ⟨gy, -, ey⟩ := fma_stepM m ghi fr4 glo (k := 16) (by norm_num) nhi (mr4.trans (by norm_num)) nlo
  refine ⟨gy, ?_⟩
  rw [mul_add, Real.sin_add]
  rw [v0, v1] at e01
  rw [v2, v3] at e23
  rw [v4, v5] at e45
  rw [v6, v7] at e67
  refine (row_errM (Real.sin_sq_add_cos_sq _) hS hrb (η := 2 * η) (by positivity)
    two_η_le
    (c := fun i => val (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64))
    (fun i hi => (hT i hi).2) er2 er4 e01 e23 e45 e67 elo ehi ey).trans (le_of_eq (by ring))

end

section
open Mathri.Tan.Row
open Mathri.Sin.Row (εc)

/-- One cubic. -/
private theorem cubM_spec (m : Mode) {j : ℕ} (hj : j < 192) {c0 c1 c2 c3 r : Binary64}
    (h0 : c0 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 0) 0).toNat)
    (h1 : c1 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 1) 0).toNat)
    (h2 : c2 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 2) 0).toNat)
    (h3 : c3 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 3) 0).toNat)
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) :
    Fin64 (cubM m c0 c1 c2 c3 r (mul64M m r r)) ∧
      |val (cubM m c0 c1 c2 c3 r (mul64M m r r)) - lam (val r) * Real.sin (Real.pi * (j / 128 + val r))| ≤
        17 / 2 ^ 53 * |Real.sin (Real.pi * (j / 128 + val r))| + 200 * η := by
  obtain ⟨hS, hT⟩ := row_spec hj
  have hc : ∀ i < 4, |val (ExecFloat.Binary.ofNatBits (TT.getD (4 * j + i) 0).toNat : Binary64)| ≤
      2 ^ 3 := by
    intro i hi
    have m := coef_le (Real.pi * (j / 128)) hi
    have hε : ((εc : ℚ) : ℝ) ≤ 1 / 10 := by norm_num [εc]
    have a := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.ofNatBits
      (TT.getD (4 * j + i) 0).toNat : Binary64)) (coef (Real.sin (Real.pi * (j / 128)))
        (Real.cos (Real.pi * (j / 128))) i)
    have b := mul_le_mul hε m (abs_nonneg _) (by norm_num)
    linarith only [a, b, (hT i hi).2, m]
  have hr1 : |val r| ≤ 1 / 100 := hrb.trans (by norm_num)
  have hr1' : |val r| ≤ 1 := hr1.trans (by norm_num)
  obtain ⟨fr2, mr2, er2⟩ := mul_stepM m hr hr hr1 hr1
  have m0 := hc 0 (by norm_num)
  have m1 := hc 1 (by norm_num)
  have m2 := hc 2 (by norm_num)
  have m3 := hc 3 (by norm_num)
  have f0 := (hT 0 (by norm_num)).1
  have f1 := (hT 1 (by norm_num)).1
  have f2 := (hT 2 (by norm_num)).1
  have f3 := (hT 3 (by norm_num)).1
  obtain ⟨g01, n01, e01⟩ := fma_stepM m f1 hr f0 (k := 3) (by norm_num) m1 hr1' m0
  obtain ⟨g23, n23, e23⟩ := fma_stepM m f3 hr f2 (k := 3) (by norm_num) m3 hr1' m2
  obtain ⟨gy, -, ey⟩ := fma_stepM m g23 fr2 g01 (k := 6) (by norm_num) n23 (mr2.trans (by norm_num)) n01
  rw [h0, h1, h2, h3, cubM]
  refine ⟨gy, ?_⟩
  rw [mul_add, Real.sin_add]
  refine (cub_errM (Real.sin_sq_add_cos_sq _) hS hrb (η := 2 * η) (by positivity)
    two_η_le
    (c := fun i => val (ExecFloat.Binary.ofNatBits (TT.getD (4 * j + i) 0).toNat : Binary64))
    (fun i hi => (hT i hi).2) er2 e01 e23 ey).trans (le_of_eq (by ring))

/-- **The kernel** at `T = tan(π(j/128 + r))`, away from its poles and with `|T| ≤ 2^64`. -/
theorem ktanM_err (m : Mode) {i4 : BitVec 32} {j : ℕ} (hi4 : i4.toNat = 4 * j) (hj : j < 128) {r : Binary64}
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) {T c : ℝ}
    (hT : T = Real.tan (Real.pi * (j / 128 + val r)))
    (hc : c = Real.cos (Real.pi * (j / 128 + val r)))
    (hc0 : 1 / 2 ^ 180 ≤ |c|) (hT1 : |T| ≤ 2 ^ 62) :
    Fin64 (ktanM m i4 r) ∧
      |val (ktanM m i4 r) - T| ≤ 40 / 2 ^ 53 * |T| + 1 / 2 ^ 200 * ((1 + |T|) / |c|) := by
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
  obtain ⟨hm, hq⟩ := quot_errM (δ := 200 * η) hL0 (abs_pos.1 hcp) (by linarith only [hη0])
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
  change Fin64 (ktanM m i4 r) at hf
  change |val (ktanM m i4 r) - a / b| ≤ _ at he
  refine ⟨hf, ?_⟩
  rw [show (u : ℝ) = 1 / 2 ^ 53 by norm_num] at he
  have t := abs_sub_le (val (ktanM m i4 r)) (a / b) T
  linarith only [t, he, hq, hab, hηW, hW, hT0, hη]

end

/-! ## `_p0` -/

/-- `|sin(πj/64)|` is 0, that of the first row, or at least twice as much. -/
private theorem row_cases {j : ℕ} (hj : j < 128) : Real.sin (Real.pi * (j / 64)) = 0 ∨
    (0.04906 ≤ |Real.sin (Real.pi * (j / 64))| ∧ |Real.sin (Real.pi * (j / 64))| ≤ 0.04908) ∨
      0.098 ≤ |Real.sin (Real.pi * (j / 64))| := by
  obtain ⟨hk, hS, -⟩ := Mathri.Sin.crRefl_spec (i := 2 * j) (by omega)
  have hkk : (Mathri.Sin.crRefl (2 * j)).1 = 0 ∨ (Mathri.Sin.crRefl (2 * j)).1 = 2 ∨
      4 ≤ (Mathri.Sin.crRefl (2 * j)).1 := by
    unfold Mathri.Sin.crRefl; split_ifs <;> simp only <;> omega
  have hσ : (Mathri.Sin.crRefl (2 * j)).2.1 = 1 ∨ (Mathri.Sin.crRefl (2 * j)).2.1 = -1 := by
    unfold Mathri.Sin.crRefl; split_ifs <;> simp
  have hσa : |((Mathri.Sin.crRefl (2 * j)).2.1 : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  rw [show ((2 * j : ℕ) : ℝ) * Real.pi / 128 = Real.pi * (j / 64) by push_cast; ring] at hS
  rw [hS, abs_mul, hσa, one_mul]
  have cvt : ∀ {a b : ℕ} {q : ℝ}, a ≤ b → (a : ℝ) = q → q ≤ b := fun h e => e ▸ (by exact_mod_cast h)
  rcases hkk with h | h | h
  · left; rw [h]; simp
  · right; left
    rw [h]
    obtain ⟨l, u⟩ := Mathri.Sin.Row.sin_bounds (k := 2) (by norm_num)
    have b1 : 4906 * 2 ^ 80 ≤ Mathri.Sin.Row.sinLo.getD 2 0 * 100000 := by decide +kernel
    have b2 : Mathri.Sin.Row.sinHi.getD 2 0 * 100000 ≤ 4908 * 2 ^ 80 := by decide +kernel
    have b1' := (Nat.cast_le (α := ℝ)).2 b1
    have b2' := (Nat.cast_le (α := ℝ)).2 b2
    push_cast at b1' b2'
    rw [div_le_iff₀ (by positivity)] at l
    rw [le_div_iff₀ (by positivity)] at u
    have h0 : 0 ≤ Real.sin ((2 : ℕ) * Real.pi / 128) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      push_cast; linarith only [Real.pi_pos]
    rw [abs_of_nonneg h0]
    constructor <;> linarith only [l, u, b1', b2']
  · right; right
    have b : ∀ k < 65, 4 ≤ k → 98 * 2 ^ 80 ≤ Mathri.Sin.Row.sinLo.getD k 0 * 1000 := by decide +kernel
    have b' := (Nat.cast_le (α := ℝ)).2 (b _ (by omega) h)
    push_cast at b'
    refine le_trans ?_ ((Mathri.Sin.Row.sin_bounds (by omega)).1.trans (le_abs_self _))
    rw [le_div_iff₀ (by positivity)]
    linarith only [b']

private theorem ec_le {a : ℝ} : ((Mathri.Sin.Row.εc : ℚ) : ℝ) * |a| ≤ 1 / 2 ^ 52 * |a| :=
  mul_le_mul_of_nonneg_right (by norm_num [Mathri.Sin.Row.εc]) (abs_nonneg a)

/-- The columns of a row of the `sinpi` table. -/
private theorem col {i : BitVec 32} {j : ℕ} (hi : i.toNat = 8 * j) (hj : j < 128) :
    ∀ (b : BitVec 32) (n : ℕ), b.toNat = n → n < 8 → Fin64 (cf i b) ∧ |val (cf i b)| ≤ 2 ^ 10 ∧
      |val (cf i b) - Mathri.Sin.Row.coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) n| ≤
        1 / 2 ^ 52 * |Mathri.Sin.Row.coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) n| := by
  intro b n hb hn
  obtain ⟨f, e⟩ := (Mathri.Sin.Row.row_spec hj).2 n hn
  rw [Mathri.Sin.Row.cf_eq hi hb hj hn]
  replace e := e.trans ec_le
  refine ⟨f, ?_, e⟩
  have m := Mathri.Sin.Row.coef_le (Real.pi * (j / 64)) hn
  have := abs_le_of_sub e
  linarith only [this, m, abs_nonneg (Mathri.Sin.Row.coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) n)]

private theorem phi_le' {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 7) : |Real.pi * r| ≤ 0.0245437 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact (mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem pow24 {φ : ℝ} (h : |φ| ≤ 0.0245437) : |φ| ^ 2 ≤ 6.0240e-4 ∧ |φ| ^ 4 ≤ 3.6289e-7 := by
  have h0 := abs_nonneg φ
  exact ⟨(pow_le_pow_left₀ h0 h 2).trans (by norm_num), (pow_le_pow_left₀ h0 h 4).trans (by norm_num)⟩

/-- The cubic, with its error against `v = sin(π(j/64 + r))`. -/
private theorem k3M_err (m : Mode) {i : BitVec 32} {j : ℕ} (hi : i.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (fr : Fin64 r) (hr : |val r| ≤ 1 / 2 ^ 7) {S C v : ℝ} (hS : S = Real.sin (Real.pi * (j / 64)))
    (hC : C = Real.cos (Real.pi * (j / 64))) (hv : v = Real.sin (Real.pi * (j / 64 + val r))) :
    Fin64 (k3M m i r) ∧ |val (k3M m i r) - v| ≤ 1.51215e-8 * |S| + 3.025e-9 * |C * (Real.pi * val r)| + 1 / 2 ^ 190 ∧
      |S| ≤ 2.02 * |v| ∧ |C * (Real.pi * val r)| ≤ 1.02 * |v| := by
  obtain ⟨f0, m0, e0⟩ := col hi hj 0#32 0 rfl (by norm_num)
  obtain ⟨f1, m1, e1⟩ := col hi hj 1#32 1 rfl (by norm_num)
  obtain ⟨f2, m2, e2⟩ := col hi hj 2#32 2 rfl (by norm_num)
  obtain ⟨f3, m3, e3⟩ := col hi hj 3#32 3 rfl (by norm_num)
  simp only [Mathri.Sin.Row.coef] at e0 e1 e2 e3
  rw [← hS] at e0 e2; rw [← hC] at e1 e3
  have hr1 : |val r| ≤ 1 := hr.trans (by norm_num)
  obtain ⟨g2, er, b2⟩ := rm_mul m fr fr hr1 hr1 (by norm_num)
  obtain ⟨g01, e01, b01⟩ := rm_fma m f1 fr f0 m1 hr1 m0 (by norm_num)
  obtain ⟨g23, e23, b23⟩ := rm_fma m f3 fr f2 m3 hr1 m2 (by norm_num)
  obtain ⟨gy, ey, -⟩ := rm_fma m g23 g2 g01 b23 b2 b01 (by norm_num)
  have h1 : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact Real.sin_sq_add_cos_sq _
  have hφ := phi_le' hr
  have hS1 : |S| ≤ 1 := hS ▸ Real.abs_sin_le_one _
  have hC1 : |C| ≤ 1 := hC ▸ Real.abs_cos_le_one _
  have hB1 : |C * (Real.pi * val r)| ≤ 1 := by
    have := pm hC1 hφ; exact this.trans (by norm_num)
  have h := round3M (C := C) hr e0 e1 e2 e3 (weakM er) (weakM e01) (weakM e23) (weakM ey) hS1 hB1
  have ht := RowLow.trunc3 S C (Real.pi * val r)
  have ev : S * Real.cos (Real.pi * val r) + C * Real.sin (Real.pi * val r) = v := by
    rw [hv, mul_add, Real.sin_add, hS, hC]
  obtain ⟨p1, p2⟩ := Mathri.Sin.Row.parts_le h1 (hS ▸ (Mathri.Sin.Row.row_spec hj).1) (hφ.trans (by norm_num))
  rw [ev] at ht p1 p2
  refine ⟨gy, ?_, p1, p2⟩
  obtain ⟨-, q4⟩ := pow24 hφ
  have t1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q4 (by norm_num : (0 : ℝ) ≤ 24)) (abs_nonneg S)
  have t2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q4 (by norm_num : (0 : ℝ) ≤ 120))
    (abs_nonneg (C * (Real.pi * val r)))
  have t3 := abs_sub_le (val (k3M m i r)) (S + C * (Real.pi * val r) + (-(S * (Real.pi * val r) ^ 2 / 2) -
    C * (Real.pi * val r) * (Real.pi * val r) ^ 2 / 6)) v
  change |val (k3M m i r) - _| ≤ _ at h
  linarith only [h, ht, t1, t2, t3, abs_nonneg S, abs_nonneg (C * (Real.pi * val r))]

/-- **The cubic is within half an ulp of binary32.** -/
theorem k3M_acc (m : Mode) {i : BitVec 32} {j : ℕ} (hi : i.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (fr : Fin64 r) (hr : |val r| ≤ 1 / 2 ^ 7) {v : ℝ} (hv : v = Real.sin (Real.pi * (j / 64 + val r)))
    (hlo : 1 / 2 ^ 149 ≤ |v|) : Fin64 (k3M m i r) ∧ |val (k3M m i r) - v| ≤ F32.ulp v / 2 := by
  obtain ⟨gy, he, p1, p2⟩ := k3M_err m hi hj fr hr rfl rfl hv
  refine ⟨gy, he.trans ?_⟩
  have hf := abs_nonneg v
  have hu := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * ((j : ℝ) / 64))
  have hφ := phi_le' hr
  -- `|S| ≤ (|v| + |φ|)/cos φ`
  have hback : 0.9996 * |Real.sin (Real.pi * ((j : ℝ) / 64))| ≤ |v| + 0.0245437 := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi * val r)
    have q := (pow24 hφ).1
    rw [sq_abs] at q
    have e : Real.sin (Real.pi * (j / 64)) * Real.cos (Real.pi * val r) =
        v - Real.cos (Real.pi * (j / 64)) * Real.sin (Real.pi * val r) := by
      rw [hv, mul_add, Real.sin_add]; ring
    have b := pm (Real.abs_cos_le_one (Real.pi * ((j : ℝ) / 64))) ((Real.abs_sin_le_abs (x := Real.pi * val r)).trans hφ)
    have a := abs_sub v (Real.cos (Real.pi * (j / 64)) * Real.sin (Real.pi * val r))
    rw [← e, abs_mul, abs_of_nonneg (by linarith only [hc, q] : 0 ≤ Real.cos (Real.pi * val r))] at a
    have := mul_le_mul_of_nonneg_left (by linarith only [hc, q] : 0.9996 ≤ Real.cos (Real.pi * val r))
      (abs_nonneg (Real.sin (Real.pi * ((j : ℝ) / 64))))
    linarith only [a, b, this]
  rcases row_cases hj with h0 | ⟨h0, h0'⟩ | h0
  · rw [h0, abs_zero, mul_zero, zero_add]
    linarith only [p2, hu, hlo, hf]
  · -- the rows next to a zero: `|v| > 2^-6`
    have hv6 : (2 : ℝ) ^ (-6 : ℤ) ≤ |v| := by
      rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; linarith only [hback, h0]
    have hu6 := F32.ulp_ge_pow hv6
    rw [show (2 : ℝ) ^ ((-6 : ℤ) - 23) = 1 / 2 ^ 29 by norm_num] at hu6
    have b := pm (Real.abs_cos_le_one (Real.pi * ((j : ℝ) / 64))) hφ
    linarith only [b, hu6, h0']
  · linarith only [p2, hu, hlo, hback, h0, hf]

private theorem colT {i : BitVec 32} {j : ℕ} (hi : i.toNat = 4 * j) (hj : j < 128) :
    ∀ (b : BitVec 32) (a n : ℕ), b.toNat = 4 * a + n → a ≤ 64 → n < 2 → Fin64 (ct i b) ∧ |val (ct i b)| ≤ 5 ∧
      |val (ct i b) - Mathri.Tan.Row.coef (Real.sin (Real.pi * ((j + a : ℕ) / 128))) (Real.cos (Real.pi * ((j + a : ℕ) / 128))) n| ≤
        1 / 2 ^ 52 * |Mathri.Tan.Row.coef (Real.sin (Real.pi * ((j + a : ℕ) / 128))) (Real.cos (Real.pi * ((j + a : ℕ) / 128))) n| := by
  intro b a n hb ha hn
  obtain ⟨f, e⟩ := (Mathri.Tan.Row.row_spec (j := j + a) (by omega)).2 n (by omega)
  rw [Mathri.Tan.Row.ct_eq hi hb (k := 4 * (j + a) + n) (by ring) (by omega)]
  replace e := e.trans ec_le
  refine ⟨f, ?_, e⟩
  have m := Mathri.Tan.Row.coef_le (Real.pi * ((j + a : ℕ) / 128)) (i := n) (by omega)
  have := abs_le_of_sub e
  linarith only [this, m]

/-- **The quotient at `ρ` is within `2^-26`**, relatively, off the zeros and the poles. -/
theorem k0TM_acc (m : Mode) {i : BitVec 32} {j : ℕ} (hi : i.toNat = 4 * j) (hj : j < 128) {r : Binary64}
    (fr : Fin64 r) (hr : |val r| ≤ 1 / 256) {A v : ℝ} (hA : A = Real.pi * (j / 128 + val r))
    (hv : v = Real.tan A) (hs0 : 1 / 2 ^ 149 ≤ |Real.sin A|) (hc0 : 1 / 2 ^ 149 ≤ |Real.cos A|)
    (hhi : |v| ≤ 2 ^ 25) (hlo : 1 / 2 ^ 149 ≤ |v|) :
    Fin64 (k0TM m i r) ∧ |val (k0TM m i r) - v| ≤ 1 / 2 ^ 26 * |v| := by
  obtain ⟨f0, m0, e0⟩ := colT hi hj 0#32 0 0 rfl (by norm_num) (by norm_num)
  obtain ⟨f1, m1, e1⟩ := colT hi hj 1#32 0 1 rfl (by norm_num) (by norm_num)
  obtain ⟨g0, n0, h0⟩ := colT hi hj 256#32 64 0 rfl (by norm_num) (by norm_num)
  obtain ⟨g1, n1, h1⟩ := colT hi hj 257#32 64 1 rfl (by norm_num) (by norm_num)
  simp only [Mathri.Tan.Row.coef, add_zero] at e0 e1 h0 h1
  have hsn : Real.sin (Real.pi * (((j + 64 : ℕ) : ℝ) / 128)) = Real.cos (Real.pi * (j / 128)) := by
    rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring
  have hcn : Real.cos (Real.pi * (((j + 64 : ℕ) : ℝ) / 128)) = -Real.sin (Real.pi * (j / 128)) := by
    rw [← Real.cos_add_pi_div_two]; congr 1; push_cast; ring
  rw [hsn] at h0; rw [hcn] at h1
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sin (Real.pi * ((j : ℝ) / 128)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos (Real.pi * ((j : ℝ) / 128)) := ⟨_, rfl⟩
  have hSj := (Mathri.Tan.Row.row_spec (j := j) (by omega)).1
  have hSk := (Mathri.Tan.Row.row_spec (j := j + 64) (by omega)).1
  rw [hsn] at hSk
  rw [← hS] at e0 h1 hSj; rw [← hC] at e1 h0 hSk
  -- `ρ`
  obtain ⟨fK, vK⟩ := of_decodes (w := 0x400a51a6625307d3) (q := 7408124450506707 / 2 ^ 51) (by decide +kernel)
  have hK : |val (ExecFloat.Binary.ofNatBits 0x400a51a6625307d3 : Binary64) - Real.pi ^ 2 / 3| ≤ 1 / 10 ^ 13 := by
    have p1 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
    have p2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
    rw [vK, abs_le]; norm_num at p1 p2 ⊢
    constructor <;> linarith only [p1, p2]
  have hK4 : |val (ExecFloat.Binary.ofNatBits 0x400a51a6625307d3 : Binary64)| ≤ 4 := by rw [vK]; norm_num
  have hr1 : |val r| ≤ 1 := hr.trans (by norm_num)
  obtain ⟨gk, ek, bk⟩ := rm_mul m fr fK hr1 hK4 (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rm_mul m fr fr hr1 hr1 (by norm_num)
  obtain ⟨gy, ey, by'⟩ := rm_fma m gk g2 fr bk b2 hr1 (by norm_num)
  change Fin64 (rhoM m r) at gy
  change |val (rhoM m r) - _| ≤ _ at ey
  change |val (rhoM m r)| ≤ _ at by'
  obtain ⟨φ, hφd⟩ : ∃ φ, φ = Real.pi * val r := ⟨_, rfl⟩
  obtain ⟨hW, hρ⟩ := rho_realM hr hφd hK (weakM ek) (weakM e2) (weakM ey)
  obtain ⟨gn, en, bn⟩ := rm_fma m f1 gy f0 m1 by' m0 (by norm_num)
  obtain ⟨gd, ed, bd⟩ := rm_fma m g1 gy g0 n1 by' n0 (by norm_num)
  have h2 : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact Real.sin_sq_add_cos_sq _
  have hφ : |φ| ≤ 122719 / 10000000 := by
    rw [hφd, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have rn := round1M (C := C) e0 e1 (weakM en)
  have rd := round1M (S := C) (C := -S) h0 h1 (weakM ed)
  obtain ⟨w, hw⟩ : ∃ w, w = Real.pi * val (rhoM m r) := ⟨_, rfl⟩
  rw [← hw] at rn rd hW
  have hwφ : |w| ≤ 1001 / 1000 * |φ| + 1 / 2 ^ 193 := by
    rw [hw, hφd, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hρ Real.pi_pos.le; linarith only [this, Real.pi_lt_d6]
  have part : ∀ {D : ℝ}, |D| ≤ 1 → |D * w| ≤ 1001 / 1000 * |D * φ| + 1 / 2 ^ 193 := by
    intro D hD
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left hwφ (abs_nonneg D); linarith only [this, hD]
  have hS1 : |S| ≤ 1 := hS ▸ Real.abs_sin_le_one _
  have hC1 : |C| ≤ 1 := hC ▸ Real.abs_cos_le_one _
  have es : Real.sin A = S * Real.cos φ + C * Real.sin φ := by
    rw [hA, mul_add, Real.sin_add, hS, hC, hφd]
  have ec : Real.cos A = C * Real.cos φ - S * Real.sin φ := by
    rw [hA, mul_add, Real.cos_add, hS, hC, hφd]
  obtain ⟨p1, p2⟩ := Mathri.Sin.Row.parts_le' h2 (hSj.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  obtain ⟨q1, q2⟩ := Mathri.Sin.Row.parts_le' (S := C) (C := -S) (by linarith only [h2])
    (hSk.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  rw [← es] at p1 p2
  rw [show C * Real.cos φ + -S * Real.sin φ = Real.cos A by rw [ec]; ring] at q1 q2
  obtain ⟨hm, -, -, -, -⟩ := Mathri.Tan.tq_cell (j : ℤ) (X := A) (r := φ) (s := Real.sin A) (c := Real.cos A)
    (by
      rw [hφd, abs_mul, abs_of_pos Real.pi_pos]
      have := mul_le_mul_of_nonneg_left hr Real.pi_pos.le; linarith only [this, Real.pi_pos]) rfl rfl
    (by rw [hA, hφd]; congr 1; push_cast; ring) (by rw [hA, hφd]; congr 1; push_cast; ring) rfl rfl
  have hcp : 0 < |Real.cos A| := lt_of_lt_of_le (by norm_num) hc0
  -- one of the two is at least `1/2`
  have hP : 1 / 2 ^ 150 ≤ |Real.sin A| * |Real.cos A| := by
    have h3 := Real.sin_sq_add_cos_sq A
    rw [← sq_abs (Real.sin A), ← sq_abs (Real.cos A)] at h3
    have hh : 1 / 2 ≤ |Real.sin A| ∨ 1 / 2 ≤ |Real.cos A| := by
      by_contra hc
      push Not at hc
      have a1 := mul_self_le_mul_self (abs_nonneg _) hc.1.le
      have a2 := mul_self_le_mul_self (abs_nonneg _) hc.2.le
      rw [sq, sq] at h3; linarith only [h3, a1, a2]
    rcases hh with hh | hh
    · have := mul_le_mul hh hc0 (by norm_num) (abs_nonneg _); norm_num at this ⊢; linarith only [this]
    · have := mul_le_mul hs0 hh (by norm_num) (abs_nonneg _); norm_num at this ⊢; linarith only [this]
  have pS := part hC1
  have pC := part (D := -S) (by rwa [abs_neg])
  obtain ⟨hd0, hq⟩ := RowLow.quotW (β := 5 / 10 ^ 9) h2 es ec (by norm_num)
    (hW.trans (by linarith only [hm, hP])) (Real.abs_sin_le_one _) hcp
    (rn.trans (by linarith only [p1, p2, pS, hs0]))
    (by
      rw [show C - S * w = C + -S * w by ring]
      exact rd.trans (by linarith only [q1, q2, pC, hc0]))
  rw [← Real.tan_eq_sin_div_cos, ← hv] at hq
  have hv0 := abs_nonneg v
  have hq' := hq.trans (mul_le_mul_of_nonneg_right
    (by norm_num : (10002 / 10000 * (5 / 10 ^ 9 + 1 / 2 ^ 47) : ℝ) ≤ 6 / 10 ^ 9) hv0)
  have bq : |val (fma64M m (ct i 1#32) (rhoM m r) (ct i 0#32)) /
      val (fma64M m (ct i 257#32) (rhoM m r) (ct i 256#32))| ≤ 101 / 100 * |v| := by
    have := abs_le_of_sub hq'; linarith only [this, hv0]
  obtain ⟨fq, e⟩ := divM_err m gn gd hd0 (bq.trans (by
    have : (101 / 100 : ℝ) * 2 ^ 25 ≤ 2 ^ (1023 : ℤ) := by
      refine (by norm_num : (101 / 100 : ℝ) * 2 ^ 25 ≤ 2 ^ (30 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hhi (by norm_num)).trans this))
  replace e := weakM e
  change Fin64 (k0TM m i r) at fq
  change |val (k0TM m i r) - _| ≤ _ at e
  refine ⟨fq, ?_⟩
  have t := abs_sub_le (val (k0TM m i r)) (val (fma64M m (ct i 1#32) (rhoM m r) (ct i 0#32)) /
    val (fma64M m (ct i 257#32) (rhoM m r) (ct i 256#32))) v
  linarith only [t, e, hq', bq, hlo, hv0]

end Mathri.Pi.AnyRow
