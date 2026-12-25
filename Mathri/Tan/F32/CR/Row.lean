/-
The row kernel of `tanf` and `tanpif` in round-to-nearest: `tan(π(j/128 + r))`, `|r| ≤ 2^-8`, as the
quotient of the cubics of the rows `j` and `j + 64` (`Mathri.Tan.Row.cub_err`):

    r2  = r·r
    num = fma(fma(c3, r, c2), r2, fma(c1, r, c0))      -- row j
    den = the same with the row j + 64
    num / den

The division is the only one, and the kernel needs no octant and no sign. The table is checked by the
kernel against integer enclosures of `sin(kπ/128)` and `π` (`tt_ok`); the value is within
`22.1·2^-53` of the tangent, relative (`ktan_err`).
-/
module

public import Mathri.Tan.F32.CR.RowData
public import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.Sin.F32.CR.RowEnt
import Mathri.Sin.F32.CR.RowKernel
import Mathri.Sin.F32.CR.Table
import Mathri.Tan.F32.CR.RowKernel

@[expose] public section

namespace Mathri.Tan.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin (crRefl crRefl_spec cos_refl)
open Mathri.Sin.Row (εc sinLo sinHi piLo piHi entOK entOK_spec sin_bounds pi_bounds allOK allOK_spec
  fma_step mul_step)

/-! ## The program -/

/-- The entry `i` past `a`. -/
def ct (a i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (TT.getD ((a + i).toNat % TT.length) 0).toNat

/-- `c0 + c1·r + c2·r² + c3·r³`. -/
def cub (c0 c1 c2 c3 r r2 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.fma c3 r c2) r2 (ExecFloat.Binary.fma c1 r c0)

/-- The kernel at the row that starts at the entry `i4`. -/
def ktan (i4 : BitVec 32) (r : Binary64) : Binary64 :=
  let r2 := r * r
  cub (ct i4 0#32) (ct i4 1#32) (ct i4 2#32) (ct i4 3#32) r r2 /
    cub (ct i4 256#32) (ct i4 257#32) (ct i4 258#32) (ct i4 259#32) r r2

/-- The entry `i` past `a`. -/
def ctIR {Γ : List Ty} (a : Exp Γ .u32) (i : BitVec 32) : Exp Γ .f64 :=
  .ofBits64 (.table "" TT (.iadd a (.word i)))

/-- The kernel, with the row's first entry at variable 0 and `r` at variable 1. -/
def ktanIR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "tan(pi*(j/128 + r)) = num/den: the sine of rows j and j + 64 (the cosine) as") <|
  .note (.rem "cubics c0 + c1*r + c2*r^2 + c3*r^3. One division, no octant or sign handling.") <|
  .let_ "r2" (.mul64 (v# 1) (v# 1))
  (.let_ "n01" (.fma64 (ctIR (v# 1) 1#32) (v# 2) (ctIR (v# 1) 0#32))
  (.let_ "n23" (.fma64 (ctIR (v# 2) 3#32) (v# 3) (ctIR (v# 2) 2#32))
  (.let_ "d01" (.fma64 (ctIR (v# 3) 257#32) (v# 4) (ctIR (v# 3) 256#32))
  (.let_ "d23" (.fma64 (ctIR (v# 4) 259#32) (v# 5) (ctIR (v# 4) 258#32))
  (.let_ "num" (.fma64 (v# 2) (v# 4) (v# 3))
  (.let_ "den" (.fma64 (v# 1) (v# 5) (v# 2))
    (.div64 (v# 1) (v# 0))))))))

theorem ktanIR_eval {Γ : List Ty} (pool : Nat → Binary32) (i4 : BitVec 32) (r : Binary64)
    (ρ : Env Γ) : ktanIR.evalP pool (.cons i4 (.cons r ρ)) = ktan i4 r := rfl

/-! ## The table -/

/-- Bounds of the magnitude of the coefficient `i`'s factor, in units of `2^-100`. -/
private def facLo (i : ℕ) : ℕ := if i = 0 then 2 ^ 100 else if i = 1 then piLo.getD 1 0 else if i = 2 then dN else bN
private def facHi (i : ℕ) : ℕ := if i = 0 then 2 ^ 100 else if i = 1 then piHi.getD 1 0 else if i = 2 then dN else bN

/-- The magnitude of the coefficient `i`'s factor. -/
private noncomputable def fac (i : ℕ) : ℝ :=
  if i = 0 then 1 else if i = 1 then Real.pi else if i = 2 then (dN : ℝ) / 2 ^ 100 else (bN : ℝ) / 2 ^ 100

private theorem fac_bounds {i : ℕ} (hi : i < 4) :
    (facLo i : ℝ) / 2 ^ 100 ≤ fac i ∧ fac i ≤ (facHi i : ℝ) / 2 ^ 100 := by
  have h := pi_bounds (i := 1) (by norm_num)
  rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
  interval_cases i
  · constructor <;> norm_num [facLo, facHi, fac]
  · exact h
  · exact ⟨le_refl ((dN : ℝ) / 2 ^ 100), le_refl _⟩
  · exact ⟨le_refl ((bN : ℝ) / 2 ^ 100), le_refl _⟩

/-- The entry `n = 4j + i` of the table. -/
private def idxOK (w n : ℕ) : Bool :=
  let r := crRefl (n / 4)
  if n % 4 % 2 = 0 then
    entOK w ((n % 4 / 2 == 1) ^^ (r.2.1 == -1)) (facLo (n % 4)) (facHi (n % 4)) r.1
  else entOK w ((n % 4 / 2 == 1) ^^ (r.2.2 == -1)) (facLo (n % 4)) (facHi (n % 4)) (64 - r.1)

private theorem tt_len : TT.length = 1024 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tt_ok : allOK idxOK TT 0 = true := by decide +kernel

private theorem coef_eq (S C : ℝ) {i : ℕ} (hi : i < 4) :
    coef S C i = (if (i / 2 == 1) = true then -1 else 1 : ℝ) *
      (fac i * if i % 2 = 0 then S else C) := by
  interval_cases i <;> simp [coef, fac, dR, bR]

/-- **The table**: every coefficient, and the least nonzero `|sin(πj/128)|`. -/
private theorem row_spec {j : ℕ} (hj : j < 192) :
    (Real.sin (Real.pi * (j / 128)) = 0 ∨ 0.02453 ≤ |Real.sin (Real.pi * (j / 128))|) ∧
    ∀ i < 4, Fin64 (ExecFloat.Binary.ofNatBits (TT.getD (4 * j + i) 0).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (TT.getD (4 * j + i) 0).toNat : Binary64) -
        coef (Real.sin (Real.pi * (j / 128))) (Real.cos (Real.pi * (j / 128))) i| ≤
      εc * |coef (Real.sin (Real.pi * (j / 128))) (Real.cos (Real.pi * (j / 128))) i| := by
  obtain ⟨hk, hS, hC⟩ := crRefl_spec (i := j) (by omega)
  have hσ : (crRefl j).2.1 = 1 ∨ (crRefl j).2.1 = -1 := by
    unfold crRefl; split_ifs <;> simp
  have hτ : (crRefl j).2.2 = 1 ∨ (crRefl j).2.2 = -1 := by
    unfold crRefl; split_ifs <;> simp
  rw [cos_refl hk] at hC
  rw [show (j : ℝ) * Real.pi / 128 = Real.pi * (j / 128) by ring] at hS hC
  have sgn : ∀ {ρ : ℤ} (b : Bool), ρ = 1 ∨ ρ = -1 →
      (if (b ^^ (ρ == -1)) = true then -1 else 1 : ℝ) = (if b = true then -1 else 1) * ρ := by
    rintro ρ (_ | _) (rfl | rfl) <;> norm_num
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (crRefl j).1 with h0 | h0
    · left; rw [hS, h0]; simp
    · right
      have hσa : |((crRefl j).2.1 : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
      rw [hS, abs_mul, hσa, one_mul]
      have b : ∀ k < 65, 1 ≤ k → 2453 * 2 ^ 80 ≤ sinLo.getD k 0 * 100000 := by decide +kernel
      have b' := (Nat.cast_le (α := ℝ)).2 (b _ (by omega) h0)
      push_cast at b'
      refine le_trans ?_ ((sin_bounds (by omega)).1.trans (le_abs_self _))
      rw [le_div_iff₀ (by positivity)]
      linarith only [b']
  · intro i hi
    obtain ⟨p1, p2⟩ := fac_bounds hi
    have g := allOK_spec tt_ok (i := 4 * j + i) (by rw [tt_len]; omega)
    rw [zero_add] at g
    simp only [idxOK, (by omega : (4 * j + i) / 4 = j), (by omega : (4 * j + i) % 4 = i)] at g
    rw [coef_eq _ _ hi]
    split_ifs at g with hp
    · have g := entOK_spec (TT.getD (4 * j + i) 0).isLt (by omega) p1 p2 g
      rw [sgn _ hσ, mul_assoc, mul_left_comm (((crRefl j).2.1 : ℤ) : ℝ), ← hS] at g
      simp only [hp, ↓reduceIte]
      exact g
    · have g := entOK_spec (TT.getD (4 * j + i) 0).isLt (by omega) p1 p2 g
      rw [sgn _ hτ, mul_assoc, mul_left_comm (((crRefl j).2.2 : ℤ) : ℝ), ← hC] at g
      simp only [hp, ↓reduceIte]
      exact g

/-! ## The kernel -/

private theorem ct_eq {i4 i : BitVec 32} {j k n : ℕ} (hi4 : i4.toNat = 4 * j) (hi : i.toNat = n)
    (hn : 4 * j + n = k) (hk : k < 1024) :
    ct i4 i = ExecFloat.Binary.ofNatBits (TT.getD k 0).toNat := by
  rw [ct, tt_len, BitVec.toNat_add, hi4, hi, hn, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt hk]

private theorem coef_le (x : ℝ) {i : ℕ} (hi : i < 4) : |coef (Real.sin x) (Real.cos x) i| ≤ 4 := by
  have h1 := Real.abs_sin_le_one x
  have h2 := Real.abs_cos_le_one x
  have key : ∀ {a b : ℝ}, |a| ≤ 4 → |b| ≤ 1 → |a * b| ≤ 4 := fun ha hb => by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  interval_cases i
  · exact h1.trans (by norm_num)
  · exact key (by rw [abs_of_pos Real.pi_pos]; linarith only [Real.pi_lt_d2]) h2
  · exact key (dR_abs.trans (by norm_num)) h1
  · exact key (bR_abs.trans (by norm_num)) h2

/-- One cubic. -/
private theorem cub_spec {j : ℕ} (hj : j < 192) {c0 c1 c2 c3 r : Binary64}
    (h0 : c0 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 0) 0).toNat)
    (h1 : c1 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 1) 0).toNat)
    (h2 : c2 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 2) 0).toNat)
    (h3 : c3 = ExecFloat.Binary.ofNatBits (TT.getD (4 * j + 3) 0).toNat)
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) :
    Fin64 (cub c0 c1 c2 c3 r (r * r)) ∧
      |val (cub c0 c1 c2 c3 r (r * r)) - lam (val r) * Real.sin (Real.pi * (j / 128 + val r))| ≤
        7 / 2 ^ 53 * |Real.sin (Real.pi * (j / 128 + val r))| + 100 * η := by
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
  obtain ⟨fr2, mr2, er2⟩ := mul_step hr hr hr1 hr1
  have m0 := hc 0 (by norm_num)
  have m1 := hc 1 (by norm_num)
  have m2 := hc 2 (by norm_num)
  have m3 := hc 3 (by norm_num)
  have f0 := (hT 0 (by norm_num)).1
  have f1 := (hT 1 (by norm_num)).1
  have f2 := (hT 2 (by norm_num)).1
  have f3 := (hT 3 (by norm_num)).1
  obtain ⟨g01, n01, e01⟩ := fma_step f1 hr f0 (k := 3) (by norm_num) m1 hr1' m0
  obtain ⟨g23, n23, e23⟩ := fma_step f3 hr f2 (k := 3) (by norm_num) m3 hr1' m2
  obtain ⟨gy, -, ey⟩ := fma_step g23 fr2 g01 (k := 5) (by norm_num) n23 (mr2.trans (by norm_num)) n01
  rw [h0, h1, h2, h3, cub]
  refine ⟨gy, ?_⟩
  rw [mul_add, Real.sin_add]
  exact cub_err (Real.sin_sq_add_cos_sq _) hS hrb (by positivity)
    (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    (c := fun i => val (ExecFloat.Binary.ofNatBits (TT.getD (4 * j + i) 0).toNat : Binary64))
    (fun i hi => (hT i hi).2) er2 e01 e23 ey

/-- `π|r|` against the sine and the cosine. -/
theorem phi_le_sin {j : ℕ} (hj : j < 192) {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) :
    Real.pi * |r| ≤ 2 * |Real.sin (Real.pi * (j / 128 + r))| := by
  obtain ⟨hS, -⟩ := row_spec hj
  have hφ : |Real.pi * r| ≤ 0.012321 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * (j / 128))
  obtain ⟨p1, p2⟩ := Mathri.Sin.Row.parts_le' h1
    (hS.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  rw [mul_add, Real.sin_add]
  rw [abs_mul, abs_of_pos Real.pi_pos] at hφ
  rcases hS with h0 | h0
  · rw [h0] at h1 p2 ⊢
    have hC : |Real.cos (Real.pi * (j / 128))| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith only [h1]
    rw [abs_mul, hC, abs_mul, abs_of_pos Real.pi_pos] at p2
    linarith only [p2, abs_nonneg (0 * Real.cos (Real.pi * r) +
      Real.cos (Real.pi * (j / 128)) * Real.sin (Real.pi * r))]
  · linarith only [p1, h0, hφ]

/-- `tan(π·)` and `|cos(π·)|` have period 1. -/
theorem tan_shift {A B : ℝ} {t : ℤ} (h : A = B - t) :
    Real.tan (Real.pi * A) = Real.tan (Real.pi * B) ∧
      |Real.cos (Real.pi * A)| = |Real.cos (Real.pi * B)| := by
  rw [h, show Real.pi * (B - t) = Real.pi * B - t * Real.pi by ring]
  refine ⟨Real.tan_sub_int_mul_pi _ _, ?_⟩
  rw [Real.cos_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- The row `j + 64` is the cosine. -/
theorem sin_row64 (j : ℕ) (r : ℝ) :
    Real.sin (Real.pi * (((j + 64 : ℕ) : ℝ) / 128 + r)) = Real.cos (Real.pi * (j / 128 + r)) := by
  rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring

/-- **The kernel** at `T = tan(π(j/128 + r))`, away from its poles and with `|T| ≤ 2^64`. -/
theorem ktan_err {i4 : BitVec 32} {j : ℕ} (hi4 : i4.toNat = 4 * j) (hj : j < 128) {r : Binary64}
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) {T c : ℝ}
    (hT : T = Real.tan (Real.pi * (j / 128 + val r)))
    (hc : c = Real.cos (Real.pi * (j / 128 + val r)))
    (hc0 : 1 / 2 ^ 180 ≤ |c|) (hT1 : |T| ≤ 2 ^ 62) :
    Fin64 (ktan i4 r) ∧
      |val (ktan i4 r) - T| ≤ 22.1 / 2 ^ 53 * |T| + 1 / 2 ^ 200 * ((1 + |T|) / |c|) := by
  obtain ⟨fn, en⟩ := cub_spec (by omega : j < 192)
    (ct_eq hi4 (i := 0#32) rfl rfl (by omega)) (ct_eq hi4 (i := 1#32) rfl rfl (by omega))
    (ct_eq hi4 (i := 2#32) rfl rfl (by omega)) (ct_eq hi4 (i := 3#32) rfl rfl (by omega)) hr hrb
  obtain ⟨fm, em⟩ := cub_spec (by omega : j + 64 < 192)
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
  obtain ⟨hm, hq⟩ := quot_err (δ := 100 * η) hL0 (abs_pos.1 hcp) (by linarith only [hη0])
    (by linarith only [hη, hc0]) (en.trans (by linarith only [hs0])) (em.trans (by linarith only [hcp]))
  rw [← hTq] at hq
  have hm0 : val (cub (ct i4 256#32) (ct i4 257#32) (ct i4 258#32) (ct i4 259#32) r (r * r)) ≠ 0 :=
    abs_pos.1 (by linarith only [hm, hcp])
  have hT0 := abs_nonneg T
  have hW : 1 + |T| ≤ (1 + |T|) / |c| := by
    rw [le_div_iff₀ hcp]; exact mul_le_of_le_one_right (by positivity) hc1
  have hWs : (1 + |T|) / |c| ≤ 2 ^ 243 := by
    rw [div_le_iff₀ hcp]; linarith only [hT1, hc0]
  have hq' : 1.1 * (100 * η * (1 + |T|) / |c|) = 110 * η * ((1 + |T|) / |c|) := by ring
  rw [hq'] at hq
  generalize (1 + |T|) / |c| = W at *
  have hηW := mul_le_mul_of_nonneg_right hη (by linarith only [hW, hT0] : 0 ≤ W)
  generalize ha : val (cub (ct i4 0#32) (ct i4 1#32) (ct i4 2#32) (ct i4 3#32) r (r * r)) = a at *
  generalize hb : val (cub (ct i4 256#32) (ct i4 257#32) (ct i4 258#32) (ct i4 259#32) r (r * r)) = b at *
  have hab := abs_sub_abs_le_abs_sub (a / b) T
  have hsz : |a / b| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (100 : ℤ) ≤ 1023))
    rw [show (2 : ℝ) ^ (100 : ℤ) = 2 ^ 100 by norm_num]
    linarith only [hab, hq, hηW, hWs, hT1, hT0]
  have hf := div_fin fn fm (by rw [hb]; exact hm0) (by rw [ha, hb]; exact hsz)
  have hv := div_val fm hf
  rw [ha, hb] at hv
  refine ⟨hf, ?_⟩
  have he : |val (ktan i4 r) - a / b| ≤ u * |a / b| + η := by
    rw [show val (ktan i4 r) = _ from hv]; exact roundAt_err _
  rw [show (u : ℝ) = 1 / 2 ^ 53 by norm_num] at he
  have t := abs_sub_le (val (ktan i4 r)) (a / b) T
  linarith only [t, he, hq, hab, hηW, hW, hT0, hη]

end Mathri.Tan.Row
