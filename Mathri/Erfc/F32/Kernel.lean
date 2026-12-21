/-
The binary32 `erfc` kernel in any rounding mode (`Mathri.Erfc.erfcValM` on the words of
`Mathri.Erf.F32.Data`, `Mathri.Erfc.F32.Data` and `exp`'s table `T512`): for a finite nonzero
binary32 `-0x1.f64p1 < x < 10.0625`, within `2^-49·erfc x` of `erfc x` (`val_spec`).

* `0 < x < 7/16`: `1 - K(x)`, with `erff`'s kernel `K` within `2^-50·erf x` of `erf x`
  (`Mathri.Erf.ker_spec`), and `erf x < 1/2 < erfc x`;
* `7/16 ≤ x < 10.0625`: `E·P`, with `X = -(x·x)` exact, `E` within `5·2^-54·e^X` of `e^X`
  (`Mathri.Exp.expE_spec`), `P` the cell's polynomial within `2^-50·erfcx x` of `erfcx x`
  (`Mathri.Erfc.XCell.ok_spec`), and `erfc x = e^(-x²)·erfcx x`;
* `-0x1.f64p1 < x < 0`: `1 + K(|x|)`, and `erfc x = 1 + erf |x|`.
-/
module

public import Mathri.Erfc.F32.Cert
public import Mathri.Erf.F32.Kernel
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.F64.Mode
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.Real.Erfcx
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM)
open Mathri.Erf (dq erfIdx erfTab erfA erfKerM erfKerG erfIdx_toNat div_bracket val16 erfB)
open Mathri.Erfc.F32.Data (cells words)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## The cells -/

/-- The cell `i < 154`: its words in the tables, its center and its check. -/
private theorem cell_at {i : ℕ} (hi : i < 154) :
    (words.T.map fun T => erfTab T (BitVec.ofNat 32 i)) = (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).ws ∧
      erfTab words.C (BitVec.ofNat 32 i) = (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).c ∧
      dq (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).c = (2 * i + 15) / 32 ∧
      (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).ok = true := by
  have hm : i ∈ List.range 154 := List.mem_range.2 hi
  have t := List.all_eq_true.1 F32.Cert.tables i hm
  have l := List.all_eq_true.1 F32.Cert.layout i hm
  have o := List.all_eq_true.1 F32.Cert.cells_ok i hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t l
  exact ⟨t.1, t.2, l.1, o⟩

set_option maxHeartbeats 1000000 in
/-- **The cells in any mode**: `P(x - c)` within `2^-50·erfcx x` of `erfcx x`, at least `1/64`, for
any Horner scheme `HM` with the promise `HornerErr`. -/
theorem cells_specG {HM : Mode → Binary64 → List Nat → Binary64} (hHM : Erf.HornerErr HM)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : 0x3ee00000 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wTiny) :
    Fin64 (HM m (sub64M m (extM m x) (f64w (erfTab words.C
        (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))) (words.T.map fun T => erfTab T
        (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) ∧
      |val (HM m (sub64M m (extM m x) (f64w (erfTab words.C
        (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))) (words.T.map fun T => erfTab T
        (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) -
        erfcx (F32.val x)| ≤ erfcxB * erfcx (F32.val x) ∧ 1 / 64 ≤ erfcx (F32.val x) := by
  set a := F32.val x with had
  set w := ExecFloat.Binary.toNatBits x with hwd
  unfold wTiny at hhi
  have hw31 : w < 2 ^ 31 := by omega
  have hE1 : 125 ≤ w / 2 ^ 23 := by omega
  have hE2 : w / 2 ^ 23 ≤ 130 := by omega
  set M := w % 2 ^ 23 + 2 ^ 23 with hMd
  set s := 146 - w / 2 ^ 23 with hsd
  set q := M / 2 ^ s with hqd
  have h16 := val16 hx hw31 (by omega) (by omega)
  rw [← hwd, ← hMd, ← hsd] at h16
  obtain ⟨b1, b2⟩ := div_bracket M s
  rw [← hqd, ← h16] at b1 b2
  -- 7/16 ≤ a < 161/16
  have hc1 := F32.word_cmp32 hx (c := 0x3ee00000) (by norm_num)
  have hc2 := F32.word_cmp32 hx (c := 0x41210000) (by norm_num)
  have hv1 : F32.wordAbs32 0x3ee00000 = 7 / 16 := by unfold F32.wordAbs32; norm_num
  have hv2 : F32.wordAbs32 0x41210000 = 161 / 16 := by unfold F32.wordAbs32; norm_num
  rw [hv1] at hc1; rw [hv2] at hc2
  have hmod : w % 2 ^ 31 = w := Nat.mod_eq_of_lt hw31
  rw [← hwd, hmod, abs_of_pos hp] at hc1 hc2
  have ha1 : 7 / 16 ≤ a := by
    rcases Nat.lt_or_ge 0x3ee00000 w with h | h
    · exact (hc1.2.2 h).le
    · exact (hc1.2.1 (by omega)).ge
  have ha2 : a < 161 / 16 := hc2.1 hhi
  have hq7 : 7 ≤ q := by
    have : (6 : ℝ) < q := by linarith only [b2, ha1]
    exact_mod_cast this
  have hq160 : q ≤ 160 := by
    have : (q : ℝ) < 161 := by linarith only [b1, ha2]
    have h' : q < 161 := by exact_mod_cast this
    omega
  -- the index
  have hidx : erfIdx (BitVec.ofNat 32 w) = BitVec.ofNat 32 (q - 7) := by
    apply BitVec.eq_of_toNat_eq
    have hq' : (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) = q := rfl
    rw [erfIdx_toNat w hw31 (by omega) (by omega) hq7, BitVec.toNat_ofNat]
    omega
  rw [hidx]
  obtain ⟨hws, hcw, hcq, hok⟩ := cell_at (i := q - 7) (by omega)
  rw [hws, hcw]
  set e := cells.getD (q - 7) ⟨0, [], 0, 0, 0, 0⟩ with hed
  -- the center
  have hok' := hok
  unfold XCell.ok at hok'
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨cf, cv⟩ := of_decodes (Erf.decodes_dq hok'.1.1.1.1.1.1.1.1.1)
  have hcv : val (f64w e.c) = (2 * q + 1) / 32 := by
    rw [cv, hcq]; push_cast [Nat.cast_sub hq7]; ring
  -- h = a - c, exactly
  have hh : |a - (2 * q + 1) / 32| ≤ 1 / 32 := by
    rw [abs_le]; constructor <;> linarith only [b1, b2]
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-2) (by
    rw [abs_of_pos hp]; have : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [this]; linarith only [ha1])
  have hn' : a = n * 2 ^ (-25 : ℤ) := by rw [had, hn]; norm_num
  have hk : a - (2 * q + 1) / 32 = ((n - (2 * q + 1) * 2 ^ 20 : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
    rw [hn']; push_cast; ring
  have hkb : |n - (2 * (q : ℤ) + 1) * 2 ^ 20| < 2 ^ 53 := by
    have h1 : |((n - (2 * q + 1) * 2 ^ 20 : ℤ) : ℝ)| * 2 ^ (-25 : ℤ) ≤ 1 / 32 := by
      rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-25 : ℤ)), ← abs_mul, ← hk]; exact hh
    have h2 : |((n - (2 * q + 1) * 2 ^ 20 : ℤ) : ℝ)| ≤ 2 ^ 20 := by
      have : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
      rw [this] at h1
      have := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2 ^ 25)
      field_simp at this ⊢; linarith only [this]
    have h3 : ((|n - (2 * q + 1) * 2 ^ 20| : ℤ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h2
    have h4 : |n - (2 * (q : ℤ) + 1) * 2 ^ 20| ≤ 2 ^ 20 := by exact_mod_cast h3
    omega
  obtain ⟨zf, zv⟩ := extM_spec m hx
  obtain ⟨hf, hv⟩ := subM_exact (m := m) zf cf (by rw [zv, hcv]; exact hh.trans (by norm_num))
    (by rw [zv, hcv, hk]; exact onGrid_of_int _ _ hkb (by norm_num))
  rw [zv, hcv] at hv
  have hhv : |val (sub64M m (extM m x) (f64w e.c))| ≤ 1 / 32 := by
    show |val (ExecFloat.Binary.sub (extM m x) (f64w e.c) m)| ≤ 1 / 32
    rw [hv]; exact hh
  obtain ⟨rf, re, r64⟩ := XCell.ok_specG hHM hok m hf hhv
  have hca : dq e.c + val (sub64M m (extM m x) (f64w e.c)) = a := by
    show dq e.c + val (ExecFloat.Binary.sub (extM m x) (f64w e.c) m) = a
    rw [hv, hcq]; push_cast [Nat.cast_sub hq7]; ring
  rw [hca] at re r64
  exact ⟨rf, re, r64⟩

/-- **The cells in any mode**: `P(x - c)` within `2^-50·erfcx x` of `erfcx x`, at least `1/64`. -/
theorem cells_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : 0x3ee00000 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wTiny) :
    Fin64 (erfcTabM m words (extM m x) (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |val (erfcTabM m words (extM m x) (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) -
        erfcx (F32.val x)| ≤ erfcxB * erfcx (F32.val x) ∧ 1 / 64 ≤ erfcx (F32.val x) :=
  cells_specG Erf.hornerM_HornerErr m hx hp hlo hhi

/-! ## `e^(-x²)·erfcx x` -/

/-- The three errors of `E·P`, on reals. -/
private theorem prod_real {V X E P y : ℝ} (hV : (2 : ℝ) ^ (-1002 : ℤ) ≤ V) (hX : 1 / 64 ≤ X)
    (hE : |E - V| ≤ 5 / 2 ^ 54 * V) (hP : |P - X| ≤ 1 / 2 ^ 50 * X)
    (hy : |y - E * P| ≤ 2 * u * |E * P| + 2 * η) : |y - V * X| ≤ 1 / 2 ^ 49 * (V * X) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at hy
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hW : (2 : ℝ) ^ (-1002 : ℤ) * (1 / 64) ≤ V * X := mul_le_mul hV hX (by norm_num) hV0
  have hη : 2 * η ≤ 1 / 2 ^ 66 * (V * X) := by
    have : 2 * η = 1 / 2 ^ 66 * (2 ^ (-1002 : ℤ) * (1 / 64)) := by norm_num [η]
    rw [this]; exact mul_le_mul_of_nonneg_left hW (by norm_num)
  have hPa : |P| ≤ (1 + 1 / 2 ^ 50) * X := by
    have := abs_sub_abs_le_abs_sub P X
    rw [abs_of_nonneg hX0] at this; linarith only [this, hP]
  have h1 : |(E - V) * P| ≤ 5 / 2 ^ 54 * V * ((1 + 1 / 2 ^ 50) * X) := by
    rw [abs_mul]; exact mul_le_mul hE hPa (abs_nonneg _) (by positivity)
  have h2 : |V * (P - X)| ≤ V * (1 / 2 ^ 50 * X) := by
    rw [abs_mul, abs_of_nonneg hV0]; exact mul_le_mul_of_nonneg_left hP hV0
  have hEP : |E * P - V * X| ≤ (5 / 2 ^ 54 * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 50) * (V * X) := by
    have := abs_add_le ((E - V) * P) (V * (P - X))
    rw [show (E - V) * P + V * (P - X) = E * P - V * X by ring] at this
    have e1 : 5 / 2 ^ 54 * V * ((1 + 1 / 2 ^ 50) * X) = 5 / 2 ^ 54 * (1 + 1 / 2 ^ 50) * (V * X) := by
      ring
    have e2 : V * (1 / 2 ^ 50 * X) = 1 / 2 ^ 50 * (V * X) := by ring
    linarith only [this, h1, h2, e1, e2]
  have hEPa : |E * P| ≤ |E * P - V * X| + V * X := by
    have := abs_add_le (E * P - V * X) (V * X)
    rw [show E * P - V * X + V * X = E * P by ring, abs_of_nonneg (mul_nonneg hV0 hX0)] at this
    exact this
  have h3 := abs_add_le (y - E * P) (E * P - V * X)
  rw [show y - E * P + (E * P - V * X) = y - V * X by ring] at h3
  have hVX : 0 ≤ V * X := mul_nonneg hV0 hX0
  linarith only [h3, hy, hEP, hEPa, hη, hVX]

/-- `a²` is exact in binary64 for a binary32 `a`. -/
private theorem sq_onGrid {x : Binary32} (hx : F32.Fin32 x) :
    OnGrid (F32.val x * F32.val x) := by
  obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val hx
  rw [he]
  have e : (mm : ℝ) * 2 ^ ee * (mm * 2 ^ ee) = ((mm * mm : ℤ) : ℝ) * 2 ^ (ee + ee) := by
    rw [zpow_add₀ (by norm_num)]; push_cast; ring
  rw [e]
  refine onGrid_of_int _ _ ?_ (by omega)
  rw [abs_mul]
  have h0 : 0 ≤ |mm| := abs_nonneg _
  have : |mm| * |mm| < 2 ^ 24 * 2 ^ 24 := by nlinarith only [hm, h0]
  omega

set_option maxHeartbeats 1000000 in
/-- **The cells' path**: `E·P` within `2^-49·erfc x` of `erfc x`, for any Horner scheme `HM` with
the promise `HornerErr` and any `E = EF` with the promise of `Mathri.Exp.expE_spec`. -/
theorem pos_specG {HM : Mode → Binary64 → List Nat → Binary64} (hHM : Erf.HornerErr HM)
    {EF : Mode → Binary64 → Binary64}
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF m x) ∧
      |val (EF m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : 0x3ee00000 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wTiny) :
    Fin64 (mul64M m (EF m (-(mul64M m (extM m x) (extM m x))))
        (HM m (sub64M m (extM m x) (f64w (erfTab words.C
          (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))) (words.T.map fun T =>
          erfTab T (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))) ∧
      |val (mul64M m (EF m (-(mul64M m (extM m x) (extM m x))))
        (HM m (sub64M m (extM m x) (f64w (erfTab words.C
          (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))) (words.T.map fun T =>
          erfTab T (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))) -
        erfc (F32.val x)| ≤ 1 / 2 ^ 49 * erfc (F32.val x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hA : erfA (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = x := by
    unfold erfA; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨Pf, Pe, P64⟩ := cells_specG hHM m hx hp hlo hhi
  set a := F32.val x with had
  set P := HM m (sub64M m (extM m x) (f64w (erfTab words.C
    (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))) (words.T.map fun T => erfTab T
    (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
  have ha2 : a < 161 / 16 := by
    have hc2 := (F32.word_cmp32 hx (c := 0x41210000) (by norm_num)).1
    have hv2 : F32.wordAbs32 0x41210000 = 161 / 16 := by unfold F32.wordAbs32; norm_num
    rw [hv2, abs_of_pos hp] at hc2
    unfold wTiny at hhi
    exact hc2 (by rw [Nat.mod_eq_of_lt (by omega)]; exact hhi)
  -- X = -(a·a), exactly
  obtain ⟨zf, zv⟩ := extM_spec m hx
  have haa : a * a < 102 := by nlinarith only [hp, ha2]
  have haa0 : 0 ≤ a * a := mul_self_nonneg a
  obtain ⟨sf, sv⟩ := mulM_exact (m := m) zf zf
    (by rw [zv, abs_of_nonneg haa0]
        exact le_trans haa.le (by norm_num))
    (by rw [zv]; exact sq_onGrid hx)
  rw [zv] at sv
  set S := mul64M m (extM m x) (extM m x)
  have hSv : val S = a * a := sv
  have nf := neg_fin sf
  have nv : val (-S) = -(a * a) := by rw [val_neg sf, hSv]
  obtain ⟨Ef, Ee, EV⟩ := hEF m nf (by
    rw [nv, abs_neg, abs_of_nonneg haa0]; linarith only [haa])
  rw [nv] at Ee EV
  set E := EF m (-S)
  -- E·P
  have hPa : |val P| ≤ 2 := by
    have h1 := erfcx_le_one hp.le
    have := abs_sub_abs_le_abs_sub (val P) (erfcx a)
    have hB : erfcxB * erfcx a ≤ 1 := by
      unfold erfcxB; push_cast
      have := erfcx_pos a; nlinarith only [h1, this]
    rw [abs_of_pos (erfcx_pos a)] at this
    linarith only [this, Pe, hB, h1]
  have hEa : |val E| ≤ 2 := by
    have h1 : Real.exp (-(a * a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [haa0])
    have := abs_sub_abs_le_abs_sub (val E) (Real.exp (-(a * a)))
    rw [abs_of_pos (Real.exp_pos _)] at this
    have h2 : 5 / 2 ^ 54 * Real.exp (-(a * a)) ≤ 1 := by
      have := Real.exp_pos (-(a * a)); nlinarith only [h1, this]
    linarith only [this, Ee, h1, h2]
  obtain ⟨yf, ye⟩ := mulM_err (m := m) Ef Pf (by
    rw [abs_mul]
    have := mul_le_mul hEa hPa (abs_nonneg _) (by norm_num)
    exact le_trans this (by norm_num))
  refine ⟨yf, ?_⟩
  have hr := prod_real EV P64 Ee (by unfold erfcxB at Pe; push_cast at Pe; exact Pe) ye
  rw [erfc_eq_exp_mul_erfcx, show -a ^ 2 = -(a * a) by ring]
  exact hr

/-- **The cells' path** for the Horner scheme `HM` and `e^X` by `EF`. -/
theorem pos_specH {HM : Mode → Binary64 → List Nat → Binary64} (hHM : Erf.HornerErr HM)
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF T512 m x) ∧
      |val (EF T512 m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : 0x3ee00000 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wTiny) :
    Fin64 (erfcPosG HM EF m T512 words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (erfcPosG HM EF m T512 words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        erfc (F32.val x)| ≤ 1 / 2 ^ 49 * erfc (F32.val x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hA : erfA (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = x := by
    unfold erfA; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ExecFloat.Binary.ofNatBits_toNatBits]
  unfold erfcPosG erfcTabG
  simp only [hA]
  exact pos_specG (EF := EF T512) hHM (fun m _ hx hxa => hEF m hx hxa) m hx hp hlo hhi


/-- **The cells' path**: `E·P` within `2^-49·erfc x` of `erfc x`. -/
theorem pos_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : 0x3ee00000 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wTiny) :
    Fin64 (erfcPosM m T512 words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (erfcPosM m T512 words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        erfc (F32.val x)| ≤ 1 / 2 ^ 49 * erfc (F32.val x) :=
  pos_specH Erf.hornerM_HornerErr (EF := Exp.expE)
    (fun m _ hx hxa => Exp.expE_spec tab512OK m hx hxa) m hx hp hlo hhi

/-! ## `1 ∓ erf |x|` -/

/-- `1 - K` against `1 - F`, on reals, for `0 ≤ F < 1/2`. -/
private theorem one_sub_real {F K y : ℝ} (_hF0 : 0 ≤ F) (hF : F < 1 / 2)
    (hK : |K - F| ≤ 1 / 2 ^ 50 * F) (hy : |y - (1 - K)| ≤ 2 * u * |1 - K| + 2 * η) :
    |y - (1 - F)| ≤ 1 / 2 ^ 49 * (1 - F) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 60 := by norm_num [η]
  rw [hu] at hy
  have h1 : |1 - K| ≤ |1 - F| + |K - F| := by
    have := abs_sub_le (1 - K) (1 - F) 0
    rw [show 1 - K - (1 - F) = -(K - F) by ring, abs_neg, sub_zero, sub_zero] at this
    linarith only [this]
  rw [abs_of_pos (by linarith only [hF] : (0 : ℝ) < 1 - F)] at h1
  have h3 := abs_sub_le y (1 - K) (1 - F)
  rw [show 1 - K - (1 - F) = -(K - F) by ring, abs_neg] at h3
  linarith only [h3, hy, h1, hK, hη, hF]

/-- `1 + K` against `1 + F`, on reals, for `0 ≤ F < 1`. -/
private theorem one_add_real {F K y : ℝ} (hF0 : 0 ≤ F) (_hF : F < 1)
    (hK : |K - F| ≤ 1 / 2 ^ 50 * F) (hy : |y - (1 + K)| ≤ 2 * u * |1 + K| + 2 * η) :
    |y - (1 + F)| ≤ 1 / 2 ^ 49 * (1 + F) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 60 := by norm_num [η]
  rw [hu] at hy
  have h1 : |1 + K| ≤ |1 + F| + |K - F| := by
    have := abs_sub_le (1 + K) (1 + F) 0
    rw [show 1 + K - (1 + F) = K - F by ring, sub_zero, sub_zero] at this
    linarith only [this]
  rw [abs_of_pos (by linarith only [hF0] : (0 : ℝ) < 1 + F)] at h1
  have h3 := abs_sub_le y (1 + K) (1 + F)
  rw [show 1 + K - (1 + F) = K - F by ring] at h3
  linarith only [h3, hy, h1, hK, hη, hF0]

/-- The binary64 `1`. -/
theorem one_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

/-- `erf a < 1/2` for `0 ≤ a < 7/16`. -/
private theorem erf_small {a : ℝ} (h0 : 0 ≤ a) (ha : a < 7 / 16) : erf a < 1 / 2 := by
  have h := abs_erf_sub_erf_le a 0
  rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg h0] at h
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith
  have hk : 2 / √Real.pi < 2 / (177 / 100) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  have := mul_le_mul hk.le ha.le h0 (by norm_num)
  have := le_abs_self (erf a)
  linarith

/-- The binary64 sum of `1` and a kernel value `|K| ≤ 2`. -/
private theorem one_op_bound {K : Binary64} (hK : |val K| ≤ 2) :
    |val (f64w wOne) - val K| ≤ 2 ^ (1023 : ℤ) ∧ |val (f64w wOne) + val K| ≤ 2 ^ (1023 : ℤ) := by
  rw [one_spec.2]
  have h : (3 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; norm_num
  constructor
  · have := abs_sub (1 : ℝ) (val K); rw [abs_one] at this; linarith only [this, hK, h]
  · have := abs_add_le (1 : ℝ) (val K); rw [abs_one] at this; linarith only [this, hK, h]

/-- **The small path**: for `0 < x < 7/16`, `1 - K(x)` within `2^-49·erfc x` of `erfc x`, for any
kernel `KER` with the promise of `Mathri.Erf.ker_spec`. -/
theorem small_specG (KER : Mode → BitVec 32 → Binary64)
    (hK : ∀ (m : Mode) {x : Binary32}, F32.Fin32 x → 0 < F32.val x →
      ExecFloat.Binary.toNatBits x < Erf.wBig →
      Fin64 (KER m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
        |val (KER m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - erf (F32.val x)| ≤
          erfB * erf (F32.val x))
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hs : ExecFloat.Binary.toNatBits x < Erf.wSmall) :
    Fin64 (sub64M m (f64w wOne) (KER m
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |val (sub64M m (f64w wOne) (KER m
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) - erfc (F32.val x)| ≤
        1 / 2 ^ 49 * erfc (F32.val x) := by
  unfold Erf.wSmall at hs
  obtain ⟨kf, ke⟩ := hK m hx hp (by unfold Erf.wBig; omega)
  set K := KER m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  have ha : F32.val x < 7 / 16 := by
    have hc := (F32.word_cmp32 hx (c := 0x3ee00000) (by norm_num)).1
    have hv : F32.wordAbs32 0x3ee00000 = 7 / 16 := by unfold F32.wordAbs32; norm_num
    rw [hv, abs_of_pos hp] at hc
    exact hc (by rw [Nat.mod_eq_of_lt (by omega)]; exact hs)
  have hF := erf_small hp.le ha
  have hF0 := erf_pos hp
  have hB : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
  rw [hB] at ke
  have hKa : |val K| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val K) (erf (F32.val x))
    rw [abs_of_pos hF0] at this
    linarith only [this, ke, hF]
  obtain ⟨hof, ov⟩ := one_spec
  obtain ⟨yf, ye⟩ := subM_err (m := m) hof kf (one_op_bound hKa).1
  rw [ov] at ye
  refine ⟨yf, ?_⟩
  unfold erfc
  exact one_sub_real hF0.le hF ke ye

/-- **The small path**: for `0 < x < 7/16`, `1 - K(x)` within `2^-49·erfc x` of `erfc x`. -/
theorem small_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hs : ExecFloat.Binary.toNatBits x < Erf.wSmall) :
    Fin64 (sub64M m (f64w wOne) (erfKerM m Erf.F32.Data.words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |val (sub64M m (f64w wOne) (erfKerM m Erf.F32.Data.words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) - erfc (F32.val x)| ≤
        1 / 2 ^ 49 * erfc (F32.val x) :=
  small_specG (fun m ax => erfKerM m Erf.F32.Data.words ax)
    (fun m _ hx hp hhi => Erf.ker_spec m hx hp hhi) m hx hp hs

/-- **The negative path**: for `-0x1.f64p1 < x < 0`, `1 + K(|x|)` within `2^-49·erfc x` of
`erfc x`, for any kernel `KER` with the promise of `Mathri.Erf.ker_spec`. -/
theorem neg_specG (KER : Mode → BitVec 32 → Binary64)
    (hK : ∀ (m : Mode) {x : Binary32}, F32.Fin32 x → 0 < F32.val x →
      ExecFloat.Binary.toNatBits x < Erf.wBig →
      Fin64 (KER m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
        |val (KER m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - erf (F32.val x)| ≤
          erfB * erf (F32.val x))
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hn : F32.val x < 0)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < Erf.wBig) :
    Fin64 (add64M m (f64w wOne) (KER m
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))) ∧
      |val (add64M m (f64w wOne) (KER m
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))) - erfc (F32.val x)| ≤
        1 / 2 ^ 49 * erfc (F32.val x) := by
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  have hab := F32.toNatBits_abs32 x
  have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact abs_pos.2 hn.ne
  obtain ⟨kf, ke⟩ := hK m haf hap (by rw [hab]; exact hhi)
  rw [hab, hav, abs_of_neg hn] at ke
  rw [hab] at kf
  set K := KER m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))
  have hF0 := erf_pos (neg_pos.2 hn)
  have hF := erf_lt_one (-F32.val x)
  have hB : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
  rw [hB] at ke
  have hKa : |val K| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val K) (erf (-F32.val x))
    rw [abs_of_pos hF0] at this
    linarith only [this, ke, hF]
  obtain ⟨hof, ov⟩ := one_spec
  obtain ⟨yf, ye⟩ := addM_err (m := m) hof kf (one_op_bound hKa).2
  rw [ov] at ye
  refine ⟨yf, ?_⟩
  have e : erfc (F32.val x) = 1 + erf (-F32.val x) := by unfold erfc; rw [erf_neg]; ring
  rw [e]
  exact one_add_real hF0.le hF ke ye

/-- **The negative path**: for `-0x1.f64p1 < x < 0`, `1 + K(|x|)` within `2^-49·erfc x` of
`erfc x`. -/
theorem neg_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hn : F32.val x < 0)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < Erf.wBig) :
    Fin64 (add64M m (f64w wOne) (erfKerM m Erf.F32.Data.words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))) ∧
      |val (add64M m (f64w wOne) (erfKerM m Erf.F32.Data.words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))) - erfc (F32.val x)| ≤
        1 / 2 ^ 49 * erfc (F32.val x) :=
  neg_specG (fun m ax => erfKerM m Erf.F32.Data.words ax)
    (fun m _ hx hp hhi => Erf.ker_spec m hx hp hhi) m hx hn hhi

/-! ## The kernel's branches for a Horner scheme `HM` and `e^X` by `EF` -/

/-- **The small path** for the Horner scheme `HM`. -/
theorem small_specH {HM : Mode → Binary64 → List Nat → Binary64} (hHM : Erf.HornerErr HM)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hs : ExecFloat.Binary.toNatBits x < Erf.wSmall) :
    Fin64 (sub64M m (f64w wOne) (erfKerG HM m Erf.F32.Data.words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |val (sub64M m (f64w wOne) (erfKerG HM m Erf.F32.Data.words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) - erfc (F32.val x)| ≤
        1 / 2 ^ 49 * erfc (F32.val x) :=
  small_specG (fun m ax => erfKerG HM m Erf.F32.Data.words ax)
    (fun m _ hx hp hhi => Erf.ker_specG hHM m hx hp hhi) m hx hp hs

/-- **The negative path** for the Horner scheme `HM`. -/
theorem neg_specH {HM : Mode → Binary64 → List Nat → Binary64} (hHM : Erf.HornerErr HM)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hn : F32.val x < 0)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < Erf.wBig) :
    Fin64 (add64M m (f64w wOne) (erfKerG HM m Erf.F32.Data.words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))) ∧
      |val (add64M m (f64w wOne) (erfKerG HM m Erf.F32.Data.words
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))) - erfc (F32.val x)| ≤
        1 / 2 ^ 49 * erfc (F32.val x) :=
  neg_specG (fun m ax => erfKerG HM m Erf.F32.Data.words ax)
    (fun m _ hx hp hhi => Erf.ker_specG hHM m hx hp hhi) m hx hn hhi

end Mathri.Erfc
