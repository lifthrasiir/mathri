/-
`mathri_erfi_p5` keeps its promise (`erfiD_spec`): within `2^5` ulp of `erfi x`, or `±∞` at the
overflow. Relative errors in units of `2^-54`, an ulp being at least 2 of them (a product adds its
factors' errors and less than 4.5, `mul_big`):

* `7/16 ≤ a < 26.75` (`bigK_spec`): `P` 16 (`ICell.ok_spec`), `F` 6, `E` 5 twice, three products: 46,
  below 32 ulp. The last product may overflow (`Mathri.F64.mul_ovf`), and gives `+∞` only when the
  exact product of its factors, within 46 of `erfi a`, exceeds the largest finite value;
* `a < 7/16` (`small_spec`): Horner's scheme 8, the rounded square 1, one product: 15;
* from `26.75` on `erfi a ≥ 2^1024` (`erfi_top64`).
-/
module

public import Mathri.Special.Erfi.F64.P5.Fn
public import Mathri.Special.Erfi.F64.Data
public import Mathri.Special.Erfi.F32.Data
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Special.Erfi.F64.Cert
import Mathri.Special.Erfi.F32.Cert
import Mathri.Erf.F32.Kernel
import Mathri.Erfc.F64.Sq
import Mathri.Special.Gelu.F64.P5.Spec
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Ovf
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Abs
import FloatLib.Tactic.FloatDecide
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Erfi.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW erfTab div_bracket)
open Mathri.Erfc (c64Sq c64Sq_spec w716)
open Mathri.Exp10m1 (hornerM)
open Mathri.Special.Erfi.F64.Data (cells words)
open Mathri.Special.Erfi.F32.Data (smallQ)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## The cell of a word -/

private theorem idx64_toNat {w : ℕ} (hE1 : 1021 ≤ w / 2 ^ 52) (hE2 : w / 2 ^ 52 ≤ 1027)
    (h7 : 7 ≤ (w % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - w / 2 ^ 52)) :
    (idx64 (BitVec.ofNat 64 w)).toNat = (w % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - w / 2 ^ 52) - 7 := by
  have hw : w < 2 ^ 64 := by omega
  have hw' : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hv : ((BitVec.ofNat 64 w >>> 32).setWidth 32).toNat = w / 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hw']
  unfold idx64
  dsimp only
  generalize (BitVec.ofNat 64 w >>> 32).setWidth 32 = v at hv ⊢
  have hm : (v &&& 0xfffff#32).toNat = w / 2 ^ 32 % 2 ^ 20 := by
    rw [BitVec.toNat_and, show (0xfffff#32).toNat = 2 ^ 20 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hv]
  have hM : ((v &&& 0xfffff#32) + 0x100000#32).toNat = (w % 2 ^ 52 + 2 ^ 52) / 2 ^ 32 := by
    rw [BitVec.toNat_add, hm, show (0x100000#32).toNat = 2 ^ 20 from rfl]
    omega
  have hE : (v >>> 20).toNat = w / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, hv, Nat.shiftRight_eq_div_pow]; omega
  have hs : (1039#32 - v >>> 20).toNat % 32 = 1039 - w / 2 ^ 52 := by
    rw [BitVec.toNat_sub, hE, show (1039#32).toNat = 1039 from rfl]
    omega
  have hq : ((((v &&& 0xfffff#32) + 0x100000#32) >>> ((1039#32 - v >>> 20).toNat % 32))).toNat =
      (w % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - w / 2 ^ 52) := by
    rw [BitVec.toNat_ushiftRight, hM, hs, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← pow_add, show 32 + (1039 - w / 2 ^ 52) = 1071 - w / 2 ^ 52 by omega]
  rw [BitVec.toNat_sub, hq, show (7#32).toNat = 7 from rfl]
  have h32 : (w % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - w / 2 ^ 52) < 2 ^ 32 := by
    rw [← hq]; exact BitVec.isLt _
  omega

/-- The value of a positive normal word, times 16. -/
private theorem val16_64 {x : Binary64} (hx : Fin64 x) (hw : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (hE1 : 1 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52)
    (hE2 : ExecFloat.Binary.toNatBits x / 2 ^ 52 ≤ 1071) :
    16 * val x = ((ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) /
      2 ^ (1071 - ExecFloat.Binary.toNatBits x / 2 ^ 52) := by
  set w := ExecFloat.Binary.toNatBits x with hwd
  have he : w / 2 ^ 52 % 2048 = w / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  have hv := val_of_word x hx (by rw [← hwd, he]; omega)
  rw [← hwd, he, ite_eq_right (by omega), one_mul] at hv
  rw [hv, add_comm (w % 2 ^ 52)]
  have e : (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) = -((1071 - w / 2 ^ 52 : ℕ) : ℤ) - 4 := by omega
  rw [e, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]
  field_simp
  norm_num

/-- The program's cell `k < 421`: its words, its center and its check. -/
private theorem cell_at {k : ℕ} (hk : k < 421) :
    (words.T.map fun T => erfTab T (BitVec.ofNat 32 k)) = (cells.getD (k + 7) ⟨[], []⟩).ws ∧
      isFinW (erfTab words.C (BitVec.ofNat 32 k)) = true ∧
      dq (erfTab words.C (BitVec.ofNat 32 k)) = ctr (k + 7) ∧
      (cells.getD (k + 7) ⟨[], []⟩).ok = true := by
  have t := List.all_eq_true.1 F64.Cert.tables k (List.mem_range.2 hk)
  have o := List.all_eq_true.1 F64.Cert.cellsAll (k + 7) (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t o
  exact ⟨t.1, t.2.1, t.2.2, o.resolve_left (by omega)⟩

private theorem chain60 {q : ℕ} (hq : q < 428) (h : ℝ) (hh : |h| ≤ 1 / 32) :
    |pv (cells.getD q ⟨[], []⟩).F h - g (ctr q + h)| ≤ 1 / 2 ^ 60 :=
  (chain F64.Cert.chainAll q hq h hh).trans (by
    have : (q : ℝ) ≤ 427 := by exact_mod_cast (by omega : q ≤ 427)
    linarith only [this])

/-! ## Products and exponentials -/

/-- A product of positive values in the mode `m`, far from the underflow and the overflow. -/
private theorem mul_big (m : Mode) {a b : Binary64} {A B k1 k2 : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (hk1 : 0 ≤ k1) (hk1' : k1 ≤ 100) (hk2 : 0 ≤ k2) (hk2' : k2 ≤ 100) (hA : 0 < A) (hB : 0 < B)
    (h1 : |val a - A| ≤ k1 / 2 ^ 54 * A) (h2 : |val b - B| ≤ k2 / 2 ^ 54 * B)
    (hlo : 1 / 2 ^ 20 ≤ A * B) (hhi : A * B ≤ 2 ^ 1000) :
    Fin64 (mul64M m a b) ∧
      |val (mul64M m a b) - A * B| ≤ (k1 + k2 + 9 / 2) / 2 ^ 54 * (A * B) := by
  have ha : |val a| ≤ 2 * A := by
    have := abs_sub_abs_le_abs_sub (val a) A
    rw [abs_of_pos hA] at this
    have h := mul_le_mul_of_nonneg_right hk1' hA.le
    linarith only [this, h1, h, hA]
  have hb : |val b| ≤ 2 * B := by
    have := abs_sub_abs_le_abs_sub (val b) B
    rw [abs_of_pos hB] at this
    have h := mul_le_mul_of_nonneg_right hk2' hB.le
    linarith only [this, h2, h, hB]
  obtain ⟨yf, ye⟩ := mulM_err (m := m) fa fb (by
    rw [abs_mul]
    have h := mul_le_mul ha hb (abs_nonneg _) (by positivity)
    have e : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1000 * 2 ^ 23 := by
      rw [← pow_add, ← zpow_natCast]; norm_num
    rw [e]
    generalize (2 : ℝ) ^ 1000 = t at hhi ⊢
    linarith only [h, hhi, hlo])
  have h := Mathri.Special.Gelu.F64.mul_real hk1 hk1' hk2 hk2' (by rwa [abs_of_pos hA])
    (by rwa [abs_of_pos hB]) ye
  rw [abs_of_pos (mul_pos hA hB)] at h
  refine ⟨yf, h.trans ?_⟩
  have hη : 2 * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 20) := by norm_num [η]
  linarith only [hη, hlo]

private theorem exp_near {q r e : ℝ} (he1 : e ≤ 1) (h : |q - r| ≤ e) :
    |Real.exp q - Real.exp r| ≤ 2 * e * Real.exp r := by
  have e1 : Real.exp q - Real.exp r = Real.exp r * (Real.exp (q - r) - 1) := by
    rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
  have h1 := Real.abs_exp_sub_one_le (h.trans he1)
  rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left (h1.trans (by linarith only [h] : 2 * |q - r| ≤ 2 * e))
    (Real.exp_pos r).le
  linarith only [this]

private theorem half_spec : Fin64 (f64w Mathri.Erfc.wHalf) ∧ val (f64w Mathri.Erfc.wHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by unfold f64w Mathri.Erfc.wHalf; rw [v]; norm_num⟩

private theorem le_big {r : ℝ} (h : |r| ≤ 1024) : |r| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  have : (2 : ℝ) ^ (10 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine le_trans ?_ this; norm_num

/-! ## The big path -/

/-- **The polynomial of the cell**, on the word of `7/16 ≤ x < 26.75`. -/
private theorem poly_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hlo : w716 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wTop64)
    (h1 : 7 / 16 ≤ val x) (h2 : val x < 107 / 4) :
    let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
    let P := hornerM m (sub64M m x (f64w (erfTab words.C (idx64 ax))))
      (words.T.map fun T => erfTab T (idx64 ax))
    Fin64 P ∧ |val P - g (val x)| ≤ 16 / 2 ^ 54 * g (val x) ∧ 1 / 64 ≤ g (val x) := by
  intro ax P
  unfold w716 at hlo
  unfold wTop64 at hhi
  have hp : 0 < val x := by linarith only [h1]
  have h16 := val16_64 hx (by omega) (by omega) (by omega)
  have hE1 : 1021 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 := by omega
  have hE2 : ExecFloat.Binary.toNatBits x / 2 ^ 52 ≤ 1027 := by omega
  have hix := idx64_toNat hE1 hE2
  set w := ExecFloat.Binary.toNatBits x with hwd
  obtain ⟨b1, b2⟩ := div_bracket (w % 2 ^ 52 + 2 ^ 52) (1071 - w / 2 ^ 52)
  rw [← h16] at b1 b2
  set q := (w % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - w / 2 ^ 52) with hqd
  have hq7 : 7 ≤ q := by
    have : (6 : ℝ) < q := by linarith only [b2, h1]
    exact_mod_cast this
  have hq428 : q < 428 := by
    have : (q : ℝ) < 428 := by linarith only [b1, h2]
    exact_mod_cast this
  have hidx : idx64 ax = BitVec.ofNat 32 (q - 7) := by
    apply BitVec.eq_of_toNat_eq
    rw [hix hq7, BitVec.toNat_ofNat]
    clear * - hq428
    omega
  obtain ⟨hws, hcf, hcq, hok⟩ := cell_at (k := q - 7) (by omega)
  rw [Nat.sub_add_cancel hq7] at hws hcq hok
  have hP : P = hornerM m (sub64M m x (f64w (erfTab words.C (BitVec.ofNat 32 (q - 7)))))
      (cells.getD q ⟨[], []⟩).ws := by rw [← hws, ← hidx]
  rw [hP]
  set wc := erfTab words.C (BitVec.ofNat 32 (q - 7)) with hwc
  obtain ⟨cf, cv⟩ := of_decodes (Erf.decodes_dq hcf)
  have hcv : val (f64w wc) = (2 * q + 1) / 32 := by
    unfold f64w; rw [cv, hcq]; unfold ctr; push_cast; ring
  have hh : |val x - (2 * q + 1) / 32| ≤ 1 / 32 := by
    rw [abs_le]; constructor <;> linarith only [b1, b2]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-2) (by
    rw [abs_of_pos hp]; have : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [this]; linarith only [h1])
  have hn' : val x = n * 2 ^ (-54 : ℤ) := by rw [hn]; norm_num
  have hk : val x - (2 * q + 1) / 32 = ((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
    rw [hn']; push_cast; norm_num; ring
  have hkb : |n - (2 * (q : ℤ) + 1) * 2 ^ 49| < 2 ^ 53 := by
    have a1 : |((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ)| * 2 ^ (-54 : ℤ) ≤ 1 / 32 := by
      rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-54 : ℤ)), ← abs_mul, ← hk]
      exact hh
    have a2 : (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 := by norm_num
    rw [a2] at a1
    have a3 : ((|n - (2 * (q : ℤ) + 1) * 2 ^ 49| : ℤ) : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by
      rw [Int.cast_abs]; push_cast at a1 ⊢; linarith only [a1]
    exact_mod_cast a3
  obtain ⟨hf, hv⟩ := subM_exact (m := m) hx cf
    (le_big (by rw [hcv]; exact hh.trans (by norm_num)))
    (by rw [hcv, hk]; exact onGrid_of_int _ _ hkb (by norm_num))
  rw [hcv] at hv
  obtain ⟨Pf, Pe, P64⟩ := ICell.ok_spec hok (G := fun h => g (ctr q + h)) (chain60 hq428) m hf
    (by rw [hv]; exact hh)
  have hca : (ctr q : ℝ) + (val x - (2 * q + 1) / 32) = val x := by unfold ctr; push_cast; ring
  simp only [hv, hca] at Pe P64
  refine ⟨Pf, Pe.trans (le_of_eq ?_), P64⟩
  congr 1; norm_num

private theorem exp_hi {t : ℝ} (h : t ≤ 392) : Real.exp t ≤ 2 ^ 630 := by
  have h1 := Real.exp_one_lt_d9
  have e : Real.exp 392 = Real.exp 1 ^ 392 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 392 ≤ (3 : ℝ) ^ 392 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) 392
  refine (Real.exp_le_exp.2 h).trans ?_
  rw [e]
  exact h2.trans (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **The big path**, for `7/16 ≤ x < 26.75`: within `46·2^-54` of `erfi x`, relatively, or `+∞` when
a value that close to `erfi x` exceeds the largest finite one. -/
private theorem bigK_spec {x : Binary64} (hx : Fin64 x)
    (hlo : w716 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wTop64)
    (h1 : 7 / 16 ≤ val x) (h2 : val x < 107 / 4) :
    (Fin64 (bigK T512 words .nearest (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧
      |val (bigK T512 words .nearest (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) -
        erfi (val x)| ≤ 46 / 2 ^ 54 * erfi (val x) + 2 * η) ∨
    (bigK T512 words .nearest (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) =
      ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
      max64 < erfi (val x) + (46 / 2 ^ 54 * erfi (val x) + 2 * η)) := by
  have hA : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat : Binary64) = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨Pf, Pe, Pl⟩ := poly_spec .nearest hx hlo hhi h1 h2
  have hp : 0 < val x := by linarith only [h1]
  have hPu := g_le hp.le
  unfold bigK
  dsimp only
  rw [hA]
  set P := hornerM .nearest (sub64M .nearest x (f64w (erfTab words.C
    (idx64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))))))
    (words.T.map fun T => erfTab T (idx64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))) with hPd
  clear_value P
  obtain ⟨hhf, hlf, hh0, hh1, -, hsum, hl⟩ := c64Sq_spec .nearest hx
    (by rw [abs_of_pos hp]; exact h1) (by rw [abs_of_pos hp]; linarith only [h2])
  set XX := c64Sq .nearest x with hXX
  have hY : val x ^ 2 ≤ 716 := by
    have := pow_le_pow_left₀ hp.le h2.le 2
    linarith only [this]
  have hY0 := sq_nonneg (val x)
  obtain ⟨u1, u2⟩ := abs_le.1 hsum
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  -- `E`
  obtain ⟨cf, cv⟩ := half_spec
  obtain ⟨yf, yv⟩ := mulM_exact (m := .nearest) hhf cf (le_big (by
    rw [cv, abs_of_pos (by linarith only [hh0])]; linarith only [hh1])) (by
      rw [cv]
      have := onGrid_half (onGrid_val hhf) (by
        rw [abs_of_pos (by linarith only [hh0])]
        refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -3)) ?_
        norm_num; linarith only [hh0])
      convert this using 1; ring)
  rw [cv] at yv
  obtain ⟨Ef, Ee, -⟩ := Exp.expE_spec tab512OK .nearest yf (by
    rw [yv, abs_of_pos (by linarith only [hh0])]; linarith only [hh1])
  rw [yv] at Ee
  set V := Real.exp (val XX.1 * (1 / 2)) with hV
  have hV1 : 1 ≤ V := Real.one_le_exp (by linarith only [hh0])
  have hV2 : V ≤ 2 ^ 630 := exp_hi (by linarith only [hh1])
  have hV0 : 0 < V := by linarith only [hV1]
  -- `F`
  obtain ⟨Ff, Fe, -⟩ := Exp.expE_spec tab512OK .nearest hlf (by
    rw [abs_lt]; constructor <;> linarith only [l1, l2, hY])
  set r := val x ^ 2 - val XX.1 with hr
  have hqr : |val XX.2 - r| ≤ 1 / 2 ^ 60 := by
    rw [hr, abs_le]; constructor <;> linarith only [u1, u2, hY]
  have hEF := exp_near (by norm_num) hqr
  set R := Real.exp r with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hrs : |r| ≤ 1 / 2 ^ 10 := by
    rw [hr, abs_le]; constructor <;> linarith only [u1, u2, l1, l2, hY]
  have hR2 : R ≤ 2 := by
    have := Real.abs_exp_sub_one_le (hrs.trans (by norm_num))
    linarith only [(abs_le.1 this).2, hrs]
  have hRl : 1 / 2 ≤ R := by
    have := Real.add_one_le_exp r; linarith only [this, (abs_le.1 hrs).1]
  have Fe' : |val (Exp.expE T512 .nearest XX.2) - R| ≤ 6 / 2 ^ 54 * R := by
    have h3 := abs_sub_le (val (Exp.expE T512 .nearest XX.2)) (Real.exp (val XX.2)) R
    linarith only [h3, (abs_le.1 hEF).2, hEF, Fe, hR0]
  -- the products
  set G := g (val x) with hG
  have hG0 : 0 < G := by linarith only [Pl]
  have z1 : 1 / 128 ≤ G * R := by
    have := mul_le_mul Pl hRl (by norm_num) hG0.le; linarith only [this]
  have z1' : G * R ≤ 108 := by
    have := mul_le_mul (by linarith only [hPu, h2] : G ≤ 54) hR2 hR0.le (by norm_num)
    linarith only [this]
  have hGR : 0 < G * R := mul_pos hG0 hR0
  have z2 : 1 / 128 ≤ G * R * V := by
    have := mul_le_mul z1 hV1 (by norm_num) hGR.le; linarith only [this]
  have z2' : G * R * V ≤ 2 ^ 1000 := by
    have := mul_le_mul z1' hV2 hV0.le (by norm_num)
    refine this.trans (by norm_num)
  obtain ⟨f1, e1⟩ := mul_big .nearest Pf Ff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hG0 hR0 Pe Fe' (by linarith only [z1]) (z1'.trans (by norm_num))
  obtain ⟨f2, e2⟩ := mul_big .nearest f1 Ef (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hGR hV0 e1 Ee (by linarith only [z2]) z2'
  have hval : G * R * V * V = erfi (val x) := by
    have e5 : R * V * V = Real.exp (val x ^ 2) := by
      rw [hR, hV, ← Real.exp_add, ← Real.exp_add, hr]; congr 1; ring
    rw [erfi_eq, ← e5]; ring
  have hGRV : 0 < G * R * V := mul_pos hGR hV0
  have hF0 : 0 < erfi (val x) := by rw [← hval]; exact mul_pos hGRV hV0
  set p := mul64M .nearest (mul64M .nearest P (Exp.expE T512 .nearest XX.2))
    (Exp.expE T512 .nearest (mul64M .nearest XX.1 (f64w Mathri.Erfc.wHalf))) with hpd
  set e := Exp.expE T512 .nearest (mul64M .nearest XX.1 (f64w Mathri.Erfc.wHalf)) with hed
  have fin : ∀ {y : ℝ}, |y - val p * val e| ≤ 2 * u * |val p * val e| + 2 * η →
      |y - erfi (val x)| ≤ 46 / 2 ^ 54 * erfi (val x) + 2 * η := by
    intro y hy
    have h := Mathri.Special.Gelu.F64.mul_real (k1 := 16 + 6 + 9 / 2 + 5 + 9 / 2) (k2 := 5)
      (A := G * R * V) (B := V) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_of_pos hGRV]; exact e2) (by rw [abs_of_pos hV0]; exact Ee) hy
    rw [hval, abs_of_pos hF0] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right (by norm_num :
      ((16 + 6 + 9 / 2 + 5 + 9 / 2 + 5 + 17 / 4) / 2 ^ 54 : ℝ) ≤ 46 / 2 ^ 54) hF0.le
    linarith only [this]
  have hpos : 0 < val p * val e := by
    refine mul_pos ?_ ?_
    · linarith only [(abs_le.1 e2).1, hGRV]
    · linarith only [(abs_le.1 Ee).1, hV0]
  rcases mul_ovf f2 Ef hpos with ⟨yf, yv⟩ | ⟨yi, yb⟩
  · refine Or.inl ⟨yf, fin ?_⟩
    have h := roundAtM_err .nearest (val p * val e)
    rw [← yv] at h
    exact h
  · refine Or.inr ⟨yi, ?_⟩
    have h := fin (y := val p * val e) (by
      rw [sub_self, abs_zero]
      have hu : 0 ≤ u := by norm_num [u]
      have hη : 0 ≤ η := by norm_num [η]
      positivity)
    have hm : max64 = (Model.posMaxFinite fmt).toReal := by
      rw [max64_def, posMax_eq]; norm_num
    rw [hm]
    linarith only [yb, (abs_le.1 h).2]

/-! ## The small path -/

private theorem small_lip : pabs (pder (smallQ.map dq)) (49 / 256) ≤ 1 := by decide +kernel

theorem erfi_odd_abs (x : ℝ) : |erfi x| = erfi |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (erfi_zero ▸ erfi_mono.monotone h)]
  · rw [abs_of_nonpos h, erfi_neg, abs_of_nonpos (erfi_zero ▸ erfi_mono.monotone h)]

/-- **The small path**, for `0 < |x| < 7/16`. -/
private theorem small_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (h1 : |val x| < 7 / 16) :
    Fin64 (mul64M m x (hornerM m (mul64M m x x) smallQ)) ∧
      |val (mul64M m x (hornerM m (mul64M m x x) smallQ)) - erfi (val x)| ≤
        62 / 2 ^ 54 * |erfi (val x)| + 2 * η := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 70 := by norm_num [η]
  set v := val x with hv
  have ha0 : 0 < |v| := abs_pos.2 h0
  have hvv : v * v ≤ 49 / 256 := by
    have := mul_self_le_mul_self ha0.le h1.le
    rw [abs_mul_abs_self] at this; linarith only [this]
  have hv0 : 0 ≤ v * v := mul_self_nonneg v
  have hb : |val x * val x| ≤ 2 ^ (1023 : ℤ) :=
    le_big (by rw [← hv, abs_of_nonneg hv0]; linarith only [hvv])
  obtain ⟨zf, ze⟩ := mulM_err (m := m) hx hx hb
  obtain ⟨-, zv⟩ := mulM_spec m hx hx hb
  have hg : OnGrid (49 / 256 : ℝ) := by
    have := onGrid_of_int 49 (-8) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have hz1 := Model.roundAt_mono fmt hvv m
  rw [roundAtM_of_onGrid m hg, ← zv] at hz1
  rw [← hv, hu, abs_of_nonneg hv0] at ze
  obtain ⟨z1, z2⟩ := abs_le.1 ze
  have hzr : |val (ExecFloat.Binary.mul x x m)| ≤ 49 / 256 := by
    rw [abs_le]; exact ⟨by linarith only [z1, hv0, hvv, hη], hz1⟩
  obtain ⟨hf, h100, E₁, E₂, he, hst, hE⟩ := smallOK_split F32.Cert.small m zf hzr ha0.le h1.le
  have hlip := pv_lip (smallQ.map dq) (r := 49 / 256) (t := |v| ^ 2) (by push_cast; exact hzr) (by
    rw [abs_pow, abs_abs, sq, abs_mul_abs_self]; push_cast; exact hvv)
  have hL := (Rat.cast_le (K := ℝ)).2 small_lip
  rw [sq_abs, sq] at hlip
  have hlip' := hlip.trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
  rw [Rat.cast_one, one_mul] at hlip'
  rw [sq_abs, sq] at hst
  set H := hornerM m (ExecFloat.Binary.mul x x m) smallQ with hH
  set p₁ := pv (smallQ.map dq) (val (ExecFloat.Binary.mul x x m))
  set p₂ := pv (smallQ.map dq) (v * v)
  have hle := le_erfi ha0.le
  -- `B = erfi a/a`
  set B := erfi |v| / |v| with hB
  have hB1 : 1 ≤ B := by rw [hB, le_div_iff₀ ha0, one_mul]; exact hle
  have haB : |v| * B = erfi |v| := by rw [hB]; field_simp
  have hHB : |val H - B| ≤ 10 / 2 ^ 54 * |B| := by
    have hBa : |B| = B := abs_of_pos (by linarith only [hB1])
    rw [hBa]
    have t0 : |p₂ - B| ≤ E₂ := by
      refine le_of_mul_le_mul_left ?_ ha0
      have e : |v| * |p₂ - B| = |(|v| * p₂ - erfi |v|)| := by
        rw [← haB, ← mul_sub, abs_mul, abs_abs]
      rw [e]; linarith only [hst]
    have t1 := abs_sub_le (val H) p₁ B
    have t2 := abs_sub_le p₁ p₂ B
    linarith only [t0, t1, t2, he, hlip', ze, hE, hB1, hvv, hη]
  obtain ⟨yf, ye⟩ := mulM_err (m := m) hx hf (le_big (by
    rw [abs_mul]
    have := mul_le_mul h1.le h100 (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)))
  have hAB : v * B = erfi v := by
    rcases lt_or_gt_of_ne h0 with h | h
    · have : |v| = -v := abs_of_neg h
      rw [this, erfi_neg] at haB; linarith only [haB]
    · have : |v| = v := abs_of_pos h
      rwa [this] at haB
  have h := Mathri.Special.Gelu.F64.mul_real (k1 := 0) (k2 := 10) (A := v) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by rw [sub_self, abs_zero]; positivity) hHB ye
  rw [hAB] at h
  refine ⟨yf, h.trans ?_⟩
  have := mul_le_mul_of_nonneg_right (by norm_num : ((0 + 10 + 17 / 4) / 2 ^ 54 : ℝ) ≤ 62 / 2 ^ 54)
    (abs_nonneg (erfi v))
  linarith only [this]

/-! ## The overflow -/

private theorem exp715 {t : ℝ} (h : 715 ≤ t) : 2 ^ 1030 ≤ Real.exp t := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 715 = Real.exp 1 ^ 715 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (1359 / 500 : ℝ) ^ 715 ≤ Real.exp 1 ^ 715 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) 715
  refine le_trans ?_ (Real.exp_le_exp.2 h)
  rw [e]
  exact le_trans (by norm_num) h2

/-- **From `26.75` on**, `erfi x ≥ 2^1024`. -/
theorem erfi_top64 {x : ℝ} (hx : 107 / 4 ≤ x) : 2 ^ 1024 ≤ erfi x := by
  refine le_trans ?_ (erfi_mono.monotone hx)
  obtain ⟨-, -, -, hok⟩ := cell_at (k := 420) (by norm_num)
  obtain ⟨hf, hv⟩ := of_decodes (w := 0x3fa0000000000000) (q := 1 / 32) (by decide +kernel)
  obtain ⟨-, -, h64⟩ := ICell.ok_spec hok (G := fun h => g (ctr 427 + h)) (chain60 (by norm_num))
    .nearest hf (by rw [hv]; norm_num)
  have e : ((ctr 427 : ℚ) : ℝ) + val (ExecFloat.Binary.ofNatBits 0x3fa0000000000000 : Binary64) =
      107 / 4 := by rw [hv]; unfold ctr; norm_num
  rw [e] at h64
  rw [erfi_eq]
  have h1 := exp715 (t := (107 / 4) ^ 2) (by norm_num)
  have := mul_le_mul h1 h64 (by norm_num) (Real.exp_pos _).le
  refine le_trans ?_ this
  rw [show 1030 = 1024 + 6 from rfl, pow_add]
  generalize (2 : ℝ) ^ 1024 = t
  linarith only

/-! ## The shell -/

private theorem close_inf {r : ℝ} (h : max64 < |r| + (62 / 2 ^ 54 * |r| + 2 * η)) :
    max64 < |r| + 2 ^ (5 : ℤ) * ulp r := by
  have h1 := ulp_ge r
  have h2 := ulp64_ge_min r
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by norm_num [η]
  have h3 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  have h4 : (2 : ℝ) ^ (5 : ℤ) = 32 := by norm_num
  rw [h3] at h1; rw [hη] at h; rw [h4]
  clear hη
  generalize (2 : ℝ) ^ (-1074 : ℤ) = t at h h2
  linarith only [h, h1, h2]

private theorem infOf_pos {r : ℝ} (h : 0 < r) :
    infOf64 r = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 := by
  unfold infOf64; rw [ite_eq_right (not_lt.2 h.le)]

private theorem infOf_neg {r : ℝ} (h : r < 0) :
    infOf64 r = ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by
  unfold infOf64; rw [ite_eq_left h]

private theorem neg_inf : -(ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) =
    ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- **Every finite nonzero input**. -/
private theorem erfiD_fin {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    Close64 (erfiD T512 smallQ words .nearest x) (erfi (val x)) 5 := by
  have hw := toNatBits_lt64 x
  have hlt := sp64_fin_lt hx
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    sp64_bits x
  have haw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNatBits_abs64, BitVec.toNat_ofNat]
    refine hax.trans ?_
    omega
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have w1 : wordAbs w716 = 7 / 16 := by unfold wordAbs w716; norm_num
  have w2 : wordAbs wTop64 = 107 / 4 := by unfold wordAbs wTop64; norm_num
  have c1 := word_cmp hx (c := w716) (by unfold w716; norm_num)
  have c2 := word_cmp hx (c := wTop64) (by unfold wTop64; norm_num)
  rw [w1] at c1; rw [w2] at c2
  have ge_of : ∀ {c : ℕ} {v : ℝ}, (ExecFloat.Binary.toNatBits x % 2 ^ 63 = c → |val x| = v) →
      (c < ExecFloat.Binary.toNatBits x % 2 ^ 63 → v < |val x|) →
      c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → v ≤ |val x| := by
    intro c v h1 h2 h
    rcases h.lt_or_eq with h | h
    · exact (h2 h).le
    · exact (h1 h.symm).ge
  have k1 : (BitVec.ofNat 64 w716).toNat = w716 := by decide
  have k2 : (BitVec.ofNat 64 wTop64).toNat = wTop64 := by decide
  have k4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have k5 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 < val x := fun h =>
    lt_of_le_of_ne (s1 h) (Ne.symm h0)
  have hneg : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 → val x < 0 := fun h =>
    lt_of_le_of_ne (s2 (not_lt.1 h)) h0
  have hFp : 0 < val x → 0 < erfi (val x) := fun h => erfi_zero ▸ erfi_mono h
  have hFn : val x < 0 → erfi (val x) < 0 := fun h => erfi_zero ▸ erfi_mono h
  have hη : 0 ≤ 2 * η := by norm_num [η]
  unfold erfiD
  dsimp only
  rw [hax, hux, k1, k2, k4, k5]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w716
  · rw [ite_eq_left h1]
    obtain ⟨f, e⟩ := small_spec .nearest hx h0 (c1.1 h1)
    exact Or.inl ⟨f, Mathri.Special.Gelu.F64.to_ulp e⟩
  rw [ite_eq_right h1]
  have g1 := ge_of c1.2.1 c1.2.2 (not_lt.1 h1)
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTop64
  · rw [ite_eq_left h2, haw]
    have g2 := c2.1 h2
    have hb := bigK_spec (abs_fin hx) (by rw [toNatBits_abs64]; exact not_lt.1 h1)
      (by rw [toNatBits_abs64]; exact h2) (by rw [val_abs hx]; exact g1) (by rw [val_abs hx]; exact g2)
    rw [val_abs hx, ← erfi_odd_abs] at hb
    set K := bigK T512 words .nearest
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))
    have h46 : 46 / 2 ^ 54 * |erfi (val x)| + 2 * η ≤ 62 / 2 ^ 54 * |erfi (val x)| + 2 * η := by
      have := mul_le_mul_of_nonneg_right (by norm_num : (46 / 2 ^ 54 : ℝ) ≤ 62 / 2 ^ 54)
        (abs_nonneg (erfi (val x)))
      linarith only [this]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left hs]
      have hp := hFp (hpos hs)
      rcases hb with ⟨f, e⟩ | ⟨i, b⟩
      · refine Or.inl ⟨f, Mathri.Special.Gelu.F64.to_ulp (le_trans ?_ h46)⟩
        rw [abs_of_pos hp] at e ⊢; exact e
      · exact Or.inr ⟨i.trans (infOf_pos hp).symm, close_inf (by linarith only [b, h46])⟩
    · rw [ite_eq_right hs]
      have hn := hFn (hneg hs)
      rcases hb with ⟨f, e⟩ | ⟨i, b⟩
      · refine Or.inl ⟨neg_fin f, Mathri.Special.Gelu.F64.to_ulp (le_trans ?_ h46)⟩
        rw [val_neg f, abs_sub_comm]
        rw [abs_of_neg hn] at e ⊢
        rw [show erfi (val x) - -val K = val K - -erfi (val x) by ring]; exact e
      · refine Or.inr ⟨?_, close_inf (by linarith only [b, h46])⟩
        rw [i, neg_inf]; exact (infOf_neg hn).symm
  rw [ite_eq_right h2, ite_eq_right (by omega)]
  have g2 := erfi_top64 (ge_of c2.2.1 c2.2.2 (not_lt.1 h2))
  rw [← erfi_odd_abs] at g2
  have hinf : max64 < |erfi (val x)| + (62 / 2 ^ 54 * |erfi (val x)| + 2 * η) := by
    have : max64 < 2 ^ 1024 := by
      rw [max64_def]; exact sub_lt_self _ (by positivity)
    have h3 : 0 ≤ 62 / 2 ^ 54 * |erfi (val x)| := by positivity
    linarith only [this, g2, hη, h3]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs]
    exact Or.inr ⟨(infOf_pos (hFp (hpos hs))).symm, close_inf hinf⟩
  · rw [ite_eq_right hs]
    exact Or.inr ⟨(infOf_neg (hFn (hneg hs))).symm, close_inf hinf⟩

set_option maxRecDepth 100000 in
/-- `±0` give `±0`. -/
private theorem zeros :
    mul64M .nearest (ExecFloat.Binary.ofNatBits 0) (hornerM .nearest (mul64M .nearest
      (ExecFloat.Binary.ofNatBits 0) (ExecFloat.Binary.ofNatBits 0)) smallQ) =
        ExecFloat.Binary.ofNatBits 0 ∧
    mul64M .nearest (ExecFloat.Binary.ofNatBits 0x8000000000000000) (hornerM .nearest (mul64M .nearest
      (ExecFloat.Binary.ofNatBits 0x8000000000000000)
      (ExecFloat.Binary.ofNatBits 0x8000000000000000)) smallQ) =
        ExecFloat.Binary.ofNatBits 0x8000000000000000 := by
  constructor <;> float_decide [mul64M, add64M, f64w, hornerM, smallQ]

/-- **`mathri_erfi_p5`'s model** keeps the promise. -/
theorem erfiD_spec : ErfiSpec64 (erfiD T512 smallQ words .nearest) 5 := by
  have k1 : (BitVec.ofNat 64 w716).toNat = 0x3fdc000000000000 := by decide
  have k2 : (BitVec.ofNat 64 wTop64).toNat = 0x403ac00000000000 := by decide
  have k5 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  refine ⟨fun x hx h0 => erfiD_fin hx h0, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
    have hw := sp64_nan_word hx
    unfold erfiD
    dsimp only
    rw [hax, k1, k2, k5, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    decide
  · unfold erfiD; simp +decide only
  · unfold erfiD; simp +decide only
  · have hz := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
    unfold erfiD
    dsimp only
    rw [hax, k1, ite_eq_left (by omega)]
    have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by
      omega
    rcases this with h | h
    · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact zeros.1
    · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; exact zeros.2

end Mathri.Special.Erfi.F64
