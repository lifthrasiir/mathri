/-
The binary32 `dawson` kernel in any rounding mode (`Mathri.Special.Dawson.valM` on the words of
`Mathri.Special.Dawson.F32.Data`): for a positive finite binary32 `a ≥ 2^-13`, within `2^-49·F(a)` of `F(a)`
(`val_spec`):

* `a < 7/16`: `a·Q(a²)`, `Q` the rounded series (`abs_small_sub_le`);
* `7/16 ≤ a < 10.0625`: the cells, within `2^-50` (`cells_spec`, from the certificates by
  `poly_spec`);
* `a ≥ 10.0625`: the asymptotic expansion (`abs_asym_sub_le`, from the last cell on).
-/
module

public import Mathri.Special.Dawson.F32.Fn
import Mathri.Special.Erfcx.F32.Kernel
public import Mathri.Special.Dawson.F32.Data
public import Mathri.Special.Dawson.F32.Poly
import Mathri.Special.Dawson.F32.Cert
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Directed
import Mathri.Erf.F32.Kernel

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM hornerR hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv erfIdx erfTab erfA erfIdx_toNat div_bracket val16)
open Mathri.Erfc (erfcTabM erfcTabG wTiny)
open Mathri.Special.Erfcx (sq_onGrid pvL c32_spec w32)
open Mathri.Special.Dawson.F32.Data (V W Q words)

set_option exponentiation.threshold 2000

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]

/-! ## The cells -/

/-- The cell `i < 154`: its words in the tables and its centre. -/
private theorem cell_at {i : ℕ} (hi : i < 154) :
    (words.T.map fun T => erfTab T (BitVec.ofNat 32 i)) = W.getD i [] ∧
      isFinW (erfTab words.C (BitVec.ofNat 32 i)) = true ∧
      dq (erfTab words.C (BitVec.ofNat 32 i)) = ctr i := by
  have t := List.all_eq_true.1 F32.Cert.tables i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  exact ⟨t.1.1, t.1.2, t.2⟩

set_option maxHeartbeats 1000000 in
/-- **The cells in any mode**: `P(x - c)` within `2^-50·F(x)` of `F(x)`, at least `1/64`. -/
theorem cells_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : 0x3ee00000 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wTiny) :
    Fin64 (erfcTabM m words (extM m x) (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |val (erfcTabM m words (extM m x) (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) -
        dawsonR (F32.val x)| ≤ 1 / 2 ^ 50 * dawsonR (F32.val x) ∧ 1 / 64 ≤ dawsonR (F32.val x) := by
  unfold erfcTabM erfcTabG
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
  obtain ⟨hws, cf0, hcq⟩ := cell_at (i := q - 7) (by omega)
  rw [hws]
  obtain ⟨cf, cv⟩ := of_decodes (Erf.decodes_dq cf0)
  set cw := erfTab words.C (BitVec.ofNat 32 (q - 7)) with hcwd
  have hcv : val (f64w cw) = (2 * q + 1) / 32 := by
    show val (ExecFloat.Binary.ofNatBits cw : Binary64) = _
    rw [cv, hcq]; unfold ctr; push_cast [Nat.cast_sub hq7]; ring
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
  have hhv : |val (sub64M m (extM m x) (f64w cw))| ≤ 1 / 32 := by
    show |val (ExecFloat.Binary.sub (extM m x) (f64w cw) m)| ≤ 1 / 32
    rw [hv]; exact hh
  obtain ⟨rf, re, r64⟩ := poly_spec (by omega : q - 7 < 154)
    (fun j hj => (F32.Cert.cells_ok (by omega)).1) (F32.Cert.cells_ok (by omega)).2 m hf hhv
  have hca : (ctr (q - 7) : ℝ) + val (sub64M m (extM m x) (f64w cw)) = a := by
    show (ctr (q - 7) : ℝ) + val (ExecFloat.Binary.sub (extM m x) (f64w cw) m) = a
    rw [hv]; unfold ctr; push_cast [Nat.cast_sub hq7]; ring
  rw [hca] at re r64
  exact ⟨rf, re, r64⟩


/-! ## The small path -/

private theorem Q_fin : Q.all isFinW = true := by decide +kernel

/-- The errors of `Q`: Horner's roundings, its coefficients', and the series'. -/
private theorem small_enc : hornerE (1 / 5) (Q.map dq) +
    pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5) +
    2 * |smallC 12| * (7 / 16) ^ (2 * 12 + 2) ≤ 2 / 2 ^ 52 := by decide +kernel

private theorem small_low : 49 / 256 * pvL (1 / 5) (Q.map dq) ≤ 1 / 6 := by decide +kernel

/-- **`a < 7/16`.** -/
theorem small_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hlo : 1 / 2 ^ 13 ≤ F32.val a)
    (hhi : F32.val a ≤ 7 / 16) :
    Fin64 (mul64M m (extM m a) (hornerM m (mul64M m (extM m a) (extM m a)) Q)) ∧
      |val (mul64M m (extM m a) (hornerM m (mul64M m (extM m a) (extM m a)) Q)) -
        dawsonR (F32.val a)| ≤ 1 / 2 ^ 49 * dawsonR (F32.val a) := by
  obtain ⟨zf, zv⟩ := extM_spec m ha
  have hg := sq_onGrid ha
  set A := F32.val a
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hlo
  have hw0 : 0 ≤ A * A := mul_self_nonneg A
  have hw1 : A * A ≤ 49 / 256 := by nlinarith only [hhi, hA0]
  obtain ⟨wf, wv⟩ := mulM_exact (m := m) zf zf
    (by rw [zv, abs_of_nonneg hw0, h1023]; exact hw1.trans (by norm_num)) (by rw [zv]; exact hg)
  rw [zv] at wv
  set w := ExecFloat.Binary.mul (extM m a) (extM m a) m
  have hwR : |val w| ≤ ((1 / 5 : ℚ) : ℝ) := by
    rw [wv, abs_of_nonneg hw0]; push_cast; linarith only [hw1]
  obtain ⟨Sf, Se⟩ := Erf.hornerM_HornerErr m (R := 1 / 5) (by norm_num) (by norm_num) wf hwR
    (forall₂_dq Q_fin) (by decide +kernel) (by decide)
  rw [hornerR_eq_pv, wv] at Se
  have hser := abs_small_sub_le 12 (X := 7 / 16) hA0.le (by push_cast; exact hhi)
  rw [pow_two] at hser
  have hc := abs_pv_le (r := 1 / 5) (s := A * A) (by rw [← wv]; exact hwR)
    (padd (Q.map dq) (psmul (-1) (smallL 13)))
  rw [pv_padd, pv_psmul] at hc
  have he := (Rat.cast_le (K := ℝ)).2 small_enc
  push_cast at he hser hc Se
  set S := hornerM m w Q
  set F := dawsonR A
  have h1 : |A * val S - F| ≤ A * (2 / 2 ^ 52) := by
    have t1 := abs_sub_le (A * val S) (A * pv (smallL (12 + 1)) (A * A)) F
    have t2 : |A * val S - A * pv (smallL (12 + 1)) (A * A)| ≤
        A * (hornerE (1 / 5) (Q.map dq) +
          pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5)) := by
      rw [← mul_sub, abs_mul, abs_of_pos hA0]
      refine mul_le_mul_of_nonneg_left ?_ hA0.le
      have t3 := abs_sub_le (val S) (pv (Q.map dq) (A * A)) (pv (smallL (12 + 1)) (A * A))
      rw [neg_one_mul, ← sub_eq_add_neg] at hc
      linarith only [t3, Se, hc]
    have t4 := mul_le_mul_of_nonneg_left he hA0.le
    linarith only [t1, t2, t4, hser]
  have hQ : |pv (Q.map dq) (A * A) - 1| ≤ 1 / 6 := by
    have h := Mathri.Special.Erfcx.abs_pv_sub_le (R := 1 / 5) (a := A * A) (b := 0) (by rw [← wv]; exact hwR)
      (by rw [abs_zero]; push_cast; norm_num) (Q.map dq)
    have e0 : pv (Q.map dq) 0 = 1 := by
      have : (Q.map dq).headD 0 = 1 := by decide +kernel
      obtain ⟨c, l, hc⟩ : ∃ c l, Q.map dq = c :: l := ⟨_, _, rfl⟩
      rw [hc] at this ⊢
      simp only [List.headD_cons] at this
      simp [this]
    rw [e0, sub_zero, abs_of_nonneg hw0] at h
    have hl := (Rat.cast_le (K := ℝ)).2 small_low
    push_cast at hl
    have h0 : (0 : ℝ) ≤ (pvL (1 / 5) (Q.map dq) : ℚ) := by
      have : (0 : ℚ) ≤ pvL (1 / 5) (Q.map dq) := by decide +kernel
      exact_mod_cast this
    exact (h.trans (mul_le_mul_of_nonneg_right hw1 h0)).trans hl
  have hhE : (0 : ℝ) ≤ pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5) := by
    have : (0 : ℚ) ≤ pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5) :=
      pabs_nonneg (by norm_num) _
    exact_mod_cast this
  have hc12 : (0 : ℝ) ≤ 2 * |(smallC 12 : ℝ)| * (7 / 16) ^ (2 * 12 + 2) := by positivity
  have hSe' : |val S - pv (Q.map dq) (A * A)| ≤ 2 / 2 ^ 52 := by linarith only [Se, he, hhE, hc12]
  obtain ⟨q1, q2⟩ := abs_le.1 hQ
  obtain ⟨s1, s2⟩ := abs_le.1 hSe'
  have hS1 : 4 / 5 ≤ val S := by linarith only [q1, s1]
  have hS2 : val S ≤ 6 / 5 := by linarith only [q2, s2]
  have hAS0 : 4 / 5 * A ≤ A * val S := by
    have := mul_le_mul_of_nonneg_left hS1 hA0.le; linarith only [this]
  have hAS1 : A * val S ≤ 6 / 5 * A := by
    have := mul_le_mul_of_nonneg_left hS2 hA0.le; linarith only [this]
  have hASa : |A * val S| = A * val S := abs_of_nonneg (by linarith only [hAS0, hA0])
  obtain ⟨yf, ye⟩ := mulM_err (m := m) zf Sf (by
    rw [zv, hASa, h1023]
    have : (1 : ℝ) ≤ 2 ^ 1023 := by norm_num
    linarith only [this, hAS1, hhi])
  rw [zv, hASa, hu] at ye
  refine ⟨yf, ?_⟩
  have hη2 : 2 * η ≤ 1 / 2 ^ 60 * A := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 13) := by norm_num
    linarith only [this, hη, hlo]
  have t := abs_sub_le (val (mul64M m (extM m a) S)) (A * val S) F
  have hF : 3 / 4 * A ≤ F := by
    have := (abs_le.1 h1).2; linarith only [this, hAS0, hA0]
  linarith only [t, ye, h1, hη2, hAS1, hF, hA0]

/-! ## Large `a` -/

/-- The coefficients of the expansion in `32/x²`, over `1/(2x)`. -/
def asymL (n : ℕ) : List ℚ := (List.range n).map fun k => 2 * asymD k / 32 ^ k

/-- The value of the expansion at a rational. -/
theorem dawAsym_eq (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    dawAsym n x = (2 * x)⁻¹ * pv (asymL n) (32 / x ^ 2) := by
  unfold dawAsym asymL
  rw [pv_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [div_pow, mul_inv, pow_succ, pow_mul, inv_pow, inv_pow]
  field_simp

private theorem far_base : |(2 * (161 / 16 : ℚ))⁻¹ * pvQ (asymL 13) (32 / (161 / 16) ^ 2) -
    pvQ (tOf V 153) (1 / 32)| + 1 / 2 ^ 67 ≤ 1 / 2 ^ 55 * (2 * (161 / 16))⁻¹ := by decide +kernel

private theorem far_res : (2 * (12 : ℕ) + 1) * asymD 12 * ((161 / 16 : ℚ)⁻¹) ^ (2 * 12 + 2) ≤
    1 / 2 ^ 55 / 2 := by decide +kernel

/-- **The expansion**: `|Σ_(k ≤ 12) … - 2x·F(x)| ≤ 2^-55` for `x ≥ 161/16`. -/
theorem far_series {x : ℝ} (hx : 161 / 16 ≤ x) :
    |pv (asymL 13) (32 / x ^ 2) - 2 * x * dawsonR x| ≤ 1 / 2 ^ 55 := by
  have hx0 : 0 < x := by linarith only [hx]
  have ht := tay_spec (V := V) (i := 153) (fun j hj => (F32.Cert.cells_ok (by omega)).1)
    (h := 1 / 32) (by norm_num)
  have hb := (Rat.cast_le (K := ℝ)).2 far_base
  push_cast [pvQ_cast] at hb
  have e153 : (ctr 153 : ℝ) + 1 / 32 = 161 / 16 := by unfold ctr; norm_num
  rw [e153] at ht
  have h0 : |dawAsym (12 + 1) ((161 / 16 : ℚ) : ℝ) - dawsonR ((161 / 16 : ℚ) : ℝ)| ≤
      ((1 / 2 ^ 55 : ℚ) : ℝ) * (2 * ((161 / 16 : ℚ) : ℝ))⁻¹ := by
    push_cast
    rw [dawAsym_eq (12 + 1) (by norm_num)]
    have t := abs_sub_le ((2 * (161 / 16 : ℝ))⁻¹ * pv (asymL (12 + 1)) (32 / (161 / 16) ^ 2))
      (pv (tOf V 153) (1 / 32)) (dawsonR (161 / 16))
    have h2 : (((153 : ℕ) : ℝ) + 1) / 2 ^ 75 ≤ 1 / 2 ^ 67 := by norm_num
    linarith only [t, hb, ht, h2]
  have h := abs_asym_sub_le 12 (by norm_num) far_res h0 (x := x) (by push_cast; exact hx)
  rw [dawAsym_eq _ hx0.ne'] at h
  have e : pv (asymL (12 + 1)) (32 / x ^ 2) - 2 * x * dawsonR x =
      2 * x * ((2 * x)⁻¹ * pv (asymL (12 + 1)) (32 / x ^ 2) - dawsonR x) := by field_simp
  rw [show (13 : ℕ) = 12 + 1 from rfl, e, abs_mul, abs_of_pos (by linarith only [hx0] : 0 < 2 * x)]
  have h3 := mul_le_mul_of_nonneg_left h (by linarith only [hx0] : 0 ≤ 2 * x)
  refine h3.trans (le_of_eq ?_)
  push_cast; field_simp

private theorem asymP_fin : asymP.all isFinW = true := by decide +kernel

private theorem far_enc : hornerE (318 / 1000) (asymP.map dq) +
    pabs (padd (asymP.map dq) (psmul (-1) (asymL 13))) (318 / 1000) ≤ 5 / 2 / 2 ^ 52 := by
  decide +kernel

private theorem half_spec : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

/-- The errors put together: `F = T·G`, `T = 1/(2x)`. -/
private theorem far_real {T G t S y : ℝ} (hT : 1 / 2 ^ 200 ≤ T) (hG1 : 49 / 50 ≤ G)
    (ht : |t - T| ≤ 1 / 2 ^ 52 * T) (hS : |S - G| ≤ 3 / 2 ^ 52)
    (hy : |y - t * S| ≤ 2 * u * |t * S| + 2 * η) : |y - T * G| ≤ 1 / 2 ^ 49 * (T * G) := by
  have hη' : 2 * η ≤ 1 / 2 ^ 60 * T := by
    have : 2 * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 200) := by norm_num [η]
    linarith only [this, hT]
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  rw [hu] at hy
  have hSa : |S| ≤ G + 3 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub S G
    rw [abs_of_pos (by linarith only [hG1] : 0 < G)] at this
    linarith only [this, hS]
  have h1 : |(t - T) * S| ≤ 1 / 2 ^ 52 * T * (G + 3 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul ht hSa (abs_nonneg _) (by positivity)
  have h2 : |T * (S - G)| ≤ T * (3 / 2 ^ 52) := by
    rw [abs_mul, abs_of_pos hT0]; exact mul_le_mul_of_nonneg_left hS hT0.le
  have h3 : |t * S - T * G| ≤ 1 / 2 ^ 52 * T * (G + 3 / 2 ^ 52) + T * (3 / 2 ^ 52) := by
    have := abs_add_le ((t - T) * S) (T * (S - G))
    rw [show (t - T) * S + T * (S - G) = t * S - T * G by ring] at this
    linarith only [this, h1, h2]
  have hTG : 49 / 50 * T ≤ T * G := by
    rw [mul_comm T G]; exact mul_le_mul_of_nonneg_right hG1 hT0.le
  have h4 : |t * S| ≤ |t * S - T * G| + T * G := by
    have := abs_add_le (t * S - T * G) (T * G)
    rwa [sub_add_cancel, abs_of_pos (by linarith only [hTG, hT0] : 0 < T * G)] at this
  have h5 := abs_sub_le y (t * S) (T * G)
  have e : 1 / 2 ^ 52 * T * (G + 3 / 2 ^ 52) = 1 / 2 ^ 52 * (T * G) + 3 / 2 ^ 104 * T := by ring
  rw [e] at h3
  linarith only [h3, h4, h5, hy, hη', hTG, hT0]

private theorem far_low : 317 / 1000 * pvL (318 / 1000) (asymL 13) ≤ 1 / 50 := by decide +kernel

/-- **`a ≥ 10.0625`.** -/
theorem far_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 161 / 16 ≤ F32.val x) :
    Fin64 (farM m (extM m x)) ∧
      |val (farM m (extM m x)) - dawsonR (F32.val x)| ≤ 1 / 2 ^ 49 * dawsonR (F32.val x) := by
  obtain ⟨zf, zv⟩ := extM_spec m hx
  have hg := sq_onGrid hx
  have hmax : F32.val x ≤ 2 ^ 128 := by
    have := (le_abs_self _).trans (F32.abs_val_le_max hx)
    rw [F32.maxR, F32.posMax_eq] at this
    exact this.trans (by norm_num)
  set a := F32.val x
  set z := extM m x
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hlo
  have haa2 : a * a ≤ 2 ^ 256 := by
    have := mul_le_mul hmax hmax ha0.le (by positivity)
    exact this.trans (by norm_num)
  obtain ⟨sf, sv⟩ := mulM_exact (m := m) zf zf
    (by rw [zv, abs_of_pos (by positivity), h1023]; exact haa2.trans (by norm_num))
    (by rw [zv]; exact hg)
  rw [zv] at sv
  obtain ⟨cf, cv⟩ := c32_spec
  have hs0 : val (ExecFloat.Binary.mul z z m) ≠ 0 := by rw [sv]; positivity
  have hv1 : 32 / (a * a) ≤ 317 / 1000 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hlo]
  have hv0 : 0 < 32 / (a * a) := by positivity
  obtain ⟨vf, ve⟩ := divM_relErr m cf sf hs0
    (by rw [cv, sv, abs_of_pos hv0]
        calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 32 / 2 ^ 256 := by
              rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 by norm_cast]; norm_num
          _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) haa2)
    (by rw [cv, sv, abs_of_pos hv0, h1023]; exact hv1.trans (by norm_num))
  rw [cv, sv, abs_of_pos hv0, hu] at ve
  set v := ExecFloat.Binary.div (f64w w32) (ExecFloat.Binary.mul z z m) m
  have ve' : |val v - 32 / (a * a)| ≤ 1 / 2 ^ 53 := by linarith only [ve, hv1]
  have hvR : |val v| ≤ ((318 / 1000 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val v) (32 / (a * a))
    rw [abs_of_pos hv0] at this
    push_cast; linarith only [this, ve', hv1]
  have hVR : |32 / (a * a)| ≤ ((318 / 1000 : ℚ) : ℝ) := by
    rw [abs_of_pos hv0]; push_cast; linarith only [hv1]
  obtain ⟨Sf, Se⟩ := Erf.hornerM_HornerErr m (R := 318 / 1000) (by norm_num) (by norm_num) vf hvR
    (forall₂_dq asymP_fin) (by decide +kernel) (by decide)
  rw [hornerR_eq_pv] at Se
  have hc := abs_pv_le hvR (padd (asymP.map dq) (psmul (-1) (asymL 13)))
  rw [pv_padd, pv_psmul] at hc
  have he := (Rat.cast_le (K := ℝ)).2 far_enc
  have hL := Mathri.Special.Erfcx.abs_pv_sub_le (R := 318 / 1000) hvR hVR (asymL 13)
  have hLb : pvL (318 / 1000) (asymL 13) ≤ 1 / 10 := by decide +kernel
  have hLb' := (Rat.cast_le (K := ℝ)).2 hLb
  have hL0 : (0 : ℝ) ≤ (pvL (318 / 1000) (asymL 13) : ℚ) := by
    have : (0 : ℚ) ≤ pvL (318 / 1000) (asymL 13) := by decide +kernel
    exact_mod_cast this
  have hser := far_series hlo
  rw [pow_two] at hser
  set S := hornerM m v asymP
  have hSG : |val S - 2 * a * dawsonR a| ≤ 3 / 2 ^ 52 := by
    have t1 := abs_sub_le (val S) (pv (asymL 13) (val v)) (2 * a * dawsonR a)
    have t2 := abs_sub_le (val S) (pv (asymP.map dq) (val v)) (pv (asymL 13) (val v))
    have t3 := abs_sub_le (pv (asymL 13) (val v)) (pv (asymL 13) (32 / (a * a)))
      (2 * a * dawsonR a)
    have t4 : |val v - 32 / (a * a)| * (pvL (318 / 1000) (asymL 13) : ℚ) ≤ 1 / 2 ^ 53 * (1 / 10) := by
      push_cast at hLb'
      exact mul_le_mul ve' hLb' hL0 (by positivity)
    push_cast at he hc
    rw [neg_one_mul, ← sub_eq_add_neg] at hc
    linarith only [t1, t2, t3, t4, Se, hc, he, hL, hser]
  have hP1 : |pv (asymL 13) (32 / (a * a)) - 1| ≤ 1 / 50 := by
    have h := Mathri.Special.Erfcx.abs_pv_sub_le (R := 318 / 1000) (b := 0) hVR
      (by rw [abs_zero]; push_cast; norm_num) (asymL 13)
    have e0 : pv (asymL 13) 0 = 1 := by
      have : (asymL 13).headD 0 = 1 := by decide +kernel
      obtain ⟨c, l, hc⟩ : ∃ c l, asymL 13 = c :: l := ⟨_, _, rfl⟩
      rw [hc] at this ⊢
      simp only [List.headD_cons] at this
      simp [this]
    have hl := (Rat.cast_le (K := ℝ)).2 far_low
    push_cast at hl
    rw [e0, sub_zero, abs_of_pos hv0] at h
    exact (h.trans (mul_le_mul_of_nonneg_right hv1 hL0)).trans hl
  have hG1 : 49 / 50 - 1 / 2 ^ 55 ≤ 2 * a * dawsonR a := by
    have := (abs_le.1 hser).2; have := (abs_le.1 hP1).1; linarith
  have hG2 : 2 * a * dawsonR a ≤ 2 := by
    have := (abs_le.1 hser).1; have := (abs_le.1 hP1).2; linarith
  obtain ⟨pf, pv'⟩ := half_spec
  have hCa : 0 < 1 / 2 / a := by positivity
  have hCa1 : 1 / 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith only [hlo]
  obtain ⟨tf, te⟩ := divM_relErr m pf zf (by rw [zv]; exact ha0.ne')
    (by rw [pv', zv, abs_of_pos hCa]
        calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 / 2 ^ 128 := by
              rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 by norm_cast]; norm_num
          _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) ha0 hmax)
    (by rw [pv', zv, abs_of_pos hCa, h1023]; exact hCa1.trans (by norm_num))
  rw [pv', zv, abs_of_pos hCa, hu] at te
  set t := ExecFloat.Binary.div (f64w wHalf) z m
  have hTlo : 1 / 2 ^ 200 ≤ 1 / 2 / a := by
    calc (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 / 2 ^ 128 := by norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) ha0 hmax
  have htb : |val t| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val t) (1 / 2 / a)
    rw [abs_of_pos hCa] at this
    linarith only [this, te, hCa1]
  have hSbd : |val S| ≤ 3 := by
    obtain ⟨q1, q2⟩ := abs_le.1 hSG
    rw [abs_le]; constructor <;> linarith only [q1, q2, hG1, hG2]
  obtain ⟨yf, ye⟩ := mulM_err (m := m) tf Sf (by
    rw [abs_mul, h1023]
    exact (mul_le_mul htb hSbd (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have hG1' : 49 / 50 ≤ 2 * a * dawsonR a + 0 := by
    have h1 : 1 ≤ pv (asymL 13) (32 / (a * a)) := by
      rw [asymL, pv_map_range, Finset.sum_range_succ']
      have h0 : 0 ≤ ∑ k ∈ Finset.range 12, ((2 * asymD (k + 1) / 32 ^ (k + 1) : ℚ) : ℝ) *
          (32 / (a * a)) ^ (k + 1) := by
        refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (pow_nonneg hv0.le _)
        have := asymD_pos (k + 1)
        have h2 : (0 : ℚ) ≤ 2 * asymD (k + 1) / 32 ^ (k + 1) := by positivity
        exact_mod_cast h2
      have e1 : ((2 * asymD 0 / 32 ^ 0 : ℚ) : ℝ) * (32 / (a * a)) ^ 0 = 1 := by norm_num [asymD]
      linarith only [h0, e1]
    have := (abs_le.1 hser).2
    have h3 : (1 : ℝ) / 2 ^ 55 ≤ 1 / 100 := by norm_num
    linarith only [this, h1, h3]
  have hr := far_real hTlo (G := 2 * a * dawsonR a) (by linarith only [hG1']) (by
    linarith only [te]) hSG ye
  have e : 1 / 2 / a * (2 * a * dawsonR a) = dawsonR a := by field_simp
  rw [e] at hr
  exact ⟨yf, hr⟩

/-! ## The kernel -/

/-- **The kernel's value**, for a positive binary32 from `2^-13` on. -/
theorem val_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (hlo : 0x39000000 ≤ ExecFloat.Binary.toNatBits a) (h31 : ExecFloat.Binary.toNatBits a < 2 ^ 31) :
    Fin64 (valM m Q words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))) ∧
      |val (valM m Q words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))) - dawsonR (F32.val a)| ≤
        1 / 2 ^ 49 * dawsonR (F32.val a) := by
  have hA := Mathri.Special.Erfcx.word_A a
  have hc13 := F32.word_cmp32 ha (c := 0x39000000) (by norm_num)
  have hc7 := F32.word_cmp32 ha (c := 0x3ee00000) (by norm_num)
  have hcT := F32.word_cmp32 ha (c := 0x41210000) (by norm_num)
  have w1 : F32.wordAbs32 0x39000000 = 1 / 2 ^ 13 := by unfold F32.wordAbs32; norm_num
  have w2 : F32.wordAbs32 0x3ee00000 = 7 / 16 := by unfold F32.wordAbs32; norm_num
  have w3 : F32.wordAbs32 0x41210000 = 161 / 16 := by unfold F32.wordAbs32; norm_num
  rw [w1, Nat.mod_eq_of_lt h31, abs_of_pos hp] at hc13
  rw [w2, Nat.mod_eq_of_lt h31, abs_of_pos hp] at hc7
  rw [w3, Nat.mod_eq_of_lt h31, abs_of_pos hp] at hcT
  have h13 : 1 / 2 ^ 13 ≤ F32.val a := by
    rcases hlo.lt_or_eq with h | h
    · exact (hc13.2.2 h).le
    · exact (hc13.2.1 h.symm).ge
  unfold valM
  dsimp only
  rw [hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32)]
  by_cases hs : ExecFloat.Binary.toNatBits a < Erf.wSmall
  · rw [ite_eq_left hs, ite_eq_right (by unfold wNear; omega)]
    exact small_spec m ha h13 (hc7.1 hs).le
  · rw [ite_eq_right hs]
    unfold Erf.wSmall at hs
    by_cases ht : ExecFloat.Binary.toNatBits a < wTiny
    · rw [ite_eq_left ht]
      obtain ⟨f, e, h64⟩ := cells_spec m ha hp (by omega) ht
      refine ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (dawsonR_pos hp).le)⟩
    · rw [ite_eq_right ht]
      unfold wTiny at ht
      refine far_spec m ha ?_
      rcases (by omega : 0x41210000 ≤ ExecFloat.Binary.toNatBits a).lt_or_eq with h | h
      · exact (hcT.2.2 h).le
      · exact (hcT.2.1 h.symm).ge

end Mathri.Special.Dawson
