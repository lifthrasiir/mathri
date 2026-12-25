/-
The binary32 `erfi` kernel in any rounding mode (`Mathri.Special.Erfi.erfiK` on the words of
`Mathri.Special.Erfi.F32.Data` and `exp`'s table `T512`): for `0 < x < 1254107/2^17`, within `2^-49·erfi x`
of `erfi x` (`erfiK_spec`), and the overflow (`erfi_top`, `erfi_below`).

* `x < 7/16`: `x·Q(x²)`, `x²` exact, within `2^-51` before the last product (`smallOK_spec`);
* from `7/16` on: `E·P`, `E` within `5·2^-54·e^(x²)` (`Mathri.Exp.expE_spec`), `P` the cell's
  polynomial within `2^-50·g x` of `g x = e^(-x²)·erfi x ≥ 1/64` (`ICell.ok_spec`).
-/
module

public import Mathri.Special.Erfi.F32.Fn
public import Mathri.Special.Erfi.F32.Data
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Special.Erfi.F32.Cert
import Mathri.Erf.F32.Kernel
import Mathri.F64.Mode
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Dual
import FloatLib.Numerics.Enclosure.Elementary.LogAddExp
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Erfi

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM)
open Mathri.Erf (dq isFinW erfIdx erfTab erfIdx_toNat div_bracket val16 wSmall)
open Mathri.Special.Erfi.F32.Data (cells words smallQ)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## The overflow -/

/-- `F_153` is within `2^-60` of `g`. -/
private theorem g153 {h : ℝ} (hh : |h| ≤ 1 / 32) :
    |pv (cells.getD 153 ⟨[], []⟩).F h - g (307 / 32 + h)| ≤ 1 / 2 ^ 60 := by
  have := chain F32.Cert.chainAll 153 (by norm_num) h hh
  have hc : ((ctr 153 : ℚ) : ℝ) = 307 / 32 := by unfold ctr; norm_num
  rw [hc] at this
  refine this.trans ?_
  norm_num

set_option maxRecDepth 100000 in
private theorem topQ : (Enclosure.expNeg ((1254107 / 2 ^ 17) ^ 2) 200).hi * 2 ^ 128 ≤
    evq (cells.getD 153 ⟨[], []⟩).F (1254107 / 2 ^ 17 - 307 / 32) - 1 / 2 ^ 60 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem belowQ : (evq (cells.getD 153 ⟨[], []⟩).F (10032855 / 2 ^ 20 - 307 / 32) + 1 / 2 ^ 60) *
    (1 + 1 / 2 ^ 48) ≤ (2 ^ 128 - 2 ^ 104) *
      (Enclosure.expNeg ((10032855 / 2 ^ 20) ^ 2) 200).lo := by decide +kernel

private theorem exp_inv (x : ℝ) : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
  rw [← Real.exp_add]; simp

/-- **From `1254107/2^17` on**, `erfi x ≥ 2^128`. -/
theorem erfi_top {x : ℝ} (hx : 1254107 / 2 ^ 17 ≤ x) : 2 ^ 128 ≤ erfi x := by
  refine le_trans ?_ (erfi_mono.monotone hx)
  have hc := ((Enclosure.converges_expNeg
    (by norm_num : (0 : ℚ) ≤ (1254107 / 2 ^ 17) ^ 2)).contains 200).2
  have hg := g153 (h := 1254107 / 2 ^ 17 - 307 / 32) (by rw [abs_le]; constructor <;> norm_num)
  rw [show (307 / 32 : ℝ) + (1254107 / 2 ^ 17 - 307 / 32) = 1254107 / 2 ^ 17 by ring] at hg
  have ht := (Rat.cast_le (K := ℝ)).2 topQ
  push_cast [evq_eq] at ht hc
  rw [erfi_eq]
  have h1 := exp_inv (1254107 / 2 ^ 17)
  have h2 := Real.exp_pos ((1254107 / 2 ^ 17 : ℝ) ^ 2)
  set G := g (1254107 / 2 ^ 17)
  set a := Real.exp ((1254107 / 2 ^ 17 : ℝ) ^ 2)
  set b := Real.exp (-(1254107 / 2 ^ 17 : ℝ) ^ 2)
  have h3 : b * 2 ^ 128 ≤ G := by linarith only [ht, hc, (abs_le.1 hg).2]
  have h4 := mul_le_mul_of_nonneg_left h3 h2.le
  rw [← mul_assoc, h1, one_mul] at h4
  exact h4

/-- **Up to the binary32 before it**, `erfi x` is below the largest binary32, with a margin. -/
theorem erfi_below {x : ℝ} (hx : x ≤ 10032855 / 2 ^ 20) :
    erfi x * (1 + 1 / 2 ^ 48) ≤ 2 ^ 128 - 2 ^ 104 := by
  refine le_trans (mul_le_mul_of_nonneg_right (erfi_mono.monotone hx) (by positivity)) ?_
  have hc := ((Enclosure.converges_expNeg
    (by norm_num : (0 : ℚ) ≤ (10032855 / 2 ^ 20) ^ 2)).contains 200).1
  have hg := g153 (h := 10032855 / 2 ^ 20 - 307 / 32) (by rw [abs_le]; constructor <;> norm_num)
  rw [show (307 / 32 : ℝ) + (10032855 / 2 ^ 20 - 307 / 32) = 10032855 / 2 ^ 20 by ring] at hg
  have ht := (Rat.cast_le (K := ℝ)).2 belowQ
  push_cast [evq_eq] at ht hc
  rw [erfi_eq]
  have h1 := exp_inv (10032855 / 2 ^ 20)
  have h2 := Real.exp_pos ((10032855 / 2 ^ 20 : ℝ) ^ 2)
  set G := g (10032855 / 2 ^ 20)
  set a := Real.exp ((10032855 / 2 ^ 20 : ℝ) ^ 2)
  set b := Real.exp (-(10032855 / 2 ^ 20 : ℝ) ^ 2)
  have h3 : G * (1 + 1 / 2 ^ 48) ≤ (2 ^ 128 - 2 ^ 104) * b := by
    have := (abs_le.1 hg).1
    linarith only [ht, hc, this]
  have h4 := mul_le_mul_of_nonneg_left h3 h2.le
  have h5 : a * ((2 ^ 128 - 2 ^ 104) * b) = (2 ^ 128 - 2 ^ 104) * (a * b) := by ring
  rw [h5, h1, mul_one] at h4
  linarith only [h4]

/-! ## The paths -/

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

private theorem le_big {r : ℝ} (h : |r| ≤ 2 ^ 200) : |r| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The small path's last product, on reals. -/
private theorem small_real {a H F y : ℝ} (ha : 1 / 2 ^ 149 ≤ a) (haF : a ≤ F)
    (hH : |a * H - F| ≤ 1 / 2 ^ 51 * F) (hy : |y - a * H| ≤ 2 * u * |a * H| + 2 * η) :
    |y - F| ≤ 1 / 2 ^ 49 * F := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 149) := by norm_num [η]
  rw [hu] at hy
  have hF : 0 < F := lt_of_lt_of_le (by positivity) (ha.trans haF)
  have h1 := abs_add_le (a * H - F) F
  rw [sub_add_cancel, abs_of_pos hF] at h1
  have h2 := abs_add_le (y - a * H) (a * H - F)
  rw [sub_add_sub_cancel] at h2
  linarith only [h1, h2, hy, hη, hH, ha, haF, hF]

/-- The cells' product, on reals. -/
private theorem prod_real {V X E P y : ℝ} (hV : 1 ≤ V) (hX : 1 / 64 ≤ X)
    (hE : |E - V| ≤ 5 / 2 ^ 54 * V) (hP : |P - X| ≤ 1 / 2 ^ 50 * X)
    (hy : |y - E * P| ≤ 2 * u * |E * P| + 2 * η) : |y - V * X| ≤ 1 / 2 ^ 49 * (V * X) := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at hy
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hW : 1 * (1 / 64) ≤ V * X := mul_le_mul hV hX (by norm_num) hV0
  have hη : 2 * η ≤ 1 / 2 ^ 66 * (1 / 64) := by norm_num [η]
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
  have hVX : 0 ≤ V * X := mul_nonneg hV0 hX0
  have hEPa := abs_add_le (E * P - V * X) (V * X)
  rw [sub_add_cancel, abs_of_nonneg hVX] at hEPa
  have h3 := abs_add_le (y - E * P) (E * P - V * X)
  rw [sub_add_sub_cancel] at h3
  linarith only [h3, hy, hEP, hEPa, hη, hW, hVX]

/-- The program's cell `k < 147`: its words, its center and its check. -/
private theorem cell_at {k : ℕ} (hk : k < 147) :
    (words.T.map fun T => erfTab T (BitVec.ofNat 32 k)) = (cells.getD (k + 7) ⟨[], []⟩).ws ∧
      isFinW (erfTab words.C (BitVec.ofNat 32 k)) = true ∧
      dq (erfTab words.C (BitVec.ofNat 32 k)) = ctr (k + 7) ∧
      (cells.getD (k + 7) ⟨[], []⟩).ok = true := by
  have t := List.all_eq_true.1 F32.Cert.tables k (List.mem_range.2 hk)
  have o := List.all_eq_true.1 F32.Cert.cellsAll (k + 7) (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t o
  exact ⟨t.1, t.2.1, t.2.2, o.resolve_left (by omega)⟩

set_option maxHeartbeats 1000000 in
/-- **The kernel**: for `0 < x`, below the word `wTop`, within `2^-49·erfi x` of `erfi x`. -/
theorem erfiK_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hhi : ExecFloat.Binary.toNatBits x < wTop) :
    Fin64 (erfiK m T512 smallQ words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (erfiK m T512 smallQ words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        erfi (F32.val x)| ≤ 1 / 2 ^ 49 * erfi (F32.val x) := by
  have hw := F32.bits32_lt x
  have hA : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat : Binary32) = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ExecFloat.Binary.ofNatBits_toNatBits]
  have hxm := F32.min_le_abs_val hx hp.ne'
  rw [abs_of_pos hp, show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at hxm
  obtain ⟨zf, zv⟩ := extM_spec m hx
  unfold erfiK
  dsimp only
  rw [hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  set a := F32.val x with had
  set w := ExecFloat.Binary.toNatBits x with hwd
  unfold wTop at hhi
  have hw31 : w < 2 ^ 31 := by omega
  have hmod : w % 2 ^ 31 = w := Nat.mod_eq_of_lt hw31
  have hc1 := F32.word_cmp32 hx (c := 0x3ee00000) (by norm_num)
  have hc2 := F32.word_cmp32 hx (c := 0x411916d8) (by norm_num)
  have hv1 : F32.wordAbs32 0x3ee00000 = 7 / 16 := by unfold F32.wordAbs32; norm_num
  have hv2 : F32.wordAbs32 0x411916d8 = 1254107 / 2 ^ 17 := by unfold F32.wordAbs32; norm_num
  rw [hv1] at hc1; rw [hv2] at hc2
  rw [← hwd, hmod, abs_of_pos hp] at hc1 hc2
  have ha2 : a < 1254107 / 2 ^ 17 := hc2.1 hhi
  have haa0 : 0 ≤ a * a := mul_self_nonneg a
  have haa : a * a < 93 := by
    have := mul_lt_mul'' ha2 ha2 hp.le hp.le
    refine this.trans (by norm_num)
  obtain ⟨sf, sv⟩ := mulM_exact (m := m) zf zf
    (le_big (by rw [zv, abs_of_nonneg haa0]; linarith only [haa]))
    (by rw [zv]; exact sq_onGrid hx)
  rw [zv] at sv
  set z := ExecFloat.Binary.mul (extM m x) (extM m x) m with hz
  by_cases hs : w < wSmall
  · rw [ite_eq_left hs]
    have ha7 : a < 7 / 16 := hc1.1 hs
    obtain ⟨hf, he, h100⟩ := smallOK_spec F32.Cert.small m sf hp.le ha7.le (by rw [sv]; ring)
    obtain ⟨yf, ye⟩ := mulM_err (m := m) zf hf (le_big (by
      rw [zv, abs_mul, abs_of_pos hp]
      have := mul_le_mul ha7.le h100 (abs_nonneg _) (by norm_num)
      refine this.trans (by norm_num)))
    rw [zv] at ye
    exact ⟨yf, small_real hxm (le_erfi hp.le) he ye⟩
  · rw [ite_eq_right hs]
    unfold wSmall at hs
    have ha1 : 7 / 16 ≤ a := by
      rcases Nat.lt_or_ge 0x3ee00000 w with h | h
      · exact (hc1.2.2 h).le
      · exact (hc1.2.1 (by omega)).ge
    have hE1 : 125 ≤ w / 2 ^ 23 := by omega
    have hE2 : w / 2 ^ 23 ≤ 130 := by omega
    set M := w % 2 ^ 23 + 2 ^ 23 with hMd
    set s := 146 - w / 2 ^ 23 with hsd
    set q := M / 2 ^ s with hqd
    have h16 := val16 hx hw31 (by omega) (by omega)
    rw [← hwd, ← hMd, ← hsd] at h16
    obtain ⟨b1, b2⟩ := div_bracket M s
    rw [← hqd, ← h16] at b1 b2
    have hq7 : 7 ≤ q := by
      have : (6 : ℝ) < q := by linarith only [b2, ha1]
      exact_mod_cast this
    have hq153 : q < 154 := by
      have : (q : ℝ) < 154 := by linarith only [b1, ha2]
      exact_mod_cast this
    have hidx : erfIdx (BitVec.ofNat 32 w) = BitVec.ofNat 32 (q - 7) := by
      apply BitVec.eq_of_toNat_eq
      have hq' : (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) = q := rfl
      rw [erfIdx_toNat w hw31 (by omega) (by omega) hq7, BitVec.toNat_ofNat]
      omega
    rw [hidx]
    obtain ⟨hws, hcf, hcq, hok⟩ := cell_at (k := q - 7) (by omega)
    rw [Nat.sub_add_cancel hq7] at hws hcq hok
    rw [hws]
    set wc := erfTab words.C (BitVec.ofNat 32 (q - 7)) with hwc
    obtain ⟨cf, cv⟩ := of_decodes (Erf.decodes_dq hcf)
    have hcv : val (f64w wc) = (2 * q + 1) / 32 := by
      unfold f64w; rw [cv, hcq]; unfold ctr; push_cast; ring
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
        rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-25 : ℤ)), ← abs_mul, ← hk]
        exact hh
      have h2 : |((n - (2 * q + 1) * 2 ^ 20 : ℤ) : ℝ)| ≤ 2 ^ 20 := by
        have : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
        rw [this] at h1
        generalize |((n - (2 * q + 1) * 2 ^ 20 : ℤ) : ℝ)| = y at h1 ⊢
        norm_num at h1 ⊢
        linarith only [h1]
      have h3 : ((|n - (2 * q + 1) * 2 ^ 20| : ℤ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h2
      have h4 : |n - (2 * (q : ℤ) + 1) * 2 ^ 20| ≤ 2 ^ 20 := by exact_mod_cast h3
      omega
    obtain ⟨hf, hv⟩ := subM_exact (m := m) zf cf
      (le_big (by rw [zv, hcv]; exact hh.trans (by norm_num)))
      (by rw [zv, hcv, hk]; exact onGrid_of_int _ _ hkb (by norm_num))
    rw [zv, hcv] at hv
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    obtain ⟨Pf, Pe, P64⟩ := ICell.ok_spec hok (G := fun h => g (ctr q + h)) (fun h hh' =>
      (chain F32.Cert.chainAll q hq153 h hh').trans (by
        have : (q : ℝ) ≤ 153 := by exact_mod_cast (by omega : q ≤ 153)
        linarith only [this])) m hf (by rw [hv]; exact hh)
    have hca : (ctr q : ℝ) + (a - (2 * q + 1) / 32) = a := by unfold ctr; push_cast; ring
    simp only [hv, hca] at Pe P64
    -- the exponential
    obtain ⟨Ef, Ee, -⟩ := Exp.expE_spec tab512OK m sf (by
      rw [sv, abs_of_nonneg haa0]; linarith only [haa])
    rw [sv] at Ee
    have hV1 : 1 ≤ Real.exp (a * a) := Real.one_le_exp haa0
    have hV2 : Real.exp (a * a) ≤ 2 ^ 190 := by
      have h1 := Real.exp_one_lt_d9
      have e : Real.exp 93 = Real.exp 1 ^ 93 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 ^ 93 ≤ (4 : ℝ) ^ 93 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) 93
      refine (Real.exp_le_exp.2 haa.le).trans ?_
      rw [e]; exact h2.trans (by norm_num)
    have hG2 : g a ≤ 64 := by have := g_le hp.le; linarith only [this, ha2]
    obtain ⟨yf, ye⟩ := mulM_err (m := m) Ef Pf (le_big (by
      have h1 := abs_sub_abs_le_abs_sub (val (Exp.expE T512 m z)) (Real.exp (a * a))
      rw [abs_of_pos (Real.exp_pos _)] at h1
      have h2 := abs_sub_abs_le_abs_sub (val (hornerM m (ExecFloat.Binary.sub (extM m x) (f64w wc) m)
        (cells.getD q ⟨[], []⟩).ws)) (g a)
      rw [abs_of_pos (by linarith only [P64] : 0 < g a)] at h2
      rw [abs_mul]
      have h3 := mul_le_mul (by linarith only [h1, Ee, hV2, hV1] :
          |val (Exp.expE T512 m z)| ≤ 2 ^ 191)
        (by linarith only [h2, Pe, hG2, P64] : |val (hornerM m
          (ExecFloat.Binary.sub (extM m x) (f64w wc) m) (cells.getD q ⟨[], []⟩).ws)| ≤ 2 ^ 7)
        (abs_nonneg _) (by positivity)
      refine h3.trans (by norm_num)))
    have hr := prod_real hV1 P64 Ee Pe ye
    refine ⟨yf, ?_⟩
    rw [erfi_eq, show a ^ 2 = a * a by ring]
    exact hr

end Mathri.Special.Erfi
