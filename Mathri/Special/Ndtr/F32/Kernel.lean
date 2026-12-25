/-
The kernel of `ndtrf` (`Mathri.Special.Ndtr.ndtrK`) in any rounding mode: for a finite binary32 `x` with
`2^-26 ≤ |x|` and `-0x1.c76074p3 < x < 0x1.64p2`, within `2^-48·Φ(x)` of `Φ(x)` (`ndtrK_spec`).

* `z = a·K` is within `3·2^-53·t` of `t = a/√2` (`tM_spec`), on the side of `7/16` and `161/16` that
  the word of `a` tells;
* `z ≤ 7/16`: `erfSmall z` within `2^-50·erf z` of `erf z` (`erfSmall_spec`, `erff`'s certificate),
  and `|erf z - erf t| ≤ 2/√π·|z - t|`;
* `7/16 ≤ z < 161/16`: `cellM z` within `2^-50·erfcx z` of `erfcx z` (`cellM_spec`, `erfcf`'s
  certificates), and `erfcx z` within `6·2^-52·erfcx t` of `erfcx t`
  (`Mathri.Real.abs_erfcx_add_sub_le`); `Φ(-a) = e^(-a²/2)·erfcx t/2`.
-/
module

public import Mathri.Special.Ndtr.F32.Fn
public import Mathri.Special.Ndtr.Real
public import Mathri.Erfc.F32.Cert
import Mathri.Erf.F32.Cert
import Mathri.Special.Real.ErfcxLip
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerE hornerR)
open Mathri.Erf (dq erfA erfTab erfB wW wR smallE smallL smallOK forall₂_dq hornerR_eq_pv)
open Mathri.Erf.F32.Data (smallQ smallN smallP smallM)
open Mathri.Erfc (erfcxB XCell)
open Mathri.Exp (expE)
open Mathri.Erfc.F32.Data (cells words)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## `erf z` for `z ≤ 7/16` -/

/-- The last steps, on reals: `G = erf a/a`. -/
private theorem small_total {a G q y E L B : ℝ} (ha : 1 / 2 ^ 149 ≤ a) (hL : 1 ≤ L) (hLG : L ≤ G)
    (hq : |q - G| ≤ E) (hy : |y - a * q| ≤ 1 / 2 ^ 52 * |a * q| + 1 / 2 ^ 1074)
    (hB : E / L + (1 + E / L) / 2 ^ 52 + 1 / 2 ^ 900 ≤ B) : |y - a * G| ≤ B * (a * G) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hq
  have hG : 1 ≤ G := hL.trans hLG
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  set r := E / L with hr
  have hL0 : L ≠ 0 := by positivity
  have hEr : E = r * L := by rw [hr]; field_simp
  have hr0 : 0 ≤ r := div_nonneg hE0 (by linarith only [hL])
  have hErG : E ≤ r * G := by rw [hEr]; exact mul_le_mul_of_nonneg_left hLG hr0
  have hqa : |q| ≤ G + E := by
    have := abs_sub_abs_le_abs_sub q G
    rw [abs_of_pos (by linarith only [hG] : (0 : ℝ) < G)] at this; linarith only [this, hq]
  have haq : |a * q| ≤ a * G + a * E := by
    rw [abs_mul, abs_of_pos ha0, ← mul_add]; exact mul_le_mul_of_nonneg_left hqa ha0.le
  have h1 : |y - a * G| ≤ |y - a * q| + a * |q - G| := by
    rw [show y - a * G = (y - a * q) + a * (q - G) by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_of_pos ha0]
  have h2 : a * |q - G| ≤ a * E := mul_le_mul_of_nonneg_left hq ha0.le
  have h3 : a * E ≤ a * (r * G) := mul_le_mul_of_nonneg_left hErG ha0.le
  have haG : a ≤ a * G := le_mul_of_one_le_right ha0.le hG
  have h4 : (1 : ℝ) / 2 ^ 1074 ≤ a * G / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 149 / 2 ^ 900 := by norm_num
    have h' : 1 / 2 ^ 149 / 2 ^ 900 ≤ a * G / 2 ^ 900 := by gcongr; linarith only [ha, haG]
    linarith only [this, h']
  have h5 : (r + (1 + r) / 2 ^ 52 + 1 / 2 ^ 900) * (a * G) ≤ B * (a * G) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have e2 : (r + (1 + r) / 2 ^ 52 + 1 / 2 ^ 900) * (a * G) =
      a * (r * G) + (a * G + a * (r * G)) / 2 ^ 52 + a * G / 2 ^ 900 := by ring
  linarith only [h1, h2, h3, h4, h5, e2, hy, haq]

/-- The lower bound of `erf a/a` from the polynomial. -/
private theorem small_lower {qs : List ℚ} (hne : qs ≠ []) {R : ℚ} (hR : 0 ≤ R) {s G es : ℝ}
    (hs : |s| ≤ (R : ℝ)) (hG : |pv qs s - G| ≤ es) :
    ((qs.headD 0 : ℚ) : ℝ) - (R : ℝ) * (pabs qs.tail R : ℚ) - es ≤ G := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.headD_cons, List.tail_cons]
  have h1 := abs_pv_le hs cs
  have h2 : |s * pv cs s| ≤ (R : ℝ) * (pabs cs R : ℚ) := by
    rw [abs_mul]; exact mul_le_mul hs h1 (abs_nonneg _) (by exact_mod_cast hR)
  rw [pv_cons] at hG
  have h3 := neg_abs_le (s * pv cs s)
  have h4 := (abs_le.1 hG).2
  linarith only [h2, h3, h4]

set_option maxHeartbeats 1000000 in
/-- **`erf z`** within `2^-50·erf z` for a binary64 `2^-149 ≤ z ≤ 7/16`, by `erff`'s small path. -/
theorem erfSmall_spec (m : Mode) {z : Binary64} (hzf : Fin64 z) (hz1 : 1 / 2 ^ 149 ≤ val z)
    (hs : val z ≤ 7 / 16) :
    Fin64 (erfSmall m z) ∧ |val (erfSmall m z) - erf (val z)| ≤ erfB * erf (val z) := by
  set a := val z with had
  have hp : 0 < a := lt_of_lt_of_le (by norm_num) hz1
  have hok := Erf.F32.Cert.small
  unfold smallOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfin, hne⟩, h8⟩, hm⟩, hqb⟩, hL⟩, hB⟩ := hok
  set Qs := smallQ.map dq with hQs
  have h8' : ∀ c ∈ Qs, |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne' : Qs ≠ [] := by simpa [hQs] using hne
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1074 := by unfold η; norm_num
  have hza : |val z| ≤ 7 / 16 := by rw [← had, abs_of_pos hp]; exact hs
  obtain ⟨hwf, hwe, -⟩ := rm_mul m hzf hzf hza hza (by norm_num)
  rw [← had, hu] at hwe
  have ha2 : a * a ≤ 49 / 256 := by
    have := mul_le_mul hs hs hp.le (by norm_num); linarith only [this]
  rw [abs_of_nonneg (mul_nonneg hp.le hp.le)] at hwe
  unfold erfSmall
  set w := mul64M m z z with hwd
  have hcW : ((wW : ℚ) : ℝ) = 49 / 256 := by unfold wW; norm_num
  have hcR : ((wR : ℚ) : ℝ) = 1 / 5 := by unfold wR; norm_num
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  have hwa : |val w - a ^ 2| ≤ ((wW : ℚ) : ℝ) / 2 ^ 51 + 1 / 2 ^ 1000 := by
    rw [pow_two, hcW]
    have t1 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1000 := by norm_num
    linarith only [t1, hwe, hη, ha2]
  have hwR : |val w| ≤ ((wR : ℚ) : ℝ) := by
    rw [hcR]
    have := abs_sub_abs_le_abs_sub (val w) (a ^ 2)
    rw [hcW] at hwa
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2), pow_two] at this
    rw [pow_two] at hwa
    linarith only [this, hwa, h1000, ha2]
  have ha2R : |a ^ 2| ≤ ((wR : ℚ) : ℝ) := by
    rw [hcR, abs_of_nonneg (by positivity), pow_two]; linarith only [ha2]
  obtain ⟨hqf, hqe⟩ := Erf.hornerM_HornerErr m (R := wR) (by unfold wR; norm_num)
    (by unfold wR; norm_num) hwf hwR (forall₂_dq hfin) h8' hne'
  rw [hornerR_eq_pv] at hqe
  set q := hornerM m w smallQ with hqd
  have hlip := abs_pv_sub_le hwR ha2R Qs
  have hser := abs_sub_erf_div_le (qs := Qs) (W := wW) (N := smallN) (n := smallP) hm hp
    (by rw [pow_two]; unfold wW; push_cast; linarith only [ha2])
  set G := erf a / a with hGd
  have hlipE : (plip Qs wR : ℝ) * |val w - a ^ 2| ≤
      (plip Qs wR : ℝ) * (((wW : ℚ) : ℝ) / 2 ^ 51 + 1 / 2 ^ 1000) :=
    mul_le_mul_of_nonneg_left hwa (by exact_mod_cast plip_nonneg (by unfold wR; norm_num) Qs)
  have hqG : |val q - G| ≤ (smallE smallQ smallN smallP smallM : ℚ) := by
    unfold smallE; rw [← hQs]; push_cast
    rw [show val q - G = (val q - pv Qs (val w)) + (pv Qs (val w) - pv Qs (a ^ 2)) +
        (pv Qs (a ^ 2) - G) by ring]
    have t1 := abs_add_le ((val q - pv Qs (val w)) + (pv Qs (val w) - pv Qs (a ^ 2)))
      (pv Qs (a ^ 2) - G)
    have t2 := abs_add_le (val q - pv Qs (val w)) (pv Qs (val w) - pv Qs (a ^ 2))
    linarith only [t1, t2, hqe, hlip, hlipE, hser]
  have hLG : ((smallL smallQ smallN smallP smallM : ℚ) : ℝ) ≤ G := by
    unfold smallL; rw [← hQs]
    have := small_lower hne' (R := wR) (by unfold wR; norm_num) (s := a ^ 2) ha2R hser
    push_cast at this ⊢; exact this
  have hqB : |val q| ≤ 2 := by
    have h1 := abs_pv_le hwR Qs
    have h2 := abs_sub_abs_le_abs_sub (val q) (pv Qs (val w))
    have h3 := (Rat.cast_le (K := ℝ)).2 hqb
    push_cast at h3
    linarith only [h1, h2, h3, hqe]
  obtain ⟨hyf, hye, -⟩ := rm_mul m hzf hqf hza hqB (by norm_num)
  rw [← had, hu] at hye
  refine ⟨hyf, ?_⟩
  have hea : erf a = a * G := by rw [hGd]; field_simp
  rw [hea]
  have hB' := (Rat.cast_le (K := ℝ)).2 hB
  have hL' := (Rat.cast_le (K := ℝ)).2 hL
  push_cast at hB' hL'
  exact small_total hz1 hL' hLG hqG (by linarith only [hye, hη])
    (by unfold erfB at hB' ⊢; push_cast at hB' ⊢; exact hB')

/-! ## `erfcx z` for `7/16 ≤ z < 161/16` -/

/-- The cell `i < 154` of `erfcf`: its words in the tables, its center and its check. -/
private theorem cell_at {i : ℕ} (hi : i < 154) :
    (words.T.map fun T => erfTab T (BitVec.ofNat 32 i)) = (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).ws ∧
      erfTab words.C (BitVec.ofNat 32 i) = (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).c ∧
      dq (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).c = (2 * i + 15) / 32 ∧
      (cells.getD i ⟨0, [], 0, 0, 0, 0⟩).ok = true := by
  have hm : i ∈ List.range 154 := List.mem_range.2 hi
  have t := List.all_eq_true.1 Erfc.F32.Cert.tables i hm
  have l := List.all_eq_true.1 Erfc.F32.Cert.layout i hm
  have o := List.all_eq_true.1 Erfc.F32.Cert.cells_ok i hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t l
  exact ⟨t.1, t.2, l.1, o⟩

/-- The index from the word `A` of `z`, `1/4 ≤ z < 16`. -/
private theorem idx_eq {A q : ℕ} (h1 : 0x3fd0000000000000 ≤ A) (h2 : A < 0x4030000000000000)
    (hq : (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) = q) (hq7 : 7 ≤ q) (hq2 : q < 2 ^ 31) :
    idx (BitVec.ofNat 64 A) = BitVec.ofNat 32 (q - 7) := by
  have hA : A < 2 ^ 64 := by omega
  have hE : (BitVec.ofNat 64 A >>> 52).toNat = A / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA]
  have hs : (1071#64 - (BitVec.ofNat 64 A >>> 52)).toNat % 64 = 1071 - A / 2 ^ 52 := by
    rw [BitVec.toNat_sub, hE]; simp only [BitVec.toNat_ofNat]; omega
  have hm : ((BitVec.ofNat 64 A &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat =
      A % 2 ^ 52 + 2 ^ 52 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x10000000000000#64).toNat = 2 ^ 52 from rfl]
    exact Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by norm_num))
  apply BitVec.eq_of_toNat_eq
  unfold idx
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hm, hs,
    Nat.shiftRight_eq_div_pow, hq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `16z` from the word of a positive normal binary64 below `16`. -/
private theorem val16 {z : Binary64} (hz : Fin64 z) (hp : 1 / 4 ≤ val z) (h16 : val z < 16) :
    ∃ A : ℕ, ExecFloat.Binary.toNatBits z = A ∧ 0x3fd0000000000000 ≤ A ∧ A < 0x4030000000000000 ∧
      16 * val z = ((A % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) / 2 ^ (1071 - A / 2 ^ 52) := by
  have hp0 : 0 < val z := lt_of_lt_of_le (by norm_num) hp
  have hsg := val_word_sign z hz
  have hw63 : ExecFloat.Binary.toNatBits z < 2 ^ 63 := by
    by_contra h; have := hsg.2.1 (by omega); linarith only [this, hp0]
  have hv1 : wordAbs 0x3fd0000000000000 = 1 / 4 := by unfold wordAbs; norm_num
  have hv2 : wordAbs 0x4030000000000000 = 16 := by unfold wordAbs; norm_num
  have c1 := word_cmp hz (c := 0x3fd0000000000000) (by norm_num)
  have c2 := word_cmp hz (c := 0x4030000000000000) (by norm_num)
  rw [hv1, abs_of_pos hp0, Nat.mod_eq_of_lt hw63] at c1
  rw [hv2, abs_of_pos hp0, Nat.mod_eq_of_lt hw63] at c2
  have l1 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits z := by
    by_contra h; have := c1.1 (by omega); linarith only [this, hp]
  have l2 : ExecFloat.Binary.toNatBits z < 0x4030000000000000 := by
    by_contra h
    rcases Nat.lt_or_ge 0x4030000000000000 (ExecFloat.Binary.toNatBits z) with h' | h'
    · have := c2.2.2 h'; linarith only [this, h16]
    · have := c2.2.1 (by omega); linarith only [this, h16]
  refine ⟨_, rfl, l1, l2, ?_⟩
  have hv := val_word hz (by rw [Nat.mod_eq_of_lt hw63]; omega)
  rw [ite_eq_left hw63, one_mul, Nat.mod_eq_of_lt hw63] at hv
  set A := ExecFloat.Binary.toNatBits z
  rw [hv, wordAbs, add_comm (A % 2 ^ 52)]
  have e : (((A / 2 ^ 52 : ℕ) : ℤ) - 1075) = -((1071 - A / 2 ^ 52 : ℕ) : ℤ) - 4 := by omega
  rw [e, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]
  field_simp
  norm_num

/-- **`erfcx z`** within `2^-50·erfcx z` for a binary64 `7/16 ≤ z < 161/16`, by `erfcf`'s cells. -/
theorem cellM_spec (m : Mode) {z : Binary64} (hz : Fin64 z) (ha1 : 7 / 16 ≤ val z)
    (ha2 : val z < 161 / 16) :
    Fin64 (cellM m z) ∧ |val (cellM m z) - erfcx (val z)| ≤ erfcxB * erfcx (val z) ∧
      1 / 64 ≤ erfcx (val z) := by
  obtain ⟨A, hA, l1, l2, h16⟩ := val16 hz (by linarith only [ha1]) (by linarith only [ha2])
  set a := val z with had
  obtain ⟨b1, b2⟩ := Erf.div_bracket (A % 2 ^ 52 + 2 ^ 52) (1071 - A / 2 ^ 52)
  rw [← h16] at b1 b2
  set q := (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) with hqd
  have hq7 : 7 ≤ q := by
    have : (6 : ℝ) < q := by linarith only [b2, ha1]
    exact_mod_cast this
  have hq160 : q ≤ 160 := by
    have : (q : ℝ) < 161 := by linarith only [b1, ha2]
    have h' : q < 161 := by exact_mod_cast this
    omega
  have hidx : idx (bits64 z) = BitVec.ofNat 32 (q - 7) := by
    rw [show bits64 z = BitVec.ofNat 64 A by rw [← hA]]
    exact idx_eq l1 l2 hqd.symm hq7 (by omega)
  obtain ⟨hws, hcw, hcq, hok⟩ := cell_at (i := q - 7) (by omega)
  unfold cellM
  dsimp only
  rw [hidx, hws, hcw]
  set e := cells.getD (q - 7) ⟨0, [], 0, 0, 0, 0⟩ with hed
  have hok' := hok
  unfold XCell.ok at hok'
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨cf, cv⟩ := of_decodes (Erf.decodes_dq hok'.1.1.1.1.1.1.1.1.1)
  have hcv : val (f64w e.c) = (2 * q + 1) / 32 := by
    rw [show val (f64w e.c) = _ from cv, hcq]; push_cast [Nat.cast_sub hq7]; ring
  have hh : |a - (2 * q + 1) / 32| ≤ 1 / 32 := by
    rw [abs_le]; constructor <;> linarith only [b1, b2]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hz) (-2) (by
    rw [abs_of_pos (by linarith only [ha1])]
    have : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [this]; linarith only [ha1])
  have hn' : a = n * 2 ^ (-54 : ℤ) := by rw [had, hn]; norm_num
  have hk : a - (2 * q + 1) / 32 = ((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
    rw [hn']; push_cast; ring
  have hkb : |n - (2 * (q : ℤ) + 1) * 2 ^ 49| < 2 ^ 53 := by
    have h1 : |((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ)| * 2 ^ (-54 : ℤ) ≤ 1 / 32 := by
      rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-54 : ℤ)), ← abs_mul, ← hk]; exact hh
    have h2 : |((n - (2 * q + 1) * 2 ^ 49 : ℤ) : ℝ)| ≤ 2 ^ 49 := by
      have : (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 := by norm_num
      rw [this] at h1
      have := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2 ^ 54)
      field_simp at this ⊢; linarith only [this]
    have h3 : ((|n - (2 * q + 1) * 2 ^ 49| : ℤ) : ℝ) ≤ 2 ^ 49 := by exact_mod_cast h2
    have h4 : |n - (2 * (q : ℤ) + 1) * 2 ^ 49| ≤ 2 ^ 49 := by exact_mod_cast h3
    omega
  obtain ⟨hf, hv⟩ := subM_exact (m := m) hz cf
    (by rw [show val (ExecFloat.Binary.ofNatBits e.c : Binary64) = _ from hcv]
        exact hh.trans (by norm_num))
    (by rw [show val (ExecFloat.Binary.ofNatBits e.c : Binary64) = _ from hcv, ← had, hk]
        exact onGrid_of_int _ _ hkb (by norm_num))
  have hv' : val (sub64M m z (f64w e.c)) = a - (2 * q + 1) / 32 := by rw [← hcv]; exact hv
  obtain ⟨rf, re, r64⟩ := XCell.ok_specG Erf.hornerM_HornerErr hok m (h := sub64M m z (f64w e.c)) hf
    (by rw [hv']; exact hh)
  have hca : ((dq e.c : ℚ) : ℝ) + val (sub64M m z (f64w e.c)) = a := by
    rw [hv', hcq]; push_cast [Nat.cast_sub hq7]; ring
  rw [hca] at re r64
  exact ⟨rf, re, r64⟩

/-! ## `t = a/√2` -/

private theorem k_spec : Fin64 (f64w wK) ∧ val (f64w wK) = 6369051672525773 / 2 ^ 53 := by
  obtain ⟨f, v⟩ := of_decodes (w := wK) (q := 6369051672525773 / 2 ^ 53)
    (by unfold wK; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

private theorem inv_sqrt2 : |6369051672525773 / 2 ^ 53 - 1 / √(2 : ℝ)| ≤ 1 / 2 ^ 54 := by
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have e : 1 / √(2 : ℝ) = √(2 : ℝ) / 2 := by
    rw [div_eq_div_iff h2.ne' (by norm_num), Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [e, abs_le]
  have a1 : √(2 : ℝ) ≤ 2 * (6369051672525773 / 2 ^ 53 + 1 / 2 ^ 54) :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have a2 : 2 * (6369051672525773 / 2 ^ 53 - 1 / 2 ^ 54) ≤ √(2 : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  constructor <;> linarith only [a1, a2]

/-- `z = a·K` is within `3·2^-53·t` of `t = a/√2`, and near `a·K` itself. -/
theorem tM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : 1 / 2 ^ 26 ≤ F32.val x)
    (h2 : F32.val x < 16) :
    Fin64 (tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - F32.val x / √2| ≤
        3 / 2 ^ 53 * (F32.val x / √2) := by
  have hA : erfA (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = x := by
    unfold erfA
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x), ExecFloat.Binary.ofNatBits_toNatBits]
  unfold tM
  rw [hA]
  set a := F32.val x with had
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨zf, zv⟩ := extM_spec m hx
  obtain ⟨kf, kv⟩ := k_spec
  obtain ⟨tf, te, -⟩ := rm_mul (A := 16) (B := 1) m zf kf (by rw [zv, abs_of_pos ha0]; exact h2.le)
    (by rw [kv]; norm_num [abs_le]) (by norm_num)
  refine ⟨tf, ?_⟩
  rw [zv, kv, ← had] at te
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 100 := by unfold η; norm_num
  rw [hu, abs_of_pos (by positivity : (0 : ℝ) < a * (6369051672525773 / 2 ^ 53))] at te
  have hk := inv_sqrt2
  have hk1 := abs_le.1 hk
  have e : a / √2 = a * (1 / √2) := by ring
  rw [e]
  have h3 : |a * (6369051672525773 / 2 ^ 53) - a * (1 / √2)| ≤ a * (1 / 2 ^ 54) := by
    rw [← mul_sub, abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left hk ha0.le
  have h4 := abs_sub_le (val (mul64M m (extM m x) (f64w wK))) (a * (6369051672525773 / 2 ^ 53))
    (a * (1 / √2))
  have h5 : a * (6369051672525773 / 2 ^ 53 - 1 / 2 ^ 54) ≤ a * (1 / √2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hk1.2]) ha0.le
  linarith only [te, h3, h4, h5, hη, h1]

/-- `z` against `v` when `a·K` is off it. -/
private theorem tM_side (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : 1 / 2 ^ 26 ≤ F32.val x)
    (h2 : F32.val x < 16) :
    val (tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ≤
        F32.val x * (6369051672525774 / 2 ^ 53) * (1 + 3 / 2 ^ 53) ∧
      F32.val x * (6369051672525772 / 2 ^ 53) * (1 - 3 / 2 ^ 53) ≤
        val (tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) := by
  obtain ⟨-, he⟩ := tM_spec m hx h1 h2
  have ha0 : 0 < F32.val x := lt_of_lt_of_le (by norm_num) h1
  have hk := abs_le.1 inv_sqrt2
  have b1 := mul_le_mul_of_nonneg_left (by linarith only [hk.1] :
    1 / √(2 : ℝ) ≤ 6369051672525774 / 2 ^ 53) ha0.le
  have b2 := mul_le_mul_of_nonneg_left (by linarith only [hk.2] :
    6369051672525772 / 2 ^ 53 ≤ 1 / √(2 : ℝ)) ha0.le
  rw [show F32.val x / √2 = F32.val x * (1 / √2) by ring] at he
  obtain ⟨e1, e2⟩ := abs_le.1 he
  constructor
  · linarith only [e2, b1]
  · linarith only [e1, b2]

/-! ## `Φ(-a)` for `a ≥ 0x1.3cc8aap-1` -/

/-- The errors of `(E·P)·(1/2)`, on reals. -/
private theorem big_real {V X X' E P y r : ℝ} (hV : (2 : ℝ) ^ (-1002 : ℤ) ≤ V) (hX : 1 / 128 ≤ X)
    (hE : |E - V| ≤ 5 / 2 ^ 54 * V) (hP : |P - X'| ≤ 1 / 2 ^ 50 * X')
    (hX' : |X' - X| ≤ 12 / 2 ^ 53 * X)
    (hy : |y - E * P| ≤ 2 * u * |E * P| + 2 * η) (hr : |r - y * (1 / 2)| ≤ 2 * u * |y * (1 / 2)| + 2 * η) :
    |r - V * X / 2| ≤ 15 / 2 ^ 52 * (V * X / 2) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at hy hr
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hVX : 0 ≤ V * X := mul_nonneg hV0 hX0
  have hW : (2 : ℝ) ^ (-1002 : ℤ) * (1 / 128) ≤ V * X := mul_le_mul hV hX (by norm_num) hV0
  have hη : 2 * η ≤ 1 / 2 ^ 60 * (V * X) := by
    have : 2 * η ≤ 1 / 2 ^ 60 * (2 ^ (-1002 : ℤ) * (1 / 128)) := by norm_num [η]
    exact this.trans (mul_le_mul_of_nonneg_left hW (by norm_num))
  obtain ⟨x1, x2⟩ := abs_le.1 hX'
  have hPX : |P - X| ≤ (1 / 2 ^ 50 + 13 / 2 ^ 53) * X := by
    have h := abs_sub_le P X' X
    linarith only [h, hP, hX', x2, hX0]
  have hPa : |P| ≤ (1 + 1 / 2 ^ 40) * X := by
    have := abs_sub_abs_le_abs_sub P X
    rw [abs_of_nonneg hX0] at this; linarith only [this, hPX, hX0]
  have h1 : |(E - V) * P| ≤ 5 / 2 ^ 54 * V * ((1 + 1 / 2 ^ 40) * X) := by
    rw [abs_mul]; exact mul_le_mul hE hPa (abs_nonneg _) (by positivity)
  have h2 : |V * (P - X)| ≤ V * ((1 / 2 ^ 50 + 13 / 2 ^ 53) * X) := by
    rw [abs_mul, abs_of_nonneg hV0]; exact mul_le_mul_of_nonneg_left hPX hV0
  have hEP : |E * P - V * X| ≤ (5 / 2 ^ 54 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 50 + 13 / 2 ^ 53) * (V * X) := by
    have h := abs_add_le ((E - V) * P) (V * (P - X))
    rw [show (E - V) * P + V * (P - X) = E * P - V * X by ring] at h
    linarith only [h, h1, h2]
  have hEPa : |E * P| ≤ (1 + 1 / 2 ^ 40) * (V * X) := by
    have := abs_sub_abs_le_abs_sub (E * P) (V * X)
    rw [abs_of_nonneg hVX] at this; linarith only [this, hEP, hVX]
  have hy' : |y - V * X| ≤ 13 / 2 ^ 52 * (V * X) := by
    have h := abs_sub_le y (E * P) (V * X)
    linarith only [h, hy, hEP, hEPa, hη, hVX]
  have hya : |y| ≤ (1 + 1 / 2 ^ 40) * (V * X) := by
    have := abs_sub_abs_le_abs_sub y (V * X)
    rw [abs_of_nonneg hVX] at this; linarith only [this, hy', hVX]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hr
  have h := abs_sub_le r (y * (1 / 2)) (V * X / 2)
  rw [show y * (1 / 2) - V * X / 2 = (y - V * X) * (1 / 2) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  linarith only [h, hr, hy', hya, hη, hVX]

private theorem wa_mid : F32.wordAbs32 0x3f1e6455 = 10380373 / 2 ^ 24 := by
  unfold F32.wordAbs32; norm_num
private theorem wa_mid' : F32.wordAbs32 0x3f1e6454 = 10380372 / 2 ^ 24 := by
  unfold F32.wordAbs32; norm_num
private theorem wa_neg' : F32.wordAbs32 0x4163b039 = 14921785 / 2 ^ 20 := by
  unfold F32.wordAbs32; norm_num

set_option maxHeartbeats 1000000 in
/-- **`Φ(-a)`** within `15·2^-52·Φ(-a)`, for `0x1.3cc8aap-1 ≤ a < 0x1.c76074p3`. -/
theorem bigM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : wMid ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wNeg) :
    Fin64 (bigM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (bigM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - ndtr (-F32.val x)| ≤
        15 / 2 ^ 52 * ndtr (-F32.val x) := by
  set a := F32.val x with had
  have ha1 : 10380373 / 2 ^ 24 ≤ a := le_word hx hp (by norm_num) wa_mid hlo
  have ha2 : a ≤ 14921785 / 2 ^ 20 := word_le hx hp (by norm_num) wa_neg'
    (by unfold wNeg at hhi; omega)
  have ha26 : 1 / 2 ^ 26 ≤ a := le_trans (by norm_num) ha1
  have ha16 : a < 16 := lt_of_le_of_lt ha2 (by norm_num)
  obtain ⟨zf, ze⟩ := tM_spec m hx ha26 ha16
  obtain ⟨s1, s2⟩ := tM_side m hx ha26 ha16
  rw [← had] at s1 s2 ze
  have hz1 : 7 / 16 ≤ val (tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) := by
    linarith only [s2, ha1]
  have hz2 : val (tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) < 161 / 16 := by
    linarith only [s1, ha2]
  obtain ⟨Pf, Pe, P64⟩ := cellM_spec m zf hz1 hz2
  unfold bigM
  set z := tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  set P := cellM m z
  obtain ⟨Ef, Ee, EV⟩ := expHalfSq_spec m hx (by rw [abs_of_pos hp]; exact ha16)
  rw [← had] at Ee EV
  set E := expE T512 m (hsqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  set t := a / √2 with htd
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have ht1 : 7 / 16 ≤ t := by
    have hk := (abs_le.1 inv_sqrt2).2
    have := mul_le_mul_of_nonneg_left (by linarith only [hk] :
      6369051672525772 / 2 ^ 53 ≤ 1 / √(2 : ℝ)) hp.le
    rw [htd, show a / √2 = a * (1 / √2) by ring]; linarith only [this, ha1]
  have ht0 : 0 ≤ t := by linarith only [ht1]
  have hL := abs_erfcx_add_sub_le (c := t) (h := val z - t) (δ := 3 / 2 ^ 53) ht1 (by norm_num)
    (by norm_num) ze
  rw [show t + (val z - t) = val z by ring, show 4 * (3 / 2 ^ 53 : ℝ) = 12 / 2 ^ 53 by norm_num] at hL
  have hXp : 0 < erfcx t := erfcx_pos t
  have hX1 : erfcx t ≤ 1 := erfcx_le_one ht0
  have hX : 1 / 128 ≤ erfcx t := by
    have := (abs_le.1 hL).2; linarith only [this, P64, hX1]
  have hz0 : 0 ≤ val z := by linarith only [hz1]
  have hXz : erfcx (val z) ≤ 1 := erfcx_le_one hz0
  have hB : (erfcxB : ℝ) = 1 / 2 ^ 50 := by unfold erfcxB; push_cast; ring
  rw [hB] at Pe
  have hPa : |val P| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val P) (erfcx (val z))
    rw [abs_of_pos (erfcx_pos _)] at this
    linarith only [this, Pe, hXz]
  have hV1 : Real.exp (-(a ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ a ^ 2 := by positivity
    linarith only [this])
  have hEa : |val E| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val E) (Real.exp (-(a ^ 2 / 2)))
    rw [abs_of_pos (Real.exp_pos _)] at this
    linarith only [this, Ee, hV1]
  obtain ⟨yf, ye, yb⟩ := rm_mul m Ef Pf hEa hPa (by norm_num)
  obtain ⟨hhf, hhv⟩ := half_spec
  obtain ⟨rf, re, -⟩ := rm_mul (B := 1) m yf hhf yb (by rw [hhv]; norm_num [abs_le]) (by norm_num)
  rw [hhv] at re
  refine ⟨rf, ?_⟩
  rw [ndtr_neg_eq]
  exact big_real EV hX Ee Pe hL ye re

/-! ## The kernel -/

private theorem one_spec : Fin64 (f64w Erfc.wOne) ∧ val (f64w Erfc.wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := Erfc.wOne) (q := 1) (by unfold Erfc.wOne; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

/-- `1/2 ± e`, `e ≈ erf t/2`, on reals: an absolute bound. -/
private theorem small_real {F F' y e r s : ℝ} (hF0 : 0 ≤ F') (hF : F' ≤ 1 / 2)
    (hy : |y - F'| ≤ 1 / 2 ^ 50 * F') (hF' : |F' - F| ≤ 1 / 2 ^ 52)
    (he : |e - y * (1 / 2)| ≤ 2 * u * |y * (1 / 2)| + 2 * η) (hs : s = 1 ∨ s = -1)
    (hr : |r - (1 / 2 + s * e)| ≤ 2 * u * |1 / 2 + s * e| + 2 * η) :
    |r - (1 / 2 + s * (F / 2))| ≤ 1 / 2 ^ 50 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 60 := by norm_num [η]
  rw [hu] at he hr
  have hya : |y| ≤ 51 / 100 := by
    have := abs_sub_abs_le_abs_sub y F'
    rw [abs_of_nonneg hF0] at this; linarith only [this, hy, hF]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at he
  have h1 : |e - F / 2| ≤ 47 / 100 / 2 ^ 50 := by
    have a1 := abs_sub_le e (y * (1 / 2)) (F / 2)
    have a2 := abs_sub_le y F' F
    rw [show y * (1 / 2) - F / 2 = (y - F) * (1 / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at a1
    linarith only [a1, a2, he, hy, hF', hya, hF, hη]
  have hea : |e| ≤ 26 / 100 := by
    have b1 := abs_sub_abs_le_abs_sub e (y * (1 / 2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at b1
    linarith only [b1, he, hya, hη]
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2 : |1 / 2 + s * e| ≤ 76 / 100 := by
    have := abs_add_le (1 / 2) (s * e)
    rw [abs_mul, hsa, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith only [this, hea]
  have h3 := abs_sub_le r (1 / 2 + s * e) (1 / 2 + s * (F / 2))
  rw [show 1 / 2 + s * e - (1 / 2 + s * (F / 2)) = s * (e - F / 2) by ring, abs_mul, hsa,
    one_mul] at h3
  linarith only [h3, hr, h2, h1, hη]

private theorem two_div_sqrt_pi : 2 / √Real.pi < 114 / 100 := by
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith only [this]
  have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) hpi
  linarith only [this]

/-- What the small path gives: `e` finite, and `1/2 + s·e` rounded within `2^-50` of
`1/2 + s·erf(a/√2)/2`. -/
private theorem small_path (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : wLo ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wMid) :
    let e := mul64M m (erfSmall m (tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
      (f64w wHalf)
    (Fin64 (add64M m (f64w wHalf) e) ∧
      |val (add64M m (f64w wHalf) e) - ndtr (F32.val x)| ≤ 1 / 2 ^ 50) ∧
    (Fin64 (sub64M m (f64w wHalf) e) ∧
      |val (sub64M m (f64w wHalf) e) - ndtr (-F32.val x)| ≤ 1 / 2 ^ 50) ∧
    F32.val x ≤ 10380372 / 2 ^ 24 := by
  intro e
  set a := F32.val x with had
  have ha1 : 1 / 2 ^ 26 ≤ a := le_word hx hp (by norm_num) Erfc.wa_near0 hlo
  have ha2 : a ≤ 10380372 / 2 ^ 24 := word_le hx hp (by norm_num) wa_mid'
    (by unfold wMid at hhi; omega)
  have ha16 : a < 16 := lt_of_le_of_lt ha2 (by norm_num)
  obtain ⟨zf, ze⟩ := tM_spec m hx ha1 ha16
  obtain ⟨s1, s2⟩ := tM_side m hx ha1 ha16
  rw [← had] at s1 s2 ze
  have hz1 : 1 / 2 ^ 149 ≤ val (tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) := by
    have : (1 : ℝ) / 2 ^ 149 ≤ 1 / 2 ^ 28 := by norm_num
    linarith only [s2, ha1, this]
  have hz2 : val (tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ≤ 7 / 16 := by
    linarith only [s1, ha2]
  obtain ⟨yf, ye⟩ := erfSmall_spec m zf hz1 hz2
  set z := tM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  set y := erfSmall m z
  have hB : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
  rw [hB] at ye
  have hz0 : 0 < val z := lt_of_lt_of_le (by norm_num) hz1
  have hpi := two_div_sqrt_pi
  have hpi0 : 0 ≤ 2 / √Real.pi := by positivity
  have hF0 : 0 ≤ erf (val z) := erf_nonneg hz0.le
  have hF : erf (val z) ≤ 1 / 2 := by
    have h := abs_erf_sub_erf_le (val z) 0
    rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg hF0, abs_of_pos hz0] at h
    have := mul_le_mul hpi.le hz2 hz0.le (by norm_num)
    linarith only [h, this]
  have ht : a / √2 ≤ 1 / 2 := by
    have := (abs_le.1 ze).1; linarith only [this, hz2]
  have hF' : |erf (val z) - erf (a / √2)| ≤ 1 / 2 ^ 52 := by
    have h := abs_erf_sub_erf_le (val z) (a / √2)
    have h3 := mul_le_mul hpi.le ze (abs_nonneg _) (by norm_num)
    linarith only [h, h3, ht]
  have hya : |val y| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val y) (erf (val z))
    rw [abs_of_nonneg hF0] at this; linarith only [this, ye, hF]
  obtain ⟨hhf, hhv⟩ := half_spec
  obtain ⟨ef, ee, eb⟩ := rm_mul (B := 1) m yf hhf hya (by rw [hhv]; norm_num [abs_le]) (by norm_num)
  rw [hhv] at ee
  have hbig : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have ea : |val e| ≤ 3 := by linarith only [eb]
  obtain ⟨e1, e2⟩ := abs_le.1 ea
  obtain ⟨af, ae⟩ := addM_err (m := m) hhf ef (by
    rw [hhv]; exact le_trans (abs_le.2 ⟨by linarith only [e1], by linarith only [e2]⟩) hbig)
  obtain ⟨bf, be⟩ := subM_err (m := m) hhf ef (by
    rw [hhv]; exact le_trans (abs_le.2 ⟨by linarith only [e2], by linarith only [e1]⟩) hbig)
  rw [hhv] at ae be
  refine ⟨⟨af, ?_⟩, ⟨bf, ?_⟩, ha2⟩
  · rw [ndtr_eq_erf]
    have h := small_real hF0 hF ye hF' ee (.inl rfl) (by rw [one_mul]; exact ae)
    rwa [one_mul] at h
  · rw [ndtr_neg, ndtr_eq_erf]
    have h := small_real hF0 hF ye hF' ee (.inr rfl)
      (by rw [show (1 / 2 : ℝ) + -1 * val e = 1 / 2 - val e by ring]; exact be)
    rwa [show (1 / 2 : ℝ) + -1 * (erf (a / √2) / 2) = 1 - (1 / 2 + erf (a / √2) / 2) by ring] at h

/-- `Φ(-a) ≥ 1/4` for `a ≤ 0x1.3cc8a8p-1`. -/
private theorem ndtr_ge {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ 10380372 / 2 ^ 24) :
    1 / 4 + 1 / 2 ^ 20 ≤ ndtr (-a) := by
  rw [ndtr_neg, ndtr_eq_erf]
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hk := (abs_le.1 inv_sqrt2).1
  have ht : a / √2 ≤ 7 / 16 := by
    have := mul_le_mul ha (by linarith only [hk] :
      1 / √(2 : ℝ) ≤ 6369051672525774 / 2 ^ 53) (by positivity) (by norm_num)
    rw [show a / √2 = a * (1 / √2) by ring]; linarith only [this]
  have ht0 : 0 ≤ a / √2 := by positivity
  have h := abs_erf_sub_erf_le (a / √2) 0
  rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg (erf_nonneg ht0), abs_of_nonneg ht0] at h
  have := mul_le_mul two_div_sqrt_pi.le ht ht0 (by norm_num)
  linarith only [h, this]

theorem ndtr_mono {a b : ℝ} (h : a ≤ b) : ndtr a ≤ ndtr b := by
  rw [ndtr_eq_erf, ndtr_eq_erf]
  have := strictMono_erf.monotone (div_le_div_of_nonneg_right h (Real.sqrt_nonneg 2))
  linarith only [this]

/-- `Φ(-a) ≤ 43/100` for `a ≥ 0x1.3cc8aap-1`. -/
private theorem ndtr_le {a : ℝ} (ha : 10380373 / 2 ^ 24 ≤ a) : ndtr (-a) ≤ 43 / 100 := by
  have h0 : 0 ≤ a := le_trans (by norm_num) ha
  have h1 := pow_le_pow_left₀ (by norm_num) ha 2
  have h2 : Real.exp (-(a ^ 2 / 2)) ≤ 85 / 100 := by
    have h3 := Real.add_one_le_exp (a ^ 2 / 2)
    rw [Real.exp_neg]
    refine (inv_anti₀ (b := 119 / 100) (by norm_num) ?_).trans (by norm_num)
    norm_num at h1
    linarith only [h1, h3]
  have h4 := erfcx_le_one (div_nonneg h0 (Real.sqrt_nonneg 2))
  have h5 := mul_le_mul h2 h4 (erfcx_pos _).le (by norm_num)
  rw [ndtr_neg_eq]
  linarith only [h5]

/-- **The kernel's value** for `2^-26 ≤ |x|`, `-0x1.c76074p3 < x < 0x1.64p2`. -/
theorem ndtrK_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hlo : wLo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hin : (ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x < wPos) ∨
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < wNeg)) :
    Fin64 (ndtrK m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (ndtrK m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - ndtr (F32.val x)| ≤
        1 / 2 ^ 48 * ndtr (F32.val x) := by
  have hw := F32.bits32_lt x
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  have hab := F32.toNatBits_abs32 x
  have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact abs_pos.2 h0
  have hsg := F32.val_word_sign x hx
  have hawl := word_pos haf hap
  rw [← hab] at hlo hin
  have hA32 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 2 ^ 32 := by omega
  unfold ndtrK
  dsimp only
  rw [Erfc.mask_eq _ hw, ← hab]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hA32]
  have hnlo : ¬ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < wLo := by omega
  have hP : (BitVec.ofNat 32 wPos).toNat = wPos := rfl
  have hN : (BitVec.ofNat 32 wNeg).toNat = wNeg := rfl
  by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
  · have hv : F32.val x = F32.val (ExecFloat.Binary.abs x) := by
      rw [hav, abs_of_nonneg (hsg.1 hp)]
    have hhi : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < wPos := by
      rw [hab]; rw [hab] at hin; omega
    by_cases hs : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < wMid
    · simp only [hp, hs, hnlo, ite_true, ite_false]
      obtain ⟨⟨f, e⟩, -, -⟩ := small_path m haf hap hlo hs
      refine ⟨f, ?_⟩
      rw [hv]
      have h := ndtr_mono hap.le
      rw [ndtr_zero] at h
      linarith only [e, h]
    · simp only [hp, hs, hP, hhi, ite_true, ite_false]
      obtain ⟨rf, re⟩ := bigM_spec m haf hap (by omega) (by unfold wPos at hhi; unfold wNeg; omega)
      obtain ⟨hof, ov⟩ := one_spec
      have h := ndtr_le (le_word haf hap (by norm_num) wa_mid (by unfold wMid at hs; omega))
      have h0 := ndtr_pos (-F32.val (ExecFloat.Binary.abs x))
      set r := bigM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))
      set G := ndtr (-F32.val (ExecFloat.Binary.abs x)) with hG
      have hF : ndtr (F32.val x) = 1 - G := by rw [hG, ndtr_neg, hv]; ring
      obtain ⟨r1, r2⟩ := abs_le.1 re
      have hra : |1 - val r| ≤ 1 := abs_le.2 ⟨by linarith only [r2, h], by linarith only [r1, h0]⟩
      obtain ⟨yf, ye⟩ := subM_err (m := m) hof rf (by
        rw [ov]; exact hra.trans (by norm_num))
      rw [ov] at ye
      have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
      have hη : 2 * η ≤ 1 / 2 ^ 60 := by norm_num [η]
      rw [hu] at ye
      refine ⟨yf, ?_⟩
      rw [hF]
      have h3 := abs_sub_le (val (sub64M m (f64w Erfc.wOne) r)) (1 - val r) (1 - G)
      rw [show 1 - val r - (1 - G) = -(val r - G) by ring, abs_neg] at h3
      have ye' : |val (sub64M m (f64w Erfc.wOne) r) - (1 - val r)| ≤ 1 / 2 ^ 52 * |1 - val r| + 2 * η :=
        ye
      linarith only [h3, ye', hra, hη, re, h, h0]
  · have hn : F32.val x < 0 := lt_of_le_of_ne (hsg.2.1 (by omega)) h0
    have hv : F32.val x = -F32.val (ExecFloat.Binary.abs x) := by
      rw [hav, abs_of_neg hn, neg_neg]
    have hhi : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < wNeg := by omega
    by_cases hs : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < wMid
    · simp only [hp, hs, hnlo, ite_true, ite_false]
      obtain ⟨-, ⟨f, e⟩, ha⟩ := small_path m haf hap hlo hs
      refine ⟨f, ?_⟩
      rw [hv]
      have h := ndtr_ge hap.le ha
      linarith only [e, h]
    · simp only [hp, hs, hN, hhi, ite_true, ite_false]
      obtain ⟨rf, re⟩ := bigM_spec m haf hap (by omega) hhi
      refine ⟨rf, ?_⟩
      rw [hv]
      have h0 := ndtr_pos (-F32.val (ExecFloat.Binary.abs x))
      linarith only [re, h0]

end Mathri.Special.Ndtr
