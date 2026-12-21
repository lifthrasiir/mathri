/-
The binary32 `erf` kernel in any rounding mode (`Mathri.Erf.erfKerM` on the words of
`Mathri.Erf.F32.Data`): for a finite binary32 `0 < x < 0x1.f64p1`, within `2^-50·erf x` of `erf x`.

* the small path (`x < 7/16`): `w = x·x`, `q = Q(w)` and `y = x·q` cost a rounding each; `Q(w)` is
  within `Mathri.Erf.smallE` of `erf x/x`, at least `smallL` (`Mathri.Erf.smallOK`);
* the cells (`7/16 ≤ x`): the index `i = ⌊16x⌋ - 7` from the word, `h = x - (2i + 15)/32` exact,
  and the cell's check (`Mathri.Erf.ECell.ok_spec`).
-/
module

public import Mathri.Erf.F32.Cert
public import Mathri.Erf.F32.HornerFma
import Mathri.F64.Mode
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerM_err)
open Mathri.Erf.F32.Data (cells words smallQ smallN smallP smallM)

set_option exponentiation.threshold 2000

/-! ## The index of the cell -/

/-- The cell's index from the word: `(mantissa + 2^23) >> (146 - e)`, less 7. -/
theorem erfIdx_toNat (w : ℕ) (hw : w < 2 ^ 31) (hE1 : 115 ≤ w / 2 ^ 23)
    (hE2 : w / 2 ^ 23 ≤ 146) (h7 : 7 ≤ (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23)) :
    (erfIdx (BitVec.ofNat 32 w)).toNat = (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) - 7 := by
  have hw' : w < 2 ^ 32 := by omega
  have hm : (BitVec.ofNat 32 w &&& 0x7fffff#32).toNat = w % 2 ^ 23 := by
    rw [BitVec.toNat_and, show (0x7fffff#32).toNat = 2 ^ 23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw']
  have hM : ((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).toNat = w % 2 ^ 23 + 2 ^ 23 := by
    rw [BitVec.toNat_add, hm, show (0x800000#32).toNat = 2 ^ 23 from rfl]
    have : w % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    omega
  have hE : (BitVec.ofNat 32 w >>> 23).toNat = w / 2 ^ 23 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw', Nat.shiftRight_eq_div_pow]
  have hs : (146#32 - BitVec.ofNat 32 w >>> 23).toNat % 32 = 146 - w / 2 ^ 23 := by
    rw [BitVec.toNat_sub, hE, show (146#32).toNat = 146 from rfl]
    omega
  have hq : ((((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32) >>>
      ((146#32 - BitVec.ofNat 32 w >>> 23).toNat % 32))).toNat =
      (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) := by
    rw [BitVec.toNat_ushiftRight, hM, hs, Nat.shiftRight_eq_div_pow]
  unfold erfIdx
  rw [BitVec.toNat_sub, hq, show (7#32).toNat = 7 from rfl]
  have : (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) ≤ w % 2 ^ 23 + 2 ^ 23 := Nat.div_le_self _ _
  have : w % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  omega

/-- `q = ⌊M/2^s⌋` brackets `M/2^s`. -/
theorem div_bracket (M s : ℕ) :
    ((M / 2 ^ s : ℕ) : ℝ) ≤ M / 2 ^ s ∧ (M : ℝ) / 2 ^ s < (M / 2 ^ s : ℕ) + 1 := by
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  have e := Nat.div_add_mod M (2 ^ s)
  have hr : M % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
  have e' : (M : ℝ) = 2 ^ s * (M / 2 ^ s : ℕ) + (M % 2 ^ s : ℕ) := by exact_mod_cast e.symm
  have hr' : ((M % 2 ^ s : ℕ) : ℝ) < 2 ^ s := by exact_mod_cast hr
  have h0 : (0 : ℝ) ≤ (M % 2 ^ s : ℕ) := Nat.cast_nonneg _
  constructor
  · rw [le_div_iff₀ h2, e']; linarith only [h0]
  · rw [div_lt_iff₀ h2, e']; linarith only [hr']

/-- The value of a positive normal word, times 16. -/
theorem val16 {x : Binary32} (hx : F32.Fin32 x) (hw : ExecFloat.Binary.toNatBits x < 2 ^ 31)
    (hE1 : 1 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23) (hE2 : ExecFloat.Binary.toNatBits x / 2 ^ 23 ≤ 146) :
    16 * F32.val x = ((ExecFloat.Binary.toNatBits x % 2 ^ 23 + 2 ^ 23 : ℕ) : ℝ) /
      2 ^ (146 - ExecFloat.Binary.toNatBits x / 2 ^ 23) := by
  set w := ExecFloat.Binary.toNatBits x with hwd
  have he : w / 2 ^ 23 % 256 = w / 2 ^ 23 := Nat.mod_eq_of_lt (by omega)
  have hv := F32.val_of_word x hx (by rw [← hwd, he]; omega)
  rw [← hwd, he, ite_eq_right (by omega), one_mul] at hv
  rw [hv, add_comm (w % 2 ^ 23)]
  have e : (((w / 2 ^ 23 : ℕ) : ℤ) - 150) = -((146 - w / 2 ^ 23 : ℕ) : ℤ) - 4 := by
    omega
  rw [e, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]
  field_simp
  norm_num

/-! ## The small path -/

/-- The last steps of the small path, on reals: `G = erf a/a`. -/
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
  have e1 : y - a * G = (y - a * q) + a * (q - G) := by ring
  have h1 : |y - a * G| ≤ |y - a * q| + a * |q - G| := by
    rw [e1]; refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_of_pos ha0]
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

/-- A finite nonzero binary32 is at least `2^-149` in magnitude. -/
private theorem abs_ge_tiny {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨mm, e, hXm, -, he⟩ := F32.onGrid_val hx
  have hm0 : mm ≠ 0 := by rintro rfl; simp [hXm] at h0
  have h1 : (1 : ℝ) ≤ |(mm : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [hXm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  have : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
  rw [this]
  have h3 : 1 * (2 : ℝ) ^ (-149 : ℤ) ≤ |(mm : ℝ)| * 2 ^ e :=
    mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
  linarith only [h3]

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
  have := neg_abs_le (s * pv cs s)
  have := (abs_le.1 hG).2
  linarith

set_option maxHeartbeats 1000000 in
/-- **The small path in any mode**, for any Horner scheme `HM` with the promise `HornerErr`. -/
theorem small_specG {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hs : F32.val x < 7 / 16) :
    Fin64 (mul64M m (extM m x) (HM m (mul64M m (extM m x) (extM m x)) smallQ)) ∧
      |val (mul64M m (extM m x) (HM m (mul64M m (extM m x) (extM m x)) smallQ)) -
        erf (F32.val x)| ≤ erfB * erf (F32.val x) := by
  set a := F32.val x with had
  obtain ⟨hzf, hzv⟩ := extM_spec m hx
  have hok := F32.Cert.small
  unfold smallOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfin, hne⟩, h8⟩, hm⟩, hqb⟩, hL⟩, hB⟩ := hok
  set Qs := smallQ.map dq with hQs
  have h8' : ∀ c ∈ Qs, |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne' : Qs ≠ [] := by simpa [hQs] using hne
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1074 := by unfold η; norm_num
  have hza : |val (extM m x)| ≤ 7 / 16 := by rw [hzv, abs_of_pos hp]; exact hs.le
  -- w = a·a
  obtain ⟨hwf, hwe, -⟩ := rm_mul m hzf hzf hza hza (by norm_num)
  rw [hzv, hu] at hwe
  set w := mul64M m (extM m x) (extM m x) with hwd
  have ha2 : a * a ≤ 49 / 256 := by
    have := mul_le_mul hs.le hs.le hp.le (by norm_num); linarith only [this]
  have haa : |a * a| = a * a := abs_of_nonneg (mul_nonneg hp.le hp.le)
  rw [haa] at hwe
  have hwa : |val w - a ^ 2| ≤ ((wW : ℚ) : ℝ) / 2 ^ 51 + 1 / 2 ^ 1000 := by
    rw [pow_two]
    have : (1 : ℝ) / 2 ^ 52 * (a * a) ≤ 49 / 256 / 2 ^ 52 := by
      have := mul_le_mul_of_nonneg_left ha2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52); linarith only [this]
    have hc : ((wW : ℚ) : ℝ) = 49 / 256 := by unfold wW; norm_num
    rw [hc]
    have : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1000 := by norm_num
    have : (49 : ℝ) / 256 / 2 ^ 52 ≤ 49 / 256 / 2 ^ 51 := by norm_num
    linarith
  have hwR : |val w| ≤ ((wR : ℚ) : ℝ) := by
    have hc : ((wR : ℚ) : ℝ) = 1 / 5 := by unfold wR; norm_num
    rw [hc]
    have := abs_sub_abs_le_abs_sub (val w) (a ^ 2)
    have hw' : ((wW : ℚ) : ℝ) = 49 / 256 := by unfold wW; norm_num
    rw [hw'] at hwa
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2), pow_two] at this
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
    linarith
  have ha2R : |a ^ 2| ≤ ((wR : ℚ) : ℝ) := by
    have hc : ((wR : ℚ) : ℝ) = 1 / 5 := by unfold wR; norm_num
    rw [hc, abs_of_nonneg (by positivity), pow_two]; linarith only [ha2]
  -- q = Q(w)
  obtain ⟨hqf, hqe⟩ := hHM m (R := wR) (by unfold wR; norm_num) (by unfold wR; norm_num)
    hwf hwR (forall₂_dq hfin) h8' hne'
  rw [hornerR_eq_pv] at hqe
  set q := HM m w smallQ with hqd
  have hlip := abs_pv_sub_le hwR ha2R Qs
  have hser := abs_sub_erf_div_le (qs := Qs) (W := wW) (N := smallN) (n := smallP) hm hp
    (by rw [pow_two]; unfold wW; push_cast; linarith only [ha2])
  set G := erf a / a with hGd
  have hlipE : (plip Qs wR : ℝ) * |val w - a ^ 2| ≤
      (plip Qs wR : ℝ) * (((wW : ℚ) : ℝ) / 2 ^ 51 + 1 / 2 ^ 1000) :=
    mul_le_mul_of_nonneg_left hwa (by exact_mod_cast plip_nonneg (by unfold wR; norm_num) Qs)
  have hqG : |val q - G| ≤ (smallE smallQ smallN smallP smallM : ℚ) := by
    unfold smallE; rw [← hQs]; push_cast
    have e : val q - G = (val q - pv Qs (val w)) + (pv Qs (val w) - pv Qs (a ^ 2)) +
        (pv Qs (a ^ 2) - G) := by ring
    rw [e]
    have t1 := abs_add_le ((val q - pv Qs (val w)) + (pv Qs (val w) - pv Qs (a ^ 2)))
      (pv Qs (a ^ 2) - G)
    have t2 := abs_add_le (val q - pv Qs (val w)) (pv Qs (val w) - pv Qs (a ^ 2))
    linarith only [t1, t2, hqe, hlip, hlipE, hser]
  -- L ≤ G
  have hLG : ((smallL smallQ smallN smallP smallM : ℚ) : ℝ) ≤ G := by
    unfold smallL; rw [← hQs]
    have := small_lower hne' (R := wR) (by unfold wR; norm_num) (s := a ^ 2) ha2R hser
    push_cast at this ⊢; exact this
  -- y = a·q
  have hqB : |val q| ≤ 2 := by
    have h1 := abs_pv_le hwR Qs
    have h2 := abs_sub_abs_le_abs_sub (val q) (pv Qs (val w))
    have h3 := (Rat.cast_le (K := ℝ)).2 hqb
    push_cast at h3
    linarith only [h1, h2, h3, hqe]
  obtain ⟨hyf, hye, -⟩ := rm_mul m hzf hqf hza hqB (by norm_num)
  rw [hzv, hu] at hye
  refine ⟨hyf, ?_⟩
  have hea : erf a = a * G := by rw [hGd]; field_simp
  rw [hea]
  have hB' := (Rat.cast_le (K := ℝ)).2 hB
  have hL' := (Rat.cast_le (K := ℝ)).2 hL
  push_cast at hB' hL'
  exact small_total (by have := abs_ge_tiny hx hp.ne'; rwa [abs_of_pos hp] at this) hL' hLG hqG
    (by linarith only [hye, hη]) (by unfold erfB at hB' ⊢; push_cast at hB' ⊢; exact hB')

/-- **The small path in any mode.** -/
theorem small_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hs : F32.val x < 7 / 16) :
    Fin64 (mul64M m (extM m x) (hornerM m (mul64M m (extM m x) (extM m x)) smallQ)) ∧
      |val (mul64M m (extM m x) (hornerM m (mul64M m (extM m x) (extM m x)) smallQ)) -
        erf (F32.val x)| ≤ erfB * erf (F32.val x) :=
  small_specG hornerM_HornerErr m hx hp hs

/-! ## The cells -/

/-- The cell `i < 56`: its words in the tables, its center and its check. -/
private theorem cell_at {i : ℕ} (hi : i < 56) :
    erfCoefs words (BitVec.ofNat 32 i) = (cells.getD i ⟨0, [], 0, 0, 0⟩).ws ∧
      erfTab words.C (BitVec.ofNat 32 i) = (cells.getD i ⟨0, [], 0, 0, 0⟩).c ∧
      dq (cells.getD i ⟨0, [], 0, 0, 0⟩).c = (2 * i + 15) / 32 ∧
      (cells.getD i ⟨0, [], 0, 0, 0⟩).ok = true := by
  have hm : i ∈ List.range 56 := List.mem_range.2 hi
  have t := List.all_eq_true.1 F32.Cert.tables i hm
  have l := List.all_eq_true.1 F32.Cert.layout i hm
  have o := List.all_eq_true.1 F32.Cert.cells_ok i hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t l
  exact ⟨t.1, t.2, l.1, o⟩

set_option maxHeartbeats 1000000 in
/-- **The cells in any mode**, for any Horner scheme `HM` with the promise `HornerErr`. -/
theorem cells_specG {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : 0x3ee00000 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wBig) :
    Fin64 (HM m (sub64M m (extM m x) (f64w (erfTab words.C
        (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))) (erfCoefs words
        (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) ∧
      |val (HM m (sub64M m (extM m x) (f64w (erfTab words.C
        (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))))) (erfCoefs words
        (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) -
        erf (F32.val x)| ≤ erfB * erf (F32.val x) := by
  set a := F32.val x with had
  set w := ExecFloat.Binary.toNatBits x with hwd
  unfold wBig at hhi
  have hw31 : w < 2 ^ 31 := by omega
  have hE1 : 125 ≤ w / 2 ^ 23 := by omega
  have hE2 : w / 2 ^ 23 ≤ 128 := by omega
  set M := w % 2 ^ 23 + 2 ^ 23 with hMd
  set s := 146 - w / 2 ^ 23 with hsd
  set q := M / 2 ^ s with hqd
  have h16 := val16 hx hw31 (by omega) (by omega)
  rw [← hwd, ← hMd, ← hsd] at h16
  obtain ⟨b1, b2⟩ := div_bracket M s
  rw [← hqd, ← h16] at b1 b2
  -- 7/16 ≤ a < 2009/512
  have hc1 := F32.word_cmp32 hx (c := 0x3ee00000) (by norm_num)
  have hc2 := F32.word_cmp32 hx (c := 0x407b2000) (by norm_num)
  have hv1 : F32.wordAbs32 0x3ee00000 = 7 / 16 := by unfold F32.wordAbs32; norm_num
  have hv2 : F32.wordAbs32 0x407b2000 = 2009 / 512 := by unfold F32.wordAbs32; norm_num
  rw [hv1] at hc1; rw [hv2] at hc2
  have hmod : w % 2 ^ 31 = w := Nat.mod_eq_of_lt hw31
  rw [← hwd, hmod, abs_of_pos hp] at hc1 hc2
  have ha1 : 7 / 16 ≤ a := by
    rcases Nat.lt_or_ge 0x3ee00000 w with h | h
    · exact (hc1.2.2 h).le
    · exact (hc1.2.1 (by omega)).ge
  have ha2 : a < 2009 / 512 := hc2.1 hhi
  have hq7 : 7 ≤ q := by
    have : (6 : ℝ) < q := by linarith only [b2, ha1]
    exact_mod_cast this
  have hq62 : q ≤ 62 := by
    have : (q : ℝ) < 63 := by linarith only [b1, ha2]
    have h' : q < 63 := by exact_mod_cast this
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
  set e := cells.getD (q - 7) ⟨0, [], 0, 0, 0⟩ with hed
  -- the center
  have hok' := hok
  unfold ECell.ok at hok'
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨cf, cv⟩ := of_decodes (decodes_dq hok'.1.1.1.1.1.1.1)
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
  obtain ⟨rf, re⟩ := ECell.ok_specG hHM hok m hf hhv
  have hca : dq e.c + val (sub64M m (extM m x) (f64w e.c)) = a := by
    show dq e.c + val (ExecFloat.Binary.sub (extM m x) (f64w e.c) m) = a
    rw [hv, hcq]; push_cast [Nat.cast_sub hq7]; ring
  rw [hca] at re
  exact ⟨rf, re⟩

/-- **The cells in any mode.** -/
theorem cells_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hlo : 0x3ee00000 ≤ ExecFloat.Binary.toNatBits x) (hhi : ExecFloat.Binary.toNatBits x < wBig) :
    Fin64 (erfTabM m words (extM m x) (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) ∧
      |val (erfTabM m words (extM m x) (erfIdx (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) -
        erf (F32.val x)| ≤ erfB * erf (F32.val x) :=
  cells_specG hornerM_HornerErr m hx hp hlo hhi

/-! ## The kernel -/

/-- **The kernel in any mode**, on the word of a finite binary32 `0 < x < 0x1.f64p1`, for any
Horner scheme `HM` with the promise `HornerErr`. -/
theorem ker_specG {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hhi : ExecFloat.Binary.toNatBits x < wBig) :
    Fin64 (erfKerG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (erfKerG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        erf (F32.val x)| ≤ erfB * erf (F32.val x) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hA : erfA (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = x := by
    unfold erfA; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ExecFloat.Binary.ofNatBits_toNatBits]
  unfold erfKerG erfTabG
  simp only [hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  unfold wSmall
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x3ee00000
  · rw [ite_eq_left hs]
    have hc := (F32.word_cmp32 hx (c := 0x3ee00000) (by norm_num)).1
    have hv : F32.wordAbs32 0x3ee00000 = 7 / 16 := by unfold F32.wordAbs32; norm_num
    rw [hv, abs_of_pos hp] at hc
    unfold wBig at hhi
    exact small_specG hHM m hx hp (hc (by omega))
  · rw [ite_eq_right hs]
    exact cells_specG hHM m hx hp (by omega) hhi

/-- **The kernel in any mode**, on the word of a finite binary32 `0 < x < 0x1.f64p1`. -/
theorem ker_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (hhi : ExecFloat.Binary.toNatBits x < wBig) :
    Fin64 (erfKerM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (erfKerM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - erf (F32.val x)| ≤
        erfB * erf (F32.val x) :=
  ker_specG hornerM_HornerErr m hx hp hhi

end Mathri.Erf
