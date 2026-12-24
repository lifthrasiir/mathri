/-
The side test of `rootn` for `n = -4`: no Liouville bound keeps `a^(-1/4)` away from midpoints
(`Mathri.Rootn.rt_far54` stops at `-3`), so where the accurate path finds `a^(-1/4)` within
`2^-248` of a grid point `G = Q·2^g` (a midpoint for `rootn_cr`, a binary64 for `rootn_in`), the
program decides on which side of `G` the root lies with integers:

    a^(-1/4) > G  ⟺  a·G^4 < 1  ⟺  Ma·Q^4 < 2^K,   K = -(ea + 4g),   a = Ma·2^ea

`Ma < 2^53`, `Q < 2^55`: `Ma·Q^4 < 2^273`, ten limbs. `side4N` gives `1` for `<`, `2` for `=` and
`0` for `>` (`side4N_spec`). For `rootn_cr` the midpoint is never the root (`rt_noMid`), and the
word is the upper neighbour `u` for `1`, the lower `u - 1` otherwise (`rt_m4_cr`); for `rootn_in`
`1` gives `[z, z⁺]`, `0` gives `[z⁻, z]`, and `2` (the root is `z`) is left to the exact check
(`rt_m4_in`).

The words: `pM w`, `pE w` are the significand and `exponent + 4096` of a binary64 word, as
`Mathri.Rootn.powEqM`'s; `mdM u`, `mdE u` those of the midpoint between the words `u - 1` and `u`
(as `Mathri.Compoundn.midMW`, `midEW`); `aM W`, `aE W` those of `a` from `pow`'s word
`W = l64AccW a` (subnormal `a` scaled by `2^52`, top bit set).
-/
module

public import Mathri.Pow.F64.CR.TMD
public import Mathri.F64.EndsW
public import Mathri.Log2.F64.CR.AccSpec
import Mathri.Exp2.F64.CR.AccOut
import Mathri.F64.Bits
import Mathri.F64.Interval
import Mathri.F64.Ovf
import Mathri.Log2.F64.Red
import Mathri.Pow.F64.CR.AccOut

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64AccW)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Words -/

/-- The integer significand of a binary64 word `w < 2^63`. -/
def pM (w : ℕ) : ℕ := w % 2 ^ 52 + (if w / 2 ^ 52 = 0 then 0 else 2 ^ 52)

/-- `max(e, 1) + 3021` for the exponent field `e` of `w`: `val w = pM w·2^(pE w - 4096)`. -/
def pE (w : ℕ) : ℕ := max (w / 2 ^ 52) 1 + 3021

/-- The odd integer of the midpoint between the words `u - 1` and `u`. -/
def mdM (u : ℕ) : ℕ := pM (u - 1) + pM u * 2 ^ (max (u / 2 ^ 52) 1 - max ((u - 1) / 2 ^ 52) 1)

/-- The midpoint's exponent `+ 4096`: the midpoint is `mdM u·2^(mdE u - 4096)`. -/
def mdE (u : ℕ) : ℕ := max ((u - 1) / 2 ^ 52) 1 + 3020

/-- `a`'s significand from `pow`'s word `W`. -/
def aM (W : ℕ) : ℕ := pM (W % 2 ^ 63)

/-- `a`'s exponent `+ 4096` from `W` (`52` less for a scaled subnormal), as an integer. -/
def aE (W : ℕ) : ℤ := (pE (W % 2 ^ 63) : ℤ) - 52 * (W / 2 ^ 63 : ℕ)

/-- The shift `K = -(ea + 4g)` as a 64-bit word, for `a` from `W` and `g = gE - 4096`. -/
def sdK (W gE : ℕ) : ℕ := ((20480 - aE W - 4 * (gE : ℤ)) % 2 ^ 64).toNat

/-! ## The test -/

/-- **The side test**: `1` when `Ma·Q^4 < 2^K`, `2` when equal, `0` when larger (`K` a signed
word: negative means larger). `K` is capped at `320`, as the program does: for `Ma < 2^53`,
`Q < 2^55`, `Ma·Q^4 < 2^273`, so the cap changes nothing there. -/
def side4N (Ma Q K : ℕ) : ℕ :=
  if 2 ^ 63 ≤ K then 0
  else if Ma * Q ^ 4 < 2 ^ min K 320 then 1
  else if Ma * Q ^ 4 = 2 ^ min K 320 then 2
  else 0

theorem pM_pE_val {w : ℕ} (hw : w < 0x7ff0000000000000) :
    val (ExecFloat.Binary.ofNatBits w : Binary64) = pM w * (2 : ℝ) ^ ((pE w : ℤ) - 4096) := by
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
    toNatBits_ofNatBits64 w (by omega)
  have h63 : w / 2 ^ 63 = 0 := by omega
  have h2048 : w / 2 ^ 52 % 2048 = w / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  unfold pM pE
  by_cases h : w / 2 ^ 52 = 0
  · rw [val_of_word_sub _ (by rw [hb, h2048, h]), hb, h63, ite_eq_right (by norm_num),
      ite_eq_left h, h]
    norm_num
  · rw [val_of_word _ (fin_of_word hw) (by rw [hb, h2048]; exact h), hb, h63,
      ite_eq_right (by norm_num), ite_eq_right h, h2048, one_mul, Nat.add_comm (2 ^ 52),
      show ((max (w / 2 ^ 52) 1 + 3021 : ℕ) : ℤ) - 4096 = ((w / 2 ^ 52 : ℕ) : ℤ) - 1075 by omega]

/-- `a` from `pow`'s word. -/
theorem aM_aE_val {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    val x = aM (l64AccW x) * (2 : ℝ) ^ (aE (l64AccW x) - 4096) ∧ 0 < aM (l64AccW x) ∧
      aM (l64AccW x) < 2 ^ 53 ∧ 2970 ≤ aE (l64AccW x) ∧ aE (l64AccW x) ≤ 5068 := by
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x hx).2.1 (by omega); linarith only [this, hpos]
  obtain ⟨f1, hlo, -, -⟩ := Mathri.Log2.l64Pre_spec hx hpos hw63
  obtain ⟨hix1, hix2, -⟩ := Mathri.Log2.l64_word f1 hlo
  obtain ⟨sc, hsc, hW, hlog⟩ := Mathri.Log2.l64AccW_eq hx hpos
  set x' := (Mathri.Log2.l64Pre x).1 with hx'
  set ix := ExecFloat.Binary.toNatBits x' with hix
  have hpos' : 0 < val x' := lt_of_lt_of_le (by positivity) hlo
  have hm : l64AccW x % 2 ^ 63 = ix := by omega
  have hd : l64AccW x / 2 ^ 63 = sc := by omega
  have hix3 : ix < 0x7ff0000000000000 := by omega
  have hof : (ExecFloat.Binary.ofNatBits ix : Binary64) = x' := by
    rw [hix]; exact ExecFloat.Binary.ofNatBits_toNatBits x'
  have hv := pM_pE_val hix3
  rw [hof] at hv
  have hx2 : val x = val x' * (2 : ℝ) ^ (-(52 * (sc : ℤ))) := by
    have h2 : 0 < val x' * (2 : ℝ) ^ (-(52 * (sc : ℤ))) := mul_pos hpos' (by positivity)
    refine Real.logb_injOn_pos (b := 2) one_lt_two hpos h2 ?_
    rw [hlog, mul_comm (val x'), Mathri.Real.logb2_mul_zpow hpos']
    push_cast; ring
  have hE : aE (l64AccW x) = (pE ix : ℤ) - 52 * sc := by unfold aE; rw [hm, hd]
  have hM : aM (l64AccW x) = pM ix := by unfold aM; rw [hm]
  have hp : 2 ^ 52 ≤ pM ix ∧ pM ix < 2 ^ 53 := by
    unfold pM; rw [ite_eq_right (by omega : ix / 2 ^ 52 ≠ 0)]; omega
  have hp2 : 3022 ≤ pE ix ∧ pE ix ≤ 5067 := by unfold pE; omega
  refine ⟨?_, by rw [hM]; omega, by rw [hM]; exact hp.2, by rw [hE]; omega, by rw [hE]; omega⟩
  rw [hM, hE, hx2, hv, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show (pE ix : ℤ) - 4096 + -(52 * (sc : ℤ)) = (pE ix : ℤ) - 52 * sc - 4096 by ring]

/-- The next word up, in the binade of `u - 1`. -/
private theorem pM_succ {u : ℕ} (h1 : 1 ≤ u) :
    pM u * 2 ^ (max (u / 2 ^ 52) 1 - max ((u - 1) / 2 ^ 52) 1) = pM (u - 1) + 1 := by
  unfold pM
  by_cases h : u % 2 ^ 52 = 0
  · by_cases h2 : (u - 1) / 2 ^ 52 = 0
    · have hu : u = 2 ^ 52 := by omega
      subst hu; norm_num
    · have e1 : max (u / 2 ^ 52) 1 - max ((u - 1) / 2 ^ 52) 1 = 1 := by omega
      rw [e1, ite_eq_right (by omega : u / 2 ^ 52 ≠ 0), ite_eq_right h2, h]
      omega
  · have e : u / 2 ^ 52 = (u - 1) / 2 ^ 52 := by omega
    have e1 : max (u / 2 ^ 52) 1 - max ((u - 1) / 2 ^ 52) 1 = 0 := by omega
    rw [e1, pow_zero, mul_one, e]
    omega

/-- The midpoint's odd integer, from the lower word. -/
theorem mdM_eq {u : ℕ} (h1 : 1 ≤ u) : mdM u = 2 * pM (u - 1) + 1 := by
  have := pM_succ h1
  unfold mdM
  omega

/-- The values around the word `u`: `val (u - 1) = s·2^K` and the next is `(s + 1)·2^K`. -/
private theorem gap_val {u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ 0x7ff0000000000000) :
    ∃ (s : ℕ) (K : ℤ), s = pM (u - 1) ∧ K = (pE (u - 1) : ℤ) - 4096 ∧ s < 2 ^ 53 ∧
      -1074 ≤ K ∧ K ≤ 971 ∧ (K = -1074 ∨ 2 ^ 52 ≤ s) ∧
      val (ExecFloat.Binary.ofNatBits (u - 1) : Binary64) = s * (2 : ℝ) ^ K ∧
      (if u = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
          else val (ExecFloat.Binary.ofNatBits u : Binary64)) = ((s : ℝ) + 1) * (2 : ℝ) ^ K := by
  have hpos : 1 ≤ max (u / 2 ^ 52) 1 := le_max_right _ _
  refine ⟨_, _, rfl, rfl, ?_, ?_, ?_, ?_, pM_pE_val (by omega), ?_⟩
  · unfold pM; split_ifs <;> omega
  · unfold pE; omega
  · unfold pE; omega
  · unfold pM pE
    by_cases h : (u - 1) / 2 ^ 52 = 0
    · left; rw [h]; norm_num
    · right; rw [ite_eq_right h]; omega
  · have hn : (if u = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
        else val (ExecFloat.Binary.ofNatBits u : Binary64)) =
        pM u * (2 : ℝ) ^ ((pE u : ℤ) - 4096) := by
      split_ifs with h
      · subst h
        rw [show pM 0x7ff0000000000000 = 2 ^ 52 by decide,
          show (pE 0x7ff0000000000000 : ℤ) - 4096 = 972 by decide, Nat.cast_pow,
          ← zpow_natCast, Nat.cast_ofNat, ← zpow_add₀ (by norm_num)]
        norm_num
      · exact pM_pE_val (by omega)
    have e : (pE u : ℤ) - 4096 = ((pE (u - 1) : ℤ) - 4096) +
        ((max (u / 2 ^ 52) 1 - max ((u - 1) / 2 ^ 52) 1 : ℕ) : ℤ) := by
      have hm : max ((u - 1) / 2 ^ 52) 1 ≤ max (u / 2 ^ 52) 1 :=
        max_le_max (Nat.div_le_div_right (by omega)) le_rfl
      unfold pE; omega
    have hs := congrArg (fun n : ℕ => (n : ℝ)) (pM_succ h1)
    push_cast at hs
    rw [hn, e, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, ← hs]
    ring_nf

/-- The midpoint between the words `u - 1` and `u` (`u = 0x7ff0000000000000`: the upper neighbour
is `2^1024`). -/
theorem mid_val {u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ 0x7ff0000000000000) :
    (val (ExecFloat.Binary.ofNatBits (u - 1) : Binary64) +
        (if u = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
          else val (ExecFloat.Binary.ofNatBits u : Binary64))) / 2 =
      mdM u * (2 : ℝ) ^ ((mdE u : ℤ) - 4096) ∧
    0 < mdM u ∧ mdM u < 2 ^ 55 ∧ 3021 ≤ mdE u ∧ mdE u ≤ 5066 := by
  obtain ⟨s, K, hs, hK, hs53, hK1, hK2, -, hv0, hv1⟩ := gap_val h1 h2
  have hmd : mdM u = 2 * s + 1 := hs ▸ mdM_eq h1
  have hE : (mdE u : ℤ) - 4096 = K - 1 := by
    rw [hK]; unfold mdE pE; omega
  refine ⟨?_, by omega, by omega, by unfold mdE; omega, by unfold mdE; omega⟩
  rw [hv0, hv1, hmd, hE, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  push_cast; ring

/-- **What the side test decides**: for `a = Ma·2^ea > 0` and `G = Q·2^g > 0`, with the word
`K = sdK`, `side4N` compares `a·G^4` with `1`. -/
theorem side4N_spec {W gE Q : ℕ} {a : ℝ} (ha : a = aM W * (2 : ℝ) ^ (aE W - 4096))
    (hMa : 0 < aM W) (hMa' : aM W < 2 ^ 53) (hE1 : 2970 ≤ aE W) (hE2 : aE W ≤ 5068)
    (hQ : 0 < Q) (hQ' : Q < 2 ^ 55) (hg1 : 3000 ≤ gE) (hg2 : gE ≤ 5200) :
    let G := (Q : ℝ) * (2 : ℝ) ^ ((gE : ℤ) - 4096)
    (side4N (aM W) Q (sdK W gE) = 1 ↔ a * G ^ 4 < 1) ∧
      (side4N (aM W) Q (sdK W gE) = 2 ↔ a * G ^ 4 = 1) := by
  intro G
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = 20480 - aE W - 4 * (gE : ℤ) := ⟨_, rfl⟩
  have hk1 : -5400 ≤ k := by omega
  have hk2 : k ≤ 5600 := by omega
  have haG : a * G ^ 4 = ((aM W * Q ^ 4 : ℕ) : ℝ) * (2 : ℝ) ^ (-k) := by
    have e : (2 : ℝ) ^ (-k) = (2 : ℝ) ^ (aE W - 4096) * ((2 : ℝ) ^ ((gE : ℤ) - 4096)) ^ 4 := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show -k = aE W - 4096 + ((gE : ℤ) - 4096) * ((4 : ℕ) : ℤ) by push_cast; omega]
    change a * ((Q : ℝ) * (2 : ℝ) ^ ((gE : ℤ) - 4096)) ^ 4 = _
    rw [e, ha]; push_cast; ring
  have hN0 : 0 < aM W * Q ^ 4 := Nat.mul_pos hMa (pow_pos hQ 4)
  have hN : aM W * Q ^ 4 < 2 ^ 273 := by
    have h4 : Q ^ 4 ≤ (2 ^ 55) ^ 4 := Nat.pow_le_pow_left hQ'.le 4
    calc aM W * Q ^ 4 < 2 ^ 53 * (2 ^ 55) ^ 4 :=
          Nat.mul_lt_mul_of_lt_of_le hMa' h4 (by positivity)
      _ = 2 ^ 273 := by rw [← pow_mul, ← pow_add]
  have hsd : sdK W gE = (k % 2 ^ 64).toNat := by unfold sdK; rw [hk]
  obtain ⟨N, hNd⟩ : ∃ N, aM W * Q ^ 4 = N := ⟨_, rfl⟩
  rw [hNd] at haG hN0 hN
  rcases lt_or_ge k 0 with hneg | hnn
  · have hbig : 2 ^ 63 ≤ sdK W gE := by rw [hsd]; omega
    have h1 : 1 < a * G ^ 4 := by
      rw [haG]
      have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (-k) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h3 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
      rw [zpow_one] at h2
      nlinarith only [h2, h3]
    unfold side4N
    rw [ite_eq_left hbig]
    exact ⟨iff_of_false (by norm_num) (not_lt.2 h1.le), iff_of_false (by norm_num) h1.ne'⟩
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
    have hj : sdK W gE = j := by rw [hsd]; omega
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have haG' : a * G ^ 4 = (N : ℝ) / (2 : ℝ) ^ j := by
      rw [haG, zpow_neg, zpow_natCast, div_eq_mul_inv]
    have hlt : a * G ^ 4 < 1 ↔ N < 2 ^ j := by
      rw [haG', div_lt_one h2j]; exact_mod_cast Iff.rfl
    have heq : a * G ^ 4 = 1 ↔ N = 2 ^ j := by
      rw [haG', div_eq_one_iff_eq h2j.ne']; exact_mod_cast Iff.rfl
    have hcap : (N < 2 ^ min j 320 ↔ N < 2 ^ j) ∧ (N = 2 ^ min j 320 ↔ N = 2 ^ j) := by
      rcases le_total j 320 with h | h
      · rw [min_eq_left h]; exact ⟨Iff.rfl, Iff.rfl⟩
      · rw [min_eq_right h]
        have h1 : N < 2 ^ 320 := hN.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
        have h2 : N < 2 ^ j := h1.trans_le (Nat.pow_le_pow_right (by norm_num) h)
        exact ⟨iff_of_true h1 h2, iff_of_false h1.ne h2.ne⟩
    unfold side4N
    rw [hNd, hj, hlt, heq, ite_eq_right (show ¬ 2 ^ 63 ≤ j by omega), ← hcap.1, ← hcap.2]
    split_ifs with h1 h2
    · exact ⟨iff_of_true rfl h1, iff_of_false (by norm_num) h1.ne⟩
    · exact ⟨iff_of_false (by norm_num) h1, iff_of_true rfl h2⟩
    · exact ⟨iff_of_false (by norm_num) h1, iff_of_false (by norm_num) h2⟩

private theorem m4_root {a : ℝ} (ha : 0 < a) :
    0 < a ^ ((1 : ℝ) / ((-4 : ℤ) : ℝ)) ∧ (a ^ ((1 : ℝ) / ((-4 : ℤ) : ℝ))) ^ 4 = a⁻¹ := by
  refine ⟨Real.rpow_pos_of_pos ha _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_neg_one]
  rw [show (1 : ℝ) / ((-4 : ℤ) : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num]

/-- `a·G^4 = 1` is `a^(-1/4) = G`. -/
theorem m4_eq_iff {a G : ℝ} (ha : 0 < a) (hG : 0 < G) :
    a * G ^ 4 = 1 ↔ a ^ ((1 : ℝ) / ((-4 : ℤ) : ℝ)) = G := by
  obtain ⟨hr, h4⟩ := m4_root ha
  generalize a ^ ((1 : ℝ) / ((-4 : ℤ) : ℝ)) = r at hr h4 ⊢
  rw [← pow_left_inj₀ hr.le hG.le (by norm_num : (4 : ℕ) ≠ 0), h4]
  exact ⟨inv_eq_of_mul_eq_one_right, fun h => h ▸ mul_inv_cancel₀ ha.ne'⟩

/-- `a·G^4 < 1` is `G < a^(-1/4)`. -/
theorem m4_iff {a G : ℝ} (ha : 0 < a) (hG : 0 < G) :
    a * G ^ 4 < 1 ↔ G < a ^ ((1 : ℝ) / ((-4 : ℤ) : ℝ)) := by
  obtain ⟨hr, h4⟩ := m4_root ha
  generalize a ^ ((1 : ℝ) / ((-4 : ℤ) : ℝ)) = r at hr h4 ⊢
  rw [← pow_lt_pow_iff_left₀ hG.le hr.le (by norm_num : (4 : ℕ) ≠ 0), h4, inv_eq_one_div,
    lt_div_iff₀ ha, mul_comm]

/-- A real within `r/2^248` of a point at most `(s + 1)·2^K` is within `2^K/4` of it. -/
private theorem near_small {r m h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : s + 1 ≤ 2 ^ 53)
    (hm : |r - m| < r / 2 ^ 248) (hms : m ≤ (s + 1) * h) : r / 2 ^ 248 < h / 4 := by
  obtain ⟨-, h2⟩ := abs_lt.1 hm
  have h3 : (s + 1) * h ≤ 2 ^ 53 * h := mul_le_mul_of_nonneg_right hs hh.le
  have h4 : r / 2 ^ 248 ≤ r / 2 := div_le_div_of_nonneg_left hr.le (by norm_num) (by norm_num)
  have h5 : r ≤ 2 ^ 54 * h := by linarith only [h2, h3, h4, hms]
  rw [div_lt_iff₀ (by positivity)]
  linarith only [h5, hh]

/-- **`rootn_cr`'s rounding by the side**: for `r > 0` within `2^-248·r` of the midpoint `m`
between the words `u - 1` and `u`, and `r ≠ m`, the word of `RN(r)` is `u` above `m`, `u - 1`
below. -/
theorem rt_m4_cr {u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ 0x7ff0000000000000) {r : ℝ} (hr : 0 < r)
    (hm : |r - (val (ExecFloat.Binary.ofNatBits (u - 1) : Binary64) +
        (if u = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
          else val (ExecFloat.Binary.ofNatBits u : Binary64))) / 2| < r / 2 ^ 248)
    (hne : r ≠ (val (ExecFloat.Binary.ofNatBits (u - 1) : Binary64) +
        (if u = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
          else val (ExecFloat.Binary.ofNatBits u : Binary64))) / 2) :
    let m := (val (ExecFloat.Binary.ofNatBits (u - 1) : Binary64) +
        (if u = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
          else val (ExecFloat.Binary.ofNatBits u : Binary64))) / 2
    RN64 (ExecFloat.Binary.ofNatBits (if m < r then u else u - 1)) r := by
  intro m
  obtain ⟨s, K, -, -, hs53, hK1, hK2, hsn, hv0, hv1⟩ := gap_val h1 h2
  set h : ℝ := (2 : ℝ) ^ K with hh
  have hh0 : 0 < h := by positivity
  have hmv : m = (2 * (s : ℝ) + 1) * h / 2 := by
    change (_ + _) / 2 = _
    rw [hv0, hv1]; ring
  change |r - m| < r / 2 ^ 248 at hm
  change r ≠ m at hne
  have hs1 : (s : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast hs53
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsmall : r / 2 ^ 248 < h / 4 :=
    near_small hr hh0 hs1 hm (by rw [hmv]; linarith only [hh0, mul_nonneg hs0 hh0.le])
  obtain ⟨hm1, hm2⟩ := abs_lt.1 hm
  have hlo : (s : ℝ) * h < r := by linarith only [hm1, hsmall, hmv, hh0]
  have hhi : r < ((s : ℝ) + 1) * h := by linarith only [hm2, hsmall, hmv, hh0]
  have hmul : ∃ n : ℤ, Model.roundAt fmt r = n * 2 ^ K := by
    refine Mathri.Exp2.roundAt_mul_of_step hK1 ?_
    rcases hsn with h | h
    · exact .inl h
    · right
      have : (2 : ℝ) ^ 52 ≤ s := by exact_mod_cast h
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← hh,
        show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
      nlinarith only [this, hlo, hh0]
  have hrnd : ∀ M : ℕ, M ≤ 2 ^ 53 → |r - M * h| < h / 2 → Model.roundAt fmt r = M * h := by
    intro M hM hd
    have hg : OnGrid (((M : ℤ) : ℝ) * 2 ^ K) := onGrid_of_int_le M K
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hM) hK1
    have := roundAt_eq_of_near64 (M := (M : ℤ)) hmul hg (by rw [Int.cast_natCast, ← hh]; exact hd)
    rw [Int.cast_natCast] at this; exact this
  have hovf : ovf64 = (2 ^ 54 - 1) * (2 : ℝ) ^ (970 : ℤ) := by rw [ovf64_def]; norm_num
  -- below the top, the upper neighbour is finite
  have htop : u ≠ 0x7ff0000000000000 → ((s : ℝ) + 1) * h < ovf64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits u : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits u : Binary64) = ((s : ℝ) + 1) * h := by
    intro hu
    rw [ite_eq_right hu] at hv1
    have hf : Fin64 (ExecFloat.Binary.ofNatBits u : Binary64) := fin_of_word (by omega)
    refine ⟨?_, hf, hv1⟩
    have hle : h ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hK2
    have h3 : ((s : ℝ) + 1) * h ≤ 2 ^ 53 * (2 : ℝ) ^ (971 : ℤ) :=
      mul_le_mul hs1 hle hh0.le (by norm_num)
    have h4 : (2 : ℝ) ^ 53 * (2 : ℝ) ^ (971 : ℤ) = 2 ^ (1024 : ℤ) := by norm_num
    have hmax := abs_val_le_max hf
    rw [posMax_eq] at hmax
    have h5 : (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) < ovf64 := by rw [ovf64_def]; norm_num
    rw [← hv1]
    exact ((le_abs_self _).trans hmax).trans_lt h5
  -- at the top, the upper neighbour is `2^1024`
  have hinf : u = 0x7ff0000000000000 → h = (2 : ℝ) ^ (971 : ℤ) ∧ (s : ℝ) + 1 = 2 ^ 53 := by
    intro hu
    rw [ite_eq_left hu] at hv1
    have h4 : ((s : ℝ) + 1) * h ≤ 2 ^ 53 * h := mul_le_mul_of_nonneg_right hs1 hh0.le
    have h5 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 53 * (2 : ℝ) ^ (971 : ℤ) := by norm_num
    have h6 : h ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hK2
    have h7 : (2 : ℝ) ^ (971 : ℤ) ≤ h := by
      have : (2 : ℝ) ^ 53 * (2 : ℝ) ^ (971 : ℤ) ≤ 2 ^ 53 * h := by rw [← h5, hv1]; exact h4
      exact le_of_mul_le_mul_left this (by positivity)
    have h8 : h = (2 : ℝ) ^ (971 : ℤ) := le_antisymm h6 h7
    rw [h5, h8] at hv1
    exact ⟨h8, (mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (971 : ℤ) ≠ 0) hv1).symm⟩
  have h970 : (2 : ℝ) ^ (971 : ℤ) = 2 * (2 : ℝ) ^ (970 : ℤ) := by
    rw [show (971 : ℤ) = 970 + 1 by norm_num, zpow_add_one₀ (by norm_num), mul_comm]
  have htopm : u = 0x7ff0000000000000 → m = ovf64 := by
    intro hu
    obtain ⟨e1, e2⟩ := hinf hu
    have e3 : (s : ℝ) = 2 ^ 53 - 1 := by linarith only [e2]
    rw [hmv, e1, e3, hovf, h970]; ring
  split_ifs with hc
  · by_cases hu : u = 0x7ff0000000000000
    · rw [hu]
      exact rn64_inf (htopm hu ▸ hc.le)
    · obtain ⟨ho, hf, hv⟩ := htop hu
      refine rn64_fin hr.le (hhi.trans ho) hf ?_
      have := hrnd (s + 1) (by omega) (by
        rw [Nat.cast_add_one, abs_lt]
        constructor <;> linarith only [hc, hhi, hmv, hh0])
      rw [hv, this, Nat.cast_add_one]
  · have hc' : r < m := lt_of_le_of_ne (not_lt.1 hc) hne
    have hf : Fin64 (ExecFloat.Binary.ofNatBits (u - 1) : Binary64) := fin_of_word (by omega)
    have hro : r < ovf64 := by
      by_cases hu : u = 0x7ff0000000000000
      · exact htopm hu ▸ hc'
      · obtain ⟨ho, -, -⟩ := htop hu
        exact hhi.trans ho
    refine rn64_fin hr.le hro hf ?_
    rw [hv0, hrnd s (by omega) (by
      rw [abs_lt]; constructor <;> linarith only [hlo, hc', hmv, hh0])]

/-- **`rootn_in`'s cell by the side**: for `r > 0` within `2^-248·r` of the finite binary64 `z`
and `r ≠ z`, the enclosure word is `z` above `z`, `z - 1` below. -/
theorem rt_m4_in {z : ℕ} (hz : z < 0x7ff0000000000000) {r : ℝ} (hr : 0 < r)
    (hm : |r - val (ExecFloat.Binary.ofNatBits z : Binary64)| < r / 2 ^ 248)
    (hne : r ≠ val (ExecFloat.Binary.ofNatBits z : Binary64)) :
    InN64 (if val (ExecFloat.Binary.ofNatBits z : Binary64) < r then z else z - 1) r := by
  obtain ⟨hm1, hm2⟩ := abs_lt.1 hm
  have h248 : r / 2 ^ 248 ≤ r / 2 := div_le_div_of_nonneg_left hr.le (by norm_num) (by norm_num)
  split_ifs with hc
  · refine inN_step hz hc ?_
    by_cases htop : z + 1 = 0x7ff0000000000000
    · exact .inl htop
    · right
      obtain ⟨s, K, -, -, hs53, -, -, -, hv0, hv1⟩ :=
        gap_val (u := z + 1) (by omega) (by omega)
      rw [ite_eq_right htop] at hv1
      rw [Nat.add_sub_cancel] at hv0
      have hs1 : (s : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast hs53
      have hh0 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hsmall := near_small (s := s) hr hh0 hs1 hm (by rw [hv0]; linarith only [hh0])
      rw [hv1]; linarith only [hm2, hsmall, hh0, hv0]
  · have hc' : r < val (ExecFloat.Binary.ofNatBits z : Binary64) :=
      lt_of_le_of_ne (not_lt.1 hc) hne
    have hz1 : 1 ≤ z := by
      rcases Nat.eq_zero_or_pos z with h | h
      · rw [h, val_w0.2] at hc'; exact absurd hc' (not_lt.2 hr.le)
      · exact h
    obtain ⟨s, K, -, -, hs53, -, -, -, hv0, hv1⟩ := gap_val (u := z) hz1 hz.le
    rw [ite_eq_right (by omega : z ≠ 0x7ff0000000000000)] at hv1
    have hs1 : (s : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast hs53
    have hh0 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hsmall := near_small (s := s) hr hh0 hs1 hm (le_of_eq hv1)
    have e : z - 1 + 1 = z := by omega
    refine inN_step (by omega) (by rw [hv0]; linarith only [hm1, hsmall, hh0, hv1]) ?_
    right; rw [e]; exact hc'

end Mathri.Rootn
