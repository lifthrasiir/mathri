/-
The Cody–Waite reduction of the faithful binary64 `sin`, for `2^-27 ≤ |x| < 2^30` (`cos` takes it
from `2^-27`, `sin` from `2^-26`):

    kf0 = fma(x, INV, SHIFT)          k = kf0 - SHIFT, the integer nearest x·INV; its word holds k
    r1  = fma(k, -P1, x)              exact
    w   = k·P2,  we = fma(k, P2, -w)  TwoProd
    rh  = r1 - w                      Fast2Sum with the next line
    rl  = ((r1 - rh) - w) - fma(k, P3, we)

`INV ≈ 128/π`, `SHIFT = 1.5·2^52`, `P1 + P2 + P3 = π/128` to `2^-169`. The result: the table
index `k mod 256` and `(rh, rl)` with `rh + rl = x - kπ/128` to `2^-104·|r| + 2^-127`.
-/
module

public import Mathri.Sin.F32.CR.Fast
import Mathri.Sin.F64.Kernel
public import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `-P1`, `P2`, `P3`: `π/128` in three parts. -/
def wNP1 : Nat := 0xbf9921fb54442d18
def wP2 : Nat := 0x3c31a62633145c07
def wP3 : Nat := 0xb8bf1976b7ed8fbc

def qP1 : ℚ := 884279719003555 / 2 ^ 55
def qP2 : ℚ := 4967757600021511 / 5192296858534827628530496329220096
def qP3 : ℚ := -2188430490166255 / 93536104789177786765035829293842113257979682750464

/-- The reduction: `(kf0, rh, rl)`. -/
def d1CWF (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let INV : Binary64 := ExecFloat.Binary.ofNatBits wMK
  let SHIFT : Binary64 := ExecFloat.Binary.ofNatBits wC
  let NP1 : Binary64 := ExecFloat.Binary.ofNatBits wNP1
  let P2 : Binary64 := ExecFloat.Binary.ofNatBits wP2
  let P3 : Binary64 := ExecFloat.Binary.ofNatBits wP3
  let kf0 := ExecFloat.Binary.fma x INV SHIFT
  let kf := kf0 - SHIFT
  let r1 := ExecFloat.Binary.fma kf NP1 x
  let w := kf * P2
  let we := ExecFloat.Binary.fma kf P2 (-w)
  let rh := r1 - w
  (kf0, rh, ((r1 - rh) - w) - ExecFloat.Binary.fma kf P3 we)

/-- The short reduction: `(kf0, rh, -RN(k·P3 + we))`, `rh` as in `d1CWF`. Without the rounding error
of `rh`, `rh + rl` is within `2^-52·|r|` of `r` rather than `2^-62·|r|`: enough below `p = 10`. -/
def d1CWF5 (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let INV : Binary64 := ExecFloat.Binary.ofNatBits wMK
  let SHIFT : Binary64 := ExecFloat.Binary.ofNatBits wC
  let NP1 : Binary64 := ExecFloat.Binary.ofNatBits wNP1
  let P2 : Binary64 := ExecFloat.Binary.ofNatBits wP2
  let P3 : Binary64 := ExecFloat.Binary.ofNatBits wP3
  let kf0 := ExecFloat.Binary.fma x INV SHIFT
  let kf := kf0 - SHIFT
  let r1 := ExecFloat.Binary.fma kf NP1 x
  let w := kf * P2
  let we := ExecFloat.Binary.fma kf P2 (-w)
  let rh := r1 - w
  (kf0, rh, -ExecFloat.Binary.fma kf P3 we)

set_option maxRecDepth 10000 in
theorem d1CW_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wNP1 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wNP1 : Binary64) = -qP1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wP2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wP2 : Binary64) = qP2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wP3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wP3 : Binary64) = qP3) := by
  refine ⟨?_, of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩
  have := of_decodes (w := wNP1) (q := -qP1) (by decide +kernel)
  push_cast at this; exact this

/-- `P1 + P2 + P3` is `π/128` to `2^-169`. -/
theorem d1_P123 : |Real.pi / 128 - ((qP1 : ℝ) + qP2 + qP3)| ≤ 1 / 2 ^ 169 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  unfold Mathri.Real.piLo at h1; unfold Mathri.Real.piHi at h2
  unfold qP1 qP2 qP3
  push_cast at h1 h2 ⊢
  rw [abs_le]; constructor <;> linarith

/-- The first step: `kf0 = SHIFT + k`, `k` the integer nearest `x·INV`, read from the word, and
`kf0 - SHIFT = k` exactly. -/
theorem d1CW_index {x : Binary64} (hx : Fin64 x) (hhi : |val x| < 2 ^ 30) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (d1CWF x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 (d1CWF x).1 ∧
      Fin64 ((d1CWF x).1 - ExecFloat.Binary.ofNatBits wC) ∧
      val ((d1CWF x).1 - ExecFloat.Binary.ofNatBits wC) = K ∧
      |(K : ℝ) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ∧ |K| ≤ 2 ^ 36 := by
  obtain ⟨-, -, ⟨hMKf, hMKv⟩, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at hMKv hCv
  set X := val x with hXdef
  set MK : Binary64 := ExecFloat.Binary.ofNatBits wMK
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC
  have hXMK : |X * (5734161139222659 / 140737488355328)| ≤ 2 ^ 36 - 1 := by
    refine (abs_mul_le_const (by norm_num) hhi.le).trans ?_; norm_num
  have hkf0 : (d1CWF x).1 = ExecFloat.Binary.fma x MK C := rfl
  rw [hkf0]
  set p := X * (5734161139222659 / 140737488355328) with hp
  have hkff : Fin64 (ExecFloat.Binary.fma x MK C) := fma_fin hx hMKf hCf (by
    rw [hMKv, hCv]; refine fin_le ?_
    have := abs_add_le p 6755399441055744
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)] at this
    linarith)
  set kf := ExecFloat.Binary.fma x MK C with hkf
  have hkfv : val kf = Model.roundAt fmt (p + 6755399441055744) := by
    rw [hkf, fma_val hkff, hMKv, hCv]
  have hkfn : |val kf - (p + 6755399441055744)| ≤ 1 / 2 := by
    rw [hkfv]
    set z := p + 6755399441055744
    have hzb : |z| ≤ 2 ^ 53 - 2 ^ 40 := by
      rw [abs_le] at hXMK ⊢; constructor <;> linarith
    obtain ⟨n0, hn0⟩ : ∃ n0 : ℤ, |(n0 : ℝ) - z| ≤ 1 / 2 ∧ |n0| < 2 ^ 53 := by
      refine ⟨round z, by rw [abs_sub_comm]; exact abs_sub_round z, ?_⟩
      have h1 := abs_sub_round z
      have : |(round z : ℝ)| < 2 ^ 53 := by
        rw [abs_le] at h1 hzb; rw [abs_lt]; constructor <;> linarith
      exact_mod_cast this
    exact (round_nearest (onGrid_int n0 hn0.2) z).trans hn0.1
  have hkfr : 4503599627370496 ≤ val kf ∧ val kf < 9007199254740992 := by
    rw [abs_le] at hXMK hkfn; constructor <;> linarith
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val kf = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkff) 52 (by
      rw [abs_of_pos (by linarith)]; norm_num; linarith)
    exact ⟨n, by rw [hn]; norm_num⟩
  have hNr : 4503599627370496 ≤ N := by rw [hN] at hkfr; exact_mod_cast hkfr.1
  have hNr' : N < 9007199254740992 := by rw [hN] at hkfr; exact_mod_cast hkfr.2
  set K : ℤ := N - 6755399441055744 with hK
  have hKN : (N : ℝ) - 6755399441055744 = K := by rw [hK]; push_cast; ring
  have hKp : |(K : ℝ) - p| ≤ 1 / 2 := by
    rw [← hKN, ← hN]
    have : val kf - 6755399441055744 - p = val kf - (p + 6755399441055744) := by ring
    rw [this]; exact hkfn
  have hKb : |(K : ℝ)| ≤ 2 ^ 36 := by
    rw [abs_le] at hKp hXMK ⊢; constructor <;> linarith
  have hKz : |K| < 2 ^ 53 := by
    have : |(K : ℝ)| < 2 ^ 53 := by linarith
    exact_mod_cast this
  have hkf' : Fin64 (kf - C) := sub_fin hkff hCf (by
    rw [hCv, hN, hKN]; exact fin_le (by linarith))
  refine ⟨K, ?_, hkff, hkf', ?_, hKp, by exact_mod_cast hKb⟩
  · have hw := toNatBits_int kf hkff N hN hNr hNr'
    omega
  · rw [sub_val hkf', hCv, hN, hKN]; exact roundAt_of_onGrid (onGrid_int K hKz)

/-- `P1` alone is `π/128` to `2^-59`. -/
private theorem d1_P1 : |Real.pi / 128 - qP1| ≤ 1 / 2 ^ 59 := by
  have := d1_P123
  have h2 : |(qP2 : ℝ)| ≤ 1 / 2 ^ 59 - 1 / 2 ^ 62 := by unfold qP2; push_cast; norm_num [abs_le]
  have h3 : |(qP3 : ℝ)| ≤ 1 / 2 ^ 100 := by unfold qP3; push_cast; norm_num [abs_le]
  rw [abs_le] at this h2 h3 ⊢; constructor <;> linarith

/-- The reduced argument `r = x - kπ/128`, from `k` being within `1/2` of `x·INV` (`INV ≈ 128/π`):
`|k| ≤ 4.59·10^10`, `|r| ≤ π/256·(1 + 2^-17)`, and `|r| ≤ 0.012273`. -/
theorem d1CW_r_bounds {X : ℝ} {K : ℤ} (hhi : |X| < 2 ^ 30)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2) :
    |(K : ℝ)| ≤ 45900000000 ∧ |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 17) ∧
      |X - K * Real.pi / 128| ≤ 12273 / 1000000 := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hT : |X * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 18 := by
    obtain ⟨hip1, hip2⟩ := ip_bounds
    have hd : |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 1 / 2 ^ 48 := by
      rw [abs_le]; unfold ipLo ipHi at *; push_cast at *; constructor <;> linarith
    have : |X * (128 / Real.pi) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 18 := by
      rw [← mul_sub, abs_mul]
      calc |X| * |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 2 ^ 30 * (1 / 2 ^ 48) :=
            mul_le_mul hhi.le hd (abs_nonneg _) (by norm_num)
        _ = 1 / 2 ^ 18 := by norm_num
    have e : X * (128 / Real.pi) - K = (X * (128 / Real.pi) - X * (5734161139222659 / 140737488355328)) -
        ((K : ℝ) - X * (5734161139222659 / 140737488355328)) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_; linarith only [this, hKp]
  have hKt : |(K : ℝ)| ≤ 45900000000 := by
    have h1 : |X * (128 / Real.pi)| ≤ 2 ^ 30 * (128 / 3) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 128 / Real.pi)]
      exact mul_le_mul hhi.le (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi3.le)
        (by positivity) (by norm_num)
    have := abs_sub_abs_le_abs_sub (K : ℝ) (X * (128 / Real.pi))
    rw [abs_sub_comm] at this
    linarith only [this, hT, h1]
  have hre : X - K * Real.pi / 128 = (X * (128 / Real.pi) - K) * (Real.pi / 128) := by
    field_simp
  have hrb : |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 17) := by
    rw [hre, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
    calc |X * (128 / Real.pi) - K| * (Real.pi / 128) ≤ (1 / 2 + 1 / 2 ^ 18) * (Real.pi / 128) :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = _ := by ring
  exact ⟨hKt, hrb, by linarith only [hrb, hpi4]⟩

/-- `r1 = x - k·P1` is a grid point of size `≤ 0.012274`, and a multiple of `2^-59` unless `k = 0`
(for `k ≠ 0`, `|x| ≥ 2^-7`). -/
theorem d1CW_r1_grid {X : ℝ} {K : ℤ} (hX : OnGrid X) (hKb : |(K : ℝ)| ≤ 2 ^ 36)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2)
    (hr0 : |X - K * Real.pi / 128| ≤ 12273 / 1000000) :
    |X - K * qP1| ≤ 12274 / 1000000 ∧
      ∃ j : ℤ, (X - K * qP1 = j * 2 ^ (-59 : ℤ) ∨ K = 0) ∧ OnGrid (X - K * qP1) := by
  have hqP1 : (qP1 : ℝ) = 884279719003555 / 2 ^ 55 := by unfold qP1; push_cast; ring
  have hKP1 : |(K : ℝ) * (Real.pi / 128 - qP1)| ≤ 1 / 2 ^ 23 := by
    rw [abs_mul]
    calc |(K : ℝ)| * |Real.pi / 128 - qP1| ≤ 2 ^ 36 * (1 / 2 ^ 59) :=
          mul_le_mul hKb d1_P1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 23 := by norm_num
  have e1 : X - K * qP1 = (X - K * Real.pi / 128) + K * (Real.pi / 128 - qP1) := by ring
  have hz1 : |X - K * qP1| ≤ 12274 / 1000000 := by
    rw [e1]; refine (abs_add_le _ _).trans ?_; linarith only [hr0, hKP1]
  -- for `k ≠ 0`, `|x| ≥ 2^-7`: `x - k·P1` is a multiple of `2^-59`
  have hX7 : K ≠ 0 → (2 : ℝ) ^ (-7 : ℤ) ≤ |X| := by
    intro hK0
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by
      have : (1 : ℤ) ≤ |K| := Int.one_le_abs hK0
      exact_mod_cast this
    have h1 : (1 : ℝ) / 2 ≤ |X * (5734161139222659 / 140737488355328)| := by
      have := abs_sub_abs_le_abs_sub (K : ℝ) (X * (5734161139222659 / 140737488355328))
      linarith only [this, hKp, hK1]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h1
    rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]
    linarith only [h1]
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, X - K * qP1 = j * 2 ^ (-59 : ℤ) ∨ K = 0 := by
    by_cases hK0 : K = 0
    · exact ⟨0, Or.inr hK0⟩
    obtain ⟨n, hn⟩ := exists_int_of_le hX (-7) (hX7 hK0)
    refine ⟨n - K * 884279719003555 * 16, Or.inl ?_⟩
    rw [hn, hqP1]; push_cast
    rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]
    ring
  refine ⟨hz1, j1, hj1, ?_⟩
  rcases hj1 with h | h
  · rw [h]
    refine onGrid_of_int j1 (-59) ?_ (by norm_num)
    have : |(j1 : ℝ)| < 2 ^ 53 := by
      have e : (j1 : ℝ) = (X - K * qP1) * 2 ^ 59 := by
        rw [h, show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]; field_simp
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 59)]
      linarith only [hz1]
    exact_mod_cast this
  · rw [h]; simp only [Int.cast_zero, zero_mul, sub_zero]; exact hX

/-- The products of `k` with the errors of the constants: `|k·P2| ≤ 2^-23`,
`|k·(π/128 - P1 - P2)| ≤ 2^-77` and `|k·(π/128 - P1 - P2 - P3)| ≤ 2^-133`. -/
private theorem d1CW_KP {K : ℤ} (hKb : |(K : ℝ)| ≤ 2 ^ 36) :
    |(K : ℝ) * qP2| ≤ 1 / 2 ^ 23 ∧ |(K : ℝ) * (Real.pi / 128 - qP1 - qP2)| ≤ 1 / 2 ^ 77 ∧
      |(K : ℝ) * (Real.pi / 128 - (qP1 + qP2 + qP3))| ≤ 1 / 2 ^ 133 := by
  have hqP2 : (1 : ℝ) / 2 ^ 60 ≤ qP2 ∧ (qP2 : ℝ) ≤ 1 / 2 ^ 59 := by
    unfold qP2; push_cast; constructor <;> norm_num
  have hqP2pos : (0 : ℝ) < qP2 := lt_of_lt_of_le (by norm_num) hqP2.1
  have hqP3 : |(qP3 : ℝ)| ≤ 1 / 2 ^ 114 := by unfold qP3; push_cast; norm_num [abs_le]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hqP2pos]
    calc |(K : ℝ)| * qP2 ≤ 2 ^ 36 * (1 / 2 ^ 59) := mul_le_mul hKb hqP2.2 hqP2pos.le (by norm_num)
      _ = 1 / 2 ^ 23 := by norm_num
  · have : |Real.pi / 128 - qP1 - qP2| ≤ 1 / 2 ^ 113 := by
      have := d1_P123
      have e : Real.pi / 128 - qP1 - qP2 = (Real.pi / 128 - (qP1 + qP2 + qP3)) + qP3 := by ring
      rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [this, hqP3]
    rw [abs_mul]
    calc |(K : ℝ)| * |Real.pi / 128 - qP1 - qP2| ≤ 2 ^ 36 * (1 / 2 ^ 113) :=
          mul_le_mul hKb this (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 77 := by norm_num
  · rw [abs_mul]
    calc |(K : ℝ)| * |Real.pi / 128 - (qP1 + qP2 + qP3)| ≤ 2 ^ 36 * (1 / 2 ^ 169) :=
          mul_le_mul hKb d1_P123 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 133 := by norm_num

/-- For `k ≠ 0` the product `k·P2` is at least `P2` in absolute value. -/
private theorem d1_KP2_lo {K : ℤ} {q : ℝ} (hK : K ≠ 0) (hq : 1 / 2 ^ 60 ≤ q) :
    1 / 2 ^ 60 ≤ |(K : ℝ) * q| := by
  have h1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hq)]
  calc (1 : ℝ) / 2 ^ 60 = 1 * (1 / 2 ^ 60) := (one_mul _).symm
    _ ≤ |(K : ℝ)| * q := mul_le_mul h1 hq (by norm_num) (abs_nonneg _)

/-- For `k ≠ 0`, `w = RN(k·P2)` is at least `2^-61` in absolute value. -/
private theorem d1CW_w_lo {K : ℤ} {q w : ℝ} (hK0 : K ≠ 0) (hq : 1 / 2 ^ 60 ≤ q)
    (hwe : |w - K * q| ≤ 1 / 9007199254740992 * |(K : ℝ) * q| + 1 / 2 ^ 200) :
    1 / 2 ^ 61 ≤ |w| := by
  have hlo := d1_KP2_lo hK0 hq
  have := abs_sub_abs_le_abs_sub ((K : ℝ) * q) w
  rw [abs_sub_comm] at this
  linarith only [this, hlo, hwe]

set_option maxRecDepth 20000 in
/-- Fast2Sum, the grid step: `r1 - RN(r1 - w)` is again on the grid, where `r1` is a multiple of
`2^-59` and `w ≈ k·P2` is a nonzero grid point of size between `2^-61` and `2^-22`. -/
private theorem d1CW_sub_grid {K j1 : ℤ} {q a w : ℝ} (hK0 : K ≠ 0) (hq : 1 / 2 ^ 60 ≤ q)
    (hj : a = j1 * 2 ^ (-59 : ℤ)) (hwg : OnGrid w)
    (hwe : |w - K * q| ≤ 1 / 9007199254740992 * |(K : ℝ) * q| + 1 / 2 ^ 200)
    (hKq : |(K : ℝ) * q| ≤ 1 / 2 ^ 23) (hz : |a - w| ≤ 12274 / 1000000) :
    OnGrid (a - Model.roundAt fmt (a - w)) := by
  have hw1 := d1CW_w_lo hK0 hq hwe
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hw1; norm_num at hw1
  obtain ⟨E, hE1, hE2⟩ := exists_binade hw0
  have hwb : |w| ≤ 1 / 2 ^ 22 := by
    have := abs_le_of_sub hwe
    linarith only [this, hKq]
  have hEle : E ≤ -7 := by
    have : (2 : ℝ) ^ E ≤ 2 ^ (-22 : ℤ) := by
      rw [show (2 : ℝ) ^ (-22 : ℤ) = 1 / 2 ^ 22 by norm_num]; linarith only [hE1, hwb]
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hEge : -1022 ≤ E := by
    have : (2 : ℝ) ^ (-61 : ℤ) < 2 ^ (E + 1) := by
      rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num]; exact lt_of_le_of_lt hw1 hE2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  exact sub_round_onGrid (a := a) (b := w) (-59) E ⟨j1, hj⟩ hwg hE1 hE2 (by omega) (by
    rw [show (-59 : ℤ) + 53 = -6 by norm_num, show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]
    linarith only [hz]) (by omega)

/-- Fast2Sum, the rounded difference `rh = RN(r1 - w)` is zero or at least `2^-200`: `r1 - w` is a
multiple of `2^-113` (`r1` a multiple of `2^-59`, `w` of `2^-113`). -/
private theorem d1CW_rh_tiny {K j1 : ℤ} {q a w rh : ℝ} (hK0 : K ≠ 0) (hq : 1 / 2 ^ 60 ≤ q)
    (hj : a = j1 * 2 ^ (-59 : ℤ)) (hwg : OnGrid w)
    (hwe : |w - K * q| ≤ 1 / 9007199254740992 * |(K : ℝ) * q| + 1 / 2 ^ 200)
    (hrh : rh = Model.roundAt fmt (a - w)) : rh = 0 ∨ 1 / 2 ^ 200 ≤ |rh| := by
  have hrhe : |rh - (a - w)| ≤ 1 / 9007199254740992 * |a - w| + 1 / 2 ^ 200 := by
    rw [hrh]; exact weaken_η (roundAt_err _)
  have hwl : (2 : ℝ) ^ (-61 : ℤ) ≤ |w| := by
    rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num]; exact d1CW_w_lo hK0 hq hwe
  obtain ⟨n, hn⟩ := exists_int_of_le hwg (-61) hwl
  have hzn : a - w = ((j1 * 2 ^ 54 - n : ℤ) : ℝ) * (1 / 2 ^ 113) := by
    rw [hj, hn]; push_cast
    rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num,
      show (2 : ℝ) ^ (-113 : ℤ) = 1 / 2 ^ 113 by norm_num]
    ring
  by_cases hz0 : j1 * 2 ^ 54 - n = 0
  · left
    rw [hrh, hzn, hz0]; simp only [Int.cast_zero, zero_mul]
    exact roundAt_of_onGrid onGrid_zero
  · right
    have h1 : (1 : ℝ) ≤ |((j1 * 2 ^ 54 - n : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
    have h2 : (1 : ℝ) / 2 ^ 113 ≤ |a - w| := by
      rw [hzn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 113)]
      have := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 113)
      linarith only [this]
    have := abs_sub_abs_le_abs_sub (a - w) rh
    rw [abs_sub_comm (a - w)] at this
    linarith only [this, hrhe, h2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The Cody–Waite reduction.** For `2^-27 ≤ |x| < 2^30`: the index word, and `(rh, rl)` with
the facts `d1_core` asks of them, `r = x - kπ/128`; then the same for the short reduction's `rl`
(`d1CWF5`), within `2^-52·|r|`. -/
theorem d1CW_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hhi : |val x| < 2 ^ 30) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (d1CWF x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 (d1CWF x).2.1 ∧ Fin64 (d1CWF x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (d1CWF x).2.1| ≤ 1 / 80 ∧
      |val (d1CWF x).2.2| ≤ 1 / 2 ^ 51 * |val (d1CWF x).2.1| + 1 / 2 ^ 76 ∧
      (val (d1CWF x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (d1CWF x).2.1|) ∧
      |val (d1CWF x).2.1 + val (d1CWF x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 103 * |val x - K * Real.pi / 128| + 1 / 2 ^ 128 ∧
      Fin64 (d1CWF5 x).2.2 ∧
      |val (d1CWF5 x).2.2| ≤ 1 / 2 ^ 50 * |val (d1CWF x).2.1| + 1 / 2 ^ 70 ∧
      |val (d1CWF x).2.1 + val (d1CWF5 x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 52 * |val x - K * Real.pi / 128| + 1 / 2 ^ 125 ∧
      |val (d1CWF x).2.2| ≤ 1 / 2 ^ 51 * |val (d1CWF x).2.1| + (1 / 2 ^ 112 * |(K : ℝ)| + 1 / 2 ^ 140) ∧
      |val (d1CWF x).2.1 + val (d1CWF x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 102 * |val x - K * Real.pi / 128| + (1 / 2 ^ 163 * |(K : ℝ)| + 1 / 2 ^ 191) := by
  obtain ⟨K, hidx, -, hkff, hkv, hKp, hKb⟩ := d1CW_index hx hhi
  obtain ⟨⟨hNP1f, hNP1v⟩, ⟨hP2f, hP2v⟩, ⟨hP3f, hP3v⟩⟩ := d1CW_consts
  refine ⟨K, hidx, ?_⟩
  set kf := (d1CWF x).1 - (ExecFloat.Binary.ofNatBits wC : Binary64) with hkfdef
  set NP1 : Binary64 := ExecFloat.Binary.ofNatBits wNP1
  set P2 : Binary64 := ExecFloat.Binary.ofNatBits wP2
  set P3 : Binary64 := ExecFloat.Binary.ofNatBits wP3
  have hd : (d1CWF x).2 = ((ExecFloat.Binary.fma kf NP1 x) - kf * P2,
      (((ExecFloat.Binary.fma kf NP1 x) - ((ExecFloat.Binary.fma kf NP1 x) - kf * P2)) - kf * P2) -
        ExecFloat.Binary.fma kf P3 (ExecFloat.Binary.fma kf P2 (-(kf * P2)))) := rfl
  have hd5 : (d1CWF5 x).2.2 = -ExecFloat.Binary.fma kf P3 (ExecFloat.Binary.fma kf P2 (-(kf * P2))) :=
    rfl
  rw [hd5, hd]
  set r1 := ExecFloat.Binary.fma kf NP1 x with hr1
  set w := kf * P2 with hw
  set we := ExecFloat.Binary.fma kf P2 (-w) with hwe
  set rh := r1 - w with hrh
  set f := ExecFloat.Binary.fma kf P3 we with hf
  set X := val x with hXdef
  have hpi := Real.pi_pos
  have hu := u_eq
  have hη := η_le
  have hη0 : 0 ≤ η := by positivity
  have hqP2 : (1 : ℝ) / 2 ^ 60 ≤ qP2 ∧ (qP2 : ℝ) ≤ 1 / 2 ^ 59 := by
    unfold qP2; push_cast; constructor <;> norm_num
  have hKb' : |(K : ℝ)| ≤ 2 ^ 36 := by exact_mod_cast hKb
  -- the exact reduced argument
  set r := X - K * Real.pi / 128 with hrdef
  obtain ⟨hKt, hrb, hr0⟩ := d1CW_r_bounds hhi hKp
  -- r1 = x - k·P1, exactly
  obtain ⟨hz1, j1, hj1, hr1g⟩ := d1CW_r1_grid (onGrid_val hx) hKb' hKp hr0
  obtain ⟨hKP2, hKP12, hKP⟩ := d1CW_KP hKb'
  have hr1f : Fin64 r1 := fma_fin hkff hNP1f hx (by
    rw [hkv, hNP1v]; refine fin_le ?_
    rw [show (K : ℝ) * -(qP1 : ℝ) + X = X - K * qP1 by ring]; linarith only [hz1])
  have hr1v : val r1 = X - K * qP1 := by
    rw [hr1, fma_exact hr1f (by rw [hkv, hNP1v]; convert hr1g using 1; ring), hkv, hNP1v]; ring
  -- w = RN(k·P2), we = k·P2 - w exactly
  have hqP2pos : (0 : ℝ) < qP2 := lt_of_lt_of_le (by norm_num) hqP2.1
  have hqP2pos : (0 : ℝ) < qP2 := lt_of_lt_of_le (by norm_num) hqP2.1
  have hwf : Fin64 w := mul_fin hkff hP2f (by rw [hkv, hP2v]; exact fin_le (by linarith only [hKP2]))
  have hwv : val w = Model.roundAt fmt (K * qP2) := by rw [hw, mul_val hwf, hkv, hP2v]
  have hwe' : |val w - K * qP2| ≤ 1 / 9007199254740992 * |(K : ℝ) * qP2| + 1 / 2 ^ 200 := by
    rw [hwv]; exact weaken_η (roundAt_err _)
  have hweg : OnGrid ((K : ℝ) * qP2 - val w) := by
    by_cases hK0 : K = 0
    · rw [hwv, hK0]; simp only [Int.cast_zero, zero_mul, roundAt_of_onGrid onGrid_zero, sub_zero]
      exact onGrid_zero
    have hK1 : (2 : ℝ) ^ (0 : ℤ) ≤ |val kf| := by
      rw [hkv, zpow_zero]
      have : (1 : ℤ) ≤ |K| := Int.one_le_abs hK0
      exact_mod_cast this
    have hP2e : (2 : ℝ) ^ (-60 : ℤ) ≤ |val P2| := by
      rw [hP2v, abs_of_pos hqP2pos]
      rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hqP2.1
    have := onGrid_neg (mul_err_onGrid (onGrid_val hkff) (onGrid_val hP2f) hK1 hP2e (by norm_num))
    rw [hkv, hP2v, ← hwv] at this
    convert this using 1; ring
  have hwef : Fin64 we := fma_fin hkff hP2f (neg_fin hwf) (by
    rw [hkv, hP2v, val_neg hwf, ← sub_eq_add_neg]; refine fin_le ?_
    rw [abs_sub_comm]; refine hwe'.trans ?_
    linarith only [hKP2])
  have hwev : val we = K * qP2 - val w := by
    rw [hwe, fma_exact hwef (by rw [hkv, hP2v, val_neg hwf]; convert hweg using 1), hkv, hP2v,
      val_neg hwf]; ring
  have hweb : |val we| ≤ 1 / 2 ^ 75 := by
    rw [hwev, abs_sub_comm]
    linarith only [hwe', hKP2]
  have hweb' : |val we| ≤ 1 / 9007199254740992 * (45900000000 * (957 / 10 ^ 21)) + 1 / 2 ^ 200 := by
    rw [hwev, abs_sub_comm]
    have hq : (qP2 : ℝ) ≤ 957 / 10 ^ 21 := by unfold qP2; push_cast; norm_num
    have hKq : |(K : ℝ) * qP2| ≤ 45900000000 * (957 / 10 ^ 21) := by
      rw [abs_mul, abs_of_pos hqP2pos]
      exact mul_le_mul hKt hq hqP2pos.le (by norm_num)
    linarith only [hwe', hKq]
  -- z = r1 - w, near r
  set z := val r1 - val w with hz
  have hzr : z - r = K * (Real.pi / 128 - qP1 - qP2) + val we := by
    rw [hz, hr1v, hwev, hrdef]; ring
  have hzr' : |z - r| ≤ 1 / 2 ^ 74 := by
    rw [hzr]; refine (abs_add_le _ _).trans ?_; linarith only [hKP12, hweb]
  have hzb : |z| ≤ 12274 / 1000000 := by
    have := abs_le_of_sub hzr'; linarith only [this, hr0]
  -- rh = RN(z), Fast2Sum
  have hrhf : Fin64 rh := sub_fin hr1f hwf (fin_le (by linarith only [hzb]))
  have hrhv : val rh = Model.roundAt fmt z := by rw [hrh, sub_val hrhf]
  have hrhe : |val rh - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 := by
    rw [hrhv]; exact weaken_η (roundAt_err _)
  have hrhb : |val rh| ≤ 12275 / 1000000 := by
    have := abs_le_of_sub hrhe; linarith only [this, hzb]
  have hdg : OnGrid (val r1 - val rh) := by
    by_cases hK0 : K = 0
    · have hw0 : val w = 0 := by
        rw [hwv, hK0]; simp only [Int.cast_zero, zero_mul]; exact roundAt_of_onGrid onGrid_zero
      rw [hrhv, hz, hw0, sub_zero, roundAt_of_onGrid (onGrid_val hr1f), sub_self]
      exact onGrid_zero
    have hj : X - K * qP1 = j1 * 2 ^ (-59 : ℤ) := by
      rcases hj1 with h | h
      · exact h
      · exact absurd h hK0
    rw [hrhv]
    exact d1CW_sub_grid hK0 hqP2.1 (hr1v.trans hj) (onGrid_val hwf) hwe' hKP2 hzb
  have hdf : Fin64 (r1 - rh) := sub_fin hr1f hrhf (fin_le (by
    have h1 := abs_sub (val r1) (val rh)
    have h2 : |val r1| ≤ 1 := by rw [hr1v]; linarith only [hz1]
    linarith only [h1, h2, hrhb]))
  have hdv : val (r1 - rh) = val r1 - val rh := sub_exact hdf hdg
  have heg : OnGrid (val (r1 - rh) - val w) := by
    have := add_err_onGrid (onGrid_val hr1f) (onGrid_neg (onGrid_val hwf))
    rw [← sub_eq_add_neg, ← hz, ← hrhv] at this
    rw [hdv]; convert this using 1; ring
  have hef : Fin64 (r1 - rh - w) := sub_fin hdf hwf (fin_le (by
    rw [hdv]
    have := abs_le_of_sub hrhe
    have : |val r1 - val rh - val w| = |val rh - z| := by rw [hz, abs_sub_comm]; ring_nf
    linarith only [this, hrhe, hzb]))
  have hev : val (r1 - rh - w) = z - val rh := by rw [sub_exact hef heg, hdv, hz]; ring
  have hea : |val (r1 - rh - w)| ≤ 1 / 2 ^ 52 * |val rh| + 1 / 2 ^ 199 := by
    rw [hev, abs_sub_comm]
    have := abs_sub_abs_le_abs_sub z (val rh)
    rw [abs_sub_comm z] at this
    linarith only [hrhe, this, abs_nonneg (val rh), abs_nonneg z]
  -- f = RN(k·P3 + we)
  have hKP3 : |(K : ℝ) * qP3 + val we| ≤ 1 / 2 ^ 77 := by
    have hq3 : |(qP3 : ℝ)| ≤ 234 / 10 ^ 37 := by unfold qP3; push_cast; norm_num [abs_le]
    have : |(K : ℝ) * qP3| ≤ 45900000000 * (234 / 10 ^ 37) := by
      rw [abs_mul]; exact mul_le_mul hKt hq3 (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ?_; linarith only [this, hweb']
  have hK0' := abs_nonneg (K : ℝ)
  have hKP3K : |(K : ℝ) * qP3 + val we| ≤ 7 / 8 * (1 / 2 ^ 112 * |(K : ℝ)|) + 1 / 2 ^ 200 := by
    have hq3 : |(qP3 : ℝ)| ≤ 234 / 10 ^ 37 := by unfold qP3; push_cast; norm_num [abs_le]
    have h3 : |(K : ℝ) * qP3| ≤ |(K : ℝ)| * (234 / 10 ^ 37) := pm le_rfl hq3
    have hq : (qP2 : ℝ) ≤ 957 / 10 ^ 21 := by unfold qP2; push_cast; norm_num
    have h2 : |(K : ℝ) * qP2| ≤ |(K : ℝ)| * (957 / 10 ^ 21) :=
      pm le_rfl (by rw [abs_of_pos hqP2pos]; exact hq)
    have h1 : |val we| ≤ 1 / 9007199254740992 * |(K : ℝ) * qP2| + 1 / 2 ^ 200 := by
      rw [hwev, abs_sub_comm]; exact hwe'
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h2, h3, hK0']
  have hff : Fin64 f := fma_fin hkff hP3f hwef (by rw [hkv, hP3v]; exact fin_le (by linarith only [hKP3]))
  have hfe : |val f - (K * qP3 + val we)| ≤ 1 / 9007199254740992 * |(K : ℝ) * qP3 + val we| +
      1 / 2 ^ 200 := by
    rw [hf, fma_val hff, hkv, hP3v]; exact weaken_η (roundAt_err _)
  have hfb : |val f| ≤ 1 / 2 ^ 77 + 1 / 2 ^ 120 := by
    have := abs_le_of_sub hfe
    linarith only [this, hKP3]
  -- rl = RN(e - f)
  have hrlf : Fin64 (r1 - rh - w - f) := sub_fin hef hff (fin_le (by
    have := abs_sub (val (r1 - rh - w)) (val f)
    linarith only [this, hea, hfb, hrhb]))
  have hrle : |val (r1 - rh - w - f) - (val (r1 - rh - w) - val f)| ≤
      1 / 9007199254740992 * |val (r1 - rh - w) - val f| + 1 / 2 ^ 200 := by
    rw [sub_val hrlf]; exact weaken_η (roundAt_err _)
  have hef' : |val (r1 - rh - w) - val f| ≤ 1 / 2 ^ 52 * |val rh| + (1 / 2 ^ 77 + 1 / 2 ^ 120) + 1 / 2 ^ 199 :=
    (abs_sub _ _).trans (by linarith only [hea, hfb])
  refine ⟨hrhf, hrlf, hrb.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)), by linarith only [hrhb], ?_, ?_, ?_, neg_fin hff,
    ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · -- |rl|
    have hrle' := abs_le_of_sub hrle
    have := mul_le_mul_of_nonneg_left hef' (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [this, hrle', hef', abs_nonneg (val rh)]
  · -- rh is zero or not tiny
    by_cases hK0 : K = 0
    · right
      have hw0 : val w = 0 := by
        rw [hwv, hK0]; simp only [Int.cast_zero, zero_mul]; exact roundAt_of_onGrid onGrid_zero
      rw [hrhv, hz, hw0, sub_zero, roundAt_of_onGrid (onGrid_val hr1f), hr1v, hK0]
      simp only [Int.cast_zero, zero_mul, sub_zero]
      exact le_trans (by norm_num) hlo
    have hj : X - K * qP1 = j1 * 2 ^ (-59 : ℤ) := by
      rcases hj1 with h | h
      · exact h
      · exact absurd h hK0
    exact d1CW_rh_tiny hK0 hqP2.1 (hr1v.trans hj) (onGrid_val hwf) hwe' hrhv
  · -- the error
    have e : val rh + val (r1 - rh - w - f) - r =
        (val (r1 - rh - w - f) - (val (r1 - rh - w) - val f)) +
          (K * qP3 + val we - val f) + K * (Real.pi / 128 - (qP1 + qP2 + qP3)) := by
      rw [hev]; have := hzr; linear_combination this
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hef' (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have h2 := mul_le_mul_of_nonneg_left hKP3 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have h3 : |val rh| ≤ (1 + 1 / 2 ^ 52) * |r| + 1 / 2 ^ 73 := by
      have h5 := abs_le_of_sub hrhe; have h6 := abs_le_of_sub hzr'
      linarith only [h5, h6, abs_nonneg r]
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    rw [abs_sub_comm (val f)] at hfe
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hrle, h1, hfe, h2, hKP, h3, h4, abs_nonneg r, abs_nonneg (val rh)]
  · -- |rl| of the short reduction
    rw [val_neg hff, abs_neg]
    linarith only [hfb, abs_nonneg (val rh)]
  · -- the short reduction's error
    have e : val rh + val (-f) - r =
        (val rh - z) + (K * qP3 + val we - val f) + K * (Real.pi / 128 - (qP1 + qP2 + qP3)) := by
      rw [val_neg hff]; have := hzr; linear_combination this
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left hKP3 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have h3 : |z| ≤ |r| + 1 / 2 ^ 74 := abs_le_of_sub hzr'
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    rw [abs_sub_comm (val f)] at hfe
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hrhe, h4, hfe, h2, hKP, abs_nonneg r]
  · -- |rl| against `|K|`
    have hfK := abs_le_of_sub hfe
    have h1 := abs_sub (val (r1 - rh - w)) (val f)
    have hrle' := abs_le_of_sub hrle
    linarith only [hfK, h1, hrle', hKP3K, hea, hK0', abs_nonneg (val rh)]
  · -- the error against `|K|`
    have e : val rh + val (r1 - rh - w - f) - r =
        (val (r1 - rh - w - f) - (val (r1 - rh - w) - val f)) +
          (K * qP3 + val we - val f) + K * (Real.pi / 128 - (qP1 + qP2 + qP3)) := by
      rw [hev]; have := hzr; linear_combination this
    rw [e]
    have hfK := abs_le_of_sub hfe
    have h1 := abs_sub (val (r1 - rh - w)) (val f)
    have h3 : |val rh| ≤ (1 + 1 / 2 ^ 52) * |r| + 2 * |z - r| + 1 / 2 ^ 199 := by
      have h5 := abs_le_of_sub hrhe
      have h6 := abs_le_of_sub (le_refl |z - r|)
      linarith only [h5, h6, abs_nonneg r, abs_nonneg (z - r)]
    have h7 : |z - r| ≤ 1 / 2 ^ 110 * |(K : ℝ)| + 1 / 2 ^ 200 := by
      have hq3 : |(qP3 : ℝ)| ≤ 234 / 10 ^ 37 := by unfold qP3; push_cast; norm_num [abs_le]
      have hq : (qP2 : ℝ) ≤ 957 / 10 ^ 21 := by unfold qP2; push_cast; norm_num
      have h2 : |(K : ℝ) * qP2| ≤ |(K : ℝ)| * (957 / 10 ^ 21) :=
        pm le_rfl (by rw [abs_of_pos hqP2pos]; exact hq)
      have h8 : |Real.pi / 128 - qP1 - qP2| ≤ 1 / 2 ^ 169 + 234 / 10 ^ 37 := by
        rw [show Real.pi / 128 - qP1 - qP2 = (Real.pi / 128 - (qP1 + qP2 + qP3)) + qP3 by ring]
        exact (abs_add_le _ _).trans (add_le_add d1_P123 hq3)
      have h9 := pm (le_refl |(K : ℝ)|) h8
      rw [hzr]
      refine (abs_add_le _ _).trans ?_
      rw [hwev, abs_sub_comm (_ * _) (val w)]
      linarith only [h2, h9, hwe', hK0']
    rw [abs_sub_comm (val f)] at hfe
    refine (abs_add_three _ _ _).trans ?_
    have hKPK : |(K : ℝ) * (Real.pi / 128 - (qP1 + qP2 + qP3))| ≤ |(K : ℝ)| * (1 / 2 ^ 169) := pm le_rfl d1_P123
    linarith only [hrle, h1, hfe, hKP3K, hfK, hea, hKPK, h3, h7, hK0', abs_nonneg r, abs_nonneg (val rh)]

end Mathri.Sin
