/-
The Cody–Waite reduction without FMA, for `2^-27 ≤ |x| < 128`:

    kf0 = x·INV + SHIFT              k = kf0 - SHIFT, the integer within `1/2 + 2^-40` of x·128/π
    r1  = x - k·C1                   exact: `C1` has 40 bits and `|k| ≤ 5216`
    w   = k·C2                       exact: `C2` has 40 bits
    rh  = r1 - w                     Fast2Sum with the next line
    rl  = ((r1 - rh) - w) - k·C3

`INV ≈ 128/π`, `SHIFT = 1.5·2^52`, `C1 + C2 + C3 = π/128` to `2^-147`. The result: the table index
`k mod 256` and `(rh, rl)` with `rh + rl = x - kπ/128` to `2^-103·|r| + 2^-126` (`nfCW_ok`). The
short form, `rl = -(k·C3)`, is within `2^-52·|r| + 2^-126` (`nfCW5_ok`). Below 64, where `|k| ≤ 2609`,
`|rl| ≤ 2^-51·|rh| + 2^-76`, as Payne–Hanek's (`nfCW_oks`): the correctly rounded kernels ask it.
-/
module

public import Mathri.Sin.F32.CR.Fast
public import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `C1`, `C2`, `C3`: `π/128` in three parts, the first two of 40 bits. -/
def wCW1 : Nat := 0x3f9921fb54442000
def wCW2 : Nat := 0x3d0a308d3131a000
def wCW3 : Nat := 0xba6d747f23e32ed7

def qCW1 : ℚ := 863554413089 / 2 ^ 45
def qCW2 : ℚ := 899869673869 / 2 ^ 86
def qCW3 : ℚ := -8290863736368855 / 2 ^ 141

/-- The reduction: `(kf0, rh, rl)`. -/
def nfCWF (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let INV : Binary64 := ExecFloat.Binary.ofNatBits wMK
  let SHIFT : Binary64 := ExecFloat.Binary.ofNatBits wC
  let C1 : Binary64 := ExecFloat.Binary.ofNatBits wCW1
  let C2 : Binary64 := ExecFloat.Binary.ofNatBits wCW2
  let C3 : Binary64 := ExecFloat.Binary.ofNatBits wCW3
  let kf0 := x * INV + SHIFT
  let kf := kf0 - SHIFT
  let r1 := x - kf * C1
  let w := kf * C2
  let rh := r1 - w
  (kf0, rh, ((r1 - rh) - w) - kf * C3)

/-- The short reduction: `(kf0, rh, -RN(k·C3))`, `rh` as in `nfCWF`. -/
def nfCWF5 (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let INV : Binary64 := ExecFloat.Binary.ofNatBits wMK
  let SHIFT : Binary64 := ExecFloat.Binary.ofNatBits wC
  let C1 : Binary64 := ExecFloat.Binary.ofNatBits wCW1
  let C2 : Binary64 := ExecFloat.Binary.ofNatBits wCW2
  let C3 : Binary64 := ExecFloat.Binary.ofNatBits wCW3
  let kf0 := x * INV + SHIFT
  let kf := kf0 - SHIFT
  let r1 := x - kf * C1
  let w := kf * C2
  (kf0, r1 - w, -(kf * C3))

/-- **A Cody–Waite reduction's promise without FMA** on `2^-27 ≤ |x| < 128`: as `D1CWOK`. -/
def NfCWOK (cw : Binary64 → Binary64 × Binary64 × Binary64) (ε : ℝ) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 128 →
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (cw x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 (cw x).2.1 ∧ Fin64 (cw x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (cw x).2.1| ≤ 1 / 80 ∧
      |val (cw x).2.2| ≤ 1 / 2 ^ 50 * |val (cw x).2.1| + 1 / 2 ^ 70 ∧
      (val (cw x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (cw x).2.1|) ∧
      |val (cw x).2.1 + val (cw x).2.2 - (val x - K * Real.pi / 128)| ≤
        ε * |val x - K * Real.pi / 128| + 1 / 2 ^ 125

set_option maxRecDepth 10000 in
theorem nfCW_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wCW1 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wCW1 : Binary64) = qCW1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wCW2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wCW2 : Binary64) = qCW2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wCW3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wCW3 : Binary64) = qCW3) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-- `C1 + C2 + C3` is `π/128` to `2^-147`, `C1 + C2` to `2^-88`, `C1` to `2^-46`. -/
theorem nfCW_P123 : |Real.pi / 128 - ((qCW1 : ℝ) + qCW2 + qCW3)| ≤ 1 / 2 ^ 147 ∧
    |Real.pi / 128 - ((qCW1 : ℝ) + qCW2)| ≤ 1 / 2 ^ 88 ∧ |Real.pi / 128 - (qCW1 : ℝ)| ≤ 1 / 2 ^ 46 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  unfold Mathri.Real.piLo at h1; unfold Mathri.Real.piHi at h2
  unfold qCW1 qCW2 qCW3
  push_cast at h1 h2 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- The first step: `kf0 = SHIFT + k`, `k` within `1/2 + 2^-40` of `x·INV`, read from the word, and
`kf0 - SHIFT = k` exactly. -/
private theorem nfCW_index {x : Binary64} (hx : Fin64 x) (hhi : |val x| < 128) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (nfCWF x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 ((nfCWF x).1 - ExecFloat.Binary.ofNatBits wC) ∧
      val ((nfCWF x).1 - ExecFloat.Binary.ofNatBits wC) = K ∧
      |(K : ℝ) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 40 ∧
      |(K : ℝ)| ≤ 5216 := by
  obtain ⟨-, -, ⟨hMKf, hMKv⟩, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at hMKv hCv
  set MK : Binary64 := ExecFloat.Binary.ofNatBits wMK
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC
  have hXMK : |val x * (5734161139222659 / 140737488355328)| ≤ 5216 - 3 / 4 := by
    refine (abs_mul_le_const (by norm_num) hhi.le).trans ?_; norm_num
  have htf : Fin64 (x * MK) := mul_fin hx hMKf (by rw [hMKv]; exact fin_le (by linarith only [hXMK]))
  have hte : |val (x * MK) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 40 := by
    rw [mul_val htf, hMKv]
    have := weaken_η (roundAt_err (val x * (5734161139222659 / 140737488355328)))
    linarith only [this, hXMK]
  have hkf0 : (nfCWF x).1 = x * MK + C := rfl
  rw [hkf0]
  set t := x * MK with htdef
  have htb : |val t| ≤ 5216 := by
    have := abs_le_of_sub hte; linarith only [this, hXMK]
  have hkff : Fin64 (t + C) := add_fin htf hCf (by
    rw [hCv]; refine fin_le ?_
    have := abs_add_le (val t) 6755399441055744
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)] at this
    linarith only [this, htb])
  set kf := t + C with hkf
  have hkfn : |val kf - (val t + 6755399441055744)| ≤ 1 / 2 := by
    rw [hkf, add_val hkff, hCv]
    set z := val t + 6755399441055744
    have hzb : |z| ≤ 2 ^ 53 - 2 ^ 40 := by
      rw [abs_le] at htb ⊢; constructor <;> linarith only [htb]
    obtain ⟨n0, hn0⟩ : ∃ n0 : ℤ, |(n0 : ℝ) - z| ≤ 1 / 2 ∧ |n0| < 2 ^ 53 := by
      refine ⟨round z, by rw [abs_sub_comm]; exact abs_sub_round z, ?_⟩
      have h1 := abs_sub_round z
      have : |(round z : ℝ)| < 2 ^ 53 := by
        rw [abs_le] at h1 hzb; rw [abs_lt]; constructor <;> linarith only [h1, hzb]
      exact_mod_cast this
    exact (round_nearest (onGrid_int n0 hn0.2) z).trans hn0.1
  have hkfr : 4503599627370496 ≤ val kf ∧ val kf < 9007199254740992 := by
    rw [abs_le] at htb hkfn; constructor <;> linarith only [htb, hkfn]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val kf = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkff) 52 (by
      rw [abs_of_pos (by linarith only [hkfr])]; norm_num; linarith only [hkfr])
    exact ⟨n, by rw [hn]; norm_num⟩
  have hNr : 4503599627370496 ≤ N := by rw [hN] at hkfr; exact_mod_cast hkfr.1
  have hNr' : N < 9007199254740992 := by rw [hN] at hkfr; exact_mod_cast hkfr.2
  set K : ℤ := N - 6755399441055744 with hK
  have hKN : (N : ℝ) - 6755399441055744 = K := by rw [hK]; push_cast; ring
  have hKp : |(K : ℝ) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 40 := by
    rw [← hKN, ← hN]
    have e : val kf - 6755399441055744 - val x * (5734161139222659 / 140737488355328) =
        (val kf - (val t + 6755399441055744)) +
          (val t - val x * (5734161139222659 / 140737488355328)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [hkfn, hte])
  have hKb : |(K : ℝ)| ≤ 5216 := by
    rw [abs_le] at hKp hXMK ⊢; constructor <;> linarith only [hKp, hXMK]
  have hKz : |K| < 2 ^ 53 := by
    have : |(K : ℝ)| < 2 ^ 53 := by linarith only [hKb]
    exact_mod_cast this
  have hkf' : Fin64 (kf - C) := sub_fin hkff hCf (by
    rw [hCv, hN, hKN]; exact fin_le (by linarith only [hKb]))
  refine ⟨K, ?_, hkf', ?_, hKp, hKb⟩
  · have hw := toNatBits_int kf hkff N hN hNr hNr'
    omega
  · rw [sub_val hkf', hCv, hN, hKN]; exact roundAt_of_onGrid (onGrid_int K hKz)

/-- The reduced argument `r = x - kπ/128`: `|r| ≤ π/256·(1 + 2^-17)`, and `|r| ≤ 0.012273`. -/
private theorem nfCW_r_bounds {X : ℝ} {K : ℤ} (hhi : |X| < 128)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 40) :
    |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 17) ∧
      |X - K * Real.pi / 128| ≤ 12273 / 1000000 := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hT : |X * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 18 := by
    obtain ⟨hip1, hip2⟩ := ip_bounds
    have hd : |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 1 / 2 ^ 48 := by
      rw [abs_le]; unfold ipLo ipHi at *; push_cast at *; constructor <;> linarith
    have : |X * (128 / Real.pi) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 41 := by
      rw [← mul_sub, abs_mul]
      calc |X| * |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 128 * (1 / 2 ^ 48) :=
            mul_le_mul hhi.le hd (abs_nonneg _) (by norm_num)
        _ = 1 / 2 ^ 41 := by norm_num
    have e : X * (128 / Real.pi) - K = (X * (128 / Real.pi) - X * (5734161139222659 / 140737488355328)) -
        ((K : ℝ) - X * (5734161139222659 / 140737488355328)) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_; linarith only [this, hKp]
  have hre : X - K * Real.pi / 128 = (X * (128 / Real.pi) - K) * (Real.pi / 128) := by
    field_simp
  have hrb : |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 17) := by
    rw [hre, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
    calc |X * (128 / Real.pi) - K| * (Real.pi / 128) ≤ (1 / 2 + 1 / 2 ^ 18) * (Real.pi / 128) :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = _ := by ring
  exact ⟨hrb, by linarith only [hrb, hpi4]⟩

/-- `r1 = x - k·C1` is a grid point of size `≤ 0.012274`, and a multiple of `2^-59` unless `k = 0`
(for `k ≠ 0`, `|x| ≥ 2^-7`). -/
private theorem nfCW_r1_grid {X : ℝ} {K : ℤ} (hX : OnGrid X) (hKb : |(K : ℝ)| ≤ 5216)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 40)
    (hr0 : |X - K * Real.pi / 128| ≤ 12273 / 1000000) :
    |X - K * qCW1| ≤ 12274 / 1000000 ∧
      ∃ j : ℤ, (X - K * qCW1 = j * 2 ^ (-59 : ℤ) ∨ K = 0) ∧ OnGrid (X - K * qCW1) := by
  have hq1 : (qCW1 : ℝ) = 863554413089 / 2 ^ 45 := by unfold qCW1; push_cast; ring
  have hKP1 : |(K : ℝ) * (Real.pi / 128 - qCW1)| ≤ 1 / 2 ^ 33 := by
    rw [abs_mul]
    calc |(K : ℝ)| * |Real.pi / 128 - qCW1| ≤ 2 ^ 13 * (1 / 2 ^ 46) :=
          mul_le_mul (hKb.trans (by norm_num)) nfCW_P123.2.2 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 33 := by norm_num
  have e1 : X - K * qCW1 = (X - K * Real.pi / 128) + K * (Real.pi / 128 - qCW1) := by ring
  have hz1 : |X - K * qCW1| ≤ 12274 / 1000000 := by
    rw [e1]; refine (abs_add_le _ _).trans ?_; linarith only [hr0, hKP1]
  have hX7 : K ≠ 0 → (2 : ℝ) ^ (-7 : ℤ) ≤ |X| := by
    intro hK0
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by
      have : (1 : ℤ) ≤ |K| := Int.one_le_abs hK0
      exact_mod_cast this
    have h1 : (1 : ℝ) / 2 - 1 / 2 ^ 40 ≤ |X * (5734161139222659 / 140737488355328)| := by
      have := abs_sub_abs_le_abs_sub (K : ℝ) (X * (5734161139222659 / 140737488355328))
      linarith only [this, hKp, hK1]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h1
    rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]
    linarith only [h1]
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, X - K * qCW1 = j * 2 ^ (-59 : ℤ) ∨ K = 0 := by
    by_cases hK0 : K = 0
    · exact ⟨0, Or.inr hK0⟩
    obtain ⟨n, hn⟩ := exists_int_of_le hX (-7) (hX7 hK0)
    refine ⟨n - K * 863554413089 * 2 ^ 14, Or.inl ?_⟩
    rw [hn, hq1]; push_cast
    rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]
    ring
  refine ⟨hz1, j1, hj1, ?_⟩
  rcases hj1 with h | h
  · rw [h]
    refine onGrid_of_int j1 (-59) ?_ (by norm_num)
    have : |(j1 : ℝ)| < 2 ^ 53 := by
      have e : (j1 : ℝ) = (X - K * qCW1) * 2 ^ 59 := by
        rw [h, show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]; field_simp
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 59)]
      linarith only [hz1]
    exact_mod_cast this
  · rw [h]; simp only [Int.cast_zero, zero_mul, sub_zero]; exact hX

/-- `k·C` is a grid point for a constant `C = c·2^-e` of 40 bits and `|k| ≤ 5216`. -/
private theorem nfCW_kc_grid {K : ℤ} (hKb : |(K : ℝ)| ≤ 5216) (c : ℤ) (e : ℕ) (hc : |c| < 2 ^ 40)
    (he : e ≤ 1074) : OnGrid ((K : ℝ) * (c / 2 ^ e)) := by
  have h : (K : ℝ) * (c / 2 ^ e) = ((K * c : ℤ) : ℝ) * 2 ^ (-(e : ℤ)) := by
    push_cast; rw [zpow_neg, zpow_natCast]; ring
  rw [h]
  refine onGrid_of_int _ _ ?_ (by omega)
  have hK : |K| ≤ 5216 := by exact_mod_cast hKb
  rw [abs_mul]
  calc |K| * |c| ≤ 5216 * (2 ^ 40) := mul_le_mul hK hc.le (abs_nonneg _) (by norm_num)
    _ < 2 ^ 53 := by norm_num

set_option maxRecDepth 20000 in
/-- Fast2Sum, the grid step: `r1 - RN(r1 - w)` is again on the grid, where `r1` is a multiple of
`2^-59` and `w = k·C2` is a grid point of size between `2^-47` and `2^-33`. -/
private theorem nfCW_sub_grid {K j1 : ℤ} {a w : ℝ} (hK0 : K ≠ 0) (hKb : |(K : ℝ)| ≤ 5216)
    (hj : a = j1 * 2 ^ (-59 : ℤ)) (hwg : OnGrid w) (hw : w = K * qCW2)
    (hz : |a - w| ≤ 12274 / 1000000) : OnGrid (a - Model.roundAt fmt (a - w)) := by
  have hq : (qCW2 : ℝ) = 899869673869 / 2 ^ 86 := by unfold qCW2; push_cast; ring
  have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
  have hwa : |w| = |(K : ℝ)| * (899869673869 / 2 ^ 86) := by
    rw [hw, hq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 899869673869 / 2 ^ 86)]
  have hw1 : 1 / 2 ^ 47 ≤ |w| := by
    rw [hwa]
    calc (1 : ℝ) / 2 ^ 47 ≤ 1 * (899869673869 / 2 ^ 86) := by norm_num
      _ ≤ |(K : ℝ)| * (899869673869 / 2 ^ 86) := mul_le_mul_of_nonneg_right hK1 (by norm_num)
  have hwb : |w| ≤ 1 / 2 ^ 22 := by
    rw [hwa]
    calc |(K : ℝ)| * (899869673869 / 2 ^ 86) ≤ 5216 * (899869673869 / 2 ^ 86) :=
          mul_le_mul_of_nonneg_right hKb (by norm_num)
      _ ≤ 1 / 2 ^ 22 := by norm_num
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hw1; norm_num at hw1
  obtain ⟨E, hE1, hE2⟩ := exists_binade hw0
  have hEle : E ≤ -7 := by
    have : (2 : ℝ) ^ E ≤ 2 ^ (-22 : ℤ) := by
      rw [show (2 : ℝ) ^ (-22 : ℤ) = 1 / 2 ^ 22 by norm_num]; linarith only [hE1, hwb]
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hEge : -1022 ≤ E := by
    have : (2 : ℝ) ^ (-47 : ℤ) < 2 ^ (E + 1) := by
      rw [show (2 : ℝ) ^ (-47 : ℤ) = 1 / 2 ^ 47 by norm_num]; exact lt_of_le_of_lt hw1 hE2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  exact sub_round_onGrid (a := a) (b := w) (-59) E ⟨j1, hj⟩ hwg hE1 hE2 (by omega) (by
    rw [show (-59 : ℤ) + 53 = -6 by norm_num, show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]
    linarith only [hz]) (by omega)

/-- `rh = RN(r1 - w)` is zero or at least `2^-200`: `r1 - w` is a multiple of `2^-86`. -/
private theorem nfCW_rh_tiny {K j1 : ℤ} {a w rh : ℝ} (hj : a = j1 * 2 ^ (-59 : ℤ))
    (hw : w = K * qCW2) (hrh : rh = Model.roundAt fmt (a - w)) : rh = 0 ∨ 1 / 2 ^ 200 ≤ |rh| := by
  have hrhe : |rh - (a - w)| ≤ 1 / 9007199254740992 * |a - w| + 1 / 2 ^ 200 := by
    rw [hrh]; exact weaken_η (roundAt_err _)
  have hzn : a - w = ((j1 * 2 ^ 27 - K * 899869673869 : ℤ) : ℝ) * (1 / 2 ^ 86) := by
    rw [hj, hw]; unfold qCW2; push_cast
    rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]
    ring
  by_cases hz0 : j1 * 2 ^ 27 - K * 899869673869 = 0
  · left
    rw [hrh, hzn, hz0]; simp only [Int.cast_zero, zero_mul]
    exact roundAt_of_onGrid onGrid_zero
  · right
    have h1 : (1 : ℝ) ≤ |((j1 * 2 ^ 27 - K * 899869673869 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
    have h2 : (1 : ℝ) / 2 ^ 86 ≤ |a - w| := by
      rw [hzn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 86)]
      have := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 86)
      linarith only [this]
    have := abs_sub_abs_le_abs_sub (a - w) rh
    rw [abs_sub_comm (a - w)] at this
    linarith only [this, hrhe, h2]

set_option maxRecDepth 20000 in
/-- **The Cody–Waite reduction without FMA.** For `2^-27 ≤ |x| < 128`: the index word, and
`(rh, rl)` with the facts `NfCWOK` asks of them, `r = x - kπ/128`; then the same for the short
reduction's `rl` (`nfCWF5`), within `2^-52·|r|`. -/
theorem nfCW_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hhi : |val x| < 128) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (nfCWF x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 (nfCWF x).2.1 ∧ Fin64 (nfCWF x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (nfCWF x).2.1| ≤ 1 / 80 ∧
      |val (nfCWF x).2.2| ≤ 1 / 2 ^ 51 * |val (nfCWF x).2.1| + 1 / 2 ^ 74 ∧
      (val (nfCWF x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (nfCWF x).2.1|) ∧
      |val (nfCWF x).2.1 + val (nfCWF x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 103 * |val x - K * Real.pi / 128| + 1 / 2 ^ 126 ∧
      Fin64 (nfCWF5 x).2.2 ∧
      |val (nfCWF5 x).2.2| ≤ 1 / 2 ^ 74 ∧
      |val (nfCWF x).2.1 + val (nfCWF5 x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 52 * |val x - K * Real.pi / 128| + 1 / 2 ^ 126 ∧
      (|val x| < 64 → |val (nfCWF x).2.2| ≤ 1 / 2 ^ 51 * |val (nfCWF x).2.1| + 1 / 2 ^ 76) := by
  obtain ⟨K, hidx, hkff, hkv, hKp, hKb⟩ := nfCW_index hx hhi
  obtain ⟨⟨hC1f, hC1v⟩, ⟨hC2f, hC2v⟩, ⟨hC3f, hC3v⟩⟩ := nfCW_consts
  obtain ⟨hP123, hP12, -⟩ := nfCW_P123
  refine ⟨K, hidx, ?_⟩
  set kf := (nfCWF x).1 - (ExecFloat.Binary.ofNatBits wC : Binary64) with hkfdef
  set C1 : Binary64 := ExecFloat.Binary.ofNatBits wCW1
  set C2 : Binary64 := ExecFloat.Binary.ofNatBits wCW2
  set C3 : Binary64 := ExecFloat.Binary.ofNatBits wCW3
  have hd : (nfCWF x).2 = (x - kf * C1 - kf * C2,
      ((x - kf * C1) - (x - kf * C1 - kf * C2) - kf * C2) - kf * C3) := rfl
  have hd5 : (nfCWF5 x).2.2 = -(kf * C3) := rfl
  rw [hd5, hd]
  set a := kf * C1 with ha
  set r1 := x - a with hr1
  set w := kf * C2 with hw
  set rh := r1 - w with hrh
  set f := kf * C3 with hf
  set X := val x with hXdef
  have hKb13 : |(K : ℝ)| ≤ 2 ^ 13 := hKb.trans (by norm_num)
  set r := X - K * Real.pi / 128 with hrdef
  obtain ⟨hrb, hr0⟩ := nfCW_r_bounds hhi hKp
  obtain ⟨hz1, j1, hj1, hr1g⟩ := nfCW_r1_grid (onGrid_val hx) hKb hKp hr0
  have hq1 : (qCW1 : ℝ) = (863554413089 : ℤ) / 2 ^ 45 := by unfold qCW1; push_cast; ring
  have hq2 : (qCW2 : ℝ) = (899869673869 : ℤ) / 2 ^ 86 := by unfold qCW2; push_cast; ring
  -- a = k·C1 and w = k·C2, exactly
  have hKq1 : |(K : ℝ) * qCW1| ≤ 2 ^ 13 := by
    rw [abs_mul, hq1]
    calc |(K : ℝ)| * |((863554413089 : ℤ) : ℝ) / 2 ^ 45| ≤ 2 ^ 13 * 1 :=
          mul_le_mul hKb13 (by norm_num [abs_le]) (abs_nonneg _) (by norm_num)
      _ = 2 ^ 13 := by norm_num
  have haf : Fin64 a := mul_fin hkff hC1f (by rw [hkv, hC1v]; exact fin_le (by linarith only [hKq1]))
  have hav : val a = K * qCW1 := by
    rw [ha, mul_exact haf (by rw [hkv, hC1v, hq1]; exact nfCW_kc_grid hKb _ _ (by norm_num) (by norm_num)),
      hkv, hC1v]
  have hr1f : Fin64 r1 := sub_fin hx haf (by rw [hav]; exact fin_le (by linarith only [hz1]))
  have hr1v : val r1 = X - K * qCW1 := by rw [hr1, sub_exact hr1f (by rw [hav]; exact hr1g), hav]
  have hKq2 : |(K : ℝ) * qCW2| ≤ 1 / 2 ^ 33 := by
    rw [abs_mul, hq2]
    calc |(K : ℝ)| * |((899869673869 : ℤ) : ℝ) / 2 ^ 86| ≤ 2 ^ 13 * (1 / 2 ^ 46) :=
          mul_le_mul hKb13 (by norm_num [abs_le]) (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 33 := by norm_num
  have hwg : OnGrid ((K : ℝ) * qCW2) := by
    rw [hq2]; exact nfCW_kc_grid hKb _ _ (by norm_num) (by norm_num)
  have hwf : Fin64 w := mul_fin hkff hC2f (by rw [hkv, hC2v]; exact fin_le (by linarith only [hKq2]))
  have hwv : val w = K * qCW2 := by rw [hw, mul_exact hwf (by rw [hkv, hC2v]; exact hwg), hkv, hC2v]
  -- z = r1 - w, near r
  set z := val r1 - val w with hz
  have hzr : z - r = K * (Real.pi / 128 - (qCW1 + qCW2)) := by rw [hz, hr1v, hwv, hrdef]; ring
  have hzr' : |z - r| ≤ 1 / 2 ^ 75 := by
    rw [hzr, abs_mul]
    calc |(K : ℝ)| * |Real.pi / 128 - (qCW1 + qCW2)| ≤ 2 ^ 13 * (1 / 2 ^ 88) :=
          mul_le_mul hKb13 hP12 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 75 := by norm_num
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
    · have hw0 : val w = 0 := by rw [hwv, hK0]; simp
      rw [hrhv, hz, hw0, sub_zero, roundAt_of_onGrid (onGrid_val hr1f), sub_self]
      exact onGrid_zero
    have hj : X - K * qCW1 = j1 * 2 ^ (-59 : ℤ) := by
      rcases hj1 with h | h
      · exact h
      · exact absurd h hK0
    rw [hrhv]
    exact nfCW_sub_grid hK0 hKb (hr1v.trans hj) (onGrid_val hwf) hwv hzb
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
    have : |val r1 - val rh - val w| = |val rh - z| := by rw [hz, abs_sub_comm]; ring_nf
    linarith only [this, hrhe, hzb]))
  have hev : val (r1 - rh - w) = z - val rh := by rw [sub_exact hef heg, hdv, hz]; ring
  have hea : |val (r1 - rh - w)| ≤ 1 / 2 ^ 52 * |val rh| + 1 / 2 ^ 199 := by
    rw [hev, abs_sub_comm]
    have := abs_sub_abs_le_abs_sub z (val rh)
    rw [abs_sub_comm z] at this
    linarith only [hrhe, this, abs_nonneg (val rh), abs_nonneg z]
  -- f = RN(k·C3)
  have hKP3 : |(K : ℝ) * qCW3| ≤ 1 / 2 ^ 75 := by
    have hq3 : |(qCW3 : ℝ)| ≤ 1 / 2 ^ 88 := by unfold qCW3; push_cast; norm_num [abs_le]
    rw [abs_mul]
    calc |(K : ℝ)| * |(qCW3 : ℝ)| ≤ 2 ^ 13 * (1 / 2 ^ 88) :=
          mul_le_mul hKb13 hq3 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 75 := by norm_num
  have hff : Fin64 f := mul_fin hkff hC3f (by rw [hkv, hC3v]; exact fin_le (by linarith only [hKP3]))
  have hfe : |val f - K * qCW3| ≤ 1 / 9007199254740992 * |(K : ℝ) * qCW3| + 1 / 2 ^ 200 := by
    rw [hf, mul_val hff, hkv, hC3v]; exact weaken_η (roundAt_err _)
  have hfb : |val f| ≤ 1 / 2 ^ 75 + 1 / 2 ^ 120 := by
    have := abs_le_of_sub hfe
    linarith only [this, hKP3]
  -- rl = RN(e - f)
  have hrlf : Fin64 (r1 - rh - w - f) := sub_fin hef hff (fin_le (by
    have := abs_sub (val (r1 - rh - w)) (val f)
    linarith only [this, hea, hfb, hrhb]))
  have hrle : |val (r1 - rh - w - f) - (val (r1 - rh - w) - val f)| ≤
      1 / 9007199254740992 * |val (r1 - rh - w) - val f| + 1 / 2 ^ 200 := by
    rw [sub_val hrlf]; exact weaken_η (roundAt_err _)
  have hef' : |val (r1 - rh - w) - val f| ≤ 1 / 2 ^ 52 * |val rh| + (1 / 2 ^ 75 + 1 / 2 ^ 120) +
      1 / 2 ^ 199 :=
    (abs_sub _ _).trans (by linarith only [hea, hfb])
  have hKP : |(K : ℝ) * (Real.pi / 128 - (qCW1 + qCW2 + qCW3))| ≤ 1 / 2 ^ 134 := by
    rw [abs_mul]
    calc |(K : ℝ)| * |Real.pi / 128 - (qCW1 + qCW2 + qCW3)| ≤ 2 ^ 13 * (1 / 2 ^ 147) :=
          mul_le_mul hKb13 hP123 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 134 := by norm_num
  have hzr3 : z - K * qCW3 - r = K * (Real.pi / 128 - (qCW1 + qCW2 + qCW3)) := by
    have := hzr; linear_combination this
  refine ⟨hrhf, hrlf, hrb.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)),
    by linarith only [hrhb], ?_, ?_, ?_, neg_fin hff, ?_, ?_, fun h64 => ?_⟩
  · -- |rl|
    have hrle' := abs_le_of_sub hrle
    have := mul_le_mul_of_nonneg_left hef' (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [this, hrle', hef', abs_nonneg (val rh)]
  · -- rh is zero or not tiny
    by_cases hK0 : K = 0
    · right
      have hw0 : val w = 0 := by rw [hwv, hK0]; simp
      rw [hrhv, hz, hw0, sub_zero, roundAt_of_onGrid (onGrid_val hr1f), hr1v, hK0]
      simp only [Int.cast_zero, zero_mul, sub_zero]
      exact le_trans (by norm_num) hlo
    have hj : X - K * qCW1 = j1 * 2 ^ (-59 : ℤ) := by
      rcases hj1 with h | h
      · exact h
      · exact absurd h hK0
    exact nfCW_rh_tiny (hr1v.trans hj) hwv hrhv
  · -- the error
    have e : val rh + val (r1 - rh - w - f) - r =
        (val (r1 - rh - w - f) - (val (r1 - rh - w) - val f)) +
          (K * qCW3 - val f) + (z - K * qCW3 - r) := by
      rw [hev]; ring
    rw [e, hzr3]
    have h1 := mul_le_mul_of_nonneg_left hef' (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have h3 : |val rh| ≤ (1 + 1 / 2 ^ 52) * |r| + 1 / 2 ^ 74 := by
      have h5 := abs_le_of_sub hrhe; have h6 := abs_le_of_sub hzr'
      linarith only [h5, h6, abs_nonneg r]
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    rw [abs_sub_comm (val f)] at hfe
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hrle, h1, hfe, hKP3, hKP, h3, h4, abs_nonneg r, abs_nonneg (val rh)]
  · -- |rl| of the short reduction
    rw [val_neg hff, abs_neg]
    linarith only [hfb]
  · -- the short reduction's error
    have e : val rh + val (-f) - r = (val rh - z) + (K * qCW3 - val f) + (z - K * qCW3 - r) := by
      rw [val_neg hff]; ring
    rw [e, hzr3]
    have h3 : |z| ≤ |r| + 1 / 2 ^ 75 := by have := abs_le_of_sub hzr'; linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    rw [abs_sub_comm (val f)] at hfe
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hrhe, h4, hfe, hKP3, hKP, abs_nonneg r]
  · -- |rl| below 64: `|k| ≤ 2609`, so `|k·C3| ≤ 0.6·2^-76`
    have hX64 : |X * (5734161139222659 / 140737488355328)| ≤ 2608 := by
      refine (abs_mul_le_const (by norm_num) h64.le).trans ?_; norm_num
    have hK64 : |(K : ℝ)| ≤ 2609 := by
      rw [abs_le] at hKp hX64 ⊢; constructor <;> linarith only [hKp, hX64]
    have hq3 : |(qCW3 : ℝ)| = 8290863736368855 / 2 ^ 141 := by
      unfold qCW3; push_cast; norm_num [abs_div]
    have hKq : |(K : ℝ) * qCW3| ≤ 6 / 10 / 2 ^ 76 := by
      rw [abs_mul, hq3]
      calc |(K : ℝ)| * (8290863736368855 / 2 ^ 141) ≤ 2609 * (8290863736368855 / 2 ^ 141) :=
            mul_le_mul_of_nonneg_right hK64 (by norm_num)
        _ ≤ 6 / 10 / 2 ^ 76 := by norm_num
    have hfb' : |val f| ≤ 6 / 10 / 2 ^ 76 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
      have := abs_le_of_sub hfe
      linarith only [this, hKq]
    have hef2 : |val (r1 - rh - w) - val f| ≤ 1 / 2 ^ 52 * |val rh| +
        (6 / 10 / 2 ^ 76 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200) + 1 / 2 ^ 199 :=
      (abs_sub _ _).trans (by linarith only [hea, hfb'])
    have hrle' := abs_le_of_sub hrle
    have := mul_le_mul_of_nonneg_left hef2 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [this, hrle', hef2, abs_nonneg (val rh)]

theorem nfCW_ok : NfCWOK nfCWF (1 / 2 ^ 62) := fun {x} hx hlo hhi => by
  obtain ⟨K, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := nfCW_spec hx hlo hhi
  have := abs_nonneg (val (nfCWF x).2.1)
  have := abs_nonneg (val x - K * Real.pi / 128)
  exact ⟨K, h1, h2, h3, h4, h5, by linarith, h7, by linarith⟩

theorem nfCW5_ok : NfCWOK nfCWF5 (1 / 2 ^ 52) := fun {x} hx hlo hhi => by
  obtain ⟨K, h1, h2, -, h4, h5, -, h7, -, h9, h10, h11, -⟩ := nfCW_spec hx hlo hhi
  have := abs_nonneg (val (nfCWF x).2.1)
  have e5 : (nfCWF5 x).2.1 = (nfCWF x).2.1 := rfl
  have := abs_nonneg (val x - K * Real.pi / 128)
  exact ⟨K, h1, h2, h9, h4, h5, by rw [e5]; linarith, h7, by rw [e5]; linarith⟩

/-- **A Cody–Waite reduction's promise without FMA on `2^-27 ≤ |x| < 64`, as Payne–Hanek's**
(`nfPH_spec`), on `x` itself: what the correctly rounded kernels and the faithful `tan` kernel
without FMA take. -/
def NfCWOKs (cw : Binary64 → Binary64 × Binary64 × Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 64 →
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (cw x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 (cw x).2.1 ∧ Fin64 (cw x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (cw x).2.1| ≤ 1 / 80 ∧
      |val (cw x).2.2| ≤ 1 / 2 ^ 51 * |val (cw x).2.1| + 1 / 2 ^ 76 ∧
      (val (cw x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (cw x).2.1|) ∧
      |val (cw x).2.1 + val (cw x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 69 * |val x - K * Real.pi / 128| + 1 / 2 ^ 126

theorem nfCW_oks : NfCWOKs nfCWF := fun {x} hx hlo hhi => by
  obtain ⟨K, h1, h2, h3, h4, h5, -, h7, h8, -, -, -, h12⟩ :=
    nfCW_spec hx hlo (hhi.trans (by norm_num))
  have := abs_nonneg (val x - K * Real.pi / 128)
  exact ⟨K, h1, h2, h3, h4, h5, h12 hhi, h7, by linarith only [h8, this]⟩

end Mathri.NoFma
