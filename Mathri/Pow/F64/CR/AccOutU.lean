/-
The output of `pow`'s accurate path that names its midpoint when it cannot decide (`paOutU`), for
`compoundn_cr`'s undecided path: `paOut`'s word, or, where `paOut` is `paUnd`, the word of the
upper neighbour `(Jp + 1)/2 + E` of the midpoint near `s`, with the top bit set. The midpoint is
then the one between the binary64s of the words `u - 1` and `u` (`u` without the top bit).
-/
module

public import Mathri.Pow.F64.CR.Und
import Mathri.Pow.F64.IN.AccOut

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The output word, or the upper neighbour of the near midpoint with the top bit set. -/
def paOutU (R ie' : ℕ) : ℕ :=
  if 3072 ≤ ie' then 0x7ff0000000000000
  else if ie' < 972 then 0
  else
    let Jp := (2 ^ 256 + R + paEU) / 2 ^ 203 / 2 ^ paSh ie'
    let Jm := (2 ^ 256 + R - paEU) / 2 ^ 203 / 2 ^ paSh ie'
    let w := (Jp + 1) / 2 + (if 1026 ≤ ie' then ie' - 1026 else 0) * 2 ^ 52
    if Jp ≠ Jm ∧ Jp % 2 = 1 then w + 2 ^ 63 else w

/-- `paOutU` is `paOut` where `paOut` decides. -/
theorem paOutU_eq {R ie' : ℕ} (h : paOut R ie' ≠ paUnd) : paOutU R ie' = paOut R ie' := by
  unfold paOut at h ⊢
  unfold paOutU
  by_cases h1 : 3072 ≤ ie'
  · rw [ite_eq_left h1, ite_eq_left h1]
  rw [ite_eq_right h1] at h ⊢
  rw [ite_eq_right h1]
  by_cases h2 : ie' < 972
  · rw [ite_eq_left h2, ite_eq_left h2]
  rw [ite_eq_right h2] at h ⊢
  rw [ite_eq_right h2]
  simp only at h ⊢
  split_ifs at h ⊢ <;> first | rfl | exact absurd rfl h

/-- Where `paOut` cannot decide: the exponent range, and `J+` odd with `J+·H` near `N`. -/
private theorem paUnd_J {R ie' : ℕ} (hR : R < 2 ^ 256) (h : paOut R ie' = paUnd) :
    ¬ 3072 ≤ ie' ∧ ¬ ie' < 972 ∧ ∃ Jp : ℕ,
      Jp = (2 ^ 256 + R + 64) / 2 ^ (203 + paSh ie') ∧
      Jp ≠ (2 ^ 256 + R - 64) / 2 ^ (203 + paSh ie') ∧ Jp % 2 = 1 ∧ Jp < 2 ^ 54 ∧
      (1026 ≤ ie' → 2 ^ 53 ≤ Jp) ∧ 2 ^ 256 + R - 64 < Jp * 2 ^ (203 + paSh ie') ∧
      Jp * 2 ^ (203 + paSh ie') ≤ 2 ^ 256 + R + 64 := by
  set N := 2 ^ 256 + R with hN
  have hN1 : 2 ^ 256 ≤ N := by rw [hN]; exact Nat.le_add_right _ _
  have hN2 : N < 2 ^ 257 := by
    rw [hN]
    calc 2 ^ 256 + R < 2 ^ 256 + 2 ^ 256 := Nat.add_lt_add_left hR _
      _ = 2 ^ 257 := by norm_num
  unfold paOut at h
  have hov : ¬ 3072 ≤ ie' := fun hov => by rw [ite_eq_left hov] at h; exact absurd h (by decide)
  rw [ite_eq_right hov] at h
  have hun : ¬ ie' < 972 := fun hun => by rw [ite_eq_left hun] at h; exact absurd h (by decide)
  rw [ite_eq_right hun] at h
  set sh := paSh ie' with hshd
  set H := 2 ^ (203 + sh) with hHd
  have hJdiv : ∀ M, M / 2 ^ 203 / 2 ^ sh = M / H := fun M => by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hEu : (paEU : ℕ) = 64 := rfl
  simp only [hJdiv, hEu, ← hN] at h
  have hH0 : 0 < H := by positivity
  have hH203 : 2 ^ 203 ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
  set Jp := (N + 64) / H with hJp
  have hJ : Jp ≠ (N - 64) / H ∧ Jp % 2 = 1 := by
    by_contra hJ
    rw [ite_eq_right hJ] at h
    have hJ1 : Jp ≤ 2 ^ 54 + 1 := by
      have : N + 64 < (2 ^ 54 + 2) * 2 ^ 203 := by clear_value N; omega
      have h2 : (N + 64) / H ≤ (N + 64) / 2 ^ 203 := Nat.div_le_div_left hH203 (by norm_num)
      have h3 : (N + 64) / 2 ^ 203 < 2 ^ 54 + 2 := (Nat.div_lt_iff_lt_mul (by norm_num)).2 this
      omega
    have : (if 1026 ≤ ie' then ie' - 1026 else 0) ≤ 2045 := by split_ifs <;> omega
    have h4 := Nat.mul_le_mul_right (2 ^ 52) this
    unfold paUnd at h
    omega
  obtain ⟨hJm, hJo⟩ := hJ
  have h1 : (N - 64) / H < Jp :=
    lt_of_le_of_ne (Nat.div_le_div_right (by omega)) (Ne.symm hJm)
  have hlo : N - 64 < Jp * H := (Nat.div_lt_iff_lt_mul hH0).1 h1
  have hhi : Jp * H ≤ N + 64 := Nat.div_mul_le_self _ _
  have hJlt : Jp < 2 ^ 54 := by
    have h1 : N + 64 < (2 ^ 54 + 1) * 2 ^ 203 := by clear_value N; omega
    have h2 : Jp ≤ (N + 64) / 2 ^ 203 := Nat.div_le_div_left hH203 (by norm_num)
    have h3 := lt_of_le_of_lt h2 ((Nat.div_lt_iff_lt_mul (by norm_num)).2 h1)
    have h4 : Jp ≠ 2 ^ 54 := fun h => by rw [h] at hJo; exact absurd hJo (by decide)
    clear_value Jp; omega
  refine ⟨hov, hun, Jp, rfl, hJm, hJo, hJlt, fun hn => ?_, hlo, hhi⟩
  have hs0 : sh = 0 := by rw [hshd, paSh, ite_eq_left hn]
  have hH : H = 2 ^ 203 := by rw [hHd, hs0]
  rw [hH] at hlo
  by_contra hc'
  have : Jp * 2 ^ 203 ≤ (2 ^ 53 - 1) * 2 ^ 203 := Nat.mul_le_mul_right _ (by omega)
  clear_value N Jp
  omega

/-- An undecided `paOut` lies within `2^-248` of the midpoint between the words `u - 1` and `u`
(`u = paOutU R ie' - 2^63`), the infinity word read as `2^1024`: the midpoint above the largest
finite binary64 is `(val (u - 1) + 2^1024)/2`, while `val` of the infinity word is `0`. -/
theorem paOutU_mid {R ie' : ℕ} {s : ℝ} (hR : R < 2 ^ 256)
    (hs : |s - (2 ^ 256 + R : ℕ) * (2 : ℝ) ^ ((ie' : ℤ) - 2304)| < 64 * (2 : ℝ) ^
        ((ie' : ℤ) - 2304))
    (h : paOut R ie' = paUnd) :
    2 ^ 63 + 1 ≤ paOutU R ie' ∧ paOutU R ie' - 2 ^ 63 ≤ 0x7ff0000000000000 ∧
      |s - (val (ExecFloat.Binary.ofNatBits (paOutU R ie' - 2 ^ 63 - 1) : Binary64) +
          (if paOutU R ie' - 2 ^ 63 = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
            else val (ExecFloat.Binary.ofNatBits (paOutU R ie' - 2 ^ 63) : Binary64))) / 2| <
        s / 2 ^ 248 := by
  obtain ⟨hov, hun, Jp, hJp, hJm, hJo, hJlt, hJn, hlo, hhi⟩ := paUnd_J hR h
  set c : ℝ := (2 : ℝ) ^ ((ie' : ℤ) - 2304) with hc
  have hc0 : 0 < c := by positivity
  set N := 2 ^ 256 + R with hN
  have hNr : (N : ℝ) = 2 ^ 256 + R := by rw [hN]; push_cast; ring
  have hN1 : 2 ^ 256 ≤ N := by rw [hN]; exact Nat.le_add_right _ _
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  have hsl : (2 ^ 256 - 64) * c < s := by
    have : 2 ^ 256 * c ≤ N * c :=
      mul_le_mul_of_nonneg_right (by rw [hNr]; linarith only [show (0:ℝ) ≤ R by positivity]) hc0.le
    linarith only [this, hs1]
  set eb := if 1026 ≤ ie' then ie' - 1026 else 0 with hebd
  set P := Jp / 2 with hPd
  have hJp2 : Jp = 2 * P + 1 := by rw [hPd]; omega
  have hP : P < 2 ^ 53 := by omega
  have heb45 : eb ≤ 2045 := by rw [hebd]; split_ifs <;> omega
  have hPn : eb = 0 ∨ 2 ^ 52 ≤ P := by
    by_cases hn : 1026 ≤ ie'
    · right; have := hJn hn; omega
    · left; rw [hebd, ite_eq_right hn]
  -- the word
  have hw : paOutU R ie' = (P + 1) + eb * 2 ^ 52 + 2 ^ 63 := by
    have hdd : ∀ M, M / 2 ^ 203 / 2 ^ paSh ie' = M / 2 ^ (203 + paSh ie') := fun M => by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hEu : (paEU : ℕ) = 64 := rfl
    have hh : (Jp + 1) / 2 = P + 1 := by omega
    unfold paOutU
    rw [ite_eq_right hov, ite_eq_right hun]
    simp only [hdd, hEu, ← hN, ← hJp, ← hebd]
    rw [ite_eq_left ⟨hJm, hJo⟩, hh]
  generalize paOutU R ie' = U at hw ⊢
  have hu : U - 2 ^ 63 = (P + 1) + eb * 2 ^ 52 := by rw [hw, Nat.add_sub_cancel]
  have hu1 : U - 2 ^ 63 - 1 = P + eb * 2 ^ 52 := by
    rw [hu, Nat.add_right_comm, Nat.add_sub_cancel]
  have htop : (P + 1) + eb * 2 ^ 52 ≤ 0x7ff0000000000000 := by
    have := Nat.mul_le_mul_right (2 ^ 52) heb45
    omega
  refine ⟨by omega, by omega, ?_⟩
  have hv1 : val (ExecFloat.Binary.ofNatBits (P + eb * 2 ^ 52) : Binary64)
      = P * (2 : ℝ) ^ ((eb : ℤ) - 1074) :=
    (paW_val heb45 hP.le hPn (by have := Nat.mul_le_mul_right (2 ^ 52) heb45; omega)).2
  have hv2 : (if (P + 1) + eb * 2 ^ 52 = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
      else val (ExecFloat.Binary.ofNatBits ((P + 1) + eb * 2 ^ 52) : Binary64))
      = (P + 1 : ℕ) * (2 : ℝ) ^ ((eb : ℤ) - 1074) := by
    split_ifs with ht
    · have he : eb = 2045 := by omega
      have hP1 : P + 1 = 2 ^ 53 := by omega
      rw [hP1, he, Nat.cast_pow, ← zpow_natCast, Nat.cast_ofNat, ← zpow_add₀ (by norm_num)]
      norm_num
    · exact (paW_val heb45 (by omega) (by omega) (by omega)).2
  rw [hu1, hu, hv1, hv2]
  -- the midpoint `Jp·H·c`
  have hsh : paSh ie' = if 1026 ≤ ie' then 0 else 1026 - ie' := rfl
  have heb : ((eb : ℤ) - 1075) = 203 + (paSh ie' : ℤ) + ((ie' : ℤ) - 2304) := by
    rw [hebd, hsh]; split_ifs <;> omega
  set H := 2 ^ (203 + paSh ie') with hHd
  have hHc : (H : ℝ) * c = (2 : ℝ) ^ ((eb : ℤ) - 1075) := by
    rw [hc, hHd, heb]; push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; push_cast; ring_nf
  have hmid : ((P : ℝ) * (2 : ℝ) ^ ((eb : ℤ) - 1074) +
      (P + 1 : ℕ) * (2 : ℝ) ^ ((eb : ℤ) - 1074)) / 2 = (Jp * H : ℕ) * c := by
    have h2 : (2 : ℝ) ^ ((eb : ℤ) - 1074) = 2 * (2 : ℝ) ^ ((eb : ℤ) - 1075) := by
      rw [show (eb : ℤ) - 1074 = 1 + ((eb : ℤ) - 1075) by ring, zpow_add₀ (by norm_num), zpow_one]
    rw [h2, Nat.cast_mul, mul_assoc, hHc, hJp2]
    push_cast; ring
  rw [hmid]
  have hlo' : (N : ℝ) - 64 < (Jp * H : ℕ) := by
    have := (Nat.cast_lt (α := ℝ)).2 hlo
    rw [Nat.cast_sub (show 64 ≤ N by clear_value N; omega)] at this
    exact_mod_cast this
  have hhi' : ((Jp * H : ℕ) : ℝ) ≤ N + 64 := by exact_mod_cast hhi
  have hd : |N * c - (Jp * H : ℕ) * c| ≤ 64 * c := by
    rw [← sub_mul, abs_mul, abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [hhi'], by linarith only [hlo']⟩)
      hc0.le
  have htri := abs_sub_le s (N * c) ((Jp * H : ℕ) * c)
  have h128 : 128 * c < s / 2 ^ 248 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hsl, hc0]
  have hs' : |s - N * c| < 64 * c := hs
  linarith only [htri, hs', hd, h128]

end Mathri.Pow
