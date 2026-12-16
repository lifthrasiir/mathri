/-
The kernels of the FMA-free binary32 `sinh` and `cosh`, on a binary64 `a`:

    nfSinhA a    within sinh a / 2^28 of sinh a, for 2^-149 ≤ a ≤ 11719932/131072   (`nfSinhA_spec`)
    nfCoshA a    within cosh a / 2^29 of cosh a, for 0 ≤ a ≤ 11719932/131072         (`nfCoshA_spec`)

With `P = 2^N`, both errors are about `P/2^31` (`nf_comb`), while `sinh a ≥ P/8` once `N ≥ 1` and
`cosh a ≥ 3P/10`. With `N = 0`, `A = 0` and `B = 1` exactly, so `nfSinhA a` is `S`, `sinh`'s
polynomial on `a` itself, within `2^-34` relative.
-/
module

public import Mathri.Sinh.F32.P0.NoFma.Err
import Mathri.Real.Sinh
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the kernels share: the reduction, `A` and `B`, `C` and `S`. -/
private theorem nf_setup {a : Binary64} (fa : Fin64 a) (ha0 : 0 ≤ val a)
    (ha1 : val a ≤ 11719932 / 131072) :
    ∃ N : ℕ, N ≤ 130 ∧
      (N = 0 → val (nfR a) = val a ∧ val (nfA a) = 0 ∧ val (nfB a) = 1) ∧
      Fin64 (nfA a) ∧ Fin64 (nfB a) ∧ Fin64 (nfC a) ∧ Fin64 (nfS a) ∧
      |val (nfA a) - (2 ^ N / 2 - 1 / (2 ^ N * 2))| ≤
        1 / 9007199254740992 * |2 ^ N / 2 - 1 / (2 ^ N * 2)| + 1 / 2 ^ 200 ∧
      |val (nfB a) - (2 ^ N / 2 + 1 / (2 ^ N * 2))| ≤
        1 / 9007199254740992 * |2 ^ N / 2 + 1 / (2 ^ N * 2)| + 1 / 2 ^ 200 ∧
      |val (nfC a) - Real.cosh (val a - N * Real.log 2)| ≤ 1 / 2 ^ 31 ∧
      |val (nfS a) - Real.sinh (val a - N * Real.log 2)| ≤ 1 / 2 ^ 35 ∧
      |val (nfS a) - Real.sinh (val (nfR a))| ≤ |val (nfR a)| / 2 ^ 34 + 1 / 2 ^ 196 ∧
      1 ≤ Real.cosh (val a - N * Real.log 2) ∧ Real.cosh (val a - N * Real.log 2) ≤ 142 / 100 ∧
      |Real.sinh (val a - N * Real.log 2)| ≤ 384 / 1000 := by
  obtain ⟨N, hN, hred, fr, hr, hz, fhi, vhi, flo, vlo⟩ :=
    nfRed fa ha0 (ha1.trans (by norm_num))
  obtain ⟨fC, eC, fS, eS, tS⟩ := nfCS fr hred hr
  obtain ⟨c1, c2, sb⟩ := nf_csb hred
  have hP1 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hP2 : (2 : ℝ) ^ N ≤ 2 ^ 130 := pow_le_pow_right₀ (by norm_num) hN
  have hq0 : 0 < 1 / ((2 : ℝ) ^ N * 2) := by positivity
  have hq1 : 1 / ((2 : ℝ) ^ N * 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hP1]
  have hhi : |val (nfHi a)| ≤ 2 ^ 130 := by
    rw [vhi, abs_of_nonneg (by positivity)]; linarith only [hP2]
  have hlo : |val (nfLo a)| ≤ 1 := by rw [vlo, abs_of_pos hq0]; linarith only [hq1]
  have hB : (2 : ℝ) ^ 130 + 1 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨fA, eA⟩ := st_sub fhi flo ((abs_sub _ _).trans (by linarith only [hhi, hlo, hB]))
  obtain ⟨fB, eB⟩ := st_add fhi flo ((abs_add_le _ _).trans (by linarith only [hhi, hlo, hB]))
  rw [vhi, vlo] at eA eB
  refine ⟨N, hN, fun h0 => ⟨hz h0, ?_, ?_⟩, fA, fB, fC, fS, eA, eB, eC, eS, tS, c1, c2, sb⟩
  · have hv : val (nfHi a) - val (nfLo a) = 0 := by rw [vhi, vlo, h0]; norm_num
    unfold nfA
    rw [sub_exact fA (by rw [hv]; exact_mod_cast onGrid_int 0 (by norm_num)), hv]
  · have hv : val (nfHi a) + val (nfLo a) = 1 := by rw [vhi, vlo, h0]; norm_num
    unfold nfB
    rw [add_exact fB (by rw [hv]; exact_mod_cast onGrid_int 1 (by norm_num)), hv]

/-- `sinh a ≤ 2^128·(1 - 2^-20)` and `cosh a ≤ 2^128·(1 - 2^-20) + 1/2` below the threshold. -/
private theorem nf_ovf {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 11719932 / 131072) :
    Real.sinh a ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) ∧ Real.cosh a ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) + 1 / 2 := by
  have h := Mathri.Real.exp_ovf_lo ha1
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [ha0])
  have h2 := Real.exp_pos (-a)
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith only [h, h1, h2]

/-- **`sinh`'s kernel**, within `2^-28` relative. -/
theorem nfSinhA_spec {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 149 ≤ val a)
    (ha1 : val a ≤ 11719932 / 131072) :
    Fin64 (nfSinhA a) ∧ |val (nfSinhA a) - Real.sinh (val a)| ≤ Real.sinh (val a) / 2 ^ 28 ∧
      val (nfSinhA a) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  have ha0' : 0 ≤ val a := le_trans (by norm_num) ha0
  obtain ⟨N, hN, h0, fA, fB, fC, fS, eA, eB, eC, eS, tS, c1, c2, sb⟩ := nf_setup fa ha0' ha1
  set ρ := val a - N * Real.log 2
  set P : ℝ := 2 ^ N with hPd
  set q : ℝ := 1 / (P * 2) with hqd
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP2 : P ≤ 2 ^ 131 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hq0 : 0 < q := by positivity
  have hqP : q ≤ P / 2 := by
    rw [hqd, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hP1]
  have hid := (nf_ident N ρ).1
  rw [show (N : ℝ) * Real.log 2 + ρ = val a by ring, ← hPd, ← hqd] at hid
  have hsh : val a ≤ Real.sinh (val a) := Real.self_le_sinh_iff.2 ha0'
  have hbnd : |val (nfSinhA a) - Real.sinh (val a)| ≤ Real.sinh (val a) / 2 ^ 28 ∧
      Fin64 (nfSinhA a) := by
    rcases Nat.eq_zero_or_pos N with hN0 | hN1
    · -- `N = 0`: the kernel is `S`
      obtain ⟨vr, vA, vB⟩ := h0 hN0
      have hm1 : Fin64 (nfA a * nfC a) := mul_fin fA fC (by rw [vA, zero_mul, abs_zero]; positivity)
      have v1 : val (nfA a * nfC a) = 0 := by
        rw [mul_exact hm1 (by rw [vA, zero_mul]; exact_mod_cast onGrid_int 0 (by norm_num)), vA,
          zero_mul]
      have hm2 : Fin64 (nfB a * nfS a) := mul_fin fB fS (by
        rw [vB, one_mul]
        have := abs_le_of_sub eS
        exact this.trans (by linarith only [sb]))
      have v2 : val (nfB a * nfS a) = val (nfS a) := by
        rw [mul_exact hm2 (by rw [vB, one_mul]; exact onGrid_val fS), vB, one_mul]
      have hK : Fin64 (nfSinhA a) := add_fin hm1 hm2 (by
        rw [v1, v2, zero_add]
        have := abs_le_of_sub eS
        exact this.trans (by linarith only [sb]))
      have vK : val (nfSinhA a) = val (nfS a) := by
        unfold nfSinhA
        rw [add_exact hK (by rw [v1, v2, zero_add]; exact onGrid_val fS), v1, v2, zero_add]
      rw [vK]; rw [vr] at tS
      refine ⟨?_, hK⟩
      rw [abs_of_nonneg ha0'] at tS
      linarith only [tS, hsh, ha0]
    · -- `N ≥ 1`
      have hP2' : 2 ≤ P := by
        rw [hPd]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN1
      have hqP' : q ≤ P / 8 := by
        rw [hqd, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hP2']
      obtain ⟨fK, eK⟩ := nf_comb (P := P) fA fB fC fS hP1 hP2 (by linarith only [hqP])
        (by linarith only [hq0, hP1]) (by linarith only [hq0, hP1]) (by linarith only [hqP, hP1])
        eA eB eC
        (by rw [abs_of_nonneg (by linarith only [c1])]; exact c2) eS (sb.trans (by norm_num))
      refine ⟨?_, fK⟩
      have l1 : (P / 2 - q) * 1 ≤ (P / 2 - q) * Real.cosh ρ :=
        mul_le_mul_of_nonneg_left c1 (by linarith only [hqP])
      have l2 : |(P / 2 + q) * Real.sinh ρ| ≤ (P / 2 + q) * (384 / 1000) := by
        rw [abs_mul, abs_of_pos (by linarith only [hq0, hP1])]
        exact mul_le_mul_of_nonneg_left sb (by linarith only [hq0, hP1])
      have l3 := neg_abs_le ((P / 2 + q) * Real.sinh ρ)
      have hlow : P / 8 ≤ Real.sinh (val a) := by
        rw [hid]; linarith only [l1, l2, l3, hqP', hP1]
      unfold nfSinhA; rw [hid]
      rw [hid] at hlow
      linarith only [eK, hlow, hqP', hP1, hq0]
  obtain ⟨hb, fK⟩ := hbnd
  refine ⟨fK, hb, ?_⟩
  have h1 := abs_le_of_sub hb
  rw [abs_of_nonneg (a := Real.sinh (val a)) (by linarith only [hsh, ha0'])] at h1
  have h2 := (nf_ovf ha0' ha1).1
  have h3 := le_abs_self (val (nfSinhA a))
  linarith only [h1, h2, h3]

/-- **`cosh`'s kernel**, within `2^-29` relative. -/
theorem nfCoshA_spec {a : Binary64} (fa : Fin64 a) (ha0 : 0 ≤ val a)
    (ha1 : val a ≤ 11719932 / 131072) :
    Fin64 (nfCoshA a) ∧ |val (nfCoshA a) - Real.cosh (val a)| ≤ Real.cosh (val a) / 2 ^ 29 ∧
      val (nfCoshA a) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
  obtain ⟨N, hN, -, fA, fB, fC, fS, eA, eB, eC, eS, -, c1, c2, sb⟩ := nf_setup fa ha0 ha1
  set ρ := val a - N * Real.log 2
  set P : ℝ := 2 ^ N with hPd
  set q : ℝ := 1 / (P * 2) with hqd
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP2 : P ≤ 2 ^ 131 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hq0 : 0 < q := by positivity
  have hqP : q ≤ P / 2 := by
    rw [hqd, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hP1]
  have hid := (nf_ident N ρ).2
  rw [show (N : ℝ) * Real.log 2 + ρ = val a by ring, ← hPd, ← hqd] at hid
  obtain ⟨fK, eK⟩ := nf_comb (P := P) fB fA fC fS hP1 hP2 (by linarith only [hq0, hP1])
    (by linarith only [hqP]) (by linarith only [hqP]) (by linarith only [hq0, hP1])
    eB eA eC (by rw [abs_of_nonneg (by linarith only [c1])]; exact c2) eS (sb.trans (by norm_num))
  have l1 : (P / 2 + q) * 1 ≤ (P / 2 + q) * Real.cosh ρ :=
    mul_le_mul_of_nonneg_left c1 (by linarith only [hq0, hP1])
  have l2 : |(P / 2 - q) * Real.sinh ρ| ≤ (P / 2 - q) * (384 / 1000) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hqP])]
    exact mul_le_mul_of_nonneg_left sb (by linarith only [hqP])
  have l3 := neg_abs_le ((P / 2 - q) * Real.sinh ρ)
  have hlow : 3 * P / 10 ≤ Real.cosh (val a) := by
    rw [hid]; linarith only [l1, l2, l3, hqP, hq0, hP1]
  have hb : |val (nfCoshA a) - Real.cosh (val a)| ≤ Real.cosh (val a) / 2 ^ 29 := by
    unfold nfCoshA; rw [hid]; rw [hid] at hlow
    linarith only [eK, hlow, hqP, hP1, hq0]
  refine ⟨fK, hb, ?_⟩
  have h1 := abs_le_of_sub hb
  rw [abs_of_nonneg (a := Real.cosh (val a)) (by linarith only [hlow, hP1])] at h1
  have h2 := (nf_ovf ha0 ha1).2
  have h3 := le_abs_self (val (nfCoshA a))
  linarith only [h1, h2, h3]

end Mathri.Sinh
