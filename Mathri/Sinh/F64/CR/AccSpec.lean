/-
**The accurate path of the correctly rounded binary64 `cosh` rounds right**: for `Y±` at most `2`
below `(±X + 2048)·2^128`, `2^-26 ≤ X ≤ 1025 - 2^-44`, the word `chAccW D Y⁺ Y⁻` is that of
`RN(c)`, `c = 2^X/2 + 2^-X/2` (`cosh a` for `X = a/log 2`), when `c ± 2^-118·c` round the same way.

The output of `exp2` runs on `N = 2^128 + R` at the exponent `IE - 2048`: `N·2^(IE - 2048 - 128)`
is `(2^128 + T)·c⁺/2`, or that less `c⁺/2` at most (`chOut_cases`), so it lies within
`2^-123·c` below `c` (`chT_real`, `c⁺ ≤ 2^-127·c`), and `rn_of_halfUp123` applies. The result is
normal (`IE ≥ 2047`) and below `2^1024`: `c ≤ 2^1024·(1 - 2^-47) + 1/2`.
-/
module

public import Mathri.Sinh.F64.CR.AccT
public import Mathri.Sinh.F64.Kernel

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The two cases of the output: `N = 2^128 + R` at `IE` against `2^128 + T` at `ie⁺ - 1`. -/
private theorem chOut_cases {T ip Yp : ℕ} (hip : ip = Yp / 2 ^ 128) (hip1 : 1 ≤ ip) (hT : T < 2 ^ 129) :
    chR T < 2 ^ 128 ∧ ip - 1 ≤ chIE Yp T ∧
      (2 ^ 128 + (T : ℝ)) * 2 ^ ((ip : ℤ) - 2048 - 128) / 2 - 2 ^ ((ip : ℤ) - 2048 - 128) / 2 ≤
        (2 ^ 128 + (chR T : ℝ)) * 2 ^ ((chIE Yp T : ℤ) - 2048 - 128) ∧
      (2 ^ 128 + (chR T : ℝ)) * 2 ^ ((chIE Yp T : ℤ) - 2048 - 128) ≤
        (2 ^ 128 + (T : ℝ)) * 2 ^ ((ip : ℤ) - 2048 - 128) / 2 := by
  have hc0 : (0 : ℝ) < 2 ^ ((ip : ℤ) - 2048 - 128) := by positivity
  unfold chR chIE
  rw [← hip]
  by_cases h : T < 2 ^ 128
  · have hL : ¬ 0 < T / 2 ^ 128 % 2 ^ 32 := by rw [Nat.div_eq_of_lt h]; simp
    simp only [hL, ite_false, Nat.add_zero]
    have e : (2 : ℝ) ^ (((ip - 1 : ℕ) : ℤ) - 2048 - 128) = 2 ^ ((ip : ℤ) - 2048 - 128) / 2 := by
      rw [show ((ip - 1 : ℕ) : ℤ) - 2048 - 128 = ((ip : ℤ) - 2048 - 128) - 1 by omega,
        zpow_sub_one₀ (by norm_num)]; ring
    rw [e]
    refine ⟨h, le_rfl, ?_, le_of_eq (by ring)⟩
    have : (0 : ℝ) ≤ 2 ^ ((ip : ℤ) - 2048 - 128) / 2 := by positivity
    linarith only [this, show (2 ^ 128 + (T : ℝ)) * (2 ^ ((ip : ℤ) - 2048 - 128) / 2) =
      (2 ^ 128 + (T : ℝ)) * 2 ^ ((ip : ℤ) - 2048 - 128) / 2 by ring]
  · have h1 : T / 2 ^ 128 = 1 := by
      have : T / 2 ^ 128 < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
      have : 1 ≤ T / 2 ^ 128 := by rw [Nat.le_div_iff_mul_le (by positivity)]; omega
      omega
    have hL : 0 < T / 2 ^ 128 % 2 ^ 32 := by rw [h1]; norm_num
    simp only [hL, ite_true]
    have e : ((ip - 1 + 1 : ℕ) : ℤ) = ip := by omega
    rw [e]
    have hm : T % 2 ^ 128 = T - 2 ^ 128 := by omega
    have n1 : 2 * (2 ^ 128 + T % 2 ^ 128 / 2) ≤ 2 ^ 128 + T := by omega
    have n2 : 2 ^ 128 + T ≤ 2 * (2 ^ 128 + T % 2 ^ 128 / 2) + 1 := by omega
    have r1 : 2 * (2 ^ 128 + ((T % 2 ^ 128 / 2 : ℕ) : ℝ)) ≤ 2 ^ 128 + T := by exact_mod_cast n1
    have r2 : 2 ^ 128 + (T : ℝ) ≤ 2 * (2 ^ 128 + ((T % 2 ^ 128 / 2 : ℕ) : ℝ)) + 1 := by exact_mod_cast n2
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right r2 hc0.le; linarith only [this]
    · have := mul_le_mul_of_nonneg_right r1 hc0.le; linarith only [this]

/-- `c = 2^X/2 + 2^-X/2 ≤ 2^1024·(1 - 2^-47) + 1/2` up to `X = 1025 - 2^-44`. -/
private theorem chC_hi {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    (2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2 ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 := by
  have c1 := two_rpow_hi1025 hX1
  have c2 : (2 : ℝ) ^ (-X) ≤ 2 ^ (0 : ℤ) := two_rpow_zpow (by push_cast; linarith only [hX0])
  rw [zpow_zero] at c2
  linarith only [c1, c2]

/-- **The accurate path rounds right.** -/
theorem chAcc_spec {D : A64Data} (hD : A64DataOK D = true) {Yp Yn : ℕ} {X : ℝ}
    (hp1 : (Yp : ℝ) ≤ (X + 2048) * 2 ^ 128) (hp2 : (X + 2048) * 2 ^ 128 ≤ (Yp : ℝ) + 2)
    (hn1 : (Yn : ℝ) ≤ (-X + 2048) * 2 ^ 128) (hn2 : (-X + 2048) * 2 ^ 128 ≤ (Yn : ℝ) + 2)
    (hX0 : 1 / 2 ^ 26 ≤ X) (hX1 : X ≤ 1025 - 1 / 2 ^ 44)
    (htmd : Model.roundAt fmt ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2 -
        ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) / 2 ^ 118) =
      Model.roundAt fmt ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2 +
        ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) / 2 ^ 118)) :
    Yp < 2 ^ 140 ∧ Yn < 2 ^ 140 ∧ 1 ≤ Yp / 2 ^ 128 ∧ chT D Yp Yn < 2 ^ 129 ∧
      973 ≤ chIE Yp (chT D Yp Yn) ∧ chIE Yp (chT D Yp Yn) ≤ 3071 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (chAccW D Yp Yn) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (chAccW D Yp Yn) : Binary64) =
        Model.roundAt fmt ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) := by
  obtain ⟨hip1, hip2, hYp, hYn, hT, hcp, hup, hlo⟩ := chT_real hD hp1 hp2 hn1 hn2 hX0 hX1
  set ip := Yp / 2 ^ 128 with hipd
  set T := chT D Yp Yn
  obtain ⟨hR, hIE1, hz1, hz2⟩ := chOut_cases (T := T) hipd (by omega) hT
  set IE := chIE Yp T
  set R := chR T
  set cp : ℝ := (2 : ℝ) ^ ((ip : ℤ) - 2048 - 128)
  set E := (2 : ℝ) ^ X
  set F := (2 : ℝ) ^ (-X)
  set C := E / 2 + F / 2 with hCd
  have hE0 : 0 < E := Mathri.Real.two_rpow_pos X
  have hF0 : 0 < F := Mathri.Real.two_rpow_pos (-X)
  have hC0 : 0 < C := by positivity
  set N := 2 ^ 128 + R with hNd
  have hNr : (N : ℝ) = 2 ^ 128 + R := by rw [hNd]; push_cast; ring
  set z := (N : ℝ) * 2 ^ ((IE : ℤ) - 2048 - 128) with hzd
  have hzC : z ≤ C := by rw [hzd, hNr]; linarith only [hz2, hup, hCd]
  have hzC1 : C - C / 2 ^ 123 ≤ z := by rw [hzd, hNr]; linarith only [hz1, hlo, hcp, hCd, hE0, hF0]
  -- the exponent
  have hc128 : (2 : ℝ) ^ ((IE : ℤ) - 2048) = 2 ^ 128 * 2 ^ ((IE : ℤ) - 2048 - 128) := by
    rw [show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hIEz : (2 : ℝ) ^ ((IE : ℤ) - 2048) ≤ z := by
    rw [hc128, hzd, hNr]
    exact mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ R by positivity]) (by positivity)
  have hCh : C ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 := chC_hi (by linarith only [hX0]) hX1
  have hIE2 : IE ≤ 3071 := by
    by_contra hc
    have : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ ((IE : ℤ) - 2048) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h47 : (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 < 2 ^ (1024 : ℤ) := by norm_num
    linarith only [this, hIEz, hzC, hCh, h47]
  have h3 : IE = 3071 → R + 2 ^ 75 < 2 ^ 128 := by
    intro h
    have e : (2 : ℝ) ^ ((IE : ℤ) - 2048 - 128) = 2 ^ 895 := by rw [h]; norm_num
    have hz : ((2 : ℝ) ^ 128 + R) * 2 ^ 895 ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 := by
      rw [← e, ← hNr]; linarith only [hzC, hCh]
    have : (R : ℝ) + 2 ^ 75 < 2 ^ 128 := by norm_num at hz ⊢; linarith only [hz]
    exact_mod_cast this
  have hIE973 : 973 ≤ IE := by omega
  refine ⟨hYp, hYn, by omega, hT, hIE973, hIE2, ?_⟩
  obtain ⟨hw64, hfin, hval, hk1, hQ53, he, hcase⟩ := a64Out_spec hR hIE973 hIE2 h3
  refine ⟨hfin, ?_⟩
  rw [show chAccW D Yp Yn = a64Out R IE from rfl, hval]
  set k : ℕ := if 1026 ≤ IE then 76 else 1102 - IE
  have hek : (k : ℤ) + ((IE : ℤ) - 2048) - 128 - k = (IE : ℤ) - 2048 - 128 := by ring
  have hNc : (N : ℝ) * 2 ^ ((k : ℤ) + ((IE : ℤ) - 2048) - 128 - k) = z := by rw [hek]
  have hzN : z < 2 * 2 ^ ((IE : ℤ) - 2048) := by
    rw [hzd, hNr, hc128]
    have : (R : ℝ) < 2 ^ 128 := by exact_mod_cast hR
    have hp : (0 : ℝ) < 2 ^ ((IE : ℤ) - 2048 - 128) := by positivity
    nlinarith only [this, hp]
  symm
  refine rn_of_halfUp123 (N := N) (k := k) (s := C) hC0 hk1 (by rw [hNc]; exact hzC1)
    (by rw [hNc]; exact hzC) rfl hQ53 he ?_ ?_ htmd
  · rcases hcase with h | h
    · right
      rw [hNc, h, show (IE : ℤ) - 2048 - 52 + 52 = (IE : ℤ) - 2048 by ring]
      exact hIEz
    · exact Or.inl h.1
  · rcases hcase with h | h
    · rw [h, show (IE : ℤ) - 2048 - 52 + 54 = ((IE : ℤ) - 2048) + 2 by ring, zpow_add₀ (by norm_num),
        show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
      linarith only [hzC1, hzN, hC0]
    · exfalso; have := h.2; omega

end Mathri.Sinh
