/-
The output of the accurate path of the binary64 `atan2pi_cr` and `atan2pi_in` on the tail: the
accurate path of the binary64 `atan2` (`Mathri.Atan2.gA2G`) up to the value `N ≈ T·2^(254+e)`
(`T = a2G xpos inv (arctan Q)`), then

    N₂ = ⌊N·IP/2^256⌋,  IP = ⌊2^257/π⌋              ≈ (T/π)·2^(254 + e + 1)

and the output of `atan2` on `N₂` and `e + 1` (`gA2pOut`). `a2p_prod` bounds `N₂`: it keeps the
error bound `2^24` of `N` and stays in `[2^252, 2^256)` when `N ≥ (79/50)·2^252`.
-/
module

public import Mathri.Atan2.F64.CR.LinAcc
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin
open Mathri.Atan2 (A2OutSpec)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `⌊2^257/π⌋`. -/
def a2pIP : ℕ := 0xa2f9836e4e441529fc2757d1f534ddc0db6295993c439041fe5163abdebbc561

/-- `N₂ = ⌊N·IP/2^256⌋ ≈ 2N/π`. -/
def a2pN2 (N : ℕ) : ℕ := N * a2pIP / 2 ^ 256

/-- The exponent of `N₂`: `e + 1` (kept at `700`, where the outputs stop). -/
def a2pE (e : ℕ) : ℕ := e + (if e < 700 then 1 else 0)

theorem a2pIP_lt : a2pIP < 2 ^ 256 := by unfold a2pIP; norm_num

/-- The output `out` on `N₂` and `e + 1`, from the 8 limbs of `N` and the word `ew` of `e`. -/
def gA2pOut (out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ) (c : ℕ × ℕ × ℕ) (N : List ℕ) (ew : ℕ) :
    Gen ℕ := do
  let IP ⇐ Gen.noted "Times 1/pi: N2 = floor(N * IP / 2^256), IP = floor(2^257/pi), so N2 ~ 2N/pi"
    (constLimbs a2pIP 8)
  let N2 ⇐ gMulShr c N IP 8 0 8
  let c700 ⇐ Gen.noted "The exponent of N2 is e + 1, not raised from 700 on."
    (Gen.emit (.const (ow 700)))
  let lt ⇐ Gen.emit (.ltu ew c700)
  let e1 ⇐ Gen.emit (.add ew lt)
  out c N2 e1

/-- **The output on `N₂`**: `F (a2pN2 N) (a2pE e)` when `out` computes `F`. -/
theorem gA2pOut_out {out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ} {F : ℕ → ℕ → ℕ}
    (hout : A2OutSpec out F) : A2OutSpec (gA2pOut out) (fun Nv e => F (a2pN2 Nv) (a2pE e)) := by
  intro Γ₀ ρ₀ c N ew Nv e he
  unfold gA2pOut
  refine Spec.start fun vs0 ⟨hc, hN, hew⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := a2pIP) (n := 8) (by have := a2pIP_lt; norm_num at this ⊢; omega))
    (fun _ _ => trivial) fun IP vs1 e1 hIP => ?_
  have hb : Nv * a2pIP / 2 ^ (32 * 8 + 0) < 2 ^ (32 * 8) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc Nv * a2pIP < 2 ^ 256 * 2 ^ 256 :=
          Nat.mul_lt_mul'' (by have := hN.lt; norm_num at this ⊢; exact this) a2pIP_lt
      _ = _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 8 (r := 0) (by norm_num) 8 hb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hN.mono (by ext_tac), hIP.mono hv⟩) fun N2 vs2 e2 hN2 => ?_
  refine Spec.emit_step (w := ow 700) (fun _ _ => rfl) fun c7 vs3 e3 hc7 => ?_
  refine Spec.emit_step (w := ow (if e < 700 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hew.mono (by ext_tac)) (hc7.mono hv), ow_ltu (by omega) (by norm_num)])
    fun lt vs4 e4 hlt => ?_
  refine Spec.emit_step (w := ow (a2pE e))
    (fun vs hv => by rw [sem_add (hew.mono (by ext_tac)) (hlt.mono hv), ow_add]; rfl)
    fun e1 vs5 e5 he1 => ?_
  have hE : a2pE e ≤ 700 := by unfold a2pE; split_ifs <;> omega
  exact Spec.last (hout ρ₀ c N2 e1 _ _ hE)
    (fun vs hv => ⟨hc.mono (by ext_tac), (hN2.mono (by ext_tac)).eq (by norm_num [a2pN2]), he1.mono hv⟩)
    fun _ _ _ h => h

/-! ## The product by `1/π` -/

/-- `IP ≤ 2^257/π < IP + 1`. -/
theorem a2pIP_pi : (a2pIP : ℝ) * Real.pi ≤ 2 ^ 257 ∧ (2 : ℝ) ^ 257 < ((a2pIP : ℝ) + 1) * Real.pi := by
  have hlo := Mathri.Real.piLo270_lt
  have hhi := Mathri.Real.lt_piHi270
  have a1 : (a2pIP : ℝ) * (Mathri.Real.piHi270 : ℝ) ≤ 2 ^ 257 := by
    unfold Mathri.Real.piHi270 a2pIP; push_cast; norm_num
  have a2 : (2 : ℝ) ^ 257 ≤ ((a2pIP : ℝ) + 1) * (Mathri.Real.piLo270 : ℝ) := by
    unfold Mathri.Real.piLo270 a2pIP; push_cast; norm_num
  have hI : (0 : ℝ) ≤ a2pIP := Nat.cast_nonneg _
  constructor
  · nlinarith only [a1, hhi, hI]
  · nlinarith only [a2, hlo, hI]

/-- **The product**: `N` within `2^24` of `T·2^(254+e)`, `(79/50)·2^252 ≤ N < 2^256`, gives `N₂` in
`[2^252, 2^256)` within `2^24` of `(T/π)·2^(254+e+1)`. -/
theorem a2p_prod {N e : ℕ} {T : ℝ} (h1 : 79 / 50 * 2 ^ 252 ≤ (N : ℝ)) (h2 : N < 2 ^ 256)
    (hT : |(N : ℝ) - T * 2 ^ (254 + e)| ≤ 2 ^ 24) :
    2 ^ 252 ≤ a2pN2 N ∧ a2pN2 N < 2 ^ 256 ∧
      |(a2pN2 N : ℝ) - T / Real.pi * 2 ^ (254 + (e + 1))| ≤ 2 ^ 24 := by
  obtain ⟨p1, p2⟩ := a2pIP_pi
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_d6
  have hp4 := Real.pi_lt_d6
  have hq1 := Nat.div_mul_le_self (N * a2pIP) (2 ^ 256)
  have hq2 := Nat.lt_div_mul_add (a := N * a2pIP) (show 0 < 2 ^ 256 by positivity)
  have r1 : (a2pN2 N : ℝ) * 2 ^ 256 ≤ N * a2pIP := by unfold a2pN2; exact_mod_cast hq1
  have r2 : (N : ℝ) * a2pIP < (a2pN2 N : ℝ) * 2 ^ 256 + 2 ^ 256 := by
    unfold a2pN2; exact_mod_cast hq2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNr : (N : ℝ) < 2 ^ 256 := by exact_mod_cast h2
  -- `|N₂ - 2N/π| ≤ 2`
  have k1 : (a2pN2 N : ℝ) * Real.pi ≤ 2 * N := by
    have : (N : ℝ) * a2pIP * Real.pi ≤ N * 2 ^ 257 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left p1 hN0
    nlinarith only [r1, this, hp]
  have k2 : 2 * (N : ℝ) < ((a2pN2 N : ℝ) + 2) * Real.pi := by
    have s1 : (N : ℝ) * 2 ^ 257 ≤ N * ((a2pIP + 1) * Real.pi) := mul_le_mul_of_nonneg_left p2.le hN0
    have s2 := mul_lt_mul_of_pos_right r2 hp
    have s3 := mul_lt_mul_of_pos_right hNr hp
    nlinarith only [s1, s2, s3]
  have e2 : T / Real.pi * 2 ^ (254 + (e + 1)) = 2 * (T * 2 ^ (254 + e)) / Real.pi := by
    rw [show 254 + (e + 1) = (254 + e) + 1 by ring, pow_succ]; field_simp
  rw [e2]
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  generalize T * 2 ^ (254 + e) = S at t1 t2
  have d1 : (a2pN2 N : ℝ) ≤ 2 * N / Real.pi := by rw [le_div_iff₀ hp]; exact k1
  have d2 : 2 * (N : ℝ) / Real.pi < a2pN2 N + 2 := by rw [div_lt_iff₀ hp]; exact k2
  have d3 : |2 * (N : ℝ) / Real.pi - 2 * S / Real.pi| ≤ 2 ^ 24 * (2 / 3.141592) := by
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp,
      show 2 * (N : ℝ) - 2 * S = 2 * (N - S) by ring, abs_mul, abs_two]
    have : |(N : ℝ) - S| ≤ 2 ^ 24 := abs_le.2 ⟨t1, t2⟩
    nlinarith only [this, hp3]
  have hlow : 2 ^ 252 * Real.pi < 2 * (N : ℝ) - 2 * Real.pi := by nlinarith only [h1, hp4]
  refine ⟨?_, ?_, ?_⟩
  · have hm : ((2 : ℝ) ^ 252 + 2) * Real.pi < ((a2pN2 N : ℝ) + 2) * Real.pi := by
      linarith only [hlow, k2]
    have : (2 : ℝ) ^ 252 < a2pN2 N := by linarith only [lt_of_mul_lt_mul_right hm hp.le]
    exact_mod_cast this.le
  · have : 2 * (N : ℝ) / Real.pi < 2 ^ 256 := by
      rw [div_lt_iff₀ hp]; nlinarith only [hNr, hp3]
    have : (a2pN2 N : ℝ) < 2 ^ 256 := by linarith only [d1, this]
    exact_mod_cast this
  · rw [abs_le]
    have d3' := abs_le.1 d3
    constructor <;> nlinarith only [d1, d2, d3'.1, d3'.2]

end Mathri.Atanpi
