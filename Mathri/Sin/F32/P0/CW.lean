/-
`sin` on binary32 within one ulp (faithful) for `|x| ≤ M`: reduction modulo π/2 to `hi + lo`
(`Mathri.Sin.F32.P0.Red`), both kernels (`Mathri.Sin.F32.P0.Faithful`), a select on the parity of the quotient and a sign flip.

    if |x| < T:  return x
    (t, hi, lo) = redQ(x)                   -- t's word is k + 1.5·2^23, k = round(x·2/π)
    z  = hi·hi
    ys = hi + ts(hi, lo, z)                 -- ≈ sin(hi + lo)
    yc = H + tc(hi, lo, z)                  -- ≈ cos(hi + lo)
    y  = (bits(t) & 1) < 1 ? ys : yc
    return y with its sign flipped by bit 1 of bits(t)
-/
module

public import Mathri.Sin.F32.P0.Red
public import Mathri.Sin.F32.P0.Faithful
public import Mathri.Sin.F32.PH

@[expose] public section

namespace Mathri.Sin

open Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats

theorem ulp_neg (v : ℝ) : ulp (-v) = ulp v := by
  unfold ulp FloatLib.Floats.Formats.BinaryInterchange.Model.ulpAt
  rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]

/-- `sin (ρ + kπ/2)` by the quadrant `k mod 4`. -/
private theorem sin_quadrant (ρ : ℝ) (k : ℤ) :
    Real.sin (ρ + k * (Real.pi / 2)) =
      if k % 4 = 0 then Real.sin ρ else if k % 4 = 1 then Real.cos ρ
      else if k % 4 = 2 then -Real.sin ρ else -Real.cos ρ := by
  have hk : k % 4 + 4 * (k / 4) = k := by omega
  have e : ρ + k * (Real.pi / 2) = (ρ + (k % 4 : ℤ) * (Real.pi / 2)) + (k / 4 : ℤ) * (2 * Real.pi) := by
    have : (k : ℝ) = ((k % 4 : ℤ) : ℝ) + 4 * ((k / 4 : ℤ) : ℝ) := by exact_mod_cast hk.symm
    rw [this]; ring
  rw [e, Real.sin_add_int_mul_two_pi]
  have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  interval_cases hr : k % 4
  · simp
  · simp [Real.sin_add_pi_div_two]
  · push_cast
    rw [show ρ + 2 * (Real.pi / 2) = ρ + Real.pi by ring, Real.sin_add_pi]
  · push_cast
    rw [show ρ + 3 * (Real.pi / 2) = (ρ + Real.pi / 2) + Real.pi by ring, Real.sin_add_pi,
      Real.sin_add_pi_div_two]

/-- The kernel on the reduced argument `hi + lo` of quadrant word `q`: sine or cosine by the low
bit of `q`, negated by the next one. -/
def sinQK (MH ONE sc : Binary32) (scs : List Binary32) (cc : Binary32) (ccs : List Binary32)
    (hi lo : Binary32) (q : BitVec 32) : Binary32 :=
  flipBy
    (if decide ((q &&& 1#32).toNat < (1#32).toNat) = true then hi + sinLoF MH sc scs hi lo
      else cosLoH MH ONE hi + cosLoT MH ONE cc ccs hi lo)
    (q >>> 1)

/-- The program, as a function of its constants and kernel coefficients. -/
def sinQF (T IP SH NP1 P2 P3 MH ONE sc : Binary32) (scs : List Binary32) (cc : Binary32)
    (ccs : List Binary32) (x : Binary32) : Binary32 :=
  if decide (ExecFloat.Binary.abs x < T) = true then x else
    sinQK MH ONE sc scs cc ccs (redQ IP SH NP1 P2 P3 x).2.1 (redQ IP SH NP1 P2 P3 x).2.2
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (redQ IP SH NP1 P2 P3 x).1))

private theorem and_one_toNat (q : BitVec 32) : (q &&& 1#32).toNat = q.toNat % 2 := by
  rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]

private theorem shr_one_toNat (q : BitVec 32) : (q >>> 1).toNat = q.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_one]

set_option maxRecDepth 8000 in
/-- The kernel step, for any reduction: `hi + lo` within `A0 + cA·|hi|` of `ρ`, `|lo|` within
`L0 + cL·|hi|`, `|ρ| ≤ B0`, the quadrant word `≡ k (mod 4)`, and `|hi| ≥ h0` for even `k`. -/
theorem quadKernel {MH ONE sc cc : Binary32} {scs ccs : List Binary32}
    {h0 lam lm mu Bh h1 tays tayc A0 L0 cA cL B0 : ℝ} {Ns Nc : ℕ}
    (hMHf : Fin32 MH) (hONEf : Fin32 ONE) (hMH : val MH = -1 / 2) (hONE : val ONE = 1)
    (hsc : Fin32 sc) (hscs : ∀ d ∈ scs, Fin32 d) (hsc1 : |val sc| ≤ 1)
    (hscs1 : ∀ d ∈ scs, |val d| ≤ 1) (hslen : scs.length ≤ 18)
    (hcc : Fin32 cc) (hccs : ∀ d ∈ ccs, Fin32 d) (hcc1 : |val cc| ≤ 1)
    (hccs1 : ∀ d ∈ ccs, |val d| ≤ 1) (hclen : ccs.length ≤ 18)
    (hh0 : 0 < h0) (hη0 : η ≤ h0) (hcA0 : 0 ≤ cA) (hcL0 : 0 ≤ cL) (hcAL : cA + cL ≤ 1 / 2)
    (hlam : L0 + cL * h0 ≤ lam * h0) (hlamc : cL ≤ lam) (hlam1 : lam ≤ 1)
    (hmu : A0 + cA * h0 ≤ mu * h0) (hmuc : cA ≤ mu)
    (hBh : B0 + A0 + L0 ≤ Bh * (1 - cA - cL)) (hBh1 : Bh ≤ 7 / 8) (hB01 : B0 ≤ 1)
    (hlm : L0 + cL * Bh ≤ lm) (hlm1 : lm ≤ 1)
    (htays : Bh ^ (2 * Ns + 2) / ((2 * Ns + 3).factorial : ℝ) ≤ tays)
    (htayc : Bh ^ (2 * Nc + 4) / ((2 * Nc + 4).factorial : ℝ) ≤ tayc)
    (hrel : ∀ S ∈ Set.Icc (0 : ℝ) (h1 ^ 2),
      sTot (val sc) (scs.map val) Ns S lam (η / h0) tays lm Bh mu ≤
        2 ^ (-25 : ℤ) * (sinL S - lam - mu))
    (habs : ∀ h ∈ Set.Icc h1 Bh,
      h * sTot (val sc) (scs.map val) Ns (h ^ 2) lam (η / h0) tays lm Bh mu ≤ 2 ^ (-25 : ℤ))
    (habs2 : ∀ h ∈ Set.Icc h1 Bh, 1 / 2 ≤ h * sinL (h ^ 2) - lm - mu * h)
    (hnum : ∀ h ∈ Set.Icc 0 Bh, cTot (val cc) (ccs.map val) Nc h L0 cL A0 cA tayc ≤ 2 ^ (-25 : ℤ))
    {hi lo : Binary32} (hhif : Fin32 hi) (hlof : Fin32 lo) {ρ : ℝ} {k : ℤ} {q : BitVec 32}
    (hw4 : (q.toNat : ℤ) % 4 = k % 4) (hρB0 : |ρ| ≤ B0)
    (hA : |val hi + val lo - ρ| ≤ A0 + cA * |val hi|) (hL : |val lo| ≤ L0 + cL * |val hi|)
    (hlow : k % 2 = 0 → h0 ≤ |val hi|) :
    Fin32 (sinQK MH ONE sc scs cc ccs hi lo q) ∧
      |val (sinQK MH ONE sc scs cc ccs hi lo q) - Real.sin (ρ + k * (Real.pi / 2))| ≤
        ulp (Real.sin (ρ + k * (Real.pi / 2))) := by
  unfold sinQK
  rw [and_one_toNat, flipBy_eq, shr_one_toNat]
  simp only [show (1#32).toNat = 1 from rfl]
  generalize q.toNat = w at hw4 ⊢
  rw [sin_quadrant]
  have hhn : 0 ≤ |val hi| := abs_nonneg _
  have hcAh := mul_nonneg hcA0 hhn
  have hcLh := mul_nonneg hcL0 hhn
  -- `|hi| ≤ Bh`
  have hhiB : |val hi| ≤ Bh := by
    have t1 := abs_sub_abs_le_abs_sub (val hi + val lo) ρ
    have t2 := abs_add_le (val hi) (val lo)
    have t3 := abs_sub_abs_le_abs_sub (val hi) (-val lo)
    rw [abs_neg, sub_neg_eq_add] at t3
    have : |val hi| * (1 - cA - cL) ≤ Bh * (1 - cA - cL) := by
      have e : |val hi| * (1 - cA - cL) = |val hi| - cA * |val hi| - cL * |val hi| := by ring
      rw [e]
      have := abs_add_le (val hi + val lo - ρ) ρ
      rw [sub_add_cancel] at this
      linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hρ1 : |ρ| ≤ 1 := hρB0.trans hB01
  have hpar : (w % 2 = 0 ↔ k % 2 = 0) := by omega
  rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
  · -- `k` even: the sine branch
    have hk2 : k % 2 = 0 := hpar.1 hw0
    have hlow := hlow hk2
    have hlam0 : 0 ≤ lam := hcL0.trans hlamc
    have hlo1 : |val lo| ≤ lam * |val hi| := by
      have := mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ lam - cL)
      have e : (lam - cL) * |val hi| = lam * |val hi| - cL * |val hi| := by ring
      have e2 : (lam - cL) * h0 = lam * h0 - cL * h0 := by ring
      linarith
    have hlo2 : |val lo| ≤ lm := by
      have := mul_le_mul_of_nonneg_left hhiB hcL0; linarith
    have hρmu : |val hi + val lo - ρ| ≤ mu * |val hi| := by
      have := mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ mu - cA)
      have e : (mu - cA) * |val hi| = mu * |val hi| - cA * |val hi| := by ring
      have e2 : (mu - cA) * h0 = mu * h0 - cA * h0 := by ring
      linarith
    obtain ⟨hyf, hy⟩ := sinBranch hMHf hMH hsc hscs hsc1 hscs1 hslen hhif hlof hh0 hη0 hlow hhiB
      (hBh1.trans (by norm_num)) hlam0 hlam1 hlo1 hlo2 hρmu htays hrel habs habs2
    have hc : w % 2 < 1 := by omega
    simp only [hc, decide_true, ite_true]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 2) with hq | hq
    · have hf : ¬ (w / 2 % 2 = 1) := by omega
      simp only [hf, ite_false, hq, ite_true]
      exact ⟨hyf, hy⟩
    · have hf : w / 2 % 2 = 1 := by omega
      simp only [hf, ite_true, hq, show (2 : ℤ) ≠ 0 by norm_num, show (2 : ℤ) ≠ 1 by norm_num,
        ite_false]
      refine ⟨neg_fin hyf, ?_⟩
      rw [val_neg hyf, ulp_neg, show -val (hi + sinLoF MH sc scs hi lo) - -Real.sin ρ =
        -(val (hi + sinLoF MH sc scs hi lo) - Real.sin ρ) by ring, abs_neg]
      exact hy
  · -- `k` odd: the cosine branch
    have hk2 : k % 2 = 1 := by omega
    obtain ⟨hyf, hy⟩ := cosBranch hMHf hMH hONEf hONE hcc hccs hcc1 hccs1 hclen hhif hlof hhiB hBh1
      hcL0 (by have := mul_le_mul_of_nonneg_left hhiB hcL0; linarith) hL hA hρ1 htayc hnum
    have hc : ¬ (w % 2 < 1) := by omega
    simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    rcases (by omega : k % 4 = 1 ∨ k % 4 = 3) with hq | hq
    · have hf : ¬ (w / 2 % 2 = 1) := by omega
      simp only [hf, ite_false, hq, show (1 : ℤ) ≠ 0 by norm_num, ite_true]
      exact ⟨hyf, hy⟩
    · have hf : w / 2 % 2 = 1 := by omega
      simp only [hf, ite_true, hq, show (3 : ℤ) ≠ 0 by norm_num, show (3 : ℤ) ≠ 1 by norm_num,
        show (3 : ℤ) ≠ 2 by norm_num, ite_false]
      refine ⟨neg_fin hyf, ?_⟩
      rw [val_neg hyf, ulp_neg, show -val (cosLoH MH ONE hi + cosLoT MH ONE cc ccs hi lo) -
        -Real.cos ρ = -(val (cosLoH MH ONE hi + cosLoT MH ONE cc ccs hi lo) - Real.cos ρ) by ring,
        abs_neg]
      exact hy


set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem sinQ_spec {T IP SH NP1 P2 P3 MH ONE sc cc : Binary32} {scs ccs : List Binary32}
    {tT ip p1 p2 p3 M B0 τ δ h0 lam lm mu Bh h1 tays tayc : ℝ} {m1 m2 e2 : ℤ} {Kmax : ℝ}
    {Ns Nc : ℕ}
    (hTf : Fin32 T) (hIPf : Fin32 IP) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 P2)
    (hP3f : Fin32 P3) (hMHf : Fin32 MH) (hONEf : Fin32 ONE)
    (hT : val T = tT) (hIP : val IP = ip) (hSH : val SH = 12582912)
    (hP1 : val NP1 = -p1) (hP2 : val P2 = p2) (hP3 : val P3 = p3)
    (hMH : val MH = -1 / 2) (hONE : val ONE = 1)
    (hm1 : p1 = m1 * 2 ^ (-23 : ℤ)) (hm2 : p2 = m2 * 2 ^ e2) (hm2' : |m2| < 2 ^ 24)
    (he2 : -149 ≤ e2)
    (hMip : M * |ip| ≤ 2097152) (hip1 : |ip| ≤ 1) (hKmax : M * |ip| + 1 / 2 ≤ Kmax)
    (hK24 : Kmax < 2 ^ 24)
    (hB0 : Real.pi / 2 * (1 / 2 + M * |2 / Real.pi - ip|) ≤ B0)
    (hB1 : B0 + Kmax * |Real.pi / 2 - p1| + 2 * Kmax * |p2| + 1 / 16 < 1)
    (hp2 : (1 : ℝ) / 2 ^ 100 ≤ |p2|) (hp3 : Kmax * |p3| ≤ 1)
    (hτ : |Real.pi / 2 - p1 - p2 - p3| ≤ τ)
    (hsc : Fin32 sc) (hscs : ∀ d ∈ scs, Fin32 d) (hsc1 : |val sc| ≤ 1)
    (hscs1 : ∀ d ∈ scs, |val d| ≤ 1) (hslen : scs.length ≤ 18)
    (hcc : Fin32 cc) (hccs : ∀ d ∈ ccs, Fin32 d) (hcc1 : |val cc| ≤ 1)
    (hccs1 : ∀ d ∈ ccs, |val d| ≤ 1) (hclen : ccs.length ≤ 18)
    (hdist : ∀ x : Binary32, Fin32 x → |val x| ≤ M → ∀ m : ℤ, m ≠ 0 →
      δ ≤ |val x - m * Real.pi|)
    (hh0 : 0 < h0) (hη0 : η ≤ h0) (hh0T : h0 ≤ tT)
    (hh0δ : h0 * (1 + u ^ 2 * (1 + 2 * u) + u * (1 + 2 * u) * (1 + u)) +
      redA0 Kmax p2 p3 τ + redL0 Kmax p2 p3 ≤ δ)
    (hlam : redL0 Kmax p2 p3 + u * (1 + 2 * u) * (1 + u) * h0 ≤ lam * h0)
    (hlamc : u * (1 + 2 * u) * (1 + u) ≤ lam) (hlam1 : lam ≤ 1)
    (hmu : redA0 Kmax p2 p3 τ + u ^ 2 * (1 + 2 * u) * h0 ≤ mu * h0)
    (hmuc : u ^ 2 * (1 + 2 * u) ≤ mu)
    (hBh : B0 + redA0 Kmax p2 p3 τ + redL0 Kmax p2 p3 ≤
      Bh * (1 - u ^ 2 * (1 + 2 * u) - u * (1 + 2 * u) * (1 + u)))
    (hBh1 : Bh ≤ 7 / 8) (hB01 : B0 ≤ 1)
    (hlm : redL0 Kmax p2 p3 + u * (1 + 2 * u) * (1 + u) * Bh ≤ lm) (hlm1 : lm ≤ 1)
    (htays : Bh ^ (2 * Ns + 2) / ((2 * Ns + 3).factorial : ℝ) ≤ tays)
    (htayc : Bh ^ (2 * Nc + 4) / ((2 * Nc + 4).factorial : ℝ) ≤ tayc)
    (hrel : ∀ S ∈ Set.Icc (0 : ℝ) (h1 ^ 2),
      sTot (val sc) (scs.map val) Ns S lam (η / h0) tays lm Bh mu ≤
        2 ^ (-25 : ℤ) * (sinL S - lam - mu))
    (habs : ∀ h ∈ Set.Icc h1 Bh,
      h * sTot (val sc) (scs.map val) Ns (h ^ 2) lam (η / h0) tays lm Bh mu ≤ 2 ^ (-25 : ℤ))
    (habs2 : ∀ h ∈ Set.Icc h1 Bh, 1 / 2 ≤ h * sinL (h ^ 2) - lm - mu * h)
    (hnum : ∀ h ∈ Set.Icc 0 Bh,
      cTot (val cc) (ccs.map val) Nc h (redL0 Kmax p2 p3) (u * (1 + 2 * u) * (1 + u))
        (redA0 Kmax p2 p3 τ) (u ^ 2 * (1 + 2 * u)) tayc ≤ 2 ^ (-25 : ℤ))
    (htiny : ∀ t ∈ Set.Icc 0 (tT ^ 2), tT ^ 2 / 6 ≤ 2 ^ (-24 : ℤ) * sinL t)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    Fin32 (sinQF T IP SH NP1 P2 P3 MH ONE sc scs cc ccs x) ∧
      |val (sinQF T IP SH NP1 P2 P3 MH ONE sc scs cc ccs x) - Real.sin (val x)| ≤
        ulp (Real.sin (val x)) := by
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 / 16 := by rw [u_eq]; norm_num
  unfold sinQF
  by_cases htin : ExecFloat.Binary.abs x < T
  · -- tiny inputs: `sin x ≈ x`
    simp only [htin, decide_true, ite_true]
    refine ⟨hx, ?_⟩
    have hlt : |val x| < tT := by rw [← hT, ← val_abs hx]; exact (lt_iff (abs_fin hx) hTf).1 htin
    have h1 := Mathri.Real.abs_sin_sub_self_le (val x)
    have h2 := abs_sin_ge' (val x)
    have h3 := htiny (val x ^ 2) ⟨sq_nonneg _, by
      rw [← sq_abs (val x)]; exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2⟩
    rw [abs_sub_comm]
    have hx3 : |val x| ^ 3 / 6 ≤ |val x| * (tT ^ 2 / 6) := by
      have : |val x| ^ 2 ≤ tT ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      have e : |val x| ^ 3 / 6 = |val x| * (|val x| ^ 2 / 6) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hε : (0 : ℝ) ≤ 2 ^ (-24 : ℤ) := by positivity
    calc _ ≤ |val x| * (tT ^ 2 / 6) := h1.trans hx3
      _ ≤ |val x| * (2 ^ (-24 : ℤ) * sinL (val x ^ 2)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = 2 ^ (-24 : ℤ) * (|val x| * sinL (val x ^ 2)) := by ring
      _ ≤ 2 ^ (-24 : ℤ) * |Real.sin (val x)| := mul_le_mul_of_nonneg_left h2 hε
      _ ≤ _ := ulp_ge _
  simp only [htin, decide_false, Bool.false_eq_true, ite_false]
  have hge : tT ≤ |val x| := by
    rw [← hT, ← val_abs hx]
    exact not_lt.1 (fun h => htin ((lt_iff (abs_fin hx) hTf).2 h))
  obtain ⟨k, hkK, hw4, hhif, hlof, hρB0, hA, hL, hk0⟩ := redQ_spec hIPf hSHf hP1f hP2f hP3f hIP
    hSH hP1 hP2 hP3 hm1 hm2 hm2' he2 hMip hip1 hKmax hK24 hB0 hB1 hp2 hp3 hτ x hx hM
  generalize redQ IP SH NP1 P2 P3 x = r at hw4 hhif hlof hA hL hk0 ⊢
  obtain ⟨t, hi, lo⟩ := r
  simp only at hw4 hhif hlof hA hL hk0 ⊢
  have hw32 : ExecFloat.Binary.toNatBits t < 2 ^ 32 :=
    (ExecFloat.Binary.toModel t).toNatBits_lt_two_pow
  have hq4 : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t)).toNat : ℤ) % 4 = k % 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw32]; exact hw4
  -- the exact reduced argument
  have hxρ : val x = (val x - k * (Real.pi / 2)) + k * (Real.pi / 2) := by ring
  rw [hxρ]
  generalize hρ : val x - k * (Real.pi / 2) = ρ at hρB0 hA
  have hcA0 : 0 ≤ u ^ 2 * (1 + 2 * u) := by positivity
  have hcL0 : 0 ≤ u * (1 + 2 * u) * (1 + u) := by positivity
  have hcAL : u ^ 2 * (1 + 2 * u) + u * (1 + 2 * u) * (1 + u) ≤ 1 / 2 := by
    have a1 : u ^ 2 * (1 + 2 * u) ≤ (1 / 16) ^ 2 * 2 :=
      mul_le_mul (pow_le_pow_left₀ hu0 hu1 2) (by lin) (by positivity) (by norm_num)
    have a2 : u * (1 + 2 * u) * (1 + u) ≤ 1 / 16 * 2 * 2 :=
      mul_le_mul (mul_le_mul hu1 (by lin) (by positivity) (by norm_num)) (by lin)
        (by positivity) (by norm_num)
    lin
  refine quadKernel hMHf hONEf hMH hONE hsc hscs hsc1 hscs1 hslen hcc hccs hcc1 hccs1 hclen hh0
    hη0 hcA0 hcL0 hcAL hlam hlamc hlam1 hmu hmuc hBh hBh1 hB01 hlm hlm1 htays htayc hrel habs
    habs2 hnum hhif hlof hq4 hρB0 hA hL ?_
  -- `|hi| ≥ h0` for even `k`: `ρ` is `x` itself or at least `δ` from a nonzero multiple of π
  intro hk2
  by_cases hkz : k = 0
  · rw [(hk0 hkz).1]; linarith
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have hd := hdist x hx hM m hm0
  rw [show val x - m * Real.pi = ρ by rw [← hρ]; push_cast; ring] at hd
  have t1 := abs_sub_abs_le_abs_sub ρ (val hi + val lo)
  rw [abs_sub_comm] at t1
  have t2 := abs_add_le (val hi) (val lo)
  have hhn : 0 ≤ |val hi| := abs_nonneg _
  have hcAh := mul_nonneg hcA0 hhn
  have hcLh := mul_nonneg hcL0 hhn
  have : h0 * (1 + u ^ 2 * (1 + 2 * u) + u * (1 + 2 * u) * (1 + u)) ≤
      |val hi| * (1 + u ^ 2 * (1 + 2 * u) + u * (1 + 2 * u) * (1 + u)) := by
    have e : |val hi| * (1 + u ^ 2 * (1 + 2 * u) + u * (1 + 2 * u) * (1 + u)) =
        |val hi| + u ^ 2 * (1 + 2 * u) * |val hi| + u * (1 + 2 * u) * (1 + u) * |val hi| := by
      ring
    rw [e]; lin
  exact le_of_mul_le_mul_right this (by lin)

end Mathri.Sin
