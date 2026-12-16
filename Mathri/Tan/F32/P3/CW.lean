/-
The `cos` that `mathri_tanf_p3` runs below the Payne–Hanek cutoff: the kernel of `mathri_sinf_p0`
(`Mathri.Sin.sinQK`) on the Cody–Waite reduction of `sin` (`Mathri.Sin.redQ`, the shift
`1.5·2^23`), with the quadrant word plus one. For the reduction `x = kπ/2 + ρ`,
`cos x = sin(ρ + (k + 1)·π/2)`, so the kernel on a word of `k + 1` is a `cos`.

`mathri_cosf_p0` runs the same kernel on the word of the reduction with the shift `1.5·2^23 + 1`
(`Mathri.Cos.cosQ_spec`); here the word is that of `sin`'s reduction plus one, so that `sin` and
`cos` share one reduction and one pair of polynomials. The kernel asks `|hi| ≥ h0` in its sine
branch, now for odd `k`, which the rows of `Mathri.Sin.QParams.cosOK` give, as for `cosf`.
-/
module

public import Mathri.Cos.F32.P0.Fn

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats

/-- `cos` in the quadrant `k` is `sin` in the quadrant `k + 1`. -/
private theorem cos_eq_sin_quad (ρ : ℝ) (k : ℤ) :
    Real.cos (ρ + k * (Real.pi / 2)) = Real.sin (ρ + ((k + 1 : ℤ) : ℝ) * (Real.pi / 2)) := by
  push_cast
  rw [show ρ + (k + 1) * (Real.pi / 2) = (ρ + k * (Real.pi / 2)) + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]

/-- The quadrant word plus one is that of `k + 1`. -/
private theorem add_one_mod4 (q : BitVec 32) {k : ℤ} (h : (q.toNat : ℤ) % 4 = k % 4) :
    ((q + 1#32).toNat : ℤ) % 4 = (k + 1) % 4 := by
  rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]
  have := q.isLt
  omega

/-- `|hi| ≥ h0` from `|ρ| ≥ δ` and the reduction's error. -/
private theorem hi_ge_of_rho {h0 δ cA cL A0 L0 ρ : ℝ} {hi lo : Binary32} (hcA0 : 0 ≤ cA)
    (hcL0 : 0 ≤ cL) (hh0δ : h0 * (1 + cA + cL) + A0 + L0 ≤ δ) (hδρ : δ ≤ |ρ|)
    (hA : |val hi + val lo - ρ| ≤ A0 + cA * |val hi|) (hL : |val lo| ≤ L0 + cL * |val hi|) :
    h0 ≤ |val hi| := by
  have t1 := abs_sub_abs_le_abs_sub ρ (val hi + val lo)
  rw [abs_sub_comm] at t1
  have t2 := abs_add_le (val hi) (val lo)
  have hhn : 0 ≤ |val hi| := abs_nonneg _
  have hcAh := mul_nonneg hcA0 hhn
  have hcLh := mul_nonneg hcL0 hhn
  have : h0 * (1 + cA + cL) ≤ |val hi| * (1 + cA + cL) := by
    have e : |val hi| * (1 + cA + cL) = |val hi| + cA * |val hi| + cL * |val hi| := by ring
    rw [e]; linarith
  exact le_of_mul_le_mul_right this (by linarith)

/-- The kernel on `sin`'s reduction with the quadrant word plus one. -/
def cosQSF (IP SH NP1 P2 P3 MH ONE sc : Binary32) (scs : List Binary32) (cc : Binary32)
    (ccs : List Binary32) (x : Binary32) : Binary32 :=
  sinQK MH ONE sc scs cc ccs (redQ IP SH NP1 P2 P3 x).2.1 (redQ IP SH NP1 P2 P3 x).2.2
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (redQ IP SH NP1 P2 P3 x).1) + 1#32)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`cosQSF` is a faithful `cos`** on `|x| ≤ M`, under the hypotheses of `Mathri.Cos.cosQ_spec`
with the shift `SH = 1.5·2^23` of `sin`. -/
private theorem cosQS_spec {IP SH NP1 P2 P3 MH ONE sc cc : Binary32} {scs ccs : List Binary32}
    {ip p1 p2 p3 M B0 τ δ h0 lam lm mu Bh h1 tays tayc : ℝ} {m1 m2 e2 : ℤ} {Kmax : ℝ}
    {Ns Nc : ℕ}
    (hIPf : Fin32 IP) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 P2)
    (hP3f : Fin32 P3) (hMHf : Fin32 MH) (hONEf : Fin32 ONE)
    (hIP : val IP = ip) (hSH : val SH = 12582912)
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
    (hdist : ∀ x : Binary32, Fin32 x → |val x| ≤ M → ∀ k : ℤ, k % 2 = 1 →
      δ ≤ |val x - k * (Real.pi / 2)|)
    (hh0 : 0 < h0) (hη0 : η ≤ h0)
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
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    Fin32 (cosQSF IP SH NP1 P2 P3 MH ONE sc scs cc ccs x) ∧
      |val (cosQSF IP SH NP1 P2 P3 MH ONE sc scs cc ccs x) - Real.cos (val x)| ≤
        ulp (Real.cos (val x)) := by
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 / 16 := by rw [u_eq]; norm_num
  unfold cosQSF
  obtain ⟨k, -, hw4, hhif, hlof, hρB0, hA, hL, -⟩ := redQ_spec_c (c := 0) (by norm_num) hIPf hSHf
    hP1f hP2f hP3f hIP (by rw [hSH]; norm_num) hP1 hP2 hP3 hm1 hm2 hm2' he2 hMip hip1 hKmax hK24
    hB0 hB1 hp2 hp3 hτ x hx hM
  have hd := fun hk => hdist x hx hM k hk
  generalize redQ IP SH NP1 P2 P3 x = r at hw4 hhif hlof hA hL ⊢
  obtain ⟨t, hi, lo⟩ := r
  simp only at hw4 hhif hlof hA hL ⊢
  have hw32 : ExecFloat.Binary.toNatBits t < 2 ^ 32 :=
    (ExecFloat.Binary.toModel t).toNatBits_lt_two_pow
  have hq4 : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t) + 1#32).toNat : ℤ) % 4 =
      (k + 1) % 4 := by
    refine add_one_mod4 _ ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw32]; simpa using hw4
  rw [show val x = (val x - k * (Real.pi / 2)) + k * (Real.pi / 2) by ring, cos_eq_sin_quad]
  generalize hρ : val x - k * (Real.pi / 2) = ρ at hρB0 hA hd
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
  -- `|hi| ≥ h0` in the sine branch: `k` is odd, so `ρ` is at least `δ` from zero
  intro hk2
  exact hi_ge_of_rho hcA0 hcL0 (by linarith) (hd (by omega)) hA hL

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`cosQSF` on an instance's constants is a faithful `cos`** below the cutoff `M`, under the
obligations of `Mathri.Cos.cosQIR_spec`. -/
theorem cosQSF_spec (P : QParams) (hP : P.ok = true) (hC : P.cosOK = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hrel : ∀ S ∈ Set.Icc (0 : ℝ) ((P.h1 : ℝ) ^ 2),
      sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns S P.lam (η / P.h0) P.tays P.lm P.Bh P.mu ≤
        2 ^ (-25 : ℤ) * (sinL S - P.lam - P.mu))
    (habs : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh,
      h * sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns (h ^ 2) P.lam (η / P.h0) P.tays P.lm P.Bh P.mu ≤
        2 ^ (-25 : ℤ))
    (habs2 : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh, 1 / 2 ≤ h * sinL (h ^ 2) - P.lm - P.mu * h)
    (hnum : ∀ h ∈ Set.Icc (0 : ℝ) P.Bh,
      cTot (P.qcc : ℝ) (P.qccs.map (↑)) P.Nc h (redL0Q P.Kmax P.p2 P.p3) cLQ
        (redA0Q P.Kmax P.p2 P.p3 P.τ) cAQ P.tayc ≤ 2 ^ (-25 : ℤ))
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ P.M) :
    let pool := fun w => (ExecFloat.Binary.ofNatBits w : Binary32)
    Fin32 (cosQSF (pool P.wIP) (pool P.wSH) (pool P.wP1) (pool P.wP2) (pool P.wP3) (pool P.wMH)
        (pool P.wONE) (pool P.sc) (P.scs.map pool) (pool P.cc) (P.ccs.map pool) x) ∧
      |val (cosQSF (pool P.wIP) (pool P.wSH) (pool P.wP1) (pool P.wP2) (pool P.wP3)
          (pool P.wMH) (pool P.wONE) (pool P.sc) (P.scs.map pool) (pool P.cc) (P.ccs.map pool) x)
        - Real.cos (val x)| ≤ ulp (Real.cos (val x)) := by
  intro pool
  simp only [QParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP
  obtain ⟨-, hdIP, hdSH, hdP1, hdP2, hdP3, hdMH, hdONE, hm1, hm2, hm2', he2, hcover, hrows,
    hsmall, -, hMip, hip1, hKmax, hK24, hlo0, hB0, hB1, hp2, hp3, hτ, hh0, hη0, -, -,
    hlam, hlamc, hlam1, hmu, hmuc, hBh, hBh1, hB01, hlm, hlm1, htays, htayc, -, -,
    hsk, hck⟩ := hP
  simp only [QParams.cosOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨h2M, hh0δ⟩ := hC
  obtain ⟨hIPf, hIPv⟩ := of_decodes hdIP
  obtain ⟨hSHf, hSHv⟩ := of_decodes hdSH
  obtain ⟨hP1f, hP1v⟩ := of_decodes hdP1
  obtain ⟨hP2f, hP2v⟩ := of_decodes hdP2
  obtain ⟨hP3f, hP3v⟩ := of_decodes hdP3
  obtain ⟨hMHf, hMHv⟩ := of_decodes hdMH
  obtain ⟨hONEf, hONEv⟩ := of_decodes hdONE
  obtain ⟨hscf, hscv, hscsf, hscsv, hsc1, hscs1, hslen⟩ := of_coeffsOK hsk
  obtain ⟨hccf, hccv, hccsf, hccsv, hcc1, hccs1, hclen⟩ := of_coeffsOK hck
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have cqlt : ∀ {a b : ℚ}, a < b → (a : ℝ) < b := fun h => Rat.cast_lt.2 h
  have hπ0 : (0 : ℝ) < P.lo := by exact_mod_cast hlo0
  -- the constants against π/2
  have hip : |2 / Real.pi - (P.ip : ℝ)| ≤ (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ) := by
    apply abs_sub_le_absDist
    · push_cast; exact div_lt_div_of_pos_left (by norm_num) Real.pi_pos hhi
    · push_cast; exact div_lt_div_of_pos_left (by norm_num) hπ0 hlo
  have hp1 : |Real.pi / 2 - (P.p1 : ℝ)| ≤ (absDist (P.lo / 2) (P.hi / 2) P.p1 : ℝ) := by
    apply abs_sub_le_absDist
    · push_cast; linarith
    · push_cast; linarith
  have hp123 : |Real.pi / 2 - (P.p1 : ℝ) - P.p2 - P.p3| ≤
      (absDist (P.lo / 2) (P.hi / 2) (P.p1 + P.p2 + P.p3) : ℝ) := by
    have := abs_sub_le_absDist (a := Real.pi / 2) (lo := P.lo / 2) (hi := P.hi / 2)
      (P.p1 + P.p2 + P.p3) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; rw [sub_sub, sub_sub, ← add_assoc]; exact this
  have hK0 : (0 : ℝ) ≤ (P.Kmax : ℝ) := by positivity
  refine cosQS_spec (ip := P.ip) (p1 := P.p1) (p2 := P.p2) (p3 := P.p3) (M := P.M)
    (B0 := P.B0) (τ := P.τ) (δ := (P.δ : ℝ) / 2) (h0 := P.h0) (lam := P.lam) (lm := P.lm)
    (mu := P.mu) (Bh := P.Bh) (h1 := P.h1) (tays := P.tays) (tayc := P.tayc) (m1 := P.m1)
    (m2 := P.m2) (e2 := P.e2) (Kmax := (P.Kmax : ℝ)) (Ns := P.Ns) (Nc := P.Nc)
    hIPf hSHf hP1f hP2f hP3f hMHf hONEf hIPv (by rw [hSHv]; norm_num)
    (by rw [hP1v]; push_cast; ring) hP2v hP3v (by rw [hMHv]; norm_num) (by rw [hONEv]; norm_num)
    (by rw [← pow2Q_cast]; exact_mod_cast hm1) (by rw [← pow2Q_cast]; exact_mod_cast hm2)
    hm2' he2 (by exact_mod_cast hMip) (by exact_mod_cast hip1)
    (by have h := cq hKmax; push_cast at h ⊢; linarith) (by exact_mod_cast hK24) ?_ ?_
    (by have h := cq hp2; push_cast at h ⊢; exact h) (by exact_mod_cast hp3)
    (hp123.trans (cq hτ)) hscf hscsf (by rw [hscv]; exact hsc1)
    (by rw [← hscsv] at hscs1; simpa using hscs1)
    (by simpa using hslen) hccf hccsf (by rw [hccv]; exact hcc1)
    (by rw [← hccsv] at hccs1; simpa using hccs1) (by simpa using hclen)
    (fun y hy hyM k hk => dist_half_of_binades hlo hhi P.Emin P.rows hcover hrows hsmall
      (onGrid_val hy) (lt_of_le_of_lt (b := 2 * ((P.M : ℚ) : ℝ)) (by linarith) (by
        have : ((2 * P.M : ℚ) : ℝ) < ((pow2Q (P.Emin + P.rows.length) : ℚ) : ℝ) := by
          exact_mod_cast h2M
        rw [pow2Q_cast] at this; push_cast at this; exact this)) k hk)
    (by exact_mod_cast hh0) (by rw [← ηQ_cast]; exact_mod_cast hη0)
    ?_ ?_ ?_ (by exact_mod_cast hlam1) ?_ ?_ ?_ (by have h := cq hBh1; push_cast at h; exact h)
    (by exact_mod_cast hB01) ?_ (by exact_mod_cast hlm1) (by exact_mod_cast htays)
    (by exact_mod_cast htayc) ?_ ?_ habs2 ?_ x hx hM
  · -- `hB0`
    have hM0 : (0 : ℝ) ≤ P.M := (abs_nonneg _).trans hM
    have hd : (0 : ℝ) ≤ (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ) := (abs_nonneg _).trans hip
    have hB0r : (P.hi : ℝ) / 2 * (1 / 2 + P.M * (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ)) ≤
        P.B0 := by
      have h := cq hB0; push_cast at h ⊢; linarith
    calc Real.pi / 2 * (1 / 2 + P.M * |2 / Real.pi - (P.ip : ℝ)|)
        ≤ Real.pi / 2 * (1 / 2 + P.M * (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ)) := by gcongr
      _ ≤ (P.hi : ℝ) / 2 * (1 / 2 + P.M * (absDist (2 / P.hi) (2 / P.lo) P.ip : ℝ)) := by gcongr
      _ ≤ P.B0 := hB0r
  · -- `hB1`
    have h := cqlt hB1
    have := mul_le_mul_of_nonneg_left hp1 hK0
    push_cast at h ⊢
    linarith
  · have h := cq hh0δ; push_cast [redA0Q_cast, redL0Q_cast, cAQ_cast, cLQ_cast] at h; exact h
  · have h := cq hlam; push_cast [redL0Q_cast, cLQ_cast] at h; exact h
  · have h := cq hlamc; push_cast [cLQ_cast] at h; exact h
  · have h := cq hmu; push_cast [redA0Q_cast, cAQ_cast] at h; exact h
  · have h := cq hmuc; push_cast [cAQ_cast] at h; exact h
  · have h := cq hBh; push_cast [redA0Q_cast, redL0Q_cast, cAQ_cast, cLQ_cast] at h; exact h
  · have h := cq hlm; push_cast [redL0Q_cast, cLQ_cast] at h; exact h
  · rw [hscv, hscsv]; exact hrel
  · rw [hscv, hscsv]; exact habs
  · intro h hh
    have := hnum h hh
    rw [redA0Q_cast, redL0Q_cast, cAQ_cast, cLQ_cast] at this
    rw [hccv, hccsv]
    simpa using this

end Mathri.Tan
