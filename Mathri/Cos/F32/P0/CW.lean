/-
The faithful binary32 `cos`, from the faithful `sin` program's reductions and quadrant kernel
(`Mathri.Sin.F32.P0.CW`, `Mathri.Sin.F32.P0.PH`): for the reduction `x = kπ/2 + ρ`,
`cos x = sin(ρ + (k + 1)·π/2)`, so the kernel `sinQK` on a quadrant word of `k + 1` is a `cos`.

    (t, hi, lo) = redQ(x)                   -- Cody–Waite with the shift 1.5·2^23 + 1:
    the kernel on hi, lo and bits(t)        --   t's word is k + 1 + bits(1.5·2^23)

and the Payne–Hanek path on `|x|` (`cos` is even), its quadrant `(G >> 62) + 1` with no sign.
The shift `1.5·2^23 + 1` (`redQ_spec_c`) puts the `+ 1` in the constant, where an addition on the
word would cost nothing either but makes clang branch on the kernel's select instead of selecting.

The kernel asks `|hi| ≥ h0` in its sine branch, now for odd `k`: `ρ` is the distance from `x` to an
odd multiple of π/2, half that from `2x` (a grid value too) to an odd multiple of π, which the
binade rows of `Mathri.F32.PiDist` bound (`dist_half_of_binades`). Every other branch of the
kernel takes any `hi`, so no input needs a branch of its own: not even `k = 0`, where `ρ = x`.
-/
module

public import Mathri.Sin.F32.P0.PH
public import Mathri.Cos.Spec

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats

/-- **No grid value is close to an odd multiple of π/2**: binade rows that cover `2x` bound its
distance to odd multiples of π by `δ`, hence that of `x` to odd multiples of π/2 by `δ/2`. -/
theorem dist_half_of_binades {lo hi δ : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi)
    (Emin : ℤ) (rows : List (ℤ × ℤ × ℤ × ℤ × ℤ))
    (hcover : rows.map (·.1) = (List.range rows.length).map (fun i : ℕ => Emin + (i : ℤ)))
    (hrows : rows.all (binadeOK lo hi δ) = true) (hsmall : pow2Q Emin + δ ≤ lo)
    {x : ℝ} (hx : OnGrid x) (hxM : 2 * |x| < 2 ^ (Emin + rows.length)) (k : ℤ) (hk : k % 2 = 1) :
    (δ : ℝ) / 2 ≤ |x - k * (Real.pi / 2)| := by
  have h2 : OnGrid (2 * x) := by
    obtain ⟨m, e, rfl, hm, he⟩ := hx
    exact ⟨m, e + 1, by rw [zpow_add_one₀ two_ne_zero]; ring, hm, by omega⟩
  have := dist_of_binades hlo hhi Emin rows hcover hrows hsmall h2
    (by rw [abs_mul, abs_two]; exact hxM) k (by omega)
  rw [show 2 * x - k * Real.pi = 2 * (x - k * (Real.pi / 2)) by ring, abs_mul, abs_two] at this
  linarith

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

/-- The algebra shared by both paths: `|hi| ≥ h0` from `|ρ| ≥ δ` and the reduction's error. -/
private theorem hi_ge_of_rho {h0 δ cA cL A0 L0 ρ : ℝ} {hi lo : Binary32} (hcA0 : 0 ≤ cA) (hcL0 : 0 ≤ cL)
    (hh0δ : h0 * (1 + cA + cL) + A0 + L0 ≤ δ) (hδρ : δ ≤ |ρ|)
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

/-! ## Cody–Waite -/

/-- The Cody–Waite program, as a function of its constants (`SH = 1.5·2^23 + 1`) and kernel
coefficients. -/
def cosQF (IP SH NP1 P2 P3 MH ONE sc : Binary32) (scs : List Binary32) (cc : Binary32)
    (ccs : List Binary32) (x : Binary32) : Binary32 :=
  sinQK MH ONE sc scs cc ccs (redQ IP SH NP1 P2 P3 x).2.1 (redQ IP SH NP1 P2 P3 x).2.2
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (redQ IP SH NP1 P2 P3 x).1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **The Cody–Waite program is a faithful `cos`** on `|x| ≤ M`, under the hypotheses of
`sinQ_spec` without its tiny branch, with the shift `SH = 1.5·2^23 + 1` and `δ` a bound on the
distance to odd multiples of π/2. -/
theorem cosQ_spec {IP SH NP1 P2 P3 MH ONE sc cc : Binary32} {scs ccs : List Binary32}
    {ip p1 p2 p3 M B0 τ δ h0 lam lm mu Bh h1 tays tayc : ℝ} {m1 m2 e2 : ℤ} {Kmax : ℝ}
    {Ns Nc : ℕ}
    (hIPf : Fin32 IP) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 P2)
    (hP3f : Fin32 P3) (hMHf : Fin32 MH) (hONEf : Fin32 ONE)
    (hIP : val IP = ip) (hSH : val SH = 12582913)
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
    Fin32 (cosQF IP SH NP1 P2 P3 MH ONE sc scs cc ccs x) ∧
      |val (cosQF IP SH NP1 P2 P3 MH ONE sc scs cc ccs x) - Real.cos (val x)| ≤
        ulp (Real.cos (val x)) := by
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 / 16 := by rw [u_eq]; norm_num
  unfold cosQF
  obtain ⟨k, -, hw4, hhif, hlof, hρB0, hA, hL, -⟩ := redQ_spec_c (c := 1) le_rfl hIPf hSHf hP1f
    hP2f hP3f hIP (by rw [hSH]; norm_num) hP1 hP2 hP3 hm1 hm2 hm2' he2 hMip hip1 hKmax hK24 hB0
    hB1 hp2 hp3 hτ x hx hM
  have hd := fun hk => hdist x hx hM k hk
  generalize redQ IP SH NP1 P2 P3 x = r at hw4 hhif hlof hA hL ⊢
  obtain ⟨t, hi, lo⟩ := r
  simp only at hw4 hhif hlof hA hL ⊢
  have hw32 : ExecFloat.Binary.toNatBits t < 2 ^ 32 :=
    (ExecFloat.Binary.toModel t).toNatBits_lt_two_pow
  have hq4 : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t)).toNat : ℤ) % 4 = (k + 1) % 4 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw32]; exact_mod_cast hw4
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

/-! ## Payne–Hanek -/

/-- The Payne–Hanek path: the quadrant word is `(G >> 62) + 1`, with no sign. -/
def cosQPF (HI MID : List (BitVec 64)) (Ch Cl MH ONE sc : Binary32) (scs : List Binary32)
    (cc : Binary32) (ccs : List Binary32) (x : Binary32) : Binary32 :=
  sinQK MH ONE sc scs cc ccs
    (phHiLo Ch Cl (phF4 (phG4 HI MID (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))).1
    (phHiLo Ch Cl (phF4 (phG4 HI MID (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))).2
    ((phG4 HI MID (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) >>> 62).setWidth 32 + 1#32)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **The Payne–Hanek path is a faithful `cos`** on `|x| ≥ 2^(bmin-127)`, under the hypotheses of
`sinQP_spec`, with `δ` a bound on the distance to odd multiples of π/2. -/
theorem cosQP_spec {Ch Cl MH ONE sc cc : Binary32} {scs ccs : List Binary32} {lo hi : ℚ}
    {bmin : ℕ} {δ h0 lam lm mu Bh h1 tays tayc κ B0 : ℝ} {Ns Nc : ℕ}
    (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi) (hb1 : 1 ≤ bmin)
    (hrows : ∀ b, bmin ≤ b → b ≤ 254 → phRowOK lo hi b = true)
    (hChf : Fin32 Ch) (hClf : Fin32 Cl)
    (hCh : val Ch = 13176795 / 2 ^ 85) (hCl : val Cl = -6151831 / 2 ^ 109)
    (hγ : |13176795 / 2 ^ 85 + -6151831 / 2 ^ 109 - Real.pi / 2 ^ 63| ≤ 1 / 2 ^ 110)
    (hMHf : Fin32 MH) (hONEf : Fin32 ONE) (hMH : val MH = -1 / 2) (hONE : val ONE = 1)
    (hsc : Fin32 sc) (hscs : ∀ d ∈ scs, Fin32 d) (hsc1 : |val sc| ≤ 1)
    (hscs1 : ∀ d ∈ scs, |val d| ≤ 1) (hslen : scs.length ≤ 18)
    (hcc : Fin32 cc) (hccs : ∀ d ∈ ccs, Fin32 d) (hcc1 : |val cc| ≤ 1)
    (hccs1 : ∀ d ∈ ccs, |val d| ≤ 1) (hclen : ccs.length ≤ 18)
    (hκ : Real.pi * (2 ^ 32 + 2 ^ 24) / 2 ^ 95 ≤ κ)
    (hdist : ∀ y : Binary32, Fin32 y → (2 : ℝ) ^ ((bmin : ℤ) - 127) ≤ |val y| →
      ∀ k : ℤ, k % 2 = 1 → δ ≤ |val y - k * (Real.pi / 2)|)
    (hh0 : 0 < h0) (hη0 : η ≤ h0)
    (hh0δ : h0 * (1 + 1 / 2 ^ 43 + (1 / 2 ^ 24 + 1 / 2 ^ 43)) + (1 / 2 ^ 68 + κ) + 1 / 2 ^ 68 ≤ δ)
    (hlam : 1 / 2 ^ 68 + (1 / 2 ^ 24 + 1 / 2 ^ 43) * h0 ≤ lam * h0)
    (hlamc : 1 / 2 ^ 24 + 1 / 2 ^ 43 ≤ lam) (hlam1 : lam ≤ 1)
    (hmu : 1 / 2 ^ 68 + κ + 1 / 2 ^ 43 * h0 ≤ mu * h0) (hmuc : 1 / 2 ^ 43 ≤ mu)
    (hB0 : Real.pi / 4 + κ ≤ B0)
    (hBh : B0 + (1 / 2 ^ 68 + κ) + 1 / 2 ^ 68 ≤ Bh * (1 - 1 / 2 ^ 43 - (1 / 2 ^ 24 + 1 / 2 ^ 43)))
    (hBh1 : Bh ≤ 7 / 8) (hB01 : B0 ≤ 1)
    (hlm : 1 / 2 ^ 68 + (1 / 2 ^ 24 + 1 / 2 ^ 43) * Bh ≤ lm) (hlm1 : lm ≤ 1)
    (htays : Bh ^ (2 * Ns + 2) / ((2 * Ns + 3).factorial : ℝ) ≤ tays)
    (htayc : Bh ^ (2 * Nc + 4) / ((2 * Nc + 4).factorial : ℝ) ≤ tayc)
    (hrel : ∀ S ∈ Set.Icc (0 : ℝ) (h1 ^ 2),
      sTot (val sc) (scs.map val) Ns S lam (η / h0) tays lm Bh mu ≤
        2 ^ (-25 : ℤ) * (sinL S - lam - mu))
    (habs : ∀ h ∈ Set.Icc h1 Bh,
      h * sTot (val sc) (scs.map val) Ns (h ^ 2) lam (η / h0) tays lm Bh mu ≤ 2 ^ (-25 : ℤ))
    (habs2 : ∀ h ∈ Set.Icc h1 Bh, 1 / 2 ≤ h * sinL (h ^ 2) - lm - mu * h)
    (hnum : ∀ h ∈ Set.Icc 0 Bh, cTot (val cc) (ccs.map val) Nc h (1 / 2 ^ 68)
      (1 / 2 ^ 24 + 1 / 2 ^ 43) (1 / 2 ^ 68 + κ) (1 / 2 ^ 43) tayc ≤ 2 ^ (-25 : ℤ))
    (x : Binary32) (hx : Fin32 x) (hE : (2 : ℝ) ^ ((bmin : ℤ) - 127) ≤ |val x|) :
    Fin32 (cosQPF (phHI lo bmin) (phMID lo bmin) Ch Cl MH ONE sc scs cc ccs x) ∧
      |val (cosQPF (phHI lo bmin) (phMID lo bmin) Ch Cl MH ONE sc scs cc ccs x) -
        Real.cos (val x)| ≤ ulp (Real.cos (val x)) := by
  have hπ := Real.pi_pos
  obtain ⟨-, hbx⟩ := ph_word hb1 x hx hE
  obtain ⟨k, hk4, hρ⟩ := ph_reduce4 hlo hhi hb1 hrows x hx hbx
  unfold cosQPF
  generalize hG : phG4 (phHI lo bmin) (phMID lo bmin)
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = G at hk4 hρ ⊢
  have hFi := phF4_toInt G
  have hF61 : |(phF4 G).toInt| ≤ 2 ^ 61 := by
    rw [hFi, abs_le]
    have := Nat.mod_lt G.toNat (by norm_num : 0 < 2 ^ 62)
    constructor <;> omega
  obtain ⟨hhif, hlof, hA', hL'⟩ := phHiLo_spec hChf hClf hCh hCl hγ (phF4 G) hF61
  generalize phHiLo Ch Cl (phF4 G) = r at hhif hlof hA' hL' ⊢
  obtain ⟨hi', lo'⟩ := r
  simp only at hhif hlof hA' hL' ⊢
  set ρ := |val x| - k * (Real.pi / 2) with hρdef
  have hρ' : |ρ - Real.pi * ((phF4 G).toInt / 2 ^ 63)| ≤ κ := hρ.trans hκ
  have hA : |val hi' + val lo' - ρ| ≤ (1 / 2 ^ 68 + κ) + 1 / 2 ^ 43 * |val hi'| := by
    have := abs_sub (val hi' + val lo' - Real.pi * ((phF4 G).toInt / 2 ^ 63))
      (ρ - Real.pi * ((phF4 G).toInt / 2 ^ 63))
    rw [show val hi' + val lo' - Real.pi * ((phF4 G).toInt / 2 ^ 63) -
      (ρ - Real.pi * ((phF4 G).toInt / 2 ^ 63)) = val hi' + val lo' - ρ by ring] at this
    linarith
  have hρB0 : |ρ| ≤ B0 := by
    have h1 : |Real.pi * (((phF4 G).toInt : ℝ) / 2 ^ 63)| ≤ Real.pi / 4 := by
      have hF : |((phF4 G).toInt : ℝ)| ≤ 2 ^ 61 := by exact_mod_cast hF61
      rw [abs_mul, abs_of_pos hπ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 63)]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hF, hπ]
    have := abs_sub_abs_le_abs_sub ρ (Real.pi * (((phF4 G).toInt : ℝ) / 2 ^ 63))
    linarith
  -- the quadrant
  have hgq : G.toNat / 2 ^ 62 < 4 := by have := G.isLt; omega
  have hv1 : (G >>> 62).setWidth 32 = BitVec.ofNat 32 (G.toNat / 2 ^ 62) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
  rw [hv1]
  generalize G.toNat / 2 ^ 62 = g at hgq hk4 ⊢
  have hq4 := add_one_mod4 (BitVec.ofNat 32 g) (k := k)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  rw [← Real.cos_abs, show |val x| = ρ + k * (Real.pi / 2) by rw [hρdef]; ring, cos_eq_sin_quad]
  refine quadKernel hMHf hONEf hMH hONE hsc hscs hsc1 hscs1 hslen hcc hccs hcc1 hccs1 hclen hh0
    hη0 (by norm_num) (by norm_num) (by norm_num) hlam hlamc hlam1 hmu hmuc hBh hBh1 hB01 hlm
    hlm1 htays htayc hrel habs habs2 hnum hhif hlof hq4 hρB0 hA hL' ?_
  -- `|hi| ≥ h0` in the sine branch: `k` is odd, so `ρ` is at least `δ` from zero
  intro hk2
  have hδρ : δ ≤ |ρ| := by
    have := hdist (ExecFloat.Binary.abs x) (abs_fin hx) (by rw [val_abs hx, abs_abs]; exact hE)
      k (by omega)
    rwa [val_abs hx] at this
  exact hi_ge_of_rho (by norm_num) (by norm_num) hh0δ hδρ hA hL'

end Mathri.Cos
