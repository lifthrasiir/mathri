/-
`cos` on binary32 for large `|x|`: the Payne–Hanek reduction of `Mathri.Sin.F32.PH` around the odd
multiples of π/2. With `y = |x|/π`, `sin` takes the word `G = H + 2^62` (its quotient `round y`);
`cos` takes `G = H + 2^63`, so that the top bit of `G` is the parity of `k = ⌊y⌋ + 1` and
`F = (G mod 2^63) - 2^62` is `(y - k + 1/2)·2^63`, i.e. `|x| - (2k - 1)·π/2 = π·F·2^-63`:

    G  = phG(ux) + 2^62                          -- H + 2^63
    F  = (G & (2^63 - 1)) - 2^62
    fh = (float)F
    r  = fma(fh, Ch, fh·Cl)
    y  = K(r)
    return y with its sign flipped by the top bit of G     -- cos x = cos |x| = (-1)^k sin r

`cosPH_spec` proves the relative error as `sinPH_spec`, from the same table check and constants.
-/
module

public import Mathri.Sin.F32.PH
import Mathri.Cos.F32.CW

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient word of `cos`: that of `sin` plus `2^62`. -/
def phGc (HI MID : List (BitVec 64)) (ux : BitVec 32) : BitVec 64 :=
  phG HI MID ux + 0x4000000000000000#64

/-- The program, as a function of its tables, its constants and its kernel. -/
def cosPHF (HI MID : List (BitVec 64)) (Ch Cl : Binary32) (K : Binary32 → Binary32)
    (x : Binary32) : Binary32 :=
  let G := phGc HI MID (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  let fh := cvtF (phF G)
  flipBy (K (ExecFloat.Binary.fma fh Ch (fh * Cl))) ((G >>> 63).setWidth 32)

/-- The integer program reduces `|x|` around the odd multiples of π/2:
`|x| - (2k - 1)·π/2 = π·F·2^-63` up to `π·(2^32+2^24)·2^-95`, with `k` of the parity of the top bit
of `G`. -/
private theorem cos_ph_reduce {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi) {bmin : ℕ}
    (hb1 : 1 ≤ bmin) (hrows : ∀ b, bmin ≤ b → b ≤ 254 → phRowOK lo hi b = true)
    (x : Binary32) (hx : Fin32 x) (hbx : bmin ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256) :
    ∃ k : ℤ, k % 2 = (((phGc (phHI lo bmin) (phMID lo bmin)
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).toNat / 2 ^ 63 : ℕ) : ℤ) % 2 ∧
      |(|val x| - (2 * k - 1) * (Real.pi / 2)) - Real.pi * ((phF (phGc (phHI lo bmin)
        (phMID lo bmin) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).toInt / 2 ^ 63)| ≤
        Real.pi * (2 ^ 32 + 2 ^ 24) / 2 ^ 95 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have h255 := expField_ne_255 x hx
  have hval := val_of_word x hx (by omega)
  generalize ExecFloat.Binary.toNatBits x = w at hw h255 hval hbx ⊢
  generalize hb : w / 2 ^ 23 % 256 = b at h255 hval hbx
  have hb256 : b < 256 := by omega
  have hb254 : b ≤ 254 := by omega
  -- the words
  have hG := phG_toNat (phHI lo bmin) (phMID lo bmin) w hw
  rw [hb, phHI_get lo bmin b hb256 hbx hb254, phMID_get lo bmin b hb256 hbx hb254] at hG
  have hGc : (phGc (phHI lo bmin) (phMID lo bmin) (BitVec.ofNat 32 w)).toNat =
      (((w % 2 ^ 23 + 2 ^ 23) * (phT lo b / 2 ^ 32) % 2 ^ 64 +
        (w % 2 ^ 23 + 2 ^ 23) * (phT lo b % 2 ^ 32) % 2 ^ 64 / 2 ^ 32) % 2 ^ 64 + 2 ^ 63) %
          2 ^ 64 := by
    unfold phGc
    rw [BitVec.toNat_add, hG, show (0x4000000000000000#64).toNat = 2 ^ 62 from rfl]
    omega
  generalize phGc (phHI lo bmin) (phMID lo bmin) (BitVec.ofNat 32 w) = Gw at hGc ⊢
  rw [phF_toInt, hGc]
  set mN := w % 2 ^ 23 + 2 ^ 23 with hmN
  have hm24 : mN < 2 ^ 24 := by omega
  set T := phT lo b with hT
  obtain ⟨J, hJ⟩ := ph_int_gen mN (T / 2 ^ 32) (T % 2 ^ 32) 63 hm24 (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod' T (2 ^ 32)] at hJ
  have hG64 : ((mN * (T / 2 ^ 32) % 2 ^ 64 + mN * (T % 2 ^ 32) % 2 ^ 64 / 2 ^ 32) % 2 ^ 64 +
      2 ^ 63) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  generalize ((mN * (T / 2 ^ 32) % 2 ^ 64 + mN * (T % 2 ^ 32) % 2 ^ 64 / 2 ^ 32) % 2 ^ 64 +
    2 ^ 63) % 2 ^ 64 = G at hJ hG64 ⊢
  rw [show G / 2 ^ (63 + 1) = 0 from Nat.div_eq_of_lt hG64,
    show G % 2 ^ (63 + 1) = G from Nat.mod_eq_of_lt hG64] at hJ
  have hGd := Nat.div_add_mod G (2 ^ 63)
  -- the window and its quotient
  set Q := phQ lo b with hQ
  have hTQ : (T : ℤ) = Q % 2 ^ 96 := by
    rw [hT, phT, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  have hQz := Int.mul_ediv_add_emod Q (2 ^ 96)
  set z := Q / 2 ^ 96
  refine ⟨((G / 2 ^ 63 : ℕ) : ℤ) + 2 * (J + mN * z), by omega, ?_⟩
  -- the real identity
  have hnear := phQ_near hlo hhi (hrows b hbx hb254)
  rw [← hQ] at hnear
  set P : ℝ := 2 ^ ((b : ℤ) - 55)
  have hπ := Real.pi_pos
  have hθ : |Real.pi * Q - P| ≤ Real.pi := by
    have e : Real.pi * Q - P = Real.pi * ((Q : ℝ) - P / Real.pi) := by field_simp
    rw [e, abs_mul, abs_of_pos hπ]
    exact mul_le_of_le_one_right hπ.le hnear
  have habs : |val x| = mN * (P / 2 ^ 95) := by
    rw [hval, abs_mul, abs_mul]
    have hs : |(if w / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    have hp : (2 : ℝ) ^ ((b : ℤ) - 150) = P / 2 ^ 95 := by
      rw [show (b : ℤ) - 150 = ((b : ℤ) - 55) + (-95) by ring, zpow_add₀ two_ne_zero]
      norm_num [P]; ring
    rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity), hp, hmN]
    push_cast; ring
  have key : ((mN : ℤ) : ℝ) * Q = ((((G / 2 ^ 63 : ℕ) : ℤ) * 2 ^ 63 - 2 ^ 62 +
      (((G % 2 ^ 63 : ℕ) : ℤ) - 2 ^ 62)) * 2 ^ 32 + ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℤ) +
      (J + mN * z) * 2 ^ 96 : ℤ) := by
    have : (mN : ℤ) * Q = (((mN * T : ℕ) : ℤ)) + mN * z * 2 ^ 96 := by
      push_cast; rw [hTQ]; linear_combination (-(mN : ℤ)) * hQz
    have hGd' : (G : ℤ) = ((G / 2 ^ 63 : ℕ) : ℤ) * 2 ^ 63 + ((G % 2 ^ 63 : ℕ) : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hGd; push_cast at this ⊢; linarith
    have hint : (mN : ℤ) * Q = (((G / 2 ^ 63 : ℕ) : ℤ) * 2 ^ 63 - 2 ^ 62 +
        (((G % 2 ^ 63 : ℕ) : ℤ) - 2 ^ 62)) * 2 ^ 32 + ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℤ) +
        (J + mN * z) * 2 ^ 96 := by
      rw [this, hJ, Nat.cast_zero, zero_mul, zero_add]; linear_combination (2 : ℤ) ^ 32 * hGd'
    rw [← Int.cast_mul, hint]
  have hε0 : (0 : ℝ) ≤ ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε1 : ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℝ) < 2 ^ 32 := by
    exact_mod_cast Nat.mod_lt _ (by norm_num)
  have hmR : (0 : ℝ) ≤ mN := Nat.cast_nonneg _
  have hm24R : (mN : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm24.le
  generalize G / 2 ^ 63 = par at key ⊢
  generalize G % 2 ^ 63 = gl at key ⊢
  generalize mN * (T % 2 ^ 32) % 2 ^ 32 = εn at key hε0 hε1
  have e : |val x| - (2 * (((par : ℤ) + 2 * (J + mN * z) : ℤ) : ℝ) - 1) * (Real.pi / 2) -
      Real.pi * ((((gl : ℤ) - 2 ^ 62 : ℤ) : ℝ) / 2 ^ 63) =
      (Real.pi * εn - mN * (Real.pi * Q - P)) / 2 ^ 95 := by
    rw [habs]; push_cast at key ⊢
    linear_combination (Real.pi / 2 ^ 95) * key
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 95)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : |(mN : ℝ) * (Real.pi * Q - P)| ≤ 2 ^ 24 * Real.pi := by
    rw [abs_mul, abs_of_nonneg hmR]; exact mul_le_mul hm24R hθ (abs_nonneg _) (by positivity)
  have h2 := abs_sub (Real.pi * εn) ((mN : ℝ) * (Real.pi * Q - P))
  rw [abs_mul, abs_of_pos hπ, abs_of_nonneg hε0] at h2
  have h3 : Real.pi * εn ≤ Real.pi * 2 ^ 32 := mul_le_mul_of_nonneg_left hε1.le hπ.le
  linarith only [h1, h2, h3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem cosPH_spec {Ch Cl : Binary32} {K : Binary32 → Binary32} {lo hi : ℚ} {bmin : ℕ}
    {ch cl γ c0 CL κ B0 B rlo δ εk εred Lmin ε : ℝ}
    (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi) (hb1 : 1 ≤ bmin)
    (hrows : ∀ b, bmin ≤ b → b ≤ 254 → phRowOK lo hi b = true)
    (hChf : Fin32 Ch) (hClf : Fin32 Cl) (hCh : val Ch = ch) (hCl : val Cl = cl)
    (hch : |ch| ≤ 1) (hclb : |cl| ≤ CL) (hCL1 : CL ≤ 1)
    (hγ : |ch + cl - Real.pi / 2 ^ 63| ≤ γ) (hc0 : 0 < c0) (hc0π : c0 ≤ Real.pi / 2 ^ 63)
    (hκ : Real.pi * (2 ^ 32 + 2 ^ 24) / 2 ^ 95 ≤ κ)
    (hK : ∀ r, Fin32 r → rlo ≤ |val r| → |val r| ≤ B →
      Fin32 (K r) ∧ |val (K r) - Real.sin (val r)| ≤ εk * |Real.sin (val r)|)
    (hdist : ∀ y : Binary32, Fin32 y → (2 : ℝ) ^ ((bmin : ℤ) - 127) ≤ |val y| →
      ∀ m : ℤ, m % 2 = 1 → δ ≤ |val y - m * (Real.pi / 2)|)
    (hδ : 0 < δ)
    (hεred : ((1 + u) ^ 2 * (γ + u * CL) / c0 + u * (2 + u)) +
      (κ * ((1 + u) ^ 2 * (γ + u * CL) / c0 + u * (2 + u)) +
        ((1 + u) * (η * (γ + u * CL) + 2 * η) + η + κ)) / δ ≤ εred)
    (hB0 : Real.pi / 2 + κ ≤ B0)
    (hrlo : rlo ≤ δ * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hL : ∀ t ∈ Set.Icc 0 (B0 ^ 2), Lmin ≤ sinL t) (hLmin : 0 < Lmin) (hεk : 0 ≤ εk)
    (hmain : εk + (1 + εk) * εred / Lmin ≤ ε)
    (x : Binary32) (hx : Fin32 x) (hE : (2 : ℝ) ^ ((bmin : ℤ) - 127) ≤ |val x|) :
    Fin32 (cosPHF (phHI lo bmin) (phMID lo bmin) Ch Cl K x) ∧
      |val (cosPHF (phHI lo bmin) (phMID lo bmin) Ch Cl K x) - Real.cos (val x)| ≤
        ε * |Real.cos (val x)| := by
  have hπ := Real.pi_pos
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  -- the exponent field is at least `bmin`
  obtain ⟨-, hbx⟩ := ph_word hb1 x hx hE
  -- the reduction
  obtain ⟨k, hkpar, hρ⟩ := cos_ph_reduce hlo hhi hb1 hrows x hx hbx
  unfold cosPHF
  simp only []
  generalize hG : phGc (phHI lo bmin) (phMID lo bmin)
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = G at hkpar hρ ⊢
  have hFi := phF_toInt G
  have hF62 : |((phF G).toInt : ℝ)| ≤ 2 ^ 62 := by
    rw [hFi, Int.cast_sub, Int.cast_natCast]
    have h1 : ((G.toNat % 2 ^ 63 : ℕ) : ℝ) < 2 ^ 63 := by
      exact_mod_cast Nat.mod_lt G.toNat (by norm_num : 0 < 2 ^ 63)
    have h2 : (0 : ℝ) ≤ ((G.toNat % 2 ^ 63 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : ((2 ^ 62 : ℤ) : ℝ) = 2 ^ 62 := by norm_num
    rw [h3, abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨hfhf, hfh⟩ := cvt_spec (phF G)
  set ρ := |val x| - (2 * k - 1) * (Real.pi / 2) with hρdef
  have hρκ : |ρ - Real.pi * ((phF G).toInt / 2 ^ 63)| ≤ κ := hρ.trans hκ
  have hδρ : δ ≤ |ρ| := by
    have := hdist (ExecFloat.Binary.abs x) (abs_fin hx) (by rw [val_abs hx, abs_abs]; exact hE)
      (2 * k - 1) (by omega)
    rw [val_abs hx] at this
    rw [hρdef]; push_cast at this; exact this
  obtain ⟨hrf, hred⟩ := ph_float (phF G).toInt hChf hClf hCh hCl hfhf hfh hF62 hch hclb hCL1 hγ
    hc0 hc0π hρκ hδ hδρ hεred
  have hρB0 : |ρ| ≤ B0 := by
    have h1 : |Real.pi * (((phF G).toInt : ℝ) / 2 ^ 63)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hπ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 63)]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hF62, hπ]
    have := abs_sub_abs_le_abs_sub ρ (Real.pi * (((phF G).toInt : ℝ) / 2 ^ 63))
    linarith
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans hγ
  have hCL0 : 0 ≤ CL := (abs_nonneg _).trans hclb
  have hεred0 : 0 ≤ εred := by
    refine le_trans ?_ hεred
    have hu0 : (0 : ℝ) ≤ u := by positivity
    have hη0 : (0 : ℝ) ≤ η := by positivity
    have hA : 0 ≤ (1 + u) ^ 2 * (γ + u * CL) / c0 + u * (2 + u) :=
      add_nonneg (div_nonneg (by positivity) hc0.le) (by positivity)
    exact add_nonneg hA (div_nonneg (by positivity) hδ.le)
  obtain ⟨hyf, hy⟩ := kernel_finish hK hδ hεred0 hrlo hB hL hLmin hεk hmain hrf hδρ hρB0 hred
  generalize K (ExecFloat.Binary.fma (cvtF (phF G)) Ch (cvtF (phF G) * Cl)) = y at hyf hy ⊢
  -- the sign: `cos x = cos |x| = (-1)^k sin ρ`
  have hpar : G.toNat / 2 ^ 63 < 2 := by have := G.isLt; omega
  have hv1 : ((G >>> 63).setWidth 32).toNat = G.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
  rw [flipBy_eq, hv1]
  have hcos : Real.cos (val x) = (-1) ^ k * Real.sin ρ := by
    rw [← Real.cos_abs, show |val x| = (ρ - Real.pi / 2) + k * Real.pi by rw [hρdef]; ring,
      Real.cos_add_int_mul_pi, Real.cos_sub_pi_div_two]
  rw [hcos]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · have hb : ¬ G.toNat / 2 ^ 63 % 2 = 1 := by omega
    rw [Even.neg_one_zpow (Int.even_iff.2 h), one_mul]
    simp only [hb, ite_false]
    exact ⟨hyf, hy⟩
  · have hb : G.toNat / 2 ^ 63 % 2 = 1 := by omega
    rw [Odd.neg_one_zpow (Int.odd_iff.2 h), neg_one_mul]
    simp only [hb, ite_true]
    refine ⟨neg_fin hyf, ?_⟩
    rw [val_neg hyf, show -val y - -Real.sin ρ = -(val y - Real.sin ρ) by ring, abs_neg, abs_neg]
    exact hy

/-! ## The MathriIR term -/

/-- The Payne–Hanek path on `x` (variable 0). -/
def cosPHIR (HI MID : List (BitVec 64)) (wCh wCl c : Nat) (cs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem "Payne-Hanek reduction of |x| around the odd multiples of pi/2") <|
  .let_ "ux" (.bits (v# 0))
  (.note (.rem
      "G = |x|/pi + 1 in fixed point with 63 fraction bits: the top bit is the parity of\nk = \
          floor(|x|/pi) + 1, the rest is the fraction") <|
   .let_ "G" (.iadd (phGIR HI MID) (.word 0x4000000000000000#64))
  (.note (.rem
      "\nr = |x| - (2k - 1)*pi/2 = pi*F/2^63 for F = (G mod 2^63) - 2^62, pi/2^63 = Ch + Cl") <|
   .let_ "fh" (.cvt (.isub (.and (v# 0) (.word 0x7fffffffffffffff#64))
      (.word 0x4000000000000000#64)))
  (.let_ "r" (.fma (v# 0) (.f32 wCh) (.mul (v# 0) (.f32 wCl)))
  (.note (.rem "\ncos x = (-1)^k sin r: odd polynomial, then the sign from the top bit of G") <|
   .let_ "y" (oddPolyIR c cs)
    (.ofBits (.xor (.bits (v# 0))
      (.shl (.trunc (.shr (v# 3) 63)) 31)))))))

theorem cosPHIR_eval (pool : Nat → Binary32) (HI MID : List (BitVec 64)) (wCh wCl c : Nat)
    (cs : List Nat) (x : Binary32) :
    (cosPHIR HI MID wCh wCl c cs).evalP pool (.cons x .nil) =
      cosPHF HI MID (pool wCh) (pool wCl) (oddPolyF (pool c) (cs.map pool)) x := by
  simp only [cosPHIR, Exp.evalP, Env.get, phGIR_eval, oddPolyIR_eval, cosPHF, flipBy, phF, phGc]
  rfl

end Mathri.Cos
