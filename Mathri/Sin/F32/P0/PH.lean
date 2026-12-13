/-
`sin` on binary32 for large `|x|`, faithfully: Payne–Hanek reduction modulo π/2 to `hi + lo`.

The integer part is that of `Mathri.Sin.F32.PH` with the rounding offset `2^61` in place of `2^62`: the same
table gives `G ≈ |x|·(2/π)·2^62 mod 2^64`, whose top two bits are the quadrant and whose low 62
the remainder:

    G  = phG(x) - 2^61                       -- m·HI + ((m·MID) >> 32) + 2^61
    q  = G >> 62                             -- round(|x|·2/π) mod 4
    F  = (G & (2^62 - 1)) - 2^61             -- (|x|·2/π - k)·2^62, signed, |F| ≤ 2^61

`F` is then split exactly into three binary32 values and turned into `hi + lo ≈ π·F·2^-63`:

    lw = F & (2^37 - 1); cw = F & (2^13 - 1)
    a = (float)(F - lw); b = (float)(lw - cw); c = (float)cw     -- exact
    s = a + b; e = b - (s - a); l = e + c                       -- Fast2Sum: s + e = a + b
    l0 = fma(s, Cl, l·Ch); hi = fma(s, Ch, l0); lo = fma(s, Ch, -hi) + l0
-/
module

public import Mathri.Sin.F32.PH
public import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Sin

open Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The integer part -/

/-- The quadrant word: `phG` with the offset `2^61`. -/
def phG4 (HI MID : List (BitVec 64)) (ux : BitVec 32) : BitVec 64 :=
  phG HI MID ux - 0x2000000000000000#64

/-- The remainder word: `(G mod 2^62) - 2^61`. -/
def phF4 (G : BitVec 64) : BitVec 64 := (G &&& 0x3fffffffffffffff#64) - 0x2000000000000000#64

private theorem c61 : (0x2000000000000000#64).toNat = 2 ^ 61 := rfl
private theorem cmask62 : (0x3fffffffffffffff#64).toNat = 2 ^ 62 - 1 := rfl

/-- The remainder word read as a signed integer. -/
theorem phF4_toInt (G : BitVec 64) : (phF4 G).toInt = ((G.toNat % 2 ^ 62 : ℕ) : ℤ) - 2 ^ 61 := by
  unfold phF4
  have hand : (G &&& 0x3fffffffffffffff#64).toNat = G.toNat % 2 ^ 62 := by
    rw [BitVec.toNat_and, cmask62, Nat.and_two_pow_sub_one_eq_mod]
  generalize hg : G &&& 0x3fffffffffffffff#64 = g at hand
  have hlt : g.toNat < 2 ^ 62 := hand ▸ Nat.mod_lt _ (by norm_num)
  rw [← hand]
  -- `g - 2^61` as a signed integer
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, c61]
  generalize g.toNat = n at hlt ⊢
  by_cases h : n < 2 ^ 61
  · have e : (2 ^ 64 - 2 ^ 61 + n) % 2 ^ 64 = 2 ^ 64 - 2 ^ 61 + n :=
      Nat.mod_eq_of_lt (by omega)
    rw [e]; simp only [show ¬ 2 * (2 ^ 64 - 2 ^ 61 + n) < 2 ^ 64 by omega, ite_false]
    push_cast [Nat.sub_le_iff_le_add, show 2 ^ 61 ≤ 2 ^ 64 by norm_num]
    ring
  · have e : (2 ^ 64 - 2 ^ 61 + n) % 2 ^ 64 = n - 2 ^ 61 := by
      rw [show 2 ^ 64 - 2 ^ 61 + n = (n - 2 ^ 61) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e]; simp only [show 2 * (n - 2 ^ 61) < 2 ^ 64 by omega, ite_true]
    rw [Nat.cast_sub (by omega)]; push_cast; ring

private theorem phG4_toNat (HI MID : List (BitVec 64)) (w : ℕ) (hw : w < 2 ^ 32) :
    (phG4 HI MID (BitVec.ofNat 32 w)).toNat =
      (((w % 2 ^ 23 + 2 ^ 23) * (HI.getD (w / 2 ^ 23 % 256 % HI.length) 0).toNat % 2 ^ 64 +
        (w % 2 ^ 23 + 2 ^ 23) * (MID.getD (w / 2 ^ 23 % 256 % MID.length) 0).toNat % 2 ^ 64 /
          2 ^ 32) % 2 ^ 64 + 2 ^ 61) % 2 ^ 64 := by
  unfold phG4
  rw [BitVec.toNat_sub, phG_toNat HI MID w hw, c61]
  omega

/-- The integer program reduces `|x|` modulo π/2: `|x| - kπ/2 = π·F·2^-63` up to
`π·(2^32+2^24)·2^-95`, with `k` congruent modulo 4 to the top two bits of `G`. -/
theorem ph_reduce4 {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi) {bmin : ℕ}
    (hb1 : 1 ≤ bmin) (hrows : ∀ b, bmin ≤ b → b ≤ 254 → phRowOK lo hi b = true)
    (x : Binary32) (hx : Fin32 x) (hbx : bmin ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256) :
    ∃ k : ℤ, k % 4 = (((phG4 (phHI lo bmin) (phMID lo bmin)
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).toNat / 2 ^ 62 : ℕ) : ℤ) % 4 ∧
      |(|val x| - k * (Real.pi / 2)) - Real.pi * ((phF4 (phG4 (phHI lo bmin) (phMID lo bmin)
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).toInt / 2 ^ 63)| ≤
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
  have hG := phG4_toNat (phHI lo bmin) (phMID lo bmin) w hw
  rw [hb, phHI_get lo bmin b hb256 hbx hb254, phMID_get lo bmin b hb256 hbx hb254] at hG
  generalize phG4 (phHI lo bmin) (phMID lo bmin) (BitVec.ofNat 32 w) = Gw at hG ⊢
  rw [phF4_toInt, hG]
  set mN := w % 2 ^ 23 + 2 ^ 23 with hmN
  have hm24 : mN < 2 ^ 24 := by omega
  set T := phT lo b with hT
  obtain ⟨J, hJ⟩ := ph_int_gen mN (T / 2 ^ 32) (T % 2 ^ 32) 61 hm24 (Nat.mod_lt _ (by norm_num))
  simp only [show (61 : ℕ) + 1 = 62 from rfl] at hJ
  rw [Nat.div_add_mod' T (2 ^ 32)] at hJ
  generalize ((mN * (T / 2 ^ 32) % 2 ^ 64 + mN * (T % 2 ^ 32) % 2 ^ 64 / 2 ^ 32) % 2 ^ 64 +
    2 ^ 61) % 2 ^ 64 = G at hJ ⊢
  -- the window and its quotient
  set Q := phQ lo b with hQ
  have hTQ : (T : ℤ) = Q % 2 ^ 96 := by
    rw [hT, phT, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  have hQz := Int.mul_ediv_add_emod Q (2 ^ 96)
  set z := Q / 2 ^ 96
  refine ⟨((G / 2 ^ 62 : ℕ) : ℤ) + 4 * (J + mN * z), by omega, ?_⟩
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
  have key : ((mN : ℤ) : ℝ) * Q = ((((G / 2 ^ 62 : ℕ) : ℤ) * 2 ^ 62 +
      (((G % 2 ^ 62 : ℕ) : ℤ) - 2 ^ 61)) * 2 ^ 32 + ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℤ) +
      (J + mN * z) * 2 ^ 96 : ℤ) := by
    have : (mN : ℤ) * Q = (((mN * T : ℕ) : ℤ)) + mN * z * 2 ^ 96 := by
      push_cast; rw [hTQ]; linear_combination (-(mN : ℤ)) * hQz
    rw [← Int.cast_mul, this, hJ]; push_cast; ring
  have hε0 : (0 : ℝ) ≤ ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε1 : ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℝ) < 2 ^ 32 := by
    exact_mod_cast Nat.mod_lt _ (by norm_num)
  have hmR : (0 : ℝ) ≤ mN := Nat.cast_nonneg _
  have hm24R : (mN : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm24.le
  generalize G / 2 ^ 62 = par at key ⊢
  generalize G % 2 ^ 62 = gl at key ⊢
  generalize mN * (T % 2 ^ 32) % 2 ^ 32 = εn at key hε0 hε1
  have e : |val x| - ((par : ℤ) + 4 * (J + mN * z) : ℤ) * (Real.pi / 2) -
      Real.pi * ((((gl : ℤ) - 2 ^ 61 : ℤ) : ℝ) / 2 ^ 63) =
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

/-! ## The conversion to `hi + lo` -/

private theorem cmask37 : (0x1fffffffff#64).toNat = 2 ^ 37 - 1 := rfl
private theorem cmask13 : (0x1fff#64).toNat = 2 ^ 13 - 1 := rfl

/-- The exact three-way split of the remainder word. -/
private theorem phSplit (Fw : BitVec 64) (hF : |Fw.toInt| ≤ 2 ^ 61) :
    ∃ na nb nc : ℤ, (Fw - (Fw &&& 0x1fffffffff#64)).toInt = na * 2 ^ 37 ∧
      ((Fw &&& 0x1fffffffff#64) - (Fw &&& 0x1fff#64)).toInt = nb * 2 ^ 13 ∧
      (Fw &&& 0x1fff#64).toInt = nc ∧ Fw.toInt = na * 2 ^ 37 + nb * 2 ^ 13 + nc ∧
      |na| ≤ 2 ^ 24 ∧ 0 ≤ nb ∧ nb < 2 ^ 24 ∧ 0 ≤ nc ∧ nc < 2 ^ 13 := by
  have h37 : (Fw &&& 0x1fffffffff#64).toNat = Fw.toNat % 2 ^ 37 := by
    rw [BitVec.toNat_and, cmask37, Nat.and_two_pow_sub_one_eq_mod]
  have h13 : (Fw &&& 0x1fff#64).toNat = Fw.toNat % 2 ^ 13 := by
    rw [BitVec.toNat_and, cmask13, Nat.and_two_pow_sub_one_eq_mod]
  have hN := Fw.isLt
  have ea : (Fw - (Fw &&& 0x1fffffffff#64)).toNat = Fw.toNat - Fw.toNat % 2 ^ 37 := by
    rw [BitVec.toNat_sub, h37]; omega
  have eb : ((Fw &&& 0x1fffffffff#64) - (Fw &&& 0x1fff#64)).toNat =
      Fw.toNat % 2 ^ 37 - Fw.toNat % 2 ^ 13 := by
    rw [BitVec.toNat_sub, h37, h13]; omega
  rw [abs_le] at hF
  rw [BitVec.toInt_eq_toNat_cond, ea, BitVec.toInt_eq_toNat_cond, eb, BitVec.toInt_eq_toNat_cond,
    h13]
  rw [BitVec.toInt_eq_toNat_cond] at hF ⊢
  generalize Fw.toNat = N at hN hF ⊢
  refine ⟨((if 2 * N < 2 ^ 64 then (N : ℤ) else (N : ℤ) - 2 ^ 64) - (N % 2 ^ 37 : ℕ)) / 2 ^ 37,
    ((N % 2 ^ 37 : ℕ) : ℤ) / 2 ^ 13, ((N % 2 ^ 13 : ℕ) : ℤ), ?_⟩
  rw [abs_le]
  split_ifs at hF ⊢ <;> omega

set_option maxRecDepth 20000 in
/-- The error of the conversion `hi + lo ≈ π·(s + e + C)·2^-63`, for the constants
`Ch = 13176795·2^-85` and `Cl = -6151831·2^-109`, each step one rounding. -/
private theorem phConv_err {s e C l p l0 hi t lo w : ℝ}
    (hw : w = 13176795 / 2 ^ 85 + -6151831 / 2 ^ 109 - Real.pi / 2 ^ 63)
    (hγ : |w| ≤ 1 / 2 ^ 110)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 2 ^ 13)
    (he : |e| ≤ u * |s + e| + η)
    (hl : |l - (e + C)| ≤ u * |e + C| + η)
    (hp : |p - l * (13176795 / 2 ^ 85)| ≤ u * |l * (13176795 / 2 ^ 85)| + η)
    (hl0 : |l0 - (s * (-6151831 / 2 ^ 109) + p)| ≤ u * |s * (-6151831 / 2 ^ 109) + p| + η)
    (hhi : |hi - (s * (13176795 / 2 ^ 85) + l0)| ≤ u * |s * (13176795 / 2 ^ 85) + l0| + η)
    (ht : |t - (s * (13176795 / 2 ^ 85) - hi)| ≤ u * |s * (13176795 / 2 ^ 85) - hi| + η)
    (hlo : |lo - (t + l0)| ≤ u * |t + l0| + η) :
    |hi + lo - Real.pi * ((s + e + C) / 2 ^ 63)| ≤ 1 / 2 ^ 68 + 1 / 2 ^ 43 * |hi| ∧
      |lo| ≤ 1 / 2 ^ 68 + (1 / 2 ^ 24 + 1 / 2 ^ 43) * |hi| := by
  rw [u_eq, η_eq] at *
  have hπ : Real.pi / 2 ^ 63 = 13176795 / 2 ^ 85 + -6151831 / 2 ^ 109 - w := by rw [hw]; ring
  -- the products with `w`
  have hsw : |s * w| ≤ |s| / 2 ^ 110 := by
    rw [abs_mul, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hγ (abs_nonneg _)
  have hew : |(e + C) * w| ≤ (|e| + C) / 2 ^ 110 := by
    rw [abs_mul, div_eq_mul_one_div]
    have : |e + C| ≤ |e| + C := (abs_add_le _ _).trans (by rw [abs_of_nonneg hC0])
    exact mul_le_mul this hγ (abs_nonneg _) (by positivity)
  -- triangle facts
  have a1 : |s + e| ≤ |s| + |e| := abs_add_le _ _
  have a2 : |e + C| ≤ |e| + C := (abs_add_le _ _).trans (by rw [abs_of_nonneg hC0])
  have a3 : |l * (13176795 / 2 ^ 85)| = |l| * (13176795 / 2 ^ 85) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13176795 / 2 ^ 85)]
  have a4 : |s * (-6151831 / 2 ^ 109) + p| ≤ |s| * (6151831 / 2 ^ 109) + |p| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, show |(-6151831 / 2 ^ 109 : ℝ)| = 6151831 / 2 ^ 109 by norm_num [abs_div]]
  have a5 : |s * (13176795 / 2 ^ 85) + l0| ≤ |s| * (13176795 / 2 ^ 85) + |l0| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13176795 / 2 ^ 85)]
  have a5' : |s| * (13176795 / 2 ^ 85) ≤ |hi| + |l0| + |hi - (s * (13176795 / 2 ^ 85) + l0)| := by
    have := abs_sub_abs_le_abs_sub (s * (13176795 / 2 ^ 85)) (hi - l0)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13176795 / 2 ^ 85)] at this
    have h2 := abs_sub (hi) (l0)
    have e3 : s * (13176795 / 2 ^ 85) - (hi - l0) = -(hi - (s * (13176795 / 2 ^ 85) + l0)) := by ring
    rw [e3, abs_neg] at this
    linarith
  have a6 : |s * (13176795 / 2 ^ 85) - hi| ≤ |l0| + |hi - (s * (13176795 / 2 ^ 85) + l0)| := by
    have e3 : s * (13176795 / 2 ^ 85) - hi = -l0 - (hi - (s * (13176795 / 2 ^ 85) + l0)) := by ring
    rw [e3]; refine (abs_sub _ _).trans ?_; rw [abs_neg]
  have a7 : |t + l0| ≤ |t - (s * (13176795 / 2 ^ 85) - hi)| +
      |hi - (s * (13176795 / 2 ^ 85) + l0)| := by
    have e3 : t + l0 = (t - (s * (13176795 / 2 ^ 85) - hi)) - (hi - (s * (13176795 / 2 ^ 85) + l0)) := by
      ring
    rw [e3]; exact abs_sub _ _
  have a8 : |lo| ≤ |lo - (t + l0)| + |t - (s * (13176795 / 2 ^ 85) - hi)| +
      |hi - (s * (13176795 / 2 ^ 85) + l0)| := by
    have h1 := abs_sub ((lo - (t + l0)) + (t - (s * (13176795 / 2 ^ 85) - hi)))
      (hi - (s * (13176795 / 2 ^ 85) + l0))
    have h2 := abs_add_le (lo - (t + l0)) (t - (s * (13176795 / 2 ^ 85) - hi))
    have e4 : (lo - (t + l0)) + (t - (s * (13176795 / 2 ^ 85) - hi)) -
        (hi - (s * (13176795 / 2 ^ 85) + l0)) = lo := by ring
    rw [e4] at h1
    linarith
  have b1 : |p| ≤ |l * (13176795 / 2 ^ 85)| + |p - l * (13176795 / 2 ^ 85)| := by
    have := abs_add_le (l * (13176795 / 2 ^ 85)) (p - l * (13176795 / 2 ^ 85))
    rwa [add_sub_cancel] at this
  have b2 : |l| ≤ |e + C| + |l - (e + C)| := by
    have := abs_add_le (e + C) (l - (e + C)); rwa [add_sub_cancel] at this
  have b3 : |l0| ≤ |s * (-6151831 / 2 ^ 109) + p| + |l0 - (s * (-6151831 / 2 ^ 109) + p)| := by
    have := abs_add_le (s * (-6151831 / 2 ^ 109) + p) (l0 - (s * (-6151831 / 2 ^ 109) + p))
    rwa [add_sub_cancel] at this
  -- the error identity
  have key : hi + lo - Real.pi * ((s + e + C) / 2 ^ 63) =
      s * w + (e + C) * w + (e + C) * (6151831 / 2 ^ 109) +
      (l - (e + C)) * (13176795 / 2 ^ 85) + (p - l * (13176795 / 2 ^ 85)) +
      (l0 - (s * (-6151831 / 2 ^ 109) + p)) + (t - (s * (13176795 / 2 ^ 85) - hi)) +
      (lo - (t + l0)) := by
    rw [show Real.pi * ((s + e + C) / 2 ^ 63) = (s + e + C) * (Real.pi / 2 ^ 63) by ring, hπ]
    ring
  have c1 : |(l - (e + C)) * (13176795 / 2 ^ 85)| = |l - (e + C)| * (13176795 / 2 ^ 85) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13176795 / 2 ^ 85)]
  have c2 : |(e + C) * (6151831 / 2 ^ 109)| ≤ (|e| + C) * (6151831 / 2 ^ 109) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6151831 / 2 ^ 109)]
    exact mul_le_mul_of_nonneg_right a2 (by norm_num)
  have hsum : |hi + lo - Real.pi * ((s + e + C) / 2 ^ 63)| ≤
      |s * w| + |(e + C) * w| + |(e + C) * (6151831 / 2 ^ 109)| +
      |(l - (e + C)) * (13176795 / 2 ^ 85)| + |p - l * (13176795 / 2 ^ 85)| +
      |l0 - (s * (-6151831 / 2 ^ 109) + p)| + |t - (s * (13176795 / 2 ^ 85) - hi)| +
      |lo - (t + l0)| := by
    rw [key]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact abs_add_le _ _
  have n1 := abs_nonneg s
  have n2 := abs_nonneg e
  have n3 := abs_nonneg hi
  have n4 := abs_nonneg l0
  have n5 := abs_nonneg p
  have n6 := abs_nonneg l
  constructor
  · linarith
  · linarith

/-- The conversion of the remainder word to `hi + lo ≈ π·F·2^-63`. -/
def phHiLo (Ch Cl : Binary32) (Fw : BitVec 64) : Binary32 × Binary32 :=
  let lw := Fw &&& 0x1fffffffff#64
  let cw := Fw &&& 0x1fff#64
  let a := cvtF (Fw - lw)
  let b := cvtF (lw - cw)
  let c := cvtF cw
  let s := a + b
  let l := b - (s - a) + c
  let l0 := ExecFloat.Binary.fma s Cl (l * Ch)
  let hi := ExecFloat.Binary.fma s Ch l0
  (hi, ExecFloat.Binary.fma s Ch (-hi) + l0)

private theorem rn_bound (z : ℝ) : |Model.roundAt fmt z| ≤ 2 * |z| + 1 := by
  have h := round_err z
  have := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
  rw [u_eq, η_eq] at h
  have := abs_nonneg z
  linarith

private theorem cvt_exact (w : BitVec 64) (n : ℤ) (e : ℕ) (hw : w.toInt = n * 2 ^ e) (hn : |n| ≤ 2 ^ 24) :
    Fin32 (cvtF w) ∧ val (cvtF w) = n * 2 ^ (e : ℤ) := by
  obtain ⟨hf, hv⟩ := cvt_spec w
  refine ⟨hf, ?_⟩
  rw [hv, hw, zpow_natCast]; push_cast
  rw [← zpow_natCast]
  exact roundAt_of_onGrid (onGrid_of_int_le n e hn (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem phHiLo_spec {Ch Cl : Binary32} (hChf : Fin32 Ch) (hClf : Fin32 Cl)
    (hCh : val Ch = 13176795 / 2 ^ 85) (hCl : val Cl = -6151831 / 2 ^ 109)
    (hγ : |13176795 / 2 ^ 85 + -6151831 / 2 ^ 109 - Real.pi / 2 ^ 63| ≤ 1 / 2 ^ 110)
    (Fw : BitVec 64) (hF : |Fw.toInt| ≤ 2 ^ 61) :
    Fin32 (phHiLo Ch Cl Fw).1 ∧ Fin32 (phHiLo Ch Cl Fw).2 ∧
      |val (phHiLo Ch Cl Fw).1 + val (phHiLo Ch Cl Fw).2 - Real.pi * (Fw.toInt / 2 ^ 63)| ≤
        1 / 2 ^ 68 + 1 / 2 ^ 43 * |val (phHiLo Ch Cl Fw).1| ∧
      |val (phHiLo Ch Cl Fw).2| ≤ 1 / 2 ^ 68 + (1 / 2 ^ 24 + 1 / 2 ^ 43) * |val (phHiLo Ch Cl Fw).1| := by
  obtain ⟨na, nb, nc, ha, hb, hc, hFe, hna, hnb0, hnb1, hnc0, hnc1⟩ := phSplit Fw hF
  unfold phHiLo
  simp only []
  obtain ⟨haf, hav⟩ := cvt_exact _ na 37 ha hna
  obtain ⟨hbf, hbv⟩ := cvt_exact _ nb 13 hb (by rw [abs_of_nonneg hnb0]; omega)
  obtain ⟨hcf, hcv⟩ := cvt_exact _ nc 0 (by rw [hc]; simp) (by rw [abs_of_nonneg hnc0]; omega)
  generalize cvtF (Fw - (Fw &&& 0x1fffffffff#64)) = a at haf hav ⊢
  generalize cvtF ((Fw &&& 0x1fffffffff#64) - (Fw &&& 0x1fff#64)) = b at hbf hbv ⊢
  generalize cvtF (Fw &&& 0x1fff#64) = c at hcf hcv ⊢
  have hFr : (Fw.toInt : ℝ) = na * 2 ^ (37 : ℤ) + nb * 2 ^ (13 : ℤ) + nc * 2 ^ (0 : ℤ) := by
    rw [hFe]; push_cast; ring
  rw [hFr]
  push_cast at hav hbv hcv
  generalize hA : (na : ℝ) * 2 ^ (37 : ℤ) = A at hav hFr
  generalize hB : (nb : ℝ) * 2 ^ (13 : ℤ) = B at hbv hFr
  generalize hC : (nc : ℝ) * 2 ^ (0 : ℤ) = C at hcv hFr
  have hAb : |A| ≤ 2 ^ 61 := by
    rw [← hA, abs_mul, abs_of_pos (two_zpow_pos _)]
    have : |(na : ℝ)| ≤ 2 ^ 24 := by rw [← Int.cast_abs]; exact_mod_cast hna
    calc |(na : ℝ)| * 2 ^ (37 : ℤ) ≤ 2 ^ 24 * 2 ^ (37 : ℤ) := by gcongr
      _ = 2 ^ 61 := by norm_num
  have hB0 : 0 ≤ B := by rw [← hB]; have : (0 : ℝ) ≤ nb := by exact_mod_cast hnb0
                         positivity
  have hB1 : B < 2 ^ 37 := by
    rw [← hB]
    have : (nb : ℝ) < 2 ^ 24 := by exact_mod_cast hnb1
    calc (nb : ℝ) * 2 ^ (13 : ℤ) < 2 ^ 24 * 2 ^ (13 : ℤ) := by gcongr
      _ = 2 ^ 37 := by norm_num
  have hC0 : 0 ≤ C := by rw [← hC]; have : (0 : ℝ) ≤ nc := by exact_mod_cast hnc0
                         positivity
  have hC1 : C ≤ 2 ^ 13 := by
    rw [← hC]; have : (nc : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hnc1.le
    simpa using this
  have hAg : OnGrid A := by rw [← hA]; exact onGrid_of_int_le na 37 hna (by norm_num)
  have hBg : OnGrid B := by
    rw [← hB]; exact onGrid_of_int_le nb 13 (by rw [abs_of_nonneg hnb0]; omega) (by norm_num)
  have t127 : (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 := by norm_num
  -- `s = a + b` and Fast2Sum
  have habs : |A| + |B| ≤ 2 ^ 62 := by rw [abs_of_nonneg hB0]; linarith
  have hsf : Fin32 (a + b) := add_fin haf hbf (by
    rw [hav, hbv, t127]; linarith [abs_add_le A B])
  have hsv : val (a + b) = Model.roundAt fmt (A + B) := by rw [add_val hsf, hav, hbv]
  have hsb := rn_bound (A + B)
  rw [← hsv] at hsb
  generalize a + b = s at hsf hsv hsb ⊢
  have hsAg : OnGrid (val s - A) := by
    by_cases hg : OnGrid (A + B)
    · rw [hsv, roundAt_of_onGrid hg]; simpa using hBg
    by_cases hnb : nb = 0
    · exfalso; apply hg; rw [← hB, hnb]; simpa using hAg
    have hBne : B ≠ 0 := by
      rw [← hB]; exact mul_ne_zero (by exact_mod_cast hnb) (two_zpow_pos _).ne'
    obtain ⟨E, hE1, hE2⟩ := exists_binade hBne
    rw [abs_of_nonneg hB0] at hE1 hE2
    have hE36 : E ≤ 36 := by
      by_contra h
      have : (2 : ℝ) ^ (37 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith
    have hE13 : 13 ≤ E := by
      by_contra h
      have hB13 : (2 : ℝ) ^ (13 : ℤ) ≤ B := by
        rw [← hB]
        have : (1 : ℝ) ≤ nb := by exact_mod_cast (by omega : (1 : ℤ) ≤ nb)
        calc (2 : ℝ) ^ (13 : ℤ) = 1 * 2 ^ (13 : ℤ) := by ring
          _ ≤ _ := by gcongr
      have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (13 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    -- `|A + B| < 2^61`, or `A + B = ±2^61` is a grid point
    have hlt : |A + B| < 2 ^ 61 := by
      by_contra hge
      apply hg
      have hz : ∃ Z : ℤ, A + B = Z * 2 ^ (13 : ℤ) ∧ (Z = 2 ^ 48 ∨ Z = -2 ^ 48) := by
        refine ⟨na * 2 ^ 24 + nb, ?_, ?_⟩
        · rw [← hA, ← hB]; push_cast
          rw [show (37 : ℤ) = 24 + 13 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num; ring
        · have hF' : |(Fw.toInt : ℝ)| ≤ 2 ^ 61 := by exact_mod_cast hF
          rw [hFr] at hF'
          have h1 : |A + B| ≤ 2 ^ 61 + 2 ^ 13 := by
            have := abs_sub (A + B + C) C
            rw [add_sub_cancel_right, abs_of_nonneg hC0] at this; linarith
          push Not at hge
          have hz1 : ((na * 2 ^ 24 + nb : ℤ) : ℝ) * 2 ^ 13 = A + B := by
            rw [← hA, ← hB]; push_cast; norm_num; ring
          rw [← hz1] at h1 hge hF'
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 13)] at h1 hge
          have h1' : |((na * 2 ^ 24 + nb : ℤ) : ℝ)| ≤ 2 ^ 48 + 1 := by
            have : |((na * 2 ^ 24 + nb : ℤ) : ℝ)| * 2 ^ 13 ≤ (2 ^ 48 + 1) * 2 ^ 13 := by linarith
            exact le_of_mul_le_mul_right this (by norm_num)
          have h2' : 2 ^ 48 ≤ |((na * 2 ^ 24 + nb : ℤ) : ℝ)| := by
            have : (2 ^ 48 : ℝ) * 2 ^ 13 ≤ |((na * 2 ^ 24 + nb : ℤ) : ℝ)| * 2 ^ 13 := by linarith
            exact le_of_mul_le_mul_right this (by norm_num)
          rw [← Int.cast_abs] at h1' h2'
          have i1 : |na * 2 ^ 24 + nb| ≤ 2 ^ 48 + 1 := by exact_mod_cast h1'
          have i2 : 2 ^ 48 ≤ |na * 2 ^ 24 + nb| := by exact_mod_cast h2'
          -- `2^48 + 1` is out: `A + B + C` would exceed `2^61`
          have i3 : |na * 2 ^ 24 + nb| ≠ 2 ^ 48 + 1 := by
            intro h
            have h4 := abs_sub_abs_le_abs_sub (((na * 2 ^ 24 + nb : ℤ) : ℝ) * 2 ^ 13) (-C)
            rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hC0, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 13), ← Int.cast_abs, h] at h4
            have hC1' : C ≤ 2 ^ 13 - 1 := by
              rw [← hC]; have : (nc : ℝ) ≤ 2 ^ 13 - 1 := by exact_mod_cast (by omega : nc ≤ 2 ^ 13 - 1)
              simpa using this
            push_cast at h4 hF'; linarith
          rcases abs_cases (na * 2 ^ 24 + nb) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at i1 i2 i3 <;> omega
      obtain ⟨Z, hZ, hZ'⟩ := hz
      rw [hZ]
      rcases hZ' with rfl | rfl
      · convert onGrid_of_int_le (2 ^ 24) 37 (by norm_num) (by norm_num) using 1; norm_num
      · convert onGrid_of_int_le (-2 ^ 24) 37 (by norm_num) (by norm_num) using 1; norm_num
    have := sub_round_onGrid (a := A) (b := -B) 37 E ⟨na, hA.symm⟩ (onGrid_neg hBg)
      (by rwa [abs_neg, abs_of_nonneg hB0]) (by rwa [abs_neg, abs_of_nonneg hB0]) (by omega)
      (by rw [sub_neg_eq_add]; norm_num; linarith) (by omega)
    rw [sub_neg_eq_add, ← hsv] at this
    have := onGrid_neg this; rwa [neg_sub] at this
  -- the exact steps
  have hAB : |A + B| ≤ 2 ^ 62 := (abs_add_le A B).trans habs
  have hsaf : Fin32 (s - a) := sub_fin hsf haf (by
    rw [hav, t127]; linarith [abs_sub (val s) A])
  have hsav : val (s - a) = val s - A := by
    rw [sub_exact hsaf (by rw [hav]; exact hsAg), hav]
  have hgE : OnGrid (B - (val s - A)) := by
    have := add_err_onGrid hAg hBg
    rw [← hsv] at this; convert this using 1; ring
  have hef : Fin32 (b - (s - a)) := sub_fin hbf hsaf (by
    rw [hbv, hsav, t127]; linarith [abs_sub B (val s - A), abs_sub (val s) A, abs_of_nonneg hB0])
  have hev : val (b - (s - a)) = A + B - val s := by
    rw [sub_exact hef (by rw [hbv, hsav]; exact hgE), hbv, hsav]; ring
  generalize b - (s - a) = e at hef hev ⊢
  have hse : val s + val e = A + B := by rw [hev]; ring
  have he1 : |val e| ≤ u * |val s + val e| + η := by
    have := round_err (A + B)
    rw [← hsv, ← hse] at this
    rwa [show val s - (val s + val e) = -val e by ring, abs_neg] at this
  have heb : |val e| ≤ 2 ^ 39 := by
    have h := he1; rw [hse, u_eq, η_eq] at h; linarith
  -- the rounded steps
  have hlf : Fin32 (e + c) := add_fin hef hcf (by
    rw [hcv, t127]; linarith [abs_add_le (val e) C, abs_of_nonneg hC0])
  have hlv : val (e + c) = Model.roundAt fmt (val e + C) := by rw [add_val hlf, hcv]
  have hlb := rn_bound (val e + C)
  rw [← hlv] at hlb
  have hle : |val (e + c) - (val e + C)| ≤ u * |val e + C| + η := by rw [hlv]; exact round_err _
  generalize e + c = l at hlf hlv hlb hle ⊢
  have hlb' : |val l| ≤ 2 ^ 41 := by
    have := abs_add_le (val e) C; rw [abs_of_nonneg hC0] at this; linarith
  have hch : (0 : ℝ) < 13176795 / 2 ^ 85 := by norm_num
  have hlc : |val l * val Ch| ≤ 1 := by
    rw [hCh, abs_mul, abs_of_pos hch]
    calc |val l| * (13176795 / 2 ^ 85) ≤ 2 ^ 41 * (13176795 / 2 ^ 85) := by gcongr
      _ ≤ 1 := by norm_num
  have hpf : Fin32 (l * Ch) := mul_fin hlf hChf (by rw [t127]; linarith)
  have hpv : val (l * Ch) = Model.roundAt fmt (val l * (13176795 / 2 ^ 85)) := by
    rw [mul_val hpf, hCh]
  have hpe : |val (l * Ch) - val l * (13176795 / 2 ^ 85)| ≤
      u * |val l * (13176795 / 2 ^ 85)| + η := by rw [hpv]; exact round_err _
  have hpb := rn_bound (val l * (13176795 / 2 ^ 85))
  rw [← hpv] at hpb
  rw [hCh] at hlc
  generalize l * Ch = p at hpf hpv hpe hpb ⊢
  have hsb' : |val s| ≤ 2 ^ 63 + 1 := by linarith
  have hsc : |val s * (-6151831 / 2 ^ 109)| ≤ 1 := by
    rw [abs_mul, show |(-6151831 / 2 ^ 109 : ℝ)| = 6151831 / 2 ^ 109 by norm_num [abs_div]]
    calc |val s| * (6151831 / 2 ^ 109) ≤ (2 ^ 63 + 1) * (6151831 / 2 ^ 109) := by gcongr
      _ ≤ 1 := by norm_num
  have hsh : |val s * (13176795 / 2 ^ 85)| ≤ 4 := by
    rw [abs_mul, abs_of_pos hch]
    calc |val s| * (13176795 / 2 ^ 85) ≤ (2 ^ 63 + 1) * (13176795 / 2 ^ 85) := by gcongr
      _ ≤ 4 := by norm_num
  have hl0f : Fin32 (ExecFloat.Binary.fma s Cl p) := fma_fin hsf hClf hpf (by
    rw [hCl, t127]; linarith [abs_add_le (val s * (-6151831 / 2 ^ 109)) (val p)])
  have hl0v : val (ExecFloat.Binary.fma s Cl p) =
      Model.roundAt fmt (val s * (-6151831 / 2 ^ 109) + val p) := by rw [fma_val hl0f, hCl]
  have hl0e : |val (ExecFloat.Binary.fma s Cl p) - (val s * (-6151831 / 2 ^ 109) + val p)| ≤
      u * |val s * (-6151831 / 2 ^ 109) + val p| + η := by rw [hl0v]; exact round_err _
  have hl0b := rn_bound (val s * (-6151831 / 2 ^ 109) + val p)
  rw [← hl0v] at hl0b
  generalize ExecFloat.Binary.fma s Cl p = l0 at hl0f hl0v hl0e hl0b ⊢
  have hl0b' : |val l0| ≤ 9 := by linarith [abs_add_le (val s * (-6151831 / 2 ^ 109)) (val p)]
  have hhf : Fin32 (ExecFloat.Binary.fma s Ch l0) := fma_fin hsf hChf hl0f (by
    rw [hCh, t127]; linarith [abs_add_le (val s * (13176795 / 2 ^ 85)) (val l0)])
  have hhv : val (ExecFloat.Binary.fma s Ch l0) =
      Model.roundAt fmt (val s * (13176795 / 2 ^ 85) + val l0) := by rw [fma_val hhf, hCh]
  have hhe : |val (ExecFloat.Binary.fma s Ch l0) - (val s * (13176795 / 2 ^ 85) + val l0)| ≤
      u * |val s * (13176795 / 2 ^ 85) + val l0| + η := by rw [hhv]; exact round_err _
  have hhb := rn_bound (val s * (13176795 / 2 ^ 85) + val l0)
  rw [← hhv] at hhb
  generalize ExecFloat.Binary.fma s Ch l0 = hi at hhf hhv hhe hhb ⊢
  have hhb' : |val hi| ≤ 27 := by linarith [abs_add_le (val s * (13176795 / 2 ^ 85)) (val l0)]
  have htf : Fin32 (ExecFloat.Binary.fma s Ch (-hi)) := fma_fin hsf hChf (neg_fin hhf) (by
    rw [hCh, val_neg hhf, t127]; linarith [abs_add_le (val s * (13176795 / 2 ^ 85)) (-val hi),
      abs_neg (val hi)])
  have htv : val (ExecFloat.Binary.fma s Ch (-hi)) =
      Model.roundAt fmt (val s * (13176795 / 2 ^ 85) - val hi) := by
    rw [fma_val htf, hCh, val_neg hhf]; ring_nf
  have hte : |val (ExecFloat.Binary.fma s Ch (-hi)) - (val s * (13176795 / 2 ^ 85) - val hi)| ≤
      u * |val s * (13176795 / 2 ^ 85) - val hi| + η := by rw [htv]; exact round_err _
  have htb := rn_bound (val s * (13176795 / 2 ^ 85) - val hi)
  rw [← htv] at htb
  generalize ExecFloat.Binary.fma s Ch (-hi) = t at htf htv hte htb ⊢
  have htb' : |val t| ≤ 63 := by linarith [abs_sub (val s * (13176795 / 2 ^ 85)) (val hi)]
  have hlof : Fin32 (t + l0) := add_fin htf hl0f (by
    rw [t127]; linarith [abs_add_le (val t) (val l0)])
  have hlov : val (t + l0) = Model.roundAt fmt (val t + val l0) := add_val hlof
  have hloe : |val (t + l0) - (val t + val l0)| ≤ u * |val t + val l0| + η := by
    rw [hlov]; exact round_err _
  generalize t + l0 = lo at hlof hlov hloe ⊢
  refine ⟨hhf, hlof, ?_⟩
  have := phConv_err rfl hγ hC0 hC1 he1 hle hpe hl0e hhe hte hloe
  rw [← hse]
  exact this

/-! ## The path -/

/-- The Payne–Hanek path, faithful: the quadrant word is `G >> 62` with the sign of `x` added
to its second bit. -/
def sinQPF (HI MID : List (BitVec 64)) (Ch Cl MH ONE sc : Binary32) (scs : List Binary32)
    (cc : Binary32) (ccs : List Binary32) (x : Binary32) : Binary32 :=
  sinQK MH ONE sc scs cc ccs
    (phHiLo Ch Cl (phF4 (phG4 HI MID (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))).1
    (phHiLo Ch Cl (phF4 (phG4 HI MID (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))).2
    ((phG4 HI MID (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) >>> 62).setWidth 32 ^^^
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31) <<< 1))

private theorem quad_word (g sb : ℕ) (hg : g < 4) (hs : sb < 2) :
    ((BitVec.ofNat 32 g ^^^ (BitVec.ofNat 32 sb <<< 1)).toNat : ℤ) % 4 = ((g : ℤ) + 2 * sb) % 4 := by
  interval_cases g <;> interval_cases sb <;> rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem sinQP_spec {Ch Cl MH ONE sc cc : Binary32} {scs ccs : List Binary32} {lo hi : ℚ}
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
      ∀ m : ℤ, m ≠ 0 → δ ≤ |val y - m * Real.pi|)
    (hδE : δ ≤ 2 ^ ((bmin : ℤ) - 127))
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
    Fin32 (sinQPF (phHI lo bmin) (phMID lo bmin) Ch Cl MH ONE sc scs cc ccs x) ∧
      |val (sinQPF (phHI lo bmin) (phMID lo bmin) Ch Cl MH ONE sc scs cc ccs x) -
        Real.sin (val x)| ≤ ulp (Real.sin (val x)) := by
  have hπ := Real.pi_pos
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨hb0, hbx⟩ := ph_word hb1 x hx hE
  have hval := val_of_word x hx hb0
  obtain ⟨k, hk4, hρ⟩ := ph_reduce4 hlo hhi hb1 hrows x hx hbx
  unfold sinQPF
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
  -- the quadrant and the sign
  have hgq : G.toNat / 2 ^ 62 < 4 := by have := G.isLt; omega
  have hsgn : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by omega
  have hv1 : (G >>> 62).setWidth 32 = BitVec.ofNat 32 (G.toNat / 2 ^ 62) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
  have hv2 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x / 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  rw [hv1, hv2]
  have hq4 := quad_word _ _ hgq hsgn
  generalize hsb : ExecFloat.Binary.toNatBits x / 2 ^ 31 = sb at hq4 hsgn hv2 ⊢
  have hq4' : ((BitVec.ofNat 32 (G.toNat / 2 ^ 62) ^^^ (BitVec.ofNat 32 sb <<< 1)).toNat : ℤ) % 4 =
      (k + 2 * sb) % 4 := by rw [hq4]; omega
  -- `sin x = sin(ρ + (k + 2·sb)·π/2)`
  have hsin : Real.sin (val x) = Real.sin (ρ + ((k + 2 * sb : ℤ) : ℝ) * (Real.pi / 2)) := by
    have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> simp
    have hP : (0 : ℝ) < 2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
      positivity
    have hxa : |val x| = ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
      rw [hval, abs_mul, abs_mul, hs, one_mul, Nat.abs_cast, abs_of_pos hP]
    have hxs : val x = (if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then -1 else 1) * |val x| := by
      rw [hxa, hval]; ring
    rw [hxs, hsb, show |val x| = ρ + k * (Real.pi / 2) by rw [hρdef]; ring]
    interval_cases sb
    · simp only [zero_ne_one, ite_false, one_mul, Nat.cast_zero, mul_zero, add_zero]
    · simp only [ite_true, Nat.cast_one, mul_one, neg_one_mul]
      push_cast
      rw [show ρ + (k + 2) * (Real.pi / 2) = (ρ + k * (Real.pi / 2)) + Real.pi by ring,
        Real.sin_add_pi, Real.sin_neg]
  rw [hsin]
  refine quadKernel hMHf hONEf hMH hONE hsc hscs hsc1 hscs1 hslen hcc hccs hcc1 hccs1 hclen hh0
    hη0 (by norm_num) (by norm_num) (by norm_num) hlam hlamc hlam1 hmu hmuc hBh hBh1 hB01 hlm
    hlm1 htays htayc hrel habs habs2 hnum hhif hlof (by push_cast at hq4' ⊢; exact hq4') hρB0 hA hL' ?_
  -- `|hi| ≥ h0` for even quadrants: `ρ` is at least `δ` from zero
  intro hk2
  have hkev : k % 2 = 0 := by omega
  have hδρ : δ ≤ |ρ| := by
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    by_cases hm0 : m = 0
    · rw [hρdef, hm0]; simp only [mul_zero, Int.cast_zero, zero_mul, sub_zero, abs_abs]; linarith
    · have := hdist (ExecFloat.Binary.abs x) (abs_fin hx) (by rw [val_abs hx, abs_abs]; exact hE)
        m hm0
      rw [val_abs hx] at this
      rw [hρdef]; push_cast
      rwa [show |val x| - 2 * (m : ℝ) * (Real.pi / 2) = |val x| - m * Real.pi by ring]
  have t1 := abs_sub_abs_le_abs_sub ρ (val hi' + val lo')
  rw [abs_sub_comm ρ (val hi' + val lo')] at t1
  have t2 := abs_add_le (val hi') (val lo')
  have hhn : 0 ≤ |val hi'| := abs_nonneg _
  have : h0 * (1 + 1 / 2 ^ 43 + (1 / 2 ^ 24 + 1 / 2 ^ 43)) ≤
      |val hi'| * (1 + 1 / 2 ^ 43 + (1 / 2 ^ 24 + 1 / 2 ^ 43)) := by
    have e : |val hi'| * (1 + 1 / 2 ^ 43 + (1 / 2 ^ 24 + 1 / 2 ^ 43)) =
        |val hi'| + 1 / 2 ^ 43 * |val hi'| + (1 / 2 ^ 24 + 1 / 2 ^ 43) * |val hi'| := by ring
    rw [e]; linarith
  exact le_of_mul_le_mul_right this (by norm_num)

end Mathri.Sin
