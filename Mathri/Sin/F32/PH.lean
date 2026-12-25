/-
`sin` on binary32 for large `|x|`: Payne–Hanek reduction modulo π in 64-bit integer arithmetic.

A finite `x` of biased exponent `b ≥ 1` is `±m·2^(b-150)` with `m = 2^23 + frac`. A table entry
`T_b = HI·2^32 + MID` holds `Q_b mod 2^96`, where `Q_b` is an integer within 1 of `2^(b-55)/π`.
Then `m·2^(b-150)/π = m·Q_b/2^95 - m·θ/2^95` with `|θ| ≤ 1`, and only `m·T_b mod 2^96` matters
modulo 2:

    m  = (w & 0x7fffff) + 0x800000               -- u64
    b  = (w >> 23) & 0xff
    H  = m·HI[b] + ((m·MID[b]) >> 32)             -- the top 64 bits of m·T_b mod 2^96, truncated
    G  = H + 2^62
    k  = G >> 63                                  -- the parity of round(|x|/π)
    F  = (G & (2^63 - 1)) - 2^62                  -- (|x|/π - k)·2^63, signed, |F| ≤ 2^62
    fh = (float)F                                 -- one rounding
    r  = fma(fh, Ch, fh·Cl)                       -- Ch + Cl ≈ π·2^-63
    y  = K(r)
    return y with its sign flipped by (k xor sign(x))

`sinPH_spec` proves the relative error from the table check, the constants and the kernel, as
`sinCW_spec` does for Cody–Waite, and shares its kernel step (`kernel_finish`).
-/
module

public import Mathri.Sin.F32.CW
public import Mathri.F32.Cvt
public import Mathri.F32.PiDist

@[expose] public section

namespace Mathri.Sin

open Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The integer part -/

/-- The integer steps, on naturals: from `m` and the table words to the quotient bits above
`2^(j+1)` and the remainder `F`, for a rounding offset `2^j`. -/
theorem ph_int_gen (m HI MID j : ℕ) (hm : m < 2 ^ 24) (hMID : MID < 2 ^ 32) :
    let H := (m * HI % 2 ^ 64 + m * MID % 2 ^ 64 / 2 ^ 32) % 2 ^ 64
    let G := (H + 2 ^ j) % 2 ^ 64
    ∃ J : ℤ, ((m * (HI * 2 ^ 32 + MID) : ℕ) : ℤ) =
      ((G / 2 ^ (j + 1) : ℕ) * 2 ^ (j + 1) + ((G % 2 ^ (j + 1) : ℕ) - 2 ^ j : ℤ)) * 2 ^ 32 +
        ((m * MID % 2 ^ 32 : ℕ) : ℤ) + J * 2 ^ 96 := by
  intro H G
  have hB : m * MID < 2 ^ 56 := by
    calc m * MID < 2 ^ 24 * 2 ^ 32 := Nat.mul_lt_mul'' hm hMID
      _ = 2 ^ 56 := by norm_num
  have hB' : m * MID % 2 ^ 64 = m * MID := Nat.mod_eq_of_lt (hB.trans (by norm_num))
  have e : m * (HI * 2 ^ 32 + MID) = (m * HI) * 2 ^ 32 + m * MID := by ring
  rw [e]
  simp only [H, G, hB']
  generalize m * HI = A
  generalize m * MID = B
  -- quotient-remainder facts, each one `Nat.div_add_mod`
  have f1 := Nat.div_add_mod B (2 ^ 32)
  have f2 := Nat.div_add_mod A (2 ^ 64)
  have f3 := Nat.div_add_mod (A % 2 ^ 64 + B / 2 ^ 32) (2 ^ 64)
  have f4 := Nat.div_add_mod ((A % 2 ^ 64 + B / 2 ^ 32) % 2 ^ 64 + 2 ^ j) (2 ^ 64)
  have f5 := Nat.div_add_mod (((A % 2 ^ 64 + B / 2 ^ 32) % 2 ^ 64 + 2 ^ j) % 2 ^ 64) (2 ^ (j + 1))
  generalize ((A % 2 ^ 64 + B / 2 ^ 32) % 2 ^ 64 + 2 ^ j) % 2 ^ 64 = G at f4 f5 ⊢
  generalize (A % 2 ^ 64 + B / 2 ^ 32) % 2 ^ 64 = H at f3 f4
  refine ⟨(A / 2 ^ 64 + (A % 2 ^ 64 + B / 2 ^ 32) / 2 ^ 64 : ℕ) + ((H + 2 ^ j) / 2 ^ 64 : ℕ), ?_⟩
  have f1' : ((B : ℕ) : ℤ) = 2 ^ 32 * ((B / 2 ^ 32 : ℕ) : ℤ) + ((B % 2 ^ 32 : ℕ) : ℤ) := by
    exact_mod_cast f1.symm
  have f2' : ((A : ℕ) : ℤ) = 2 ^ 64 * ((A / 2 ^ 64 : ℕ) : ℤ) + ((A % 2 ^ 64 : ℕ) : ℤ) := by
    exact_mod_cast f2.symm
  have f3' : ((A % 2 ^ 64 : ℕ) : ℤ) + ((B / 2 ^ 32 : ℕ) : ℤ) =
      2 ^ 64 * (((A % 2 ^ 64 + B / 2 ^ 32) / 2 ^ 64 : ℕ) : ℤ) + (H : ℤ) := by
    exact_mod_cast f3.symm
  have f4' : (H : ℤ) + 2 ^ j = 2 ^ 64 * (((H + 2 ^ j) / 2 ^ 64 : ℕ) : ℤ) + (G : ℤ) := by
    exact_mod_cast f4.symm
  have f5' : (G : ℤ) = 2 ^ (j + 1) * ((G / 2 ^ (j + 1) : ℕ) : ℤ) + ((G % 2 ^ (j + 1) : ℕ) : ℤ) := by
    exact_mod_cast f5.symm
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination f1' + 2 ^ 32 * f2' + 2 ^ 32 * f3' + 2 ^ 32 * f4' + 2 ^ 32 * f5'

/-- `ph_int_gen` for the reduction modulo π (offset `2^62`). -/
private theorem ph_int (m HI MID : ℕ) (hm : m < 2 ^ 24) (hMID : MID < 2 ^ 32) :
    let H := (m * HI % 2 ^ 64 + m * MID % 2 ^ 64 / 2 ^ 32) % 2 ^ 64
    let G := (H + 2 ^ 62) % 2 ^ 64
    ∃ J : ℤ, ((m * (HI * 2 ^ 32 + MID) : ℕ) : ℤ) =
      ((G / 2 ^ 63 : ℕ) * 2 ^ 63 + ((G % 2 ^ 63 : ℕ) - 2 ^ 62 : ℤ)) * 2 ^ 32 +
        ((m * MID % 2 ^ 32 : ℕ) : ℤ) + J * 2 ^ 96 :=
  ph_int_gen m HI MID 62 hm hMID

/-! ## The program -/

/-- `y`, negated when the low bit of `v` is set. -/
def flipBy (y : Binary32) (v : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) ^^^ (v <<< 31)).toNat)

theorem flipBy_eq (y : Binary32) (v : BitVec 32) :
    flipBy y v = if v.toNat % 2 = 1 then -y else y := by
  unfold flipBy
  have hshift : v <<< 31 = if v.toNat % 2 = 1 then 0x80000000#32 else 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft]
    have := v.isLt
    split_ifs with h <;> simp <;> omega
  rw [hshift]
  split_ifs
  · exact ofNatBits_xor_sign y
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · exact ExecFloat.Binary.ofNatBits_toNatBits y
    · exact (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow

/-- The integer steps of the program, from the word `ux` of `x`: the quotient word `G` and the
fixed-point remainder `F` (as a 64-bit word). -/
def phG (HI MID : List (BitVec 64)) (ux : BitVec 32) : BitVec 64 :=
  let m : BitVec 64 := ((ux &&& 0x7fffff#32) + 0x800000#32).setWidth 64
  let b : BitVec 32 := (ux >>> 23) &&& 0xff#32
  m * HI.getD (b.toNat % HI.length) 0 + (m * MID.getD (b.toNat % MID.length) 0) >>> 32 +
    0x4000000000000000#64

/-- The remainder word: `(G mod 2^63) - 2^62`. -/
def phF (G : BitVec 64) : BitVec 64 := (G &&& 0x7fffffffffffffff#64) - 0x4000000000000000#64

/-- The program, as a function of its tables, its constants and its kernel. -/
def sinPHF (HI MID : List (BitVec 64)) (Ch Cl : Binary32) (K : Binary32 → Binary32)
    (x : Binary32) : Binary32 :=
  let ux : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let G := phG HI MID ux
  let fh := cvtF (phF G)
  flipBy (K (ExecFloat.Binary.fma fh Ch (fh * Cl))) ((G >>> 63).setWidth 32 ^^^ (ux >>> 31))

private theorem c62 : (0x4000000000000000#64).toNat = 2 ^ 62 := rfl
private theorem cmask63 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl

/-- The remainder word read as a signed integer. -/
theorem phF_toInt (G : BitVec 64) : (phF G).toInt = ((G.toNat % 2 ^ 63 : ℕ) : ℤ) - 2 ^ 62 := by
  unfold phF
  have hand : (G &&& 0x7fffffffffffffff#64).toNat = G.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, cmask63, Nat.and_two_pow_sub_one_eq_mod]
  generalize hg : G &&& 0x7fffffffffffffff#64 = g at hand
  have hlt : g.toNat < 2 ^ 63 := hand ▸ Nat.mod_lt _ (by norm_num)
  rw [← hand]
  -- `g - 2^62` as a signed integer
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, c62]
  generalize g.toNat = n at hlt ⊢
  by_cases h : n < 2 ^ 62
  · have e : (2 ^ 64 - 2 ^ 62 + n) % 2 ^ 64 = 2 ^ 64 - 2 ^ 62 + n :=
      Nat.mod_eq_of_lt (by omega)
    rw [e]; simp only [show ¬ 2 * (2 ^ 64 - 2 ^ 62 + n) < 2 ^ 64 by omega, ite_false]
    push_cast [Nat.sub_le_iff_le_add, show 2 ^ 62 ≤ 2 ^ 64 by norm_num]
    ring
  · have e : (2 ^ 64 - 2 ^ 62 + n) % 2 ^ 64 = n - 2 ^ 62 := by
      rw [show 2 ^ 64 - 2 ^ 62 + n = (n - 2 ^ 62) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e]; simp only [show 2 * (n - 2 ^ 62) < 2 ^ 64 by omega, ite_true]
    rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- The words of the program as naturals. -/
theorem phG_toNat (HI MID : List (BitVec 64)) (w : ℕ) (hw : w < 2 ^ 32) :
    (phG HI MID (BitVec.ofNat 32 w)).toNat =
      (((w % 2 ^ 23 + 2 ^ 23) * (HI.getD (w / 2 ^ 23 % 256 % HI.length) 0).toNat % 2 ^ 64 +
        (w % 2 ^ 23 + 2 ^ 23) * (MID.getD (w / 2 ^ 23 % 256 % MID.length) 0).toNat % 2 ^ 64 /
          2 ^ 32) % 2 ^ 64 + 2 ^ 62) % 2 ^ 64 := by
  have hw' : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have hm : (((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64).toNat =
      w % 2 ^ 23 + 2 ^ 23 := by
    have c1 : (0x7fffff#32).toNat = 2 ^ 23 - 1 := rfl
    have c2 : (0x800000#32).toNat = 2 ^ 23 := rfl
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_and, hw', c1, c2,
      Nat.and_two_pow_sub_one_eq_mod]
    have : w % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hb : ((BitVec.ofNat 32 w >>> 23) &&& 0xff#32).toNat = w / 2 ^ 23 % 256 := by
    have c3 : (0xff#32).toNat = 2 ^ 8 - 1 := rfl
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hw', c3, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  unfold phG
  simp only []
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, hm, hb, c62, Nat.shiftRight_eq_div_pow]

/-! ## The table of `1/π` -/

/-- `Q_b = ⌊2^(b-55)/lo⌋`, within 1 of `2^(b-55)/π` when `lo` is close enough to π (`phRowOK`). -/
def phQ (lo : ℚ) (b : ℕ) : ℤ := ⌊pow2Q ((b : ℤ) - 55) / lo⌋

/-- The window `Q_b mod 2^96`. -/
def phT (lo : ℚ) (b : ℕ) : ℕ := (phQ lo b % 2 ^ 96).toNat

/-- The tables: the high 64 and the low 32 bits of the window, for `bmin ≤ b ≤ 254`. -/
def phHI (lo : ℚ) (bmin : ℕ) : List (BitVec 64) :=
  (List.range 256).map fun b => if bmin ≤ b ∧ b ≤ 254 then BitVec.ofNat 64 (phT lo b / 2 ^ 32) else 0

def phMID (lo : ℚ) (bmin : ℕ) : List (BitVec 64) :=
  (List.range 256).map fun b => if bmin ≤ b ∧ b ≤ 254 then BitVec.ofNat 64 (phT lo b % 2 ^ 32) else 0

/-- `|Q_b - 2^(b-55)/π| ≤ 1`, given `lo < π < hi`. -/
def phRowOK (lo hi : ℚ) (b : ℕ) : Bool :=
  decide (0 ≤ phQ lo b + 1) && decide (phQ lo b ≤ 1 ∨ (phQ lo b - 1) * hi ≤ pow2Q ((b : ℤ) - 55)) &&
    decide (pow2Q ((b : ℤ) - 55) ≤ (phQ lo b + 1) * lo)

theorem phQ_near {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi) {b : ℕ}
    (h : phRowOK lo hi b = true) :
    |(phQ lo b : ℝ) - 2 ^ ((b : ℤ) - 55) / Real.pi| ≤ 1 := by
  simp only [phRowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hπ := Real.pi_pos
  have hs : (0 : ℝ) < 2 ^ ((b : ℤ) - 55) := by positivity
  have h2' : (2 : ℝ) ^ ((b : ℤ) - 55) ≤ ((phQ lo b : ℝ) + 1) * lo := by
    have : ((pow2Q ((b : ℤ) - 55) : ℚ) : ℝ) ≤ (((phQ lo b + 1) * lo : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at this; rwa [pow2Q_cast] at this
  have hq1 : (0 : ℝ) ≤ (phQ lo b : ℝ) + 1 := by exact_mod_cast h0
  rw [abs_le]; constructor
  · -- `2^s/π ≤ Q + 1`
    rw [neg_le_sub_iff_le_add, div_le_iff₀ hπ]
    calc (2 : ℝ) ^ ((b : ℤ) - 55) ≤ ((phQ lo b : ℝ) + 1) * lo := h2'
      _ ≤ ((phQ lo b : ℝ) + 1) * Real.pi := mul_le_mul_of_nonneg_left hlo.le hq1
      _ = _ := by ring
  · -- `Q - 1 ≤ 2^s/π`
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hπ]
    rcases h1 with h1 | h1
    · have : (phQ lo b : ℝ) ≤ 1 := by exact_mod_cast h1
      nlinarith
    · have h1' : ((phQ lo b : ℝ) - 1) * hi ≤ 2 ^ ((b : ℤ) - 55) := by
        have : (((phQ lo b - 1) * hi : ℚ) : ℝ) ≤ ((pow2Q ((b : ℤ) - 55) : ℚ) : ℝ) := by
          exact_mod_cast h1
        push_cast at this; rwa [pow2Q_cast] at this
      rcases le_or_gt ((phQ lo b : ℝ) - 1) 0 with hq | hq
      · nlinarith
      · nlinarith

theorem phHI_get (lo : ℚ) (bmin b : ℕ) (hb : b < 256) (h1 : bmin ≤ b) (h2 : b ≤ 254) :
    ((phHI lo bmin).getD (b % (phHI lo bmin).length) 0).toNat = phT lo b / 2 ^ 32 := by
  have hT : phT lo b < 2 ^ 96 := by
    unfold phT
    have := Int.emod_lt_of_pos (phQ lo b) (by norm_num : (0 : ℤ) < 2 ^ 96)
    have := Int.emod_nonneg (phQ lo b) (by norm_num : (2 : ℤ) ^ 96 ≠ 0)
    omega
  simp only [phHI, List.length_map, List.length_range, Nat.mod_eq_of_lt hb]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
  simp only [Option.map_some, Option.getD_some, h1, h2, and_self, ite_true, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem phMID_get (lo : ℚ) (bmin b : ℕ) (hb : b < 256) (h1 : bmin ≤ b) (h2 : b ≤ 254) :
    ((phMID lo bmin).getD (b % (phMID lo bmin).length) 0).toNat = phT lo b % 2 ^ 32 := by
  simp only [phMID, List.length_map, List.length_range, Nat.mod_eq_of_lt hb]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
  simp only [Option.map_some, Option.getD_some, h1, h2, and_self, ite_true, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))

/-! ## The reduction -/

/-- The integer program reduces `|x|` modulo π: `|x| - kπ = π·F·2^-63` up to `π·(2^32+2^24)·2^-95`,
with `k` of the parity of the top bit of `G`. -/
private theorem ph_reduce {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi) {bmin : ℕ}
    (hb1 : 1 ≤ bmin) (hrows : ∀ b, bmin ≤ b → b ≤ 254 → phRowOK lo hi b = true)
    (x : Binary32) (hx : Fin32 x) (hbx : bmin ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256) :
    ∃ k : ℤ, k % 2 = (((phG (phHI lo bmin) (phMID lo bmin)
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).toNat / 2 ^ 63 : ℕ) : ℤ) % 2 ∧
      |(|val x| - k * Real.pi) - Real.pi * ((phF (phG (phHI lo bmin) (phMID lo bmin)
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
  have hG := phG_toNat (phHI lo bmin) (phMID lo bmin) w hw
  rw [hb, phHI_get lo bmin b hb256 hbx hb254, phMID_get lo bmin b hb256 hbx hb254] at hG
  generalize phG (phHI lo bmin) (phMID lo bmin) (BitVec.ofNat 32 w) = Gw at hG ⊢
  rw [phF_toInt, hG]
  set mN := w % 2 ^ 23 + 2 ^ 23 with hmN
  have hm24 : mN < 2 ^ 24 := by omega
  set T := phT lo b with hT
  obtain ⟨J, hJ⟩ := ph_int mN (T / 2 ^ 32) (T % 2 ^ 32) hm24 (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod' T (2 ^ 32)] at hJ
  generalize ((mN * (T / 2 ^ 32) % 2 ^ 64 + mN * (T % 2 ^ 32) % 2 ^ 64 / 2 ^ 32) % 2 ^ 64 +
    2 ^ 62) % 2 ^ 64 = G at hJ ⊢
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
  have key : ((mN : ℤ) : ℝ) * Q = ((((G / 2 ^ 63 : ℕ) : ℤ) * 2 ^ 63 +
      (((G % 2 ^ 63 : ℕ) : ℤ) - 2 ^ 62)) * 2 ^ 32 + ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℤ) +
      (J + mN * z) * 2 ^ 96 : ℤ) := by
    have : (mN : ℤ) * Q = (((mN * T : ℕ) : ℤ)) + mN * z * 2 ^ 96 := by
      push_cast; rw [hTQ]; linear_combination (-(mN : ℤ)) * hQz
    rw [← Int.cast_mul, this, hJ]; push_cast; ring
  have hε0 : (0 : ℝ) ≤ ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε1 : ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℝ) < 2 ^ 32 := by
    exact_mod_cast Nat.mod_lt _ (by norm_num)
  have hmR : (0 : ℝ) ≤ mN := Nat.cast_nonneg _
  have hm24R : (mN : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm24.le
  generalize G / 2 ^ 63 = par at key ⊢
  generalize G % 2 ^ 63 = gl at key ⊢
  generalize mN * (T % 2 ^ 32) % 2 ^ 32 = εn at key hε0 hε1
  have e : |val x| - ((par : ℤ) + 2 * (J + mN * z) : ℤ) * Real.pi -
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

/-! ## The floating-point steps -/

/-- `fh = RN(F)`, `r = fma(fh, Ch, fh·Cl)` against `ρ ≈ π·F·2^-63`: relative error `εred`. -/
theorem ph_float {Ch Cl fh : Binary32} {ch cl γ c0 CL κ δ εred : ℝ} (Fi : ℤ)
    (hChf : Fin32 Ch) (hClf : Fin32 Cl) (hCh : val Ch = ch) (hCl : val Cl = cl)
    (hfhf : Fin32 fh) (hfh : val fh = Model.roundAt fmt (Fi : ℝ)) (hF : |(Fi : ℝ)| ≤ 2 ^ 62)
    (hch : |ch| ≤ 1) (hclb : |cl| ≤ CL) (hCL1 : CL ≤ 1)
    (hγ : |ch + cl - Real.pi / 2 ^ 63| ≤ γ)
    (hc0 : 0 < c0) (hc0π : c0 ≤ Real.pi / 2 ^ 63)
    {ρ : ℝ} (hρ : |ρ - Real.pi * (Fi / 2 ^ 63)| ≤ κ) (hδ : 0 < δ) (hδρ : δ ≤ |ρ|)
    (hεred : ((1 + u) ^ 2 * (γ + u * CL) / c0 + u * (2 + u)) +
      (κ * ((1 + u) ^ 2 * (γ + u * CL) / c0 + u * (2 + u)) +
        ((1 + u) * (η * (γ + u * CL) + 2 * η) + η + κ)) / δ ≤ εred) :
    Fin32 (ExecFloat.Binary.fma fh Ch (fh * Cl)) ∧
      |val (ExecFloat.Binary.fma fh Ch (fh * Cl)) - ρ| ≤ εred * |ρ| := by
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hu1 : u ≤ 1 := by rw [u_eq]; norm_num
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hη1 : η ≤ 1 := by rw [η_eq]; norm_num
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans hγ
  have hCL0 : 0 ≤ CL := (abs_nonneg _).trans hclb
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans hρ
  have hπ := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c, c = Real.pi / 2 ^ 63 := ⟨_, rfl⟩
  rw [← hc] at hγ hc0π
  have hc0' : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]; linarith [Real.pi_lt_four]
  set a := |(Fi : ℝ)| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  -- `fh`
  have e1 : |val fh - Fi| ≤ u * a + η := by
    rw [hfh]; exact (Model.abs_roundAt_sub_le fmt _).trans (halfUlp_le _)
  have hfa : |val fh| ≤ (1 + u) * a + η := by
    have := abs_sub_abs_le_abs_sub (val fh) Fi; linarith
  have hfa' : |val fh| ≤ 2 ^ 64 := by
    have : (1 + u) * a ≤ 2 * 2 ^ 62 := mul_le_mul (by linarith) hF ha0 (by norm_num)
    linarith
  -- `p = fh·Cl`
  have hpf : Fin32 (fh * Cl) := mul_fin hfhf hClf (by
    rw [abs_mul, hCl]
    have := mul_le_mul hfa' (hclb.trans hCL1) (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num))
  have e2 := mul_err hpf
  rw [hCl] at e2
  have e2' : |val (fh * Cl) - val fh * cl| ≤ u * CL * |val fh| + η := by
    refine e2.trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hclb (abs_nonneg (val fh))
    nlinarith only [this, hu0]
  generalize fh * Cl = p at hpf e2' ⊢
  -- `r = fma(fh, Ch, p)`
  have hv : |val fh * ch + val p| ≤ 2 ^ 67 := by
    have h1 : |val fh * ch| ≤ 2 ^ 64 := by
      rw [abs_mul]; nlinarith only [hfa', hch, abs_nonneg (val fh), abs_nonneg ch]
    have h2 : |val p| ≤ 2 ^ 64 + 2 ^ 64 + 1 := by
      have h3 : |val fh * cl| ≤ 2 ^ 64 := by
        rw [abs_mul]
        nlinarith only [hfa', hclb, hCL1, abs_nonneg (val fh), abs_nonneg cl]
      have h4 : u * CL * |val fh| ≤ 2 ^ 64 := by
        have : u * CL ≤ 1 := by nlinarith only [hu0, hu1, hCL0, hCL1]
        nlinarith only [this, hfa', abs_nonneg (val fh), mul_nonneg hu0 hCL0]
      have := abs_sub_abs_le_abs_sub (val p) (val fh * cl)
      linarith only [this, e2', h3, h4, hη1]
    have := abs_add_le (val fh * ch) (val p)
    linarith only [this, h1, h2]
  have hrf : Fin32 (ExecFloat.Binary.fma fh Ch p) := fma_fin hfhf hChf hpf (by
    rw [hCh, two_127]; linarith only [hv])
  have e3 := fma_err hrf
  rw [hCh] at e3
  refine ⟨hrf, ?_⟩
  generalize ExecFloat.Binary.fma fh Ch p = r at hrf e3 ⊢
  -- against `ρ0 = c·F`
  set ρ0 := Real.pi * (Fi / 2 ^ 63) with hρ0
  have hρ0a : |ρ0| = c * a := by
    rw [hρ0, ha, abs_mul, abs_div, abs_of_pos hπ, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 63), hc]
    ring
  set W := ((1 + u) * a + η) * (γ + u * CL) + η + c * u * a + η with hW
  have hvρ0 : |val fh * ch + val p - ρ0| ≤ W := by
    have e : val fh * ch + val p - ρ0 =
        val fh * (ch + cl - c) + (val p - val fh * cl) + c * (val fh - Fi) := by
      rw [hρ0, hc]; ring
    rw [e]
    have h1 : |val fh * (ch + cl - c)| ≤ ((1 + u) * a + η) * γ := by
      rw [abs_mul]; exact mul_le_mul hfa hγ (abs_nonneg _) (by positivity)
    have h2 : u * CL * |val fh| ≤ ((1 + u) * a + η) * (u * CL) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfa (mul_nonneg hu0 hCL0)
    have h3 : |c * (val fh - Fi)| ≤ c * u * a + η := by
      have hcabs : |c| = c := abs_of_pos hc0'
      rw [abs_mul, hcabs]
      have : c * η ≤ η := mul_le_of_le_one_left hη0 hc1
      nlinarith only [this, mul_le_mul_of_nonneg_left e1 hc0'.le]
    have := abs_add_le (val fh * (ch + cl - c) + (val p - val fh * cl)) (c * (val fh - Fi))
    have := abs_add_le (val fh * (ch + cl - c)) (val p - val fh * cl)
    rw [hW]; nlinarith only [this, h1, h2, h3, e2',
      abs_add_le (val fh * (ch + cl - c) + (val p - val fh * cl)) (c * (val fh - Fi))]
  have hrρ : |val r - ρ| ≤ (1 + u) * W + u * (c * a) + η + κ := by
    have hvabs : |val fh * ch + val p| ≤ c * a + W := by
      have := abs_sub_abs_le_abs_sub (val fh * ch + val p) ρ0; linarith
    have h1 : |val r - ρ0| ≤ (1 + u) * W + u * (c * a) + η := by
      have := abs_sub_le (val r) (val fh * ch + val p) ρ0
      have := mul_le_mul_of_nonneg_left hvabs hu0
      nlinarith only [this, e3, hvρ0, abs_sub_le (val r) (val fh * ch + val p) ρ0]
    have := abs_sub_le (val r) ρ0 ρ
    rw [abs_sub_comm ρ0 ρ] at this
    linarith
  -- relative to `|ρ|`
  set A := (1 + u) ^ 2 * (γ + u * CL) / c0 + u * (2 + u) with hA
  set C := (1 + u) * (η * (γ + u * CL) + 2 * η) + η + κ with hC
  have hca : c * a ≤ |ρ| + κ := by
    have := abs_sub_abs_le_abs_sub ρ0 ρ; rw [abs_sub_comm] at this; linarith
  have hA0 : 0 ≤ A := by positivity
  have hsum : (1 + u) * W + u * (c * a) + η + κ ≤ (|ρ| + κ) * A + C := by
    have e : (1 + u) * W + u * (c * a) + η + κ =
        a * ((1 + u) ^ 2 * (γ + u * CL)) + (c * a) * (u * (2 + u)) + C := by
      rw [hW, hC]; ring
    have e2 : (|ρ| + κ) * A = (|ρ| + κ) * ((1 + u) ^ 2 * (γ + u * CL) / c0) +
        (|ρ| + κ) * (u * (2 + u)) := by rw [hA]; ring
    rw [e, e2]
    have hg0 : 0 ≤ (1 + u) ^ 2 * (γ + u * CL) := by positivity
    have h1 : a * ((1 + u) ^ 2 * (γ + u * CL)) ≤ (|ρ| + κ) * ((1 + u) ^ 2 * (γ + u * CL) / c0) := by
      rw [mul_div_assoc', le_div_iff₀ hc0]
      have : c0 * a ≤ |ρ| + κ := (mul_le_mul_of_nonneg_right hc0π ha0).trans hca
      nlinarith only [this, hg0]
    have h2 := mul_le_mul_of_nonneg_right hca (by positivity : (0 : ℝ) ≤ u * (2 + u))
    exact add_le_add_left (add_le_add h1 h2) C |>.trans_eq' rfl |>.trans_eq (by ring)
  have hfin : (|ρ| + κ) * A + C ≤ εred * |ρ| := by
    have h1 : κ * A + C ≤ (κ * A + C) / δ * |ρ| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left hδρ (by positivity)
    have h2 : (A + (κ * A + C) / δ) * |ρ| ≤ εred * |ρ| :=
      mul_le_mul_of_nonneg_right hεred (abs_nonneg _)
    nlinarith only [h1, h2]
  linarith only [hrρ, hsum, hfin]

/-! ## The whole path -/

private theorem xor_low_bit (a b : BitVec 32) (ha : a.toNat < 2) (hb : b.toNat < 2) :
    (a ^^^ b).toNat % 2 = (a.toNat + b.toNat) % 2 := by
  rw [BitVec.toNat_xor]
  interval_cases h1 : a.toNat <;> interval_cases h2 : b.toNat <;> rfl

set_option maxRecDepth 8000 in
/-- Above `2^(bmin-127)` the exponent field is nonzero and at least `bmin`. -/
theorem ph_word {bmin : ℕ} (hb1 : 1 ≤ bmin) (x : Binary32) (hx : Fin32 x)
    (hE : (2 : ℝ) ^ ((bmin : ℤ) - 127) ≤ |val x|) :
    ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 ∧
      bmin ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 := by
  have hb0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
    have hbits : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
    have he0 : m.expField = 0 := (fields_of_word m).2.1.trans (hbits ▸ h0)
    have h1 := model_abs_toReal_lt_of_expField_eq_zero m he0
    have hv : val x = m.toReal := by rw [← hm]; rfl
    have h2 : |val x| < 2 ^ (-126 : ℤ) := hv ▸ h1
    have : (2 : ℝ) ^ ((bmin : ℤ) - 127) ≥ 2 ^ (-126 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hval := val_of_word x hx hb0
  have hbx : bmin ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 := by
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hax : |val x| < 2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 126) := by
      rw [hval, abs_mul, abs_mul]
      have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
        split_ifs <;> simp
      have hm : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
        have : ExecFloat.Binary.toNatBits x % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
        exact_mod_cast (by omega : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 < 2 ^ 24)
      rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity),
        show (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 126) =
          24 + (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) by ring,
        zpow_add₀ two_ne_zero]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) (by positivity)
    have : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 126) ≤
        2 ^ ((bmin : ℤ) - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  exact ⟨hb0, hbx⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem sinPH_spec {Ch Cl : Binary32} {K : Binary32 → Binary32} {lo hi : ℚ} {bmin : ℕ}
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
      ∀ k : ℤ, k ≠ 0 → δ ≤ |val y - k * Real.pi|)
    (hδ : 0 < δ) (hδE : δ ≤ 2 ^ ((bmin : ℤ) - 127))
    (hεred : ((1 + u) ^ 2 * (γ + u * CL) / c0 + u * (2 + u)) +
      (κ * ((1 + u) ^ 2 * (γ + u * CL) / c0 + u * (2 + u)) +
        ((1 + u) * (η * (γ + u * CL) + 2 * η) + η + κ)) / δ ≤ εred)
    (hB0 : Real.pi / 2 + κ ≤ B0)
    (hrlo : rlo ≤ δ * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hL : ∀ t ∈ Set.Icc 0 (B0 ^ 2), Lmin ≤ sinL t) (hLmin : 0 < Lmin) (hεk : 0 ≤ εk)
    (hmain : εk + (1 + εk) * εred / Lmin ≤ ε)
    (x : Binary32) (hx : Fin32 x) (hE : (2 : ℝ) ^ ((bmin : ℤ) - 127) ≤ |val x|) :
    Fin32 (sinPHF (phHI lo bmin) (phMID lo bmin) Ch Cl K x) ∧
      |val (sinPHF (phHI lo bmin) (phMID lo bmin) Ch Cl K x) - Real.sin (val x)| ≤
        ε * |Real.sin (val x)| := by
  have hπ := Real.pi_pos
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  -- the exponent field is at least `bmin`
  obtain ⟨hb0, hbx⟩ := ph_word hb1 x hx hE
  have hval := val_of_word x hx hb0
  -- the reduction
  obtain ⟨k, hkpar, hρ⟩ := ph_reduce hlo hhi hb1 hrows x hx hbx
  unfold sinPHF
  simp only []
  generalize hG : phG (phHI lo bmin) (phMID lo bmin)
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
  set ρ := |val x| - k * Real.pi with hρdef
  have hρκ : |ρ - Real.pi * ((phF G).toInt / 2 ^ 63)| ≤ κ := hρ.trans hκ
  have hδρ : δ ≤ |ρ| := by
    by_cases hk0 : k = 0
    · rw [hρdef, hk0]; simp only [Int.cast_zero, zero_mul, sub_zero, abs_abs]; linarith
    · have := hdist (ExecFloat.Binary.abs x) (abs_fin hx) (by rw [val_abs hx, abs_abs]; exact hE) k hk0
      rw [val_abs hx] at this; exact this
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
  -- the sign
  have hpar : G.toNat / 2 ^ 63 < 2 := by have := G.isLt; omega
  have hsgn : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by omega
  have hv1 : ((G >>> 63).setWidth 32).toNat = G.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
  have hv2 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31).toNat =
      ExecFloat.Binary.toNatBits x / 2 ^ 31 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftRight_eq_div_pow]
  rw [flipBy_eq, xor_low_bit _ _ (by omega) (by omega), hv1, hv2]
  have hsin : Real.sin (val x) = (if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then -1 else 1) *
      ((-1) ^ k * Real.sin ρ) := by
    have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> simp
    have hP : (0 : ℝ) < 2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
      positivity
    have hxa : |val x| = ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
      rw [hval, abs_mul, abs_mul, hs, one_mul, Nat.abs_cast, abs_of_pos hP]
    have hxs : val x = (if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then -1 else 1) * |val x| := by
      rw [hxa, hval]; ring
    rw [hxs, show |val x| = ρ + k * Real.pi by rw [hρdef]; ring]
    split_ifs
    · rw [neg_one_mul, Real.sin_neg, Real.sin_add_int_mul_pi]; ring
    · rw [one_mul, Real.sin_add_int_mul_pi]; ring
  rw [hsin]
  have hk2 : (-1 : ℝ) ^ k = if G.toNat / 2 ^ 63 = 1 then -1 else 1 := by
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · rw [Even.neg_one_zpow (Int.even_iff.2 h)]
      have : ¬ G.toNat / 2 ^ 63 = 1 := by omega
      simp only [this, ite_false]
    · rw [Odd.neg_one_zpow (Int.odd_iff.2 h)]
      have : G.toNat / 2 ^ 63 = 1 := by omega
      simp only [this, ite_true]
  rw [hk2]
  generalize G.toNat / 2 ^ 63 = pb at hpar ⊢
  generalize ExecFloat.Binary.toNatBits x / 2 ^ 31 = sb at hsgn ⊢
  interval_cases pb <;> interval_cases sb <;> simp only [Nat.reduceAdd, Nat.reduceMod,
    Nat.zero_mod, zero_add, Nat.one_mod, ite_true, ite_false, zero_ne_one,
    one_mul, neg_mul, neg_neg, mul_neg] <;>
    first
    | exact ⟨hyf, hy⟩
    | refine ⟨neg_fin hyf, ?_⟩
      rw [val_neg hyf, show -val y - -Real.sin ρ = -(val y - Real.sin ρ) by ring, abs_neg,
        abs_neg]
      exact hy

/-! ## The MathriIR term -/

/-- `G` from the word `ux` (variable 0). -/
def phGIR {Γ : List Ty} (HI MID : List (BitVec 64)) : Exp (.u32 :: Γ) .u64 :=
  .note (.rem "Top 64 bits of m * T_b mod 2^96 (T_b: table bits of 2^(b-55)/pi), plus 2^62.") <|
  .let_ "m" (.zext (.iadd (.and (v# 0) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 1) 23) (.word 0xff#32))
  (.iadd (.iadd (.imul (v# 1) (.table "" HI (v# 0)))
      (.shr (.imul (v# 1) (.table "" MID (v# 0))) 32))
    (.word 0x4000000000000000#64)))

/-- The Payne–Hanek path on `x` (variable 0). -/
def sinPHIR (HI MID : List (BitVec 64)) (wCh wCl c : Nat) (cs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem "\nPayne-Hanek: |x|/pi = k + f mod 2, |f| <= 1/2; then sin of pi*f.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "G" (phGIR HI MID)
  (.note (.rem "Bit 63 of G is the parity of k; the other bits give f * 2^63, offset by 2^62.") <|
  .let_ "fh" (.cvt (.isub (.and (v# 0) (.word 0x7fffffffffffffff#64))
      (.word 0x4000000000000000#64)))
  (.note (.rem "r = pi*f, Ch + Cl = pi * 2^-63.") <|
  .let_ "r" (.fma (v# 0) (.f32 wCh) (.mul (v# 0) (.f32 wCl)))
  (.note (.rem "Negate when k is odd, and once more for negative x.") <|
  .let_ "y" (oddPolyIR c cs)
    (.ofBits (.xor (.bits (v# 0))
      (.shl (.xor (.trunc (.shr (v# 3) 63))
        (.shr (v# 4) 31)) 31)))))))

theorem phGIR_eval {Γ : List Ty} (pool : Nat → Binary32) (HI MID : List (BitVec 64))
    (ux : BitVec 32) (ρ : Env Γ) :
    (phGIR HI MID).evalP pool (.cons ux ρ) = phG HI MID ux := by
  simp only [phGIR, Exp.evalP, Env.get, phG]

theorem sinPHIR_eval (pool : Nat → Binary32) (HI MID : List (BitVec 64)) (wCh wCl c : Nat)
    (cs : List Nat) (x : Binary32) :
    (sinPHIR HI MID wCh wCl c cs).evalP pool (.cons x .nil) =
      sinPHF HI MID (pool wCh) (pool wCl) (oddPolyF (pool c) (cs.map pool)) x := by
  simp only [sinPHIR, Exp.evalP, Env.get, phGIR_eval, oddPolyIR_eval, sinPHF, flipBy, phF]
  rfl

end Mathri.Sin
