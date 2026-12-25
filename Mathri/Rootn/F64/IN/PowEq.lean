/-
The exact check of the interval (and correctly rounded) accurate paths of `rootn` and `compoundn`:
is `B^n = G` exactly, for a positive binary64 `B` (its word `bw`), an `int64_t` `n ≠ 0` and
`G = gM·2^gE` (`0 < gM < 2^55`)? (`powEqM`, its word program `gPowEq`, its MathriIR `powEqIR`,
printed as the C function `pow_eq`.)

With the odd parts `B = Zb·2^fb`, `G = Mg·2^eg` (`v2`, the trailing zeros, by a de Bruijn table):

    n·fb = eg                         (in words; exact for |n| ≤ 2099, and false otherwise
                                      unless fb = 0)
    Zb = Mg = 1, or n > 0, n ≤ 34 and Zb^n = Mg (`powSat`: square and multiply on 6 bits of `n`,
                                      saturated at 2^55, each product in 2×2 limbs)

`powEqM_spec`: `powEqM = true ↔ B^n = G`. Both `rootn_in` (`z^n = |x|`) and `compoundn`
(`X^n` or `x^n` against a midpoint or a binary64) use it.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathlib.Data.Nat.Factorization.Basic
public import Mathri.IR.LinInline
public import Mathri.IR.LinMul
public import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats

/-! ## The model -/

/-- The trailing zeros of `m < 2^63`, `m > 0`. -/
def v2 (m : ℕ) : ℕ := ((List.range 63).filter (fun i => m % 2 ^ (i + 1) = 0)).length

/-- The odd part of `m`. -/
def oddP (m : ℕ) : ℕ := m / 2 ^ v2 m

/-- `B`'s integer significand from its word. -/
def peM (bw : ℕ) : ℕ := bw % 2 ^ 52 + (if bw / 2 ^ 52 % 2048 = 0 then 0 else 2 ^ 52)

/-- `B`'s exponent: `B = peM·2^peE`. -/
def peE (bw : ℕ) : ℤ := (max (bw / 2 ^ 52 % 2048) 1 : ℕ) - 1075

/-- `z^n` saturated at `2^55`. -/
def powSat (z n : ℕ) : ℕ := min (z ^ n) (2 ^ 55)

/-- **The exact check**: `(peM·2^peE)^n = gM·2^gE`, on odd parts. -/
def powEqM (bw : ℕ) (n : ℤ) (gM : ℕ) (gE : ℤ) : Bool :=
  let Zb := oddP (peM bw)
  let fb := peE bw + v2 (peM bw)
  let Mg := oddP gM
  let eg := gE + v2 gM
  decide (n * fb = eg) &&
    (decide (Zb = 1 ∧ Mg = 1) || (decide (0 < n) && decide (n ≤ 34) && decide
        (powSat Zb n.toNat = Mg)))

/-! ## The model is exact -/

private theorem v2_eq {m : ℕ} (hm : m ≠ 0) (hlt : m < 2 ^ 63) :
    v2 m = m.factorization 2 ∧ m.factorization 2 < 63 := by
  have hv : m.factorization 2 < 63 := by
    have h1 : 2 ^ m.factorization 2 ≤ m :=
      Nat.ordProj_le 2 hm
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 (lt_of_le_of_lt h1 hlt)
  refine ⟨?_, hv⟩
  unfold v2
  have hf : (List.range 63).filter (fun i => m % 2 ^ (i + 1) = 0) =
      (List.range 63).filter (fun i => decide (i < m.factorization 2)) := by
    refine List.filter_congr fun i _ => ?_
    have : m % 2 ^ (i + 1) = 0 ↔ i < m.factorization 2 := by
      rw [← Nat.dvd_iff_mod_eq_zero, Nat.prime_two.pow_dvd_iff_le_factorization hm]; omega
    simp [this]
  rw [hf]
  have h : ∀ k, k ≤ 63 → (List.range 63).filter (fun i => decide (i < k)) = List.range k := by
    intro k hk
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    rw [hj, List.range_add, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2]
    · simp
    · intro a ha
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      simp
    · intro a ha
      simpa using ha
  rw [h _ hv.le, List.length_range]

/-- The odd part and the trailing zeros. -/
theorem oddP_spec {m : ℕ} (hm : m ≠ 0) (hlt : m < 2 ^ 63) :
    oddP m * 2 ^ v2 m = m ∧ Odd (oddP m) ∧ v2 m < 63 := by
  obtain ⟨h, hv⟩ := v2_eq hm hlt
  have hd : 2 ^ v2 m ∣ m := by rw [h]; exact Nat.ordProj_dvd m 2
  have h1 : oddP m * 2 ^ v2 m = m := Nat.div_mul_cancel hd
  refine ⟨h1, ?_, h ▸ hv⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  unfold oddP
  rw [h]
  exact Nat.not_dvd_ordCompl Nat.prime_two hm

private theorem odd_zpow_aux {a b : ℕ} {i j : ℤ} (hij : i ≤ j) (ha : Odd a)
    (h : (a : ℝ) * (2 : ℝ) ^ i = b * (2 : ℝ) ^ j) : a = b ∧ i = j := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + k := ⟨(j - i).toNat, by omega⟩
  have h2 : (a : ℝ) = (b * 2 ^ k : ℕ) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast] at h
    push_cast
    have h0 : (0 : ℝ) < (2 : ℝ) ^ i := zpow_pos (by norm_num) _
    exact mul_right_cancel₀ h0.ne' (h.trans (by ring))
  have h3 : a = b * 2 ^ k := by exact_mod_cast h2
  cases k with
  | zero => simp_all
  | succ k =>
      exfalso
      have : Even a :=
        h3 ▸ (Even.pow_of_ne_zero (even_two : Even (2 : ℕ)) (Nat.succ_ne_zero k)).mul_left b
      exact Nat.not_even_iff_odd.2 ha this

/-- An odd number times a power of two determines both. -/
private theorem odd_zpow {a b : ℕ} {i j : ℤ} (ha : Odd a) (hb : Odd b) :
    (a : ℝ) * (2 : ℝ) ^ i = b * (2 : ℝ) ^ j ↔ a = b ∧ i = j := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  rcases le_total i j with hij | hij
  · exact odd_zpow_aux hij ha h
  · obtain ⟨h1, h2⟩ := odd_zpow_aux hij hb h.symm
    exact ⟨h1.symm, h2.symm⟩

/-- A positive finite binary64 is `peM·2^peE`. -/
theorem val_pe {B : Binary64} (hB : Fin64 B) (hpos : 0 < val B) :
    val B = (peM (ExecFloat.Binary.toNatBits B) : ℝ) *
        (2 : ℝ) ^ peE (ExecFloat.Binary.toNatBits B) ∧
      peM (ExecFloat.Binary.toNatBits B) ≠ 0 ∧ peM (ExecFloat.Binary.toNatBits B) < 2 ^ 63 := by
  have hw := toNatBits_lt64 B
  have hlt : peM (ExecFloat.Binary.toNatBits B) < 2 ^ 63 := by
    unfold peM; split_ifs <;> omega
  have key : val B = (if ExecFloat.Binary.toNatBits B / 2 ^ 63 = 1 then -1 else 1) *
      (peM (ExecFloat.Binary.toNatBits B) : ℝ) *
      (2 : ℝ) ^ peE (ExecFloat.Binary.toNatBits B) := by
    unfold peM peE
    by_cases h : ExecFloat.Binary.toNatBits B / 2 ^ 52 % 2048 = 0
    · rw [val_of_word_sub B h, h]
      norm_num
    · rw [val_of_word B hB h, ite_eq_right h, max_eq_left (by omega : 1 ≤ _), Nat.add_comm (2 ^ 52)]
  have h0 : (0 : ℝ) ≤ (peM (ExecFloat.Binary.toNatBits B) : ℝ) *
      (2 : ℝ) ^ peE (ExecFloat.Binary.toNatBits B) :=
    mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _)
  have hs : ¬ ExecFloat.Binary.toNatBits B / 2 ^ 63 = 1 := by
    intro hs
    rw [ite_eq_left hs] at key
    linarith only [key, hpos, h0]
  rw [ite_eq_right hs, one_mul] at key
  refine ⟨key, ?_, hlt⟩
  intro hm
  rw [key, hm, Nat.cast_zero, zero_mul] at hpos
  exact lt_irrefl _ hpos

/-- The exact equation on odd parts. -/
private theorem pow_eq_iff {Zb Mg : ℕ} {fb eg n : ℤ} (hZ : Odd Zb) (hM : Odd Mg) (hn : n ≠ 0) :
    ((Zb : ℝ) * (2 : ℝ) ^ fb) ^ n = (Mg : ℝ) * (2 : ℝ) ^ eg ↔
      n * fb = eg ∧ (if 0 < n then Zb ^ n.toNat = Mg else Zb = 1 ∧ Mg = 1) := by
  have e2 : ((2 : ℝ) ^ fb) ^ n = (2 : ℝ) ^ (n * fb) := by rw [← zpow_mul, mul_comm]
  rw [mul_zpow, e2]
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    rw [zpow_natCast, Int.toNat_natCast, ← Nat.cast_pow, odd_zpow hZ.pow hM, and_comm]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hZk : ((Zb : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hZ.pos.ne')
    rw [zpow_neg, zpow_natCast, inv_mul_eq_iff_eq_mul₀ hZk, ← mul_assoc, ← Nat.cast_pow,
      ← Nat.cast_mul]
    have h1 := odd_zpow (i := -(k : ℤ) * fb) (j := eg) odd_one (hZ.pow.mul hM : Odd (Zb ^ k * Mg))
    rw [Nat.cast_one, one_mul] at h1
    rw [h1, and_comm, eq_comm (a := 1), mul_eq_one, Nat.pow_eq_one]
    have hk : k ≠ 0 := by omega
    simp [hk]

/-- **The exact check is exact**: for a positive finite binary64 `B` with the word `bw`, `n ≠ 0`
and `0 < gM`, `powEqM` holds exactly when `B^n = gM·2^gE`. -/
theorem powEqM_spec {B : Binary64} (hB : Fin64 B) (hpos : 0 < val B) {n : ℤ} (hn : n ≠ 0)
    {gM : ℕ} (hg0 : 0 < gM) (hg1 : gM < 2 ^ 55) (gE : ℤ) :
    powEqM (ExecFloat.Binary.toNatBits B) n gM gE = true ↔ val B ^ n = gM * (2 : ℝ) ^ gE := by
  obtain ⟨hv, hm0, hm1⟩ := val_pe hB hpos
  generalize hbw : ExecFloat.Binary.toNatBits B = bw at hv hm0 hm1 ⊢
  obtain ⟨hB1, hZ, -⟩ := oddP_spec hm0 hm1
  have hg63 : gM < 2 ^ 63 := lt_trans hg1 (by norm_num)
  obtain ⟨hG1, hM, -⟩ := oddP_spec hg0.ne' hg63
  have hMg : oddP gM < 2 ^ 55 := lt_of_le_of_lt (Nat.div_le_self _ _) hg1
  have eB : val B = (oddP (peM bw) : ℝ) * (2 : ℝ) ^ (peE bw + v2 (peM bw)) := by
    rw [hv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    conv_lhs => rw [← hB1]
    push_cast; ring
  have eG : (gM : ℝ) * (2 : ℝ) ^ gE = (oddP gM : ℝ) * (2 : ℝ) ^ (gE + v2 gM) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    conv_lhs => rw [← hG1]
    push_cast; ring
  rw [eB, eG, pow_eq_iff hZ hM hn]
  unfold powEqM
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  have hsat : ∀ k : ℕ, powSat (oddP (peM bw)) k = oddP gM ↔ oddP (peM bw) ^ k = oddP gM := by
    intro k; unfold powSat; omega
  rw [hsat]
  split_ifs with h
  · constructor
    · rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
      · rw [h1, h2, one_pow]
      · exact h2
    · intro h2
      by_cases h34 : n ≤ 34
      · exact Or.inr ⟨⟨h, h34⟩, h2⟩
      · have h1 : oddP (peM bw) = 1 := by
          by_contra h1
          have h3 : 3 ≤ oddP (peM bw) := by
            obtain ⟨t, ht⟩ := hZ; omega
          have h4 : 3 ^ 35 ≤ oddP (peM bw) ^ n.toNat :=
            le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_le_pow_left h3 _)
          rw [h2] at h4
          exact absurd (lt_of_le_of_lt h4 hMg) (by norm_num)
        refine Or.inl ⟨h1, ?_⟩
        rw [← h2, h1, one_pow]
  · constructor
    · rintro (h1 | ⟨⟨h1, -⟩, -⟩)
      · exact h1
      · exact absurd h1 h
    · exact Or.inl

/-! ## The word program -/

/-- The de Bruijn table of `ctz`: `ctz(m) = tab[((m & -m)·0x03f79d71b4ca8b09) >> 58]`. -/
def ctzTab : List (BitVec 64) :=
  [0, 1, 56, 2, 57, 49, 28, 3, 61, 58, 42, 50, 38, 29, 17, 4, 62, 47, 59, 36, 45, 43, 51, 22, 53,
    39, 33, 30, 24, 18, 12, 5, 63, 55, 48, 27, 60, 41, 37, 16, 46, 35, 44, 21, 52, 32, 23, 11, 54,
    26, 40, 15, 34, 20, 31, 10, 25, 14, 19, 9, 13, 8, 7, 6]

/-- `ctz(m)` for the word `m ≠ 0`. -/
def gCtz (zr m : ℕ) : Gen ℕ := do
  let nm ⇐ Gen.noted "Count trailing zeros: isolate the lowest bit, then de Bruijn lookup"
    (Gen.emit (.sub zr m))
  let lb ⇐ Gen.emit (.and m nm)
  let cD ⇐ Gen.emit (.const 0x03f79d71b4ca8b09)
  let p ⇐ Gen.emit (.mul lb cD)
  let i ⇐ Gen.emit (.shr p 58)
  Gen.emit (.tab "" ctzTab i)

/-- `min(a·b, 2^55)` for the words `a, b ≤ 2^55`: the product in 2×2 limbs. -/
def gSatMul (mask zr a b : ℕ) : Gen ℕ := do
  let a0 ⇐ Gen.noted "a*b in 32-bit halves, saturated at 2^55"
    (Gen.emit (.and a mask))
  let a1 ⇐ Gen.emit (.shr a 32)
  let b0 ⇐ Gen.emit (.and b mask)
  let b1 ⇐ Gen.emit (.shr b 32)
  let P ⇐ mulLimbs mask [a0, a1] [b0, b1]
  let h ⇐ Gen.emit (.or (P.getD 2 0) (P.getD 3 0))
  let hi ⇐ Gen.emit (.shl (P.getD 1 0) 32)
  let lo ⇐ Gen.emit (.or hi (P.getD 0 0))
  let cap ⇐ Gen.emit (.const 0x80000000000000)
  let big ⇐ Gen.emit (.ltu cap lo)
  let ovf ⇐ Gen.emit (.ltu zr h)
  let o ⇐ Gen.emit (.or big ovf)
  Gen.emit (.sel o cap lo)

/-- `powSat z n` for `n < 64`: square and multiply on the 6 bits of `n`. -/
def gPowSat (mask zr one n : ℕ) : ℕ → ℕ → ℕ → Gen ℕ
  | 0, p, _ => pure p
  | k + 1, p, s => do
      let i := 6 - (k + 1)
      let b0 ⇐ Gen.emit (.shr n i)
      let b ⇐ Gen.emit (.and b0 one)
      let ps ⇐ gSatMul mask zr p s
      let p' ⇐ Gen.emit (.sel b ps p)
      let s' ⇐ gSatMul mask zr s s
      gPowSat mask zr one n k p' s'

/-- `x ≠ y` as `1`/`0`. -/
def gNe (zr x y : ℕ) : Gen ℕ := do
  let d ⇐ Gen.emit (.xor x y)
  Gen.emit (.ltu zr d)

/-- **The exact check** on the words `bw`, `nw` and `gM`, `gEw = gE + 4096`: `1` or `0`. -/
def gPowEq (bw nw gM gEw : ℕ) : Gen ℕ := do
  let mask ⇐ Gen.noted "Is B^n = gM*2^gE exactly? B = Zb*2^fb and G = Mg*2^eg with Zb, Mg odd"
    (Gen.emit (.const 0xffffffff))
  let zr ⇐ Gen.emit (.const 0)
  let one ⇐ Gen.emit (.const 1)
  -- B: significand, exponent, odd part
  let e0 ⇐ Gen.noted "\nB from its word: significand mB, biased exponent, then Zb and fb"
    (Gen.emit (.shr bw 52))
  let c2047 ⇐ Gen.emit (.const 2047)
  let eB ⇐ Gen.emit (.and e0 c2047)
  let cF ⇐ Gen.emit (.const 0xfffffffffffff)
  let f ⇐ Gen.emit (.and bw cF)
  let nz ⇐ Gen.emit (.ltu zr eB)
  let hb ⇐ Gen.emit (.shl nz 52)
  let mB ⇐ Gen.emit (.or f hb)
  let eB1 ⇐ Gen.emit (.sel eB eB one)
  let vB ⇐ gCtz zr mB
  let Zb ⇐ Gen.emit (.shrv mB vB)
  let c1075 ⇐ Gen.emit (.const (ow 1075))
  let fb0 ⇐ Gen.emit (.add eB1 vB)
  let fb ⇐ Gen.emit (.sub fb0 c1075)
  -- G: odd part
  let vG ⇐ Gen.noted "\nG: odd part Mg and exponent eg"
    (gCtz zr gM)
  let Mg ⇐ Gen.emit (.shrv gM vG)
  let c4096 ⇐ Gen.emit (.const (ow 4096))
  let eg0 ⇐ Gen.emit (.add gEw vG)
  let eg ⇐ Gen.emit (.sub eg0 c4096)
  -- the exponents
  let cH ⇐ Gen.noted "\nExponents: n*fb = eg; |n| < 2100 makes the product exact (or fb = 0)"
    (Gen.emit (.const 0x7fffffffffffffff))
  let ng ⇐ Gen.emit (.ltu cH nw)
  let mn ⇐ Gen.emit (.sub zr nw)
  let an ⇐ Gen.emit (.sel ng mn nw)
  let c2100 ⇐ Gen.emit (.const (ow 2100))
  let sm ⇐ Gen.emit (.ltu an c2100)
  let fz ⇐ Gen.emit (.ltu zr fb)
  let nfz ⇐ Gen.emit (.xor fz one)
  let okS ⇐ Gen.emit (.or nfz sm)
  let pr ⇐ Gen.emit (.mul nw fb)
  let dE ⇐ gNe zr pr eg
  let eqE ⇐ Gen.emit (.xor dE one)
  let okE ⇐ Gen.emit (.and eqE okS)
  -- the significands
  let z1 ⇐ Gen.noted "\nOdd parts: both 1, or 0 < n <= 34 and Zb^n = Mg"
    (gNe zr Zb one)
  let m1 ⇐ gNe zr Mg one
  let o1 ⇐ Gen.emit (.or z1 m1)
  let both1 ⇐ Gen.emit (.xor o1 one)
  let n1 ⇐ Gen.emit (.sub nw one)
  let c34 ⇐ Gen.emit (.const (ow 34))
  let le34 ⇐ Gen.emit (.ltu n1 c34)
  let pS ⇐ gPowSat mask zr one nw 6 one Zb
  let dP ⇐ gNe zr pS Mg
  let eqP ⇐ Gen.emit (.xor dP one)
  let okP ⇐ Gen.emit (.and le34 eqP)
  let okM ⇐ Gen.emit (.or both1 okP)
  Gen.emit (.and okE okM)

/-! ## The word program is the model -/

/-- A boolean as a word. -/
private def b01 (b : Bool) : BitVec 64 := if b then 1 else 0

private theorem b01_and (p q : Bool) : b01 p &&& b01 q = b01 (p && q) := by
  cases p <;> cases q <;> rfl

private theorem b01_or (p q : Bool) : b01 p ||| b01 q = b01 (p || q) := by
  cases p <;> cases q <;> rfl

private theorem b01_not (p : Bool) : b01 p ^^^ ow 1 = b01 (!p) := by cases p <;> rfl

private theorem b01_sel (p : Bool) (x y : BitVec 64) :
    (if 0 < (b01 p).toNat then x else y) = if p then x else y := by
  cases p <;> rfl

private theorem odd_and {o k : ℕ} (ho : Odd o) (hk : o < 2 ^ k) : o &&& (2 ^ k - o) = 1 := by
  have h1 : o % 2 = 1 := Nat.odd_iff.1 ho
  have e : 2 ^ k - o = 2 ^ k - ((o - 1) + 1) := by omega
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, e, Nat.testBit_two_pow_sub_succ (by omega)]
  cases i with
  | zero =>
      have h2 : (o - 1) % 2 = 0 := by omega
      have hk0 : 0 < k := by
        rcases k with _ | k
        · simp only [pow_zero] at hk; omega
        · omega
      simp [Nat.testBit_zero, h1, h2, hk0]
  | succ i =>
      have h2 : (o - 1) / 2 = o / 2 := by omega
      simp only [Nat.testBit_succ, h2, show (1 : ℕ) / 2 = 0 from rfl, Nat.zero_testBit]
      cases Nat.testBit (o / 2) i <;> simp

/-- The lowest bit of `M`. -/
private theorem and_neg {M : ℕ} (hM : M ≠ 0) (hlt : M < 2 ^ 63) :
    ow M &&& (0 - ow M) = ow (2 ^ v2 M) := by
  obtain ⟨h1, hodd, hv⟩ := oddP_spec hM hlt
  have hM64 : M < 2 ^ 64 := by omega
  have hsplit : 2 ^ 64 = 2 ^ (64 - v2 M) * 2 ^ v2 M := by rw [← pow_add]; congr 1; omega
  have hklt : oddP M < 2 ^ (64 - v2 M) := by
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ v2 M) ?_
    rw [h1, ← hsplit]; exact hM64
  have hneg : (0 - ow M).toNat = 2 ^ 64 - M := by
    rw [BitVec.toNat_sub, ow_toNat hM64, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega)]
  have key : M &&& (2 ^ 64 - M) = 2 ^ v2 M := by
    have e1 : 2 ^ 64 - M = (2 ^ (64 - v2 M) - oddP M) <<< v2 M := by
      rw [Nat.shiftLeft_eq, Nat.sub_mul, h1, ← hsplit]
    have e2 : M = oddP M <<< v2 M := by rw [Nat.shiftLeft_eq, h1]
    conv_lhs => rw [e1]
    conv_lhs => arg 1; rw [e2]
    rw [← Nat.shiftLeft_and_distrib, odd_and hodd hklt, Nat.one_shiftLeft]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_and, hneg, ow_toNat hM64, key, ow_toNat (Nat.pow_lt_pow_right (by omega)
    (by omega))]

set_option maxRecDepth 4000 in
private theorem ctzTab_spec : ∀ k < 64, ctzTab.getD
    ((((ow (2 ^ k) * 0x03f79d71b4ca8b09) >>> 58).setWidth 32).toNat % ctzTab.length) 0 = ow k := by
  decide

private theorem gCtz_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {zr m M : ℕ} (hM : M ≠ 0)
    (hlt : M < 2 ^ 63) :
    Spec ρ₀ (gCtz zr m) (fun vs => Has vs zr 0 ∧ Has vs m (ow M))
      (fun o vs => Has vs o (ow (v2 M))) := by
  unfold gCtz
  refine Spec.start fun vs0 ⟨hz, hm⟩ => ?_
  refine Spec.emit_step (w := 0 - ow M) (fun vs hv => sem_sub (hz.mono hv) (hm.mono hv))
    fun nm vs1 e1 hnm => ?_
  refine Spec.emit_step (w := ow (2 ^ v2 M))
    (fun vs hv => (sem_and ((hm.mono e1).mono hv) (hnm.mono hv)).trans (and_neg hM hlt))
    fun lb vs2 e2 hlb => ?_
  refine Spec.emit_step (w := 0x03f79d71b4ca8b09) (fun _ _ => rfl) fun cD vs3 e3 hcD => ?_
  refine Spec.emit_step (w := ow (2 ^ v2 M) * 0x03f79d71b4ca8b09)
    (fun vs hv => sem_mul ((hlb.mono e3).mono hv) (hcD.mono hv)) fun q vs4 e4 hq => ?_
  refine Spec.emit_step (w := (ow (2 ^ v2 M) * 0x03f79d71b4ca8b09) >>> 58)
    (fun vs hv => sem_shr (hq.mono hv) 58) fun i vs5 e5 hi => ?_
  have hv63 := (oddP_spec hM hlt).2.2
  refine Spec.last (Spec.emit (w := ow (v2 M)) (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨?_, trivial⟩) fun _ _ _ h => h.1
  simp only [Ins.sem]
  rw [(hi.mono hv).2]
  exact ctzTab_spec _ (by omega)

private theorem gSatMul_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {mask zr a b A B : ℕ}
    (hA : A ≤ 2 ^ 55) (hB : B ≤ 2 ^ 55) :
    Spec ρ₀ (gSatMul mask zr a b)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs zr 0 ∧ Has vs a (ow A) ∧ Has vs b (ow B))
      (fun o vs => Has vs o (ow (min (A * B) (2 ^ 55)))) := by
  unfold gSatMul
  refine Spec.start fun vs0 ⟨hm, hz, ha, hb⟩ => ?_
  have hA64 : A < 2 ^ 64 := by omega
  have hB64 : B < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow (A % 2 ^ 32))
    (fun vs hv => (sem_and (ha.mono hv) (hm.mono hv)).trans (ow_and32 hA64)) fun a0 vs1 e1 h0 => ?_
  refine Spec.emit_step (w := ow (A / 2 ^ 32))
    (fun vs hv => (sem_shr ((ha.mono e1).mono hv) 32).trans (ow_shr hA64 32))
    fun a1 vs2 e2 h1 => ?_
  refine Spec.emit_step (w := ow (B % 2 ^ 32))
    (fun vs hv => (sem_and (((hb.mono e1).mono e2).mono hv)
      (((hm.mono e1).mono e2).mono hv)).trans (ow_and32 hB64)) fun b0 vs3 e3 h2 => ?_
  refine Spec.emit_step (w := ow (B / 2 ^ 32))
    (fun vs hv => (sem_shr ((((hb.mono e1).mono e2).mono e3).mono hv) 32).trans (ow_shr hB64 32))
    fun b1 vs4 e4 h3 => ?_
  have l0 : A % 2 ^ 32 < 2 ^ 64 := by omega
  have l1 : A / 2 ^ 32 < 2 ^ 64 := by omega
  have l2 : B % 2 ^ 32 < 2 ^ 64 := by omega
  have l3 : B / 2 ^ 32 < 2 ^ 64 := by omega
  have x0 := ((h0.mono e2).mono e3).mono e4
  have x1 := (h1.mono e3).mono e4
  have x2 := h2.mono e4
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [a0, a1] [b0, b1] (by simp))
    (fun vs hv => ⟨(((( hm.mono e1).mono e2).mono e3).mono e4).mono hv, ?_, ?_⟩)
    fun P vs5 e5 ⟨hPl, hPn, hPv⟩ => ?_
  · intro ix hix
    rcases List.mem_pair.1 hix with rfl | rfl
    · exact ⟨(x0.mono hv).1, by rw [(x0.mono hv).2, ow_toNat l0]; omega⟩
    · exact ⟨(x1.mono hv).1, by rw [(x1.mono hv).2, ow_toNat l1]; omega⟩
  · intro ix hix
    rcases List.mem_pair.1 hix with rfl | rfl
    · exact ⟨(x2.mono hv).1, by rw [(x2.mono hv).2, ow_toNat l2]; omega⟩
    · exact ⟨(h3.mono hv).1, by rw [(h3.mono hv).2, ow_toNat l3]; omega⟩
  have hv5 : lval vs5 P = A * B := by
    rw [hPv]
    simp only [lval]
    rw [(x0.mono e5).2, (x1.mono e5).2, (x2.mono e5).2, (h3.mono e5).2, ow_toNat l0, ow_toNat l1,
      ow_toNat l2, ow_toNat l3]
    conv_rhs => rw [← Nat.mod_add_div A (2 ^ 32), ← Nat.mod_add_div B (2 ^ 32)]
    ring
  obtain ⟨p0, p1, p2, p3, rfl⟩ : ∃ p0 p1 p2 p3, P = [p0, p1, p2, p3] := by
    match P, hPn with
    | [p0, p1, p2, p3], _ => exact ⟨p0, p1, p2, p3, rfl⟩
  have q0 := hPl p0 (by simp)
  have q1 := hPl p1 (by simp)
  have q2 := hPl p2 (by simp)
  have q3 := hPl p3 (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  simp only [lval] at hv5
  set v0 := (vs5.getD p0 0).toNat with hv0
  set v1 := (vs5.getD p1 0).toNat with hv1
  set v2' := (vs5.getD p2 0).toNat with hv2
  set v3 := (vs5.getD p3 0).toNat with hv3
  have w0 : Has vs5 p0 (ow v0) := ⟨q0.1, by rw [hv0]; simp [ow]⟩
  have w1 : Has vs5 p1 (ow v1) := ⟨q1.1, by rw [hv1]; simp [ow]⟩
  have w2 : Has vs5 p2 (ow v2') := ⟨q2.1, by rw [hv2]; simp [ow]⟩
  have w3 : Has vs5 p3 (ow v3) := ⟨q3.1, by rw [hv3]; simp [ow]⟩
  refine Spec.emit_step (w := ow v2' ||| ow v3)
    (fun vs hv => sem_or (w2.mono hv) (w3.mono hv)) fun h vs6 e6 hh => ?_
  refine Spec.emit_step (w := ow (v1 * 2 ^ 32))
    (fun vs hv => (sem_shl ((w1.mono e6).mono hv) 32).trans (ow_shl v1 32)) fun hi vs7 e7 hhi => ?_
  refine Spec.emit_step (w := ow (v0 + v1 * 2 ^ 32)) (fun vs hv => ?_) fun lo vs8 e8 hlo => ?_
  · refine (sem_or (hhi.mono hv) (((w0.mono e6).mono e7).mono hv)).trans
      (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_or, ow_toNat (by omega), ow_toNat (by omega), ow_toNat (by omega),
      Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt q0.2]
    omega
  refine Spec.emit_step (w := ow (2 ^ 55)) (fun _ _ => rfl) fun cap vs9 e9 hcap => ?_
  refine Spec.emit_step (w := b01 (decide (2 ^ 55 < v0 + v1 * 2 ^ 32))) (fun vs hv => ?_)
    fun big vs10 e10 hbig => ?_
  · rw [sem_ltu (hcap.mono hv) ((hlo.mono e9).mono hv), ow_toNat (by norm_num),
      ow_toNat (by omega)]
    unfold b01; simp only [decide_eq_true_eq]
  refine Spec.emit_step (w := b01 (decide (0 < (ow v2' ||| ow v3).toNat))) (fun vs hv => ?_)
    fun ovf vs11 e11 hovf => ?_
  · rw [sem_ltu (((((((hz.mono e1).mono e2).mono e3).mono e4).mono e5).mono
      (by ext_tac : Ext vs5 vs10)).mono hv)
      ((((((hh.mono e7).mono e8).mono e9).mono e10)).mono hv),
      show (0 : BitVec 64).toNat = 0 from rfl]
    unfold b01; simp only [decide_eq_true_eq]
  refine Spec.emit_step (w := b01 (decide (2 ^ 55 < v0 + v1 * 2 ^ 32) ||
      decide (0 < (ow v2' ||| ow v3).toNat)))
    (fun vs hv => (sem_or ((hbig.mono e11).mono hv) (hovf.mono hv)).trans (b01_or _ _))
    fun o vs12 e12 ho => ?_
  refine Spec.last (Spec.emit (w := ow (min (A * B) (2 ^ 55))) (F := fun _ => True)
    (fun _ _ _ => trivial)) (fun vs hv => ⟨?_, trivial⟩) fun _ _ _ h => h.1
  rw [sem_sel (ho.mono hv) ((((((hcap.mono e10).mono e11).mono e12)).mono hv))
    (((((hlo.mono e9).mono e10).mono e11).mono e12).mono hv)]
  have hor : (0 < (ow v2' ||| ow v3).toNat) ↔ (v2' ≠ 0 ∨ v3 ≠ 0) := by
    rw [BitVec.toNat_or, ow_toNat (by omega), ow_toNat (by omega), Nat.pos_iff_ne_zero]
    simp only [ne_eq, Nat.or_eq_zero_iff]
    omega
  unfold b01
  simp only [hor]
  by_cases hc : (decide (2 ^ 55 < v0 + v1 * 2 ^ 32) || decide (v2' ≠ 0 ∨ v3 ≠ 0)) = true
  · rw [ite_eq_left hc]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    have : 2 ^ 55 ≤ A * B := by omega
    rw [min_eq_right this]; rfl
  · rw [ite_eq_right hc]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ne_eq, not_not] at hc
    have e : A * B = v0 + v1 * 2 ^ 32 := by omega
    rw [e, min_eq_left (by omega)]; rfl

private theorem powSat_mul {z i j : ℕ} (hz : 0 < z) :
    min (powSat z i * powSat z j) (2 ^ 55) = powSat z (i + j) := by
  unfold powSat
  rw [pow_add]
  have hi : 0 < z ^ i := pow_pos hz _
  have hj : 0 < z ^ j := pow_pos hz _
  generalize z ^ i = x at hi ⊢
  generalize z ^ j = y at hj ⊢
  rcases le_total x (2 ^ 55) with h1 | h1 <;> rcases le_total y (2 ^ 55) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, min_eq_right (Nat.le_mul_of_pos_left _ hi),
      min_eq_right (le_trans h2 (Nat.le_mul_of_pos_left _ hi))]
  · rw [min_eq_right h1, min_eq_left h2, min_eq_right (Nat.le_mul_of_pos_right _ hj),
      min_eq_right (le_trans h1 (Nat.le_mul_of_pos_right _ hj))]
  · rw [min_eq_right h1, min_eq_right h2, min_eq_right (Nat.le_mul_of_pos_left _ (by norm_num)),
      min_eq_right (le_trans h1 (Nat.le_mul_of_pos_right _ hj))]

private theorem gPowSat_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {mask zr one n N z : ℕ}
    (hN : N < 2 ^ 64) (hz : 0 < z) : ∀ (k p s : ℕ), k ≤ 6 →
    Spec ρ₀ (gPowSat mask zr one n k p s)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs zr 0 ∧ Has vs one (ow 1) ∧ Has vs n (ow N) ∧
        Has vs p (ow (powSat z (N % 2 ^ (6 - k)))) ∧ Has vs s (ow (powSat z (2 ^ (6 - k)))))
      (fun o vs => Has vs o (ow (powSat z (N % 64))))
  | 0, p, s, _ => by
      unfold gPowSat
      exact Spec.pure fun vs h => h.2.2.2.2.1
  | k + 1, p, s, hk => by
      unfold gPowSat
      refine Spec.start fun vs0 ⟨hm, hzr, h1, hn, hp, hs⟩ => ?_
      have hi : 6 - (k + 1) + 1 = 6 - k := by omega
      have hle : ∀ j, powSat z j ≤ 2 ^ 55 := fun j => min_le_right _ _
      refine Spec.emit_step (w := ow (N / 2 ^ (6 - (k + 1))))
        (fun vs hv => (sem_shr (hn.mono hv) _).trans (ow_shr hN _)) fun b0 vs1 e1 hb0 => ?_
      have hbd : N / 2 ^ (6 - (k + 1)) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hN
      refine Spec.emit_step (w := ow (N / 2 ^ (6 - (k + 1)) % 2))
        (fun vs hv => (sem_and (hb0.mono hv) ((h1.mono e1).mono hv)).trans
          (by simpa using ow_and (k := 1) hbd (by norm_num))) fun b vs2 e2 hb => ?_
      refine Spec.gen_step (gSatMul_spec ρ₀ (mask := mask) (zr := zr) (a := p) (b := s)
        (hle _) (hle _))
        (fun vs hv => ⟨((hm.mono e1).mono e2).mono hv, ((hzr.mono e1).mono e2).mono hv,
          ((hp.mono e1).mono e2).mono hv, ((hs.mono e1).mono e2).mono hv⟩)
        fun ps vs3 e3 hps => ?_
      rw [powSat_mul hz] at hps
      have hmod : ∀ i : ℕ, N % 2 ^ (i + 1) = N % 2 ^ i + 2 ^ i * (N / 2 ^ i % 2) := fun i => by
        rw [pow_succ, Nat.mod_mul]
      have hsel : (if 0 < (ow (N / 2 ^ (6 - (k + 1)) % 2)).toNat then
            ow (powSat z (N % 2 ^ (6 - (k + 1)) + 2 ^ (6 - (k + 1))))
          else ow (powSat z (N % 2 ^ (6 - (k + 1))))) = ow (powSat z (N % 2 ^ (6 - k))) := by
        have e := hmod (6 - (k + 1))
        rw [hi] at e
        rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ (6 - (k + 1))) with h | h <;>
          rw [h] at e <;> rw [h, e] <;> simp
      refine Spec.emit_step (w := ow (powSat z (N % 2 ^ (6 - k))))
        (fun vs hv => (sem_sel ((hb.mono e3).mono hv) (hps.mono hv)
          ((((hp.mono e1).mono e2).mono e3).mono hv)).trans hsel) fun p' vs4 e4 hp' => ?_
      have hsq : min (powSat z (2 ^ (6 - (k + 1))) * powSat z (2 ^ (6 - (k + 1)))) (2 ^ 55) =
          powSat z (2 ^ (6 - k)) := by
        rw [powSat_mul hz, ← hi, pow_succ, Nat.mul_two]
      refine Spec.gen_step (gSatMul_spec ρ₀ (mask := mask) (zr := zr) (a := s) (b := s)
        (hle _) (hle _))
        (fun vs hv => ⟨((((hm.mono e1).mono e2).mono e3).mono e4).mono hv,
          ((((hzr.mono e1).mono e2).mono e3).mono e4).mono hv,
          ((((hs.mono e1).mono e2).mono e3).mono e4).mono hv,
          ((((hs.mono e1).mono e2).mono e3).mono e4).mono hv⟩)
        fun s' vs5 e5 hs' => ?_
      rw [hsq] at hs'
      exact Spec.last (gPowSat_spec ρ₀ hN hz k p' s' (by omega))
        (fun vs hv => ⟨(((((hm.mono e1).mono e2).mono e3).mono e4).mono e5).mono hv,
          (((((hzr.mono e1).mono e2).mono e3).mono e4).mono e5).mono hv,
          (((((h1.mono e1).mono e2).mono e3).mono e4).mono e5).mono hv,
          (((((hn.mono e1).mono e2).mono e3).mono e4).mono e5).mono hv,
          (hp'.mono e5).mono hv, hs'.mono hv⟩) fun _ _ _ h => h

private theorem gNe_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {zr x y : ℕ} {X Y : BitVec 64} :
    Spec ρ₀ (gNe zr x y) (fun vs => Has vs zr 0 ∧ Has vs x X ∧ Has vs y Y)
      (fun o vs => Has vs o (b01 (decide (X ≠ Y)))) := by
  unfold gNe
  refine Spec.start fun vs0 ⟨hz, hx, hy⟩ => ?_
  refine Spec.emit_step (w := X ^^^ Y) (fun vs hv => sem_xor (hx.mono hv) (hy.mono hv))
    fun d vs1 e1 hd => ?_
  refine Spec.last (Spec.emit (w := b01 (decide (X ≠ Y))) (F := fun _ => True)
    (fun _ _ _ => trivial)) (fun vs hv => ⟨?_, trivial⟩) fun _ _ _ h => h.1
  rw [sem_ltu ((hz.mono e1).mono hv) (hd.mono hv), show (0 : BitVec 64).toNat = 0 from rfl]
  have : 0 < (X ^^^ Y).toNat ↔ X ≠ Y := by
    rw [Nat.pos_iff_ne_zero, ne_eq, ne_eq, not_iff_not, ← show (0 : BitVec 64).toNat = 0 from rfl,
      BitVec.toNat_inj]
    exact BitVec.xor_eq_zero_iff
  unfold b01
  simp only [this, decide_eq_true_eq]

private theorem ofInt_sub_ow (a b : ℕ) : ow a - ow b = BitVec.ofInt 64 ((a : ℤ) - b) := by
  rw [BitVec.sub_eq_iff_eq_add, ow, ow, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast,
    ← BitVec.ofInt_add, Int.sub_add_cancel]

private theorem b01_ne (X Y : BitVec 64) :
    b01 (decide (X ≠ Y)) ^^^ ow 1 = b01 (decide (X = Y)) := by
  rw [b01_not]; by_cases h : X = Y <;> simp [h]

private theorem ow_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : ow a = ow b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  rwa [ow_toNat ha, ow_toNat hb] at this

/-- The exponent test in words. -/
private theorem exp_test {N : ℕ} (hN : N < 2 ^ 64) {fb eg : ℤ} (hf : |fb| ≤ 1100)
    (he1 : -2054 ≤ eg) (he2 : eg ≤ 2054) :
    (decide (ow N * BitVec.ofInt 64 fb = BitVec.ofInt 64 eg) &&
      (decide (fb = 0) || decide (((if decide ((0x7fffffffffffffff#64).toNat < (ow N).toNat) = true
        then 0 - ow N else ow N)).toNat < 2100))) =
      decide ((BitVec.ofNat 64 N).toInt * fb = eg) := by
  set n := (BitVec.ofNat 64 N).toInt with hndef
  have hmul : ow N * BitVec.ofInt 64 fb = BitVec.ofInt 64 (n * fb) := by
    rw [BitVec.ofInt_mul, hndef, BitVec.ofInt_toInt]
  have hinj : ∀ a b : ℤ, |a| < 2 ^ 62 → |b| < 2 ^ 62 →
      (BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b) := by
    intro a b ha hb
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h' := congrArg BitVec.toInt h
    rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt] at h'
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    rwa [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h'
  have han : ((if decide ((0x7fffffffffffffff#64).toNat < (ow N).toNat) = true
      then 0 - ow N else ow N)).toNat = n.natAbs := by
    have hn : n = if N < 2 ^ 63 then (N : ℤ) else (N : ℤ) - 2 ^ 64 := by
      rw [hndef, BitVec.toInt_eq_toNat_cond, ow_toNat hN]
      split_ifs <;> omega
    rw [ow_toNat hN, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
    by_cases h : 2 ^ 63 - 1 < N
    · rw [ite_eq_left (by simpa using h), BitVec.toNat_sub,
        show (0 : BitVec 64).toNat = 0 from rfl, ow_toNat hN,
        Nat.add_zero, Nat.mod_eq_of_lt (by omega), hn, ite_eq_right (by omega)]
      omega
    · rw [ite_eq_right (by simpa using h), ow_toNat hN, hn, ite_eq_left (by omega)]
      omega
  rw [han, hmul, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  have heg : |eg| < 2 ^ 62 := by rw [abs_lt]; omega
  by_cases h0 : fb = 0
  · subst h0
    rw [mul_zero, hinj 0 eg (by norm_num) heg]
    simp
  by_cases hs : n.natAbs < 2100
  · have hp : |n * fb| < 2 ^ 62 := by
      rw [abs_mul]
      have h1 : |n| ≤ 2100 := by rw [Int.abs_eq_natAbs]; omega
      have h2 := mul_le_mul h1 hf (abs_nonneg _) (by norm_num)
      omega
    rw [hinj _ _ hp heg]
    simp [hs]
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h.2 with h2 | h2
      · exact absurd h2 h0
      · exact absurd h2 hs
    · exfalso
      have h1 : 2100 ≤ |n| := by rw [Int.abs_eq_natAbs]; omega
      have h2 : 1 ≤ |fb| := by have := abs_pos.2 h0; omega
      have h3 := mul_le_mul h1 h2 (by norm_num) (abs_nonneg _)
      rw [← abs_mul, h] at h3
      have h4 : |eg| ≤ 2054 := by rw [abs_le]; omega
      omega

/-- **The exact check as a word program**: `1` exactly when `powEqM`, for `gM < 2^55` and
`|gE| ≤ 2000`. -/
theorem gPowEq_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {bw nw gM gEw : ℕ} {B N GM GE : ℕ}
    (hB : B < 2 ^ 63) (hBz : B % 2 ^ 63 ≠ 0) (hN : N < 2 ^ 64) (hGM0 : 0 < GM) (hGM : GM < 2 ^ 55)
    (hGE1 : 2096 ≤ GE) (hGE2 : GE ≤ 6096) :
    Spec ρ₀ (gPowEq bw nw gM gEw)
      (fun vs => Has vs bw (ow B) ∧ Has vs nw (ow N) ∧ Has vs gM (ow GM) ∧ Has vs gEw (ow GE))
      (fun o vs => Has vs o (ow (if powEqM B (BitVec.toInt (BitVec.ofNat 64 N)) GM ((GE : ℤ) - 4096)
        then 1 else 0))) := by
  have hB64 : B < 2 ^ 64 := by omega
  have hGE64 : GE < 2 ^ 64 := by omega
  have hGM63 : GM < 2 ^ 63 := by omega
  set E := B / 2 ^ 52 % 2048 with hE
  set M := peM B with hMdef
  have hMv : M = B % 2 ^ 52 + (if E = 0 then 0 else 2 ^ 52) := rfl
  have hM53 : M < 2 ^ 53 := by rw [hMv]; split_ifs <;> omega
  have hM63 : M < 2 ^ 63 := by omega
  have hM0 : M ≠ 0 := by
    rw [hMv]; rw [hE]; split_ifs <;> omega
  obtain ⟨hMsplit, hModd, hvM⟩ := oddP_spec hM0 hM63
  obtain ⟨hGsplit, hGodd, hvG⟩ := oddP_spec hGM0.ne' hGM63
  have hE64 : E < 2 ^ 64 := by omega
  have hE1 : max E 1 < 2 ^ 12 := by omega
  have hZlt : oddP M < 2 ^ 55 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hGlt : oddP GM < 2 ^ 55 := lt_of_le_of_lt (Nat.div_le_self _ _) hGM
  have hvG54 : v2 GM ≤ 54 := by
    have h1 : 2 ^ v2 GM ≤ GM := by
      have := Nat.le_mul_of_pos_left (2 ^ v2 GM) hGodd.pos
      omega
    have h2 : 2 ^ v2 GM < 2 ^ 55 := by omega
    have := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 h2
    omega
  refine Spec.start fun vs0 ⟨hbw, hnw, hgM, hgE⟩ => ?_
  unfold gPowEq
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hmask => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs2 e2 hzr => ?_
  refine Spec.emit_step (w := ow 1) (fun _ _ => rfl) fun one vs3 e3 hone => ?_
  refine Spec.emit_step (w := ow (B / 2 ^ 52))
    (fun vs hv => (sem_shr ((hbw.mono (by ext_tac)).mono hv) 52).trans (ow_shr hB64 52))
    fun e0 vs4 e4 he0 => ?_
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun c2047 vs5 e5 h2047 => ?_
  refine Spec.emit_step (w := ow E) (fun vs hv => ?_) fun eB vs6 e6 heB => ?_
  · refine (sem_and ((he0.mono (by ext_tac)).mono hv) (h2047.mono hv)).trans ?_
    exact ow_and (lt_of_le_of_lt (Nat.div_le_self _ _) hB64) (by norm_num)
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun cF vs7 e7 hcF => ?_
  refine Spec.emit_step (w := ow (B % 2 ^ 52)) (fun vs hv => ?_) fun f vs8 e8 hf => ?_
  · refine (sem_and ((hbw.mono (by ext_tac)).mono hv) (hcF.mono hv)).trans
      (ow_and hB64 (by norm_num))
  refine Spec.emit_step (w := b01 (decide (0 < E))) (fun vs hv => ?_) fun nz vs9 e9 hnz => ?_
  · rw [sem_ltu (((hzr.mono (by ext_tac))).mono hv)
      (((heB.mono (by ext_tac))).mono hv), show (0 : BitVec 64).toNat = 0 from rfl,
      ow_toNat hE64]
    unfold b01; simp only [decide_eq_true_eq]
  refine Spec.emit_step (w := ow (if E = 0 then 0 else 2 ^ 52)) (fun vs hv => ?_)
    fun hb vs10 e10 hhb => ?_
  · rw [sem_shl (hnz.mono hv) 52]
    by_cases h : E = 0
    · rw [ite_eq_left h, h]; rfl
    · rw [ite_eq_right h, decide_eq_true (Nat.pos_of_ne_zero h)]; rfl
  refine Spec.emit_step (w := ow M) (fun vs hv => ?_) fun mB vs11 e11 hmB => ?_
  · refine (sem_or ((hf.mono (by ext_tac)).mono hv) (hhb.mono hv)).trans
      (BitVec.eq_of_toNat_eq ?_)
    have l1 : B % 2 ^ 52 < 2 ^ 64 := by omega
    have l2 : (if E = 0 then 0 else 2 ^ 52) < 2 ^ 64 := by split_ifs <;> omega
    rw [BitVec.toNat_or, ow_toNat l1, ow_toNat l2, ow_toNat (by omega : M < 2 ^ 64), hMv]
    by_cases h : E = 0
    · simp only [h, ↓reduceIte, Nat.or_zero, Nat.add_zero]
    · simp only [h, ↓reduceIte]
      have h2 := Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt B (by positivity) : B % 2 ^ 52 < 2 ^ 52) 1
      rw [Nat.mul_one] at h2
      rw [Nat.or_comm, ← h2]
      omega
  refine Spec.emit_step (w := ow (max E 1)) (fun vs hv => ?_) fun eB1 vs12 e12 heB1 => ?_
  · have x : Has vs11 eB (ow E) := heB.mono (by ext_tac)
    rw [sem_sel (x.mono hv) (x.mono hv)
      ((hone.mono (by ext_tac)).mono hv), ow_toNat hE64]
    by_cases h : 0 < E
    · rw [ite_eq_left h, max_eq_left (by omega : 1 ≤ E)]
    · rw [ite_eq_right h, max_eq_right (by omega : E ≤ 1)]
  refine Spec.gen_step (gCtz_spec ρ₀ (zr := zr) (m := mB) hM0 hM63)
    (fun vs hv => ⟨(hzr.mono (by ext_tac)).mono hv, (hmB.mono (by ext_tac)).mono hv⟩)
    fun vB vs13 e13 hvB => ?_
  refine Spec.emit_step (w := ow (oddP M)) (fun vs hv => ?_) fun Zb vs14 e14 hZb => ?_
  · rw [sem_shrv ((hmB.mono (by ext_tac)).mono hv) (hvB.mono hv), ow_toNat (by omega),
      Nat.mod_eq_of_lt (by omega : v2 M < 64), ow_shr (by omega : M < 2 ^ 64)]
    rfl
  refine Spec.emit_step (w := ow 1075) (fun _ _ => rfl) fun c1075 vs15 e15 h1075 => ?_
  refine Spec.emit_step (w := ow (max E 1 + v2 M)) (fun vs hv => ?_) fun fb0 vs16 e16 hfb0 => ?_
  · refine (sem_add ((heB1.mono (by ext_tac)).mono hv)
      ((hvB.mono (by ext_tac)).mono hv)).trans (ow_add _ _)
  set fbI : ℤ := peE B + v2 M with hfbI
  have hfbw : ow (max E 1 + v2 M) - ow 1075 = BitVec.ofInt 64 fbI := by
    have e : fbI = ((max E 1 + v2 M : ℕ) : ℤ) - (1075 : ℕ) := by
      rw [hfbI]; unfold peE; rw [← hE]; push_cast; ring
    rw [e, ← ofInt_sub_ow]
  refine Spec.emit_step (w := BitVec.ofInt 64 fbI) (fun vs hv =>
      (sem_sub (hfb0.mono hv)
        ((h1075.mono (by ext_tac)).mono hv)).trans hfbw) fun fb vs17 e17 hfb => ?_
  have hz17 : Has vs17 zr 0 := hzr.mono (by ext_tac)
  have hgM17 : Has vs17 gM (ow GM) := hgM.mono (by ext_tac)
  refine Spec.gen_step (gCtz_spec ρ₀ (zr := zr) (m := gM) hGM0.ne' hGM63)
    (fun vs hv => ⟨hz17.mono hv, hgM17.mono hv⟩) fun vG vs18 e18 hvGw => ?_
  refine Spec.emit_step (w := ow (oddP GM)) (fun vs hv => ?_) fun Mg vs19 e19 hMg => ?_
  · rw [sem_shrv ((hgM17.mono (by ext_tac)).mono hv) (hvGw.mono hv), ow_toNat (by omega),
      Nat.mod_eq_of_lt (by omega : v2 GM < 64), ow_shr (by omega : GM < 2 ^ 64)]
    rfl
  refine Spec.emit_step (w := ow 4096) (fun _ _ => rfl) fun c4096 vs20 e20 h4096 => ?_
  have hgE : Has vs20 gEw (ow GE) := hgE.mono (by ext_tac)
  refine Spec.emit_step (w := ow (GE + v2 GM)) (fun vs hv =>
      (sem_add (hgE.mono hv) ((hvGw.mono (by ext_tac)).mono hv)).trans (ow_add _ _))
    fun eg0 vs21 e21 heg0 => ?_
  set egI : ℤ := (GE : ℤ) - 4096 + v2 GM with hegI
  have hegw : ow (GE + v2 GM) - ow 4096 = BitVec.ofInt 64 egI := by
    have e : egI = ((GE + v2 GM : ℕ) : ℤ) - (4096 : ℕ) := by rw [hegI]; push_cast; ring
    rw [e, ← ofInt_sub_ow]
  refine Spec.emit_step (w := BitVec.ofInt 64 egI) (fun vs hv =>
      (sem_sub (heg0.mono hv)
        ((h4096.mono (by ext_tac)).mono hv)).trans hegw) fun eg vs22 e22 heg => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun cH vs23 e23 hcH => ?_
  have hnw : Has vs23 nw (ow N) := hnw.mono (by ext_tac)
  refine Spec.emit_step (w := b01 (decide ((0x7fffffffffffffff#64).toNat < (ow N).toNat)))
    (fun vs hv => by
      rw [sem_ltu (hcH.mono hv) (hnw.mono hv)]
      unfold b01; simp only [decide_eq_true_eq]; rfl) fun ng vs24 e24 hng => ?_
  refine Spec.emit_step (w := 0 - ow N) (fun vs hv =>
      sem_sub ((hzr.mono (by ext_tac)).mono hv)
        ((hnw.mono (by ext_tac)).mono hv)) fun mn vs25 e25 hmn => ?_
  refine Spec.emit_step (w := if decide ((0x7fffffffffffffff#64).toNat < (ow N).toNat) = true
      then 0 - ow N else ow N) (fun vs hv => by
      rw [sem_sel ((hng.mono (by ext_tac)).mono hv) (hmn.mono hv) ((hnw.mono (by ext_tac)).mono hv),
        b01_sel]) fun an vs26 e26 han => ?_
  refine Spec.emit_step (w := ow 2100) (fun _ _ => rfl) fun c2100 vs27 e27 h2100 => ?_
  refine Spec.emit_step (w := b01 (decide ((if decide ((0x7fffffffffffffff#64).toNat <
      (ow N).toNat) = true then 0 - ow N else ow N).toNat < 2100)))
    (fun vs hv => by
      rw [sem_ltu ((han.mono (by ext_tac)).mono hv) (h2100.mono hv),
        ow_toNat (by norm_num : 2100 < 2 ^ 64)]
      unfold b01; simp only [decide_eq_true_eq]) fun sm vs28 e28 hsm => ?_
  have hfb0' : decide (0 < (BitVec.ofInt 64 fbI).toNat) = !decide (fbI = 0) := by
    have hfbb : |fbI| ≤ 1100 := by
      rw [hfbI, abs_le]; unfold peE; rw [← hE]
      omega
    have e : (BitVec.ofInt 64 fbI).toNat = 0 ↔ fbI = 0 := by
      refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
      have h0 : BitVec.ofInt 64 fbI = 0#64 := BitVec.eq_of_toNat_eq h
      have h1 := congrArg BitVec.toInt h0
      rw [BitVec.toInt_ofInt, show (0#64).toInt = 0 from rfl] at h1
      obtain ⟨a1, a2⟩ := abs_le.1 hfbb
      rwa [Int.bmod_eq_of_le (by omega) (by omega)] at h1
    by_cases h : fbI = 0
    · rw [h]; rfl
    · have : 0 < (BitVec.ofInt 64 fbI).toNat := Nat.pos_of_ne_zero (mt e.1 h)
      rw [decide_eq_true this]; simp [h]
  have hfb28 : Has vs28 fb (BitVec.ofInt 64 fbI) := hfb.mono (by ext_tac)
  have hz28 : Has vs28 zr 0 := hz17.mono (by ext_tac)
  refine Spec.emit_step (w := b01 (decide (0 < (BitVec.ofInt 64 fbI).toNat))) (fun vs hv => by
      rw [sem_ltu (hz28.mono hv) (hfb28.mono hv), show (0 : BitVec 64).toNat = 0 from rfl]
      unfold b01; simp only [decide_eq_true_eq]) fun fz vs29 e29 hfz => ?_
  have hone29 : Has vs29 one (ow 1) := by
    exact (hone.mono (by ext_tac))
  refine Spec.emit_step (w := b01 (decide (fbI = 0))) (fun vs hv => by
      refine (sem_xor (hfz.mono hv) (hone29.mono hv)).trans ?_
      rw [b01_not, hfb0', Bool.not_not]) fun nfz vs30 e30 hnfz => ?_
  set NB := decide (fbI = 0) with hNB
  set SM := decide ((if decide ((0x7fffffffffffffff#64).toNat < (ow N).toNat) = true then 0 - ow N
    else ow N).toNat < 2100) with hSM
  refine Spec.emit_step (w := b01 (NB || SM)) (fun vs hv =>
      (sem_or (hnfz.mono hv) ((hsm.mono (by ext_tac)).mono hv)).trans (b01_or _ _))
    fun okS vs31 e31 hokS => ?_
  refine Spec.emit_step (w := ow N * BitVec.ofInt 64 fbI) (fun vs hv =>
      sem_mul (hnw.mono (by ext_tac) |>.mono hv) ((hfb28.mono (by ext_tac)).mono hv))
    fun pr vs32 e32 hpr => ?_
  have heg32 : Has vs32 eg (BitVec.ofInt 64 egI) := heg.mono (by ext_tac)
  have hz32 : Has vs32 zr 0 := hz28.mono (by ext_tac)
  refine Spec.gen_step (gNe_spec ρ₀ (zr := zr) (x := pr) (y := eg)
      (X := ow N * BitVec.ofInt 64 fbI) (Y := BitVec.ofInt 64 egI))
    (fun vs hv => ⟨hz32.mono hv, hpr.mono hv, heg32.mono hv⟩) fun dE vs33 e33 hdE => ?_
  have hone33 : Has vs33 one (ow 1) := hone29.mono (by ext_tac)
  set EQ := decide (ow N * BitVec.ofInt 64 fbI = BitVec.ofInt 64 egI) with hEQ
  refine Spec.emit_step (w := b01 EQ) (fun vs hv => by
      refine (sem_xor (hdE.mono hv) (hone33.mono hv)).trans ?_
      rw [hEQ, b01_ne]) fun eqE vs34 e34 heqE => ?_
  refine Spec.emit_step (w := b01 (EQ && (NB || SM))) (fun vs hv =>
      (sem_and (heqE.mono hv) ((hokS.mono (by ext_tac)).mono hv)).trans (b01_and _ _))
    fun okE vs35 e35 hokE => ?_
  have hz35 : Has vs35 zr 0 := hz32.mono (by ext_tac)
  have hone35 : Has vs35 one (ow 1) := hone33.mono (by ext_tac)
  have hZ35 : Has vs35 Zb (ow (oddP M)) := hZb.mono (by ext_tac)
  have hMg35 : Has vs35 Mg (ow (oddP GM)) := hMg.mono (by ext_tac)
  refine Spec.gen_step (gNe_spec ρ₀ (zr := zr) (x := Zb) (y := one) (X := ow (oddP M))
      (Y := ow 1))
    (fun vs hv => ⟨hz35.mono hv, hZ35.mono hv, hone35.mono hv⟩) fun z1 vs36 e36 hz1 => ?_
  refine Spec.gen_step (gNe_spec ρ₀ (zr := zr) (x := Mg) (y := one) (X := ow (oddP GM))
      (Y := ow 1))
    (fun vs hv => ⟨(hz35.mono (by ext_tac)).mono hv, (hMg35.mono (by ext_tac)).mono hv,
       (hone35.mono (by ext_tac)).mono hv⟩)
    fun m1 vs37 e37 hm1 => ?_
  set Z1 := decide (ow (oddP M) ≠ ow 1) with hZ1
  set M1 := decide (ow (oddP GM) ≠ ow 1) with hM1
  refine Spec.emit_step (w := b01 (Z1 || M1)) (fun vs hv =>
      (sem_or ((hz1.mono (by ext_tac)).mono hv) (hm1.mono hv)).trans (b01_or _ _))
    fun o1 vs38 e38 ho1 => ?_
  have hone38 : Has vs38 one (ow 1) := hone35.mono (by ext_tac)
  refine Spec.emit_step (w := b01 (!(Z1 || M1))) (fun vs hv =>
      (sem_xor (ho1.mono hv) (hone38.mono hv)).trans (b01_not _))
    fun both1 vs39 e39 hboth => ?_
  have hnw39 : Has vs39 nw (ow N) := hnw.mono (by ext_tac)
  refine Spec.emit_step (w := ow N - ow 1) (fun vs hv =>
      sem_sub (hnw39.mono hv) ((hone38.mono (by ext_tac)).mono hv)) fun n1 vs40 e40 hn1 => ?_
  refine Spec.emit_step (w := ow 34) (fun _ _ => rfl) fun c34 vs41 e41 h34 => ?_
  set LE := decide ((ow N - ow 1).toNat < 34) with hLE
  refine Spec.emit_step (w := b01 LE) (fun vs hv => by
      rw [sem_ltu ((hn1.mono (by ext_tac)).mono hv) (h34.mono hv),
        ow_toNat (by norm_num : 34 < 2 ^ 64)]
      unfold b01; simp only [hLE, decide_eq_true_eq]) fun le34 vs42 e42 hle => ?_
  have h42 : Ext vs35 vs42 := by ext_tac
  have hmask42 : Has vs42 mask 0xffffffff := by
    have := (hmask.mono (by ext_tac))
    exact this.mono (by ext_tac)
  have hz42 := hz35.mono h42
  have hone42 := hone35.mono h42
  have hnw42 : Has vs42 nw (ow N) := hnw39.mono (by ext_tac)
  have hZ42 := hZ35.mono h42
  have p1 : powSat (oddP M) (N % 2 ^ (6 - 6)) = 1 := by
    simp [powSat, Nat.mod_one]
  have s1 : powSat (oddP M) (2 ^ (6 - 6)) = oddP M := by
    simp only [Nat.sub_self, pow_zero, powSat, pow_one]
    omega
  refine Spec.gen_step (gPowSat_spec ρ₀ (mask := mask) (zr := zr) (one := one) (n := nw)
      (N := N) (z := oddP M) hN hModd.pos 6 one Zb le_rfl)
    (fun vs hv => ⟨hmask42.mono hv, hz42.mono hv, hone42.mono hv, hnw42.mono hv,
      by rw [p1]; exact hone42.mono hv, by rw [s1]; exact hZ42.mono hv⟩)
    fun pS vs43 e43 hpS => ?_
  have h43 : Ext vs35 vs43 := by ext_tac
  refine Spec.gen_step (gNe_spec ρ₀ (zr := zr) (x := pS) (y := Mg)
      (X := ow (powSat (oddP M) (N % 64))) (Y := ow (oddP GM)))
    (fun vs hv => ⟨(hz35.mono h43).mono hv, hpS.mono hv, (hMg35.mono h43).mono hv⟩)
    fun dP vs44 e44 hdP => ?_
  have h44 : Ext vs35 vs44 := h43.trans e44
  set PS := decide (ow (powSat (oddP M) (N % 64)) = ow (oddP GM)) with hPS
  refine Spec.emit_step (w := b01 PS) (fun vs hv => by
      refine (sem_xor (hdP.mono hv) ((hone35.mono h44).mono hv)).trans ?_
      rw [hPS, b01_ne]) fun eqP vs45 e45 heqP => ?_
  refine Spec.emit_step (w := b01 (LE && PS)) (fun vs hv =>
      (sem_and ((hle.mono (by ext_tac)).mono hv) (heqP.mono hv)).trans
        (b01_and _ _)) fun okP vs46 e46 hokP => ?_
  have hb46 : Ext vs39 vs46 := by ext_tac
  refine Spec.emit_step (w := b01 (!(Z1 || M1) || (LE && PS))) (fun vs hv =>
      (sem_or ((hboth.mono hb46).mono hv) (hokP.mono hv)).trans (b01_or _ _))
    fun okM vs47 e47 hokM => ?_
  have hE47 : Ext vs35 vs47 := by ext_tac
  have hfinal : (EQ && (NB || SM) && (!(Z1 || M1) || (LE && PS))) =
      powEqM B (BitVec.toInt (BitVec.ofNat 64 N)) GM ((GE : ℤ) - 4096) := by
    have hfbb : |fbI| ≤ 1100 := by
      rw [hfbI, abs_le]; unfold peE; rw [← hE]; omega
    have h1 : (EQ && (NB || SM)) = decide ((BitVec.ofNat 64 N).toInt * fbI = egI) := by
      rw [hEQ, hNB, hSM]
      exact exp_test hN hfbb (by rw [hegI]; omega) (by rw [hegI]; omega)
    have h64 : ∀ k : ℕ, k < 2 ^ 55 → k < 2 ^ 64 := fun k h => lt_of_lt_of_le h (by norm_num)
    have h1' : (1 : ℕ) < 2 ^ 64 := by norm_num
    have hZ : Z1 = !decide (oddP M = 1) := by
      rw [hZ1]; by_cases h : oddP M = 1 <;> simp [h, ow_inj (h64 _ hZlt) h1']
    have hMm : M1 = !decide (oddP GM = 1) := by
      rw [hM1]; by_cases h : oddP GM = 1 <;> simp [h, ow_inj (h64 _ hGlt) h1']
    set n := (BitVec.ofNat 64 N).toInt with hndef
    have hn : n = if N < 2 ^ 63 then (N : ℤ) else (N : ℤ) - 2 ^ 64 := by
      rw [hndef, BitVec.toInt_eq_toNat_cond, ow_toNat hN]
      split_ifs <;> omega
    have hLEn : LE = decide (0 < n ∧ n ≤ 34) := by
      rw [hLE]
      refine decide_eq_decide.2 ?_
      rw [BitVec.toNat_sub, ow_toNat hN, ow_toNat (by norm_num : 1 < 2 ^ 64), hn]
      split_ifs <;> omega
    have h2 : (!(Z1 || M1) || (LE && PS)) =
        (decide (oddP M = 1 ∧ oddP GM = 1) || (decide (0 < n) && decide (n ≤ 34) &&
          decide (powSat (oddP M) n.toNat = oddP GM))) := by
      rw [hZ, hMm, hLEn, Bool.not_or, Bool.not_not, Bool.not_not, ← Bool.decide_and,
        ← Bool.decide_and (0 < n)]
      congr 1
      by_cases h : 0 < n ∧ n ≤ 34
      · have e1 : N % 64 = n.toNat := by
          have : N < 2 ^ 63 := by
            by_contra hc
            rw [ite_eq_right hc] at hn
            omega
          rw [ite_eq_left this] at hn
          omega
        rw [decide_eq_true h, Bool.true_and, Bool.true_and, hPS, e1]
        refine decide_eq_decide.2 ⟨fun hh => ?_, fun hh => by rw [hh]⟩
        have := congrArg BitVec.toNat hh
        have hp : powSat (oddP M) n.toNat < 2 ^ 64 :=
          lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        rwa [ow_toNat hp, ow_toNat (by omega)] at this
      · rw [decide_eq_false h, Bool.false_and, Bool.false_and]
    rw [h1, h2]
    rfl
  refine Spec.last (Spec.emit (w := ow (if powEqM B (BitVec.toInt (BitVec.ofNat 64 N)) GM
      ((GE : ℤ) - 4096) then 1 else 0)) (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨?_, trivial⟩) fun _ _ _ h => h.1
  rw [sem_and (((hokE.mono hE47)).mono hv) (hokM.mono hv), b01_and, hfinal]
  cases powEqM B (BitVec.toInt (BitVec.ofNat 64 N)) GM ((GE : ℤ) - 4096) <;> rfl

/-- The inputs `inp 0` (`bw`), `inp 1` (`n`), `inp 2` (`gM`), `inp 3` (`gE + 4096`). -/
def gPowEqX : Gen ℕ := do
  let bw ⇐ Gen.emit (.inp 0)
  let nw ⇐ Gen.emit (.inp 1)
  let gM ⇐ Gen.emit (.inp 2)
  let gE ⇐ Gen.emit (.inp 3)
  gPowEq bw nw gM gE

/-- The exact check as MathriIR, on the four words on top of the context. -/
def powEqIR (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gPowEqX 0).1 (gPowEqX 0).2

theorem powEqIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ)
    {wb wn wm we : BitVec 64} (h0 : ρ.word 0 = wb) (h1 : ρ.word 1 = wn) (h2 : ρ.word 2 = wm)
    (h3 : ρ.word 3 = we) (hB : wb.toNat < 2 ^ 63) (hBz : wb.toNat ≠ 0) (hGM0 : 0 < wm.toNat)
    (hGM : wm.toNat < 2 ^ 55) (hGE1 : 2096 ≤ we.toNat) (hGE2 : we.toNat ≤ 6096) :
    (powEqIR Γ).evalP pool ρ =
      (if powEqM wb.toNat wn.toInt wm.toNat ((we.toNat : ℤ) - 4096) then 1 else 0) := by
  have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
  have hBz' : wb.toNat % 2 ^ 63 ≠ 0 := by rwa [Nat.mod_eq_of_lt hB]
  have hS : Spec ρ gPowEqX (fun vs => vs = []) (fun o vs => Has vs o
      (ow (if powEqM wb.toNat wn.toInt wm.toNat ((we.toNat : ℤ) - 4096) then 1 else 0))) := by
    unfold gPowEqX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wb) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wn) (fun _ _ => by rw [← h1]; rfl) fun xn vs2 e2 hxn => ?_
    refine Spec.emit_step (w := wm) (fun _ _ => by rw [← h2]; rfl) fun xm vs3 e3 hxm => ?_
    refine Spec.emit_step (w := we) (fun _ _ => by rw [← h3]; rfl) fun xe vs4 e4 hxe => ?_
    have hn : BitVec.toInt (BitVec.ofNat 64 wn.toNat) = wn.toInt := by
      rw [show BitVec.ofNat 64 wn.toNat = wn from ow' wn]
    have hg := gPowEq_spec ρ (bw := xb) (nw := xn) (gM := xm) (gEw := xe) (B := wb.toNat)
      (N := wn.toNat) (GM := wm.toNat) (GE := we.toNat) hB hBz' wn.isLt hGM0 hGM hGE1 hGE2
    rw [hn] at hg
    exact Spec.last hg (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac),
      by rw [ow']; exact hxn.mono (by ext_tac), by rw [ow']; exact hxm.mono (by ext_tac),
      by rw [ow']; exact hxe.mono hv⟩) fun _ _ _ h => h
  generalize hG : gPowEqX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold powEqIR
  rw [hG]
  have key : (Lin.compile (fun _ e => e) Γ G.1 G.2).evalP pool ρ =
      ow (if powEqM wb.toNat wn.toInt wm.toNat ((we.toNat : ℤ) - 4096) then 1 else 0) := by
    refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2
      (· = ow (if powEqM wb.toNat wn.toInt wm.toNat ((we.toNat : ℤ) - 4096) then 1 else 0))
      fun Γ' ρ' e hrel => ?_
    rw [List.nil_append] at hrun hhas
    rw [hrel, hrun, hhas.2]
  rw [key]
  cases powEqM wb.toNat wn.toInt wm.toNat ((we.toNat : ℤ) - 4096) <;> rfl

end Mathri.Rootn
