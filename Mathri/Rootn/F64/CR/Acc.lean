/-
The accurate path of the correctly rounded binary64 `rootn` (and of `rootn_in`), on naturals, and
what it guarantees. From the word `W` of `a = |x|` (`Mathri.Log2.l64AccW`) and `n` with
`|n| ≥ 2`:

    (S1, S2) = paLog D W                      log2 a ≈ (S1 - S2)/2^320       (`pow`'s)
    S' = ⌊|S1 - S2|/2^64⌋
    N = |n| (2^63 for INT64_MIN), sN = 63 - e with e the exponent of RN(N): Dn = N·2^sN ∈ [2^62,
        2^64)
    V = rcp Dn qw                             ≈ 2^333/Dn, qw the word of RN(2^64/RN(Dn))
    T = ⌊S'·V/2^(333 - sN)⌋                   ≈ |log2 a/n|·2^256
    Toff = 2048·2^256 ± T                     sign: (S1 < S2) xor (n < 0)
    word = paOut (paExp D Toff) (Toff/2^256)  (`rtAcc`; `rtAccIn` with `paOutIn`)

`T` is within `1.75` units of `|log2 a/n|·2^256` (`rtToff_err`: `1/2` from `S'`, `1/4` from `V`,
`1` from the floor, `2^-22` from `paLog`), so `pow`'s `paAcc_near_t` applies: unless the word is
`paUnd` it holds `RN(a^(1/n))` (`rtAcc_spec`). `rtAcc` is `paUnd` only next to a midpoint, and
no midpoint is ever `a^(1/n)` for `|n| ≥ 2` (`rt_noMid`): `rootn_cr` fails there.
-/
module

public import Mathri.Pow.F64.CR.AccSpec
public import Mathri.Pow.F64.CR.Und
public import Mathri.Pow.F64.IN.AccOut
public import Mathri.Rootn.F64.CR.Rcp
import Mathri.Log2.F64.Spec
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The model -/

/-- `|n|` as a natural, for the word `n`: `2^63` for `INT64_MIN`. -/
def rtN (n : ℕ) : ℕ := if 2 ^ 63 ≤ n then 2 ^ 64 - n else n

/-- The biased exponent `e + 1023` of `RN(|n|)`, from the word `dw` of `cvt64(|n|)` (signed: the
sign bit of `INT64_MIN`'s is masked). -/
def rtEw (dw : ℕ) : ℕ := dw / 2 ^ 52 % 2048

/-- `sN = 63 - e`. -/
def rtSh (dw : ℕ) : ℕ := 63 - (rtEw dw - 1023)

/-- `T ≈ |log2 a/n|·2^256` from `S1`, `S2`, `N`, the word `dw` of `RN(N)` and the word `qw` of
`q0 = RN(2^64/RN(N·2^sN))`. -/
def rtT (S1 S2 N dw qw : ℕ) : ℕ :=
  (if S1 < S2 then S2 - S1 else S1 - S2) / 2 ^ 64 * rcp (N * 2 ^ rtSh dw) qw / 2 ^ (333 - rtSh dw)

/-- `Toff ≈ (2048 + log2 a/n)·2^256`; `nneg` is `n < 0`. -/
def rtToff (S1 S2 N dw qw : ℕ) (nneg : Bool) : ℕ :=
  if decide (S1 < S2) != nneg then 2048 * 2 ^ 256 - rtT S1 S2 N dw qw
  else 2048 * 2 ^ 256 + rtT S1 S2 N dw qw

/-- `Toff` from `W` and the words `n`, `dw`, `qw`. -/
def rtTW (D : PAccData) (W n dw qw : ℕ) : ℕ :=
  rtToff (paLog D W).1 (paLog D W).2 (rtN n) dw qw (decide (2 ^ 63 ≤ n))

/-- **The accurate path of `rootn_cr`**: the word of `RN(a^(1/n))`, or `paUnd`. -/
def rtAcc (D : PAccData) (W n dw qw : ℕ) : ℕ :=
  paOut (paExp D (rtTW D W n dw qw)) (rtTW D W n dw qw / 2 ^ 256)

/-- **The accurate path of `rootn_in`**: an enclosure word (`Mathri.F64.InN64`), or a binary64
near `a^(1/n)` with the top bit set. -/
def rtAccIn (D : PAccData) (W n dw qw : ℕ) : ℕ :=
  paOutIn (paExp D (rtTW D W n dw qw)) (rtTW D W n dw qw / 2 ^ 256)

/-! ## What the words `dw`, `qw` are -/

/-- `dw` is the word of `RN(N)` and `qw` that of `RN(2^64/RN(N·2^sN))`, `1 ≤ N ≤ 2^63`. -/
def RtWords (N dw qw : ℕ) : Prop :=
  1 ≤ N ∧ N ≤ 2 ^ 63 ∧ 1023 ≤ rtEw dw ∧ rtEw dw ≤ 1086 ∧
    2 ^ 62 ≤ N * 2 ^ rtSh dw ∧ N * 2 ^ rtSh dw < 2 ^ 64 ∧ RcpQ0 (N * 2 ^ rtSh dw) qw

/-! ## The error -/

/-- The floor of a quotient of naturals. -/
private theorem rt_floor (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hb']; exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hb', add_mul, one_mul]; exact_mod_cast Nat.lt_div_mul_add (a := a) hb

/-- **The exponent**: `rtToff` within `3` units of `(2048 + L/n)·2^256` for `S1 - S2` within
`paLog_err`'s bounds of `L·2^320`; `T < 2^267`. -/
theorem rtToff_err {S1 S2 N dw qw : ℕ} {nneg : Bool} {L : ℝ} (hw : RtWords N dw qw)
    (hL : |L| ≤ 1075)
    (hS : (|(S1 : ℝ) - S2 - L * 2 ^ 320| ≤ |L| * 2 ^ 320 / 2 ^ 270 + 1) ∨
      (1 / 512 ≤ |L| ∧ |(S1 : ℝ) - S2 - L * 2 ^ 320| ≤ 2 ^ 43)) :
    |(rtToff S1 S2 N dw qw nneg : ℝ) -
        (2048 + (if nneg then -1 else 1) * L / N) * 2 ^ 256| ≤ 3 ∧
      rtT S1 S2 N dw qw < 2 ^ 267 := by
  obtain ⟨hN1, hN63, he1, -, hDn1, hDn2, hq⟩ := hw
  obtain ⟨sh, hshd⟩ : ∃ sh, sh = rtSh dw := ⟨_, rfl⟩
  have hsh : sh ≤ 63 := by rw [hshd]; unfold rtSh; omega
  rw [← hshd] at hDn1 hDn2 hq
  obtain ⟨S, hSd⟩ : ∃ S, S = if S1 < S2 then S2 - S1 else S1 - S2 := ⟨_, rfl⟩
  obtain ⟨S', hS'd⟩ : ∃ S', S' = S / 2 ^ 64 := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V, V = rcp (N * 2 ^ sh) qw := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = rtT S1 S2 N dw qw := ⟨_, rfl⟩
  rw [← hTd]
  have hT : T = S' * V / 2 ^ (333 - sh) := by
    rw [hTd, hS'd, hSd, hVd, hshd]; unfold rtT; rfl
  have hSD : (S : ℝ) = |(S1 : ℝ) - S2| := by
    rw [hSd]; split_ifs with h
    · have h' : (S1 : ℝ) < S2 := by exact_mod_cast h
      rw [Nat.cast_sub h.le, abs_of_neg (by linarith only [h'])]; ring
    · have h' : (S2 : ℝ) ≤ S1 := by exact_mod_cast not_lt.1 h
      rw [Nat.cast_sub (not_lt.1 h), abs_of_nonneg (by linarith only [h'])]
  have hA : |L * 2 ^ 320| = |L| * 2 ^ 320 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 320)]
  -- the error of `S` against `|L|·2^320`
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℝ, δ ≤ 2 ^ 61 ∧ |(S1 : ℝ) - S2 - L * 2 ^ 320| ≤ δ := by
    rcases hS with h | ⟨-, h⟩
    · refine ⟨_, ?_, h⟩
      have e : |L| * 2 ^ 320 / 2 ^ 270 = |L| * 2 ^ 50 := by ring
      have h1 := mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ 2 ^ 50 by positivity)
      have h2 : (1075 : ℝ) * 2 ^ 50 + 1 ≤ 2 ^ 61 := by norm_num
      rw [e]; linarith only [h1, h2]
    · exact ⟨_, by norm_num, h⟩
  have hSA : |(S : ℝ) - |L| * 2 ^ 320| ≤ δ := by
    rw [hSD, ← hA]; exact (abs_abs_sub_abs_le_abs_sub _ _).trans hδS
  have hSup : (S : ℝ) ≤ 1076 * 2 ^ 320 := by
    have h1 := (abs_le.1 hSA).2
    have h2 := mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ 2 ^ 320 by positivity)
    have h3 : (2 : ℝ) ^ 61 ≤ 2 ^ 320 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h3, hδ]
  -- the floor of `S/2^64`
  have hb64 : ((2 ^ 64 : ℕ) : ℝ) = 2 ^ 64 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨hS'1, hS'2⟩ : (S' : ℝ) ≤ S / 2 ^ 64 ∧ (S : ℝ) / 2 ^ 64 < S' + 1 := by
    have h := rt_floor S (b := 2 ^ 64) (Nat.two_pow_pos 64)
    rwa [← hS'd, hb64] at h
  have hS'up : (S' : ℝ) ≤ 1076 * 2 ^ 256 := by
    refine hS'1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have e : (1076 : ℝ) * 2 ^ 256 * 2 ^ 64 = 1076 * 2 ^ 320 := by rw [mul_assoc, ← pow_add]
    rw [e]; exact hSup
  have hS'0 : (0 : ℝ) ≤ S' := by positivity
  -- the reciprocal
  have hV := (rcp_spec hDn1 hDn2 hq).1
  rw [← hVd] at hV
  obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = 2 ^ (333 - sh) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw']; positivity
  have hwsh : w * 2 ^ sh = 2 ^ 333 := by
    rw [hw', ← pow_add]; congr 1; omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith only [hNr]
  -- the floor of `S'·V/w`
  obtain ⟨hT1, hT2⟩ : (T : ℝ) ≤ S' * V / w ∧ (S' : ℝ) * V / w < T + 1 := by
    have h := rt_floor (S' * V) (b := 2 ^ (333 - sh)) (Nat.two_pow_pos _)
    rwa [← hT, Nat.cast_pow, Nat.cast_ofNat, ← hw', Nat.cast_mul] at h
  have hQ : |(S' : ℝ) * V / w - S' / N| ≤ 1 / 4 := by
    have e : (S' : ℝ) * V / w - S' / N = S' / w * (V - 2 ^ 333 / ((N * 2 ^ sh : ℕ) : ℝ)) := by
      rw [← hwsh, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp
    have h1 : (S' : ℝ) / w ≤ 1 / 8 := by
      rw [div_le_iff₀ hw0]
      have h2 : (2 : ℝ) ^ 270 ≤ w := by
        rw [hw']; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (1076 : ℝ) * 2 ^ 256 ≤ 1 / 8 * 2 ^ 270 := by
        have : (2 : ℝ) ^ 270 = 2 ^ 14 * 2 ^ 256 := by rw [← pow_add]
        rw [this, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h2, h3, hS'up]
    have h0 : (0 : ℝ) ≤ S' / w := div_nonneg hS'0 hw0.le
    rw [e, abs_mul, abs_of_nonneg h0]
    refine (mul_le_mul h1 hV (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hR : |(S' : ℝ) / N - S / (2 ^ 64 * N)| ≤ 1 := by
    have e : (S' : ℝ) / N - S / (2 ^ 64 * N) = (S' - S / 2 ^ 64) / N := by
      field_simp
    have h1 : |(S' : ℝ) - S / 2 ^ 64| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hS'1, hS'2]
    rw [e, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    linarith only [h1, hNr]
  have hE : δ / (2 ^ 64 * N) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hNr (show (0 : ℝ) ≤ 2 ^ 64 by positivity)
    have h2 : (2 : ℝ) ^ 61 ≤ 1 / 8 * (2 ^ 64 * 1) := by norm_num
    linarith only [h1, h2, hδ]
  have hTS : |(T : ℝ) - S / (2 ^ 64 * N)| ≤ 9 / 4 := by
    have h1 := abs_le.1 hQ
    have h2 := abs_le.1 hR
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hT1, hT2]
  have hSL : |(S : ℝ) / (2 ^ 64 * N) - |L| * 2 ^ 256 / N| ≤ 1 / 8 := by
    have e : (S : ℝ) / (2 ^ 64 * N) - |L| * 2 ^ 256 / N =
        (S - |L| * 2 ^ 320) / (2 ^ 64 * N) := by
      have : (2 : ℝ) ^ 320 = 2 ^ 256 * 2 ^ 64 := by rw [← pow_add]
      rw [this]; field_simp
    have hd : (0 : ℝ) < 2 ^ 64 * N := by positivity
    rw [e, abs_div, abs_of_pos hd]
    exact (div_le_div_of_nonneg_right hSA hd.le).trans hE
  have hLN : |L| * 2 ^ 256 / N ≤ 1075 * 2 ^ 256 := by
    rw [div_le_iff₀ hN0]
    have h1 := mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hNr
      (show (0 : ℝ) ≤ 1075 * 2 ^ 256 by positivity)
    linarith only [h1, h2]
  have hTlt : (T : ℝ) < 2 ^ 267 := by
    have h1 := (abs_le.1 hTS).2
    have h2 := (abs_le.1 hSL).2
    have h3 : (2 : ℝ) ^ 267 = 2048 * 2 ^ 256 := by
      rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, ← pow_add]
    have h4 : (2 : ℝ) ≤ 2 ^ 256 := by
      exact le_self_pow₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h3, h4, hLN]
  have hTlt' : T < 2 ^ 267 := by exact_mod_cast hTlt
  refine ⟨?_, hTlt'⟩
  have hTle : T ≤ 2048 * 2 ^ 256 := by
    have : (2 : ℕ) ^ 267 = 2048 * 2 ^ 256 := by
      rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_add]
    omega
  -- the sign
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = if S1 < S2 then -1 else 1 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = if nneg then -1 else 1 := ⟨_, rfl⟩
  rw [← hν]
  have hσ1 : σ = 1 ∨ σ = -1 := by rw [hσ]; split_ifs <;> simp
  have hν1 : ν = 1 ∨ ν = -1 := by rw [hν]; split_ifs <;> simp
  have hDS : (S1 : ℝ) - S2 = σ * S := by
    rw [hSD, hσ]; split_ifs with h
    · have h' : (S1 : ℝ) < S2 := by exact_mod_cast h
      rw [abs_of_neg (by linarith only [h'])]; ring
    · have h' : (S2 : ℝ) ≤ S1 := by exact_mod_cast not_lt.1 h
      rw [abs_of_nonneg (by linarith only [h'])]; ring
  have hTo : (rtToff S1 S2 N dw qw nneg : ℝ) = 2048 * 2 ^ 256 + σ * ν * T := by
    unfold rtToff
    rw [← hTd, hσ, hν]
    by_cases h1 : S1 < S2 <;> cases nneg <;>
      simp only [h1, decide_true, decide_false, Bool.bne_true, Bool.bne_false, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;>
      (try rw [Nat.cast_sub hTle]) <;> push_cast <;> ring
  have hfin : |σ * T - L * 2 ^ 256 / N| ≤ 3 := by
    have e : σ * T - L * 2 ^ 256 / N =
        σ * (T - S / (2 ^ 64 * N)) + ((S1 : ℝ) - S2 - L * 2 ^ 320) / (2 ^ 64 * N) := by
      have : (2 : ℝ) ^ 320 = 2 ^ 256 * 2 ^ 64 := by rw [← pow_add]
      rw [hDS, this]; field_simp; ring
    have hσa : |σ| = 1 := by rcases hσ1 with h | h <;> rw [h] <;> norm_num
    have hd : (0 : ℝ) < 2 ^ 64 * N := by positivity
    have h1 : |((S1 : ℝ) - S2 - L * 2 ^ 320) / (2 ^ 64 * N)| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos hd]
      exact (div_le_div_of_nonneg_right hδS hd.le).trans hE
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσa, one_mul]
    linarith only [hTS, h1]
  have e : (rtToff S1 S2 N dw qw nneg : ℝ) - (2048 + ν * L / N) * 2 ^ 256 =
      ν * (σ * T - L * 2 ^ 256 / N) := by
    rw [hTo]; ring
  have hνa : |ν| = 1 := by rcases hν1 with h | h <;> rw [h] <;> norm_num
  rw [e, abs_mul, hνa, one_mul]
  exact hfin

/-- `a^(1/n) = 2^(log2 a/n)` for `a > 0`. -/
theorem rt_rpow {a : ℝ} (ha : 0 < a) (n : ℤ) (hn : n ≠ 0) :
    a ^ ((1 : ℝ) / n) = (2 : ℝ) ^ (Real.logb 2 a / n) := by
  rw [Real.rpow_def_of_pos ha, Mathri.Real.two_rpow_eq, Real.logb]
  congr 1
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- The signed `n` of the word: `±N`. -/
theorem rt_toInt {n : BitVec 64} (_hn : n ≠ 0) :
    (n.toInt : ℝ) = (if 2 ^ 63 ≤ n.toNat then -1 else 1) * (rtN n.toNat : ℝ) := by
  have h := n.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  unfold rtN
  by_cases hc : 2 ^ 63 ≤ n.toNat
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right (by omega), Int.cast_sub,
      Nat.cast_sub h.le]
    push_cast; ring
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left (by omega)]
    push_cast; ring

/-- `a^(1/n)` within `64·c` of `(2^256 + R)·c`, `R = paExp D Toff`, `Toff = rtTW …`. -/
theorem rt_near {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n : BitVec 64} {dw qw : ℕ}
    (hw : RtWords (rtN n.toNat) dw qw) :
    let Toff := rtTW D (l64AccW x) n.toNat dw qw
    paExp D Toff < 2 ^ 256 ∧
      |val x ^ ((1 : ℝ) / n.toInt) -
          (2 ^ 256 + paExp D Toff : ℕ) * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304)| <
      64 * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304) := by
  intro Toff
  have hb := (abs_logb2_le64 hx hpos).trans (show (1074 : ℝ) ≤ 1075 by norm_num)
  have ht := (rtToff_err (nneg := decide (2 ^ 63 ≤ n.toNat)) hw hb
    (paLog_err hI hDL hD hRn hx hpos)).1
  have hN0 : (rtN n.toNat : ℝ) ≠ 0 := by
    have : 0 < rtN n.toNat := lt_of_lt_of_le one_pos hw.1
    exact_mod_cast this.ne'
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact absurd hw.1 (by decide)
  have hni : n.toInt ≠ 0 := by
    intro h; exact hn0 (BitVec.toInt_inj.1 (h.trans BitVec.toInt_zero.symm))
  have htn := rt_toInt hn0
  have e : Real.logb 2 (val x) / n.toInt =
      (if decide (2 ^ 63 ≤ n.toNat) then -1 else 1) * Real.logb 2 (val x) / rtN n.toNat := by
    rw [htn]
    simp only [decide_eq_true_eq]
    split_ifs <;> field_simp
  rw [rt_rpow hpos _ hni, e]
  exact paAcc_near_t hD ht

/-- **The accurate path of `rootn_cr`**: unless `rtAcc` is `paUnd`, its word is `RN(a^(1/n))`. -/
theorem rtAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n : BitVec 64} {dw qw : ℕ}
    (hw : RtWords (rtN n.toNat) dw qw)
    (hne : rtAcc D (l64AccW x) n.toNat dw qw ≠ paUnd) :
    rtAcc D (l64AccW x) n.toNat dw qw < 2 ^ 64 ∧
      RN64 (ExecFloat.Binary.ofNatBits (rtAcc D (l64AccW x) n.toNat dw qw))
        (val x ^ ((1 : ℝ) / n.toInt)) := by
  have h := rt_near hI hDL hD hRn hx hpos hw
  exact paOut_spec h.1 h.2 hne

/-- **Where `rtAcc` is `paUnd`**, a midpoint lies within `2^-248` of `a^(1/n)`. -/
theorem rtAcc_und {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n : BitVec 64} {dw qw : ℕ}
    (hw : RtWords (rtN n.toNat) dw qw)
    (hu : rtAcc D (l64AccW x) n.toNat dw qw = paUnd) :
    ∃ m, IsMid64 m ∧ |val x ^ ((1 : ℝ) / n.toInt) - m| < val x ^ ((1 : ℝ) / n.toInt) / 2 ^ 248 := by
  have h := rt_near hI hDL hD hRn hx hpos hw
  exact paOut_und h.1 h.2 hu

/-- **The interval accurate path**: below `2^63` its word is an enclosure of `a^(1/n)`; from
`2^63` it names a binary64 within `2^-248` of it. -/
theorem rtAccIn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n : BitVec 64} {dw qw : ℕ}
    (hw : RtWords (rtN n.toNat) dw qw) :
    (rtAccIn D (l64AccW x) n.toNat dw qw < 2 ^ 63 →
        InN64 (rtAccIn D (l64AccW x) n.toNat dw qw) (val x ^ ((1 : ℝ) / n.toInt))) ∧
      (2 ^ 63 ≤ rtAccIn D (l64AccW x) n.toNat dw qw →
        rtAccIn D (l64AccW x) n.toNat dw qw - 2 ^ 63 < 0x7ff0000000000000 ∧
        |val x ^ ((1 : ℝ) / n.toInt) -
            val (ExecFloat.Binary.ofNatBits (rtAccIn D
                (l64AccW x) n.toNat dw qw - 2 ^ 63) : Binary64)| <
          val x ^ ((1 : ℝ) / n.toInt) / 2 ^ 248) := by
  have h := rt_near hI hDL hD hRn hx hpos hw
  refine ⟨fun hlt => (paOutIn_spec h.1 h.2).1 hlt, fun hge => ?_⟩
  exact paOutIn_near h.1 h.2 hge

/-- **No midpoint is a root**: for `n ∉ {0, 1}`, `a^(1/n)` is never a binary64 midpoint. -/
theorem rt_noMid_ne {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n : ℤ} (hn0 : n ≠ 0)
    (hn1 : n ≠ 1)
    {m : ℝ} (hm : IsMid64 m) : val x ^ ((1 : ℝ) / n) ≠ m := by
  intro h
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hm0 : (val x) ^ (n : ℝ)⁻¹ = m := by rw [← one_div]; exact h
  have hmn : m ^ n = val x := by
    rw [← hm0, ← Real.rpow_intCast, ← Real.rpow_mul hpos.le, inv_mul_cancel₀ hnr,
      Real.rpow_one]
  obtain ⟨P, eb, hP, -, hPeb, hm⟩ := hm
  obtain ⟨M, e, hxe, hM, -⟩ := onGrid_val hx
  have h2 : ∀ z : ℤ, (0 : ℝ) < 2 ^ z := fun z => zpow_pos (by norm_num) z
  have hM0 : 0 < M := by
    have hMr : (0 : ℝ) < M := pos_of_mul_pos_left (hxe ▸ hpos) (h2 e).le
    exact_mod_cast hMr
  have hMlt : M < 2 ^ 53 := (le_abs_self M).trans_lt hM
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℤ) = M := ⟨M.toNat, by omega⟩
  have hxA : val x = (A : ℝ) * 2 ^ e := by
    have : (A : ℝ) = (M : ℝ) := by exact_mod_cast hA
    rw [this, hxe]
  have hA0 : 0 < A := by omega
  have hAlt : A < 2 ^ 53 := by
    have e53 : ((2 ^ 53 : ℕ) : ℤ) = 2 ^ 53 := by rw [Nat.cast_pow]; rfl
    omega
  set Q := 2 * P + 1 with hQ
  have hQodd : ∀ k : ℕ, Nat.Coprime (Q ^ k) 2 := fun k =>
    Nat.Coprime.pow_left k (Nat.coprime_two_right.2 ⟨P, hQ⟩)
  have hup : val x ≤ 2 ^ (1074 : ℤ) := by
    have h1 := (abs_le.1 (abs_logb2_le64 hx hpos)).2
    have h3 := (Real.logb_le_iff_le_rpow (by norm_num) hpos).1 h1
    have h4 : (2 : ℝ) ^ (1074 : ℝ) = 2 ^ (1074 : ℤ) := by
      rw [show (1074 : ℝ) = ((1074 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact h3.trans h4.le
  have hlo := f64_pos_ge hx hpos
  -- `m^k = Q^k·2^(k(eb - 1075))`
  have hmk : ∀ k : ℕ, m ^ k = ((Q ^ k : ℕ) : ℝ) * 2 ^ (((eb : ℤ) - 1075) * k) := fun k => by
    rw [hm, mul_pow, zpow_mul, zpow_natCast, Nat.cast_pow]
  rcases le_or_gt 0 n with hs | hs
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    have hk : 2 ≤ k := by omega
    rw [zpow_natCast, hmk, hxA] at hmn
    set f := ((eb : ℤ) - 1075) * k with hf
    have hdvd : Q ^ k ≤ A := by
      rcases le_total f e with c | c
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, e = f + j := ⟨(e - f).toNat, by omega⟩
        rw [hj, zpow_add₀ (by norm_num), zpow_natCast] at hmn
        have h1 : Q ^ k = A * 2 ^ j := by
          have h1r : ((Q ^ k : ℕ) : ℝ) = (A : ℝ) * 2 ^ j := by
            apply mul_right_cancel₀ (h2 f).ne'
            rw [hmn]; ring
          exact_mod_cast h1r
        have h3 : 2 ^ j ∣ Q ^ k := ⟨A, by rw [h1, Nat.mul_comm]⟩
        have h4 : 2 ^ j = 1 :=
          Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left j (hQodd k).symm) h3
        rw [h4, Nat.mul_one] at h1; omega
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, f = e + j := ⟨(f - e).toNat, by omega⟩
        rw [hj, zpow_add₀ (by norm_num), zpow_natCast] at hmn
        have h1 : A = Q ^ k * 2 ^ j := by
          have h1r : (A : ℝ) = ((Q ^ k : ℕ) : ℝ) * 2 ^ j := by
            apply mul_right_cancel₀ (h2 e).ne'
            rw [← hmn]; ring
          exact_mod_cast h1r
        rw [h1]; exact Nat.le_mul_of_pos_right _ (by positivity)
    rcases hPeb with hP52 | heb
    · have h1 : 2 ^ 53 ≤ Q := by rw [hQ, pow_succ']; omega
      have h3 : Q ≤ Q ^ k := Nat.le_self_pow (by omega) Q
      omega
    · have hm1 : m ≤ 2 ^ (-1021 : ℤ) := by
        rw [hm, heb]
        have h1 : (Q : ℝ) ≤ 2 ^ (54 : ℤ) := by
          have : Q ≤ 2 ^ 54 := by rw [hQ, pow_succ']; omega
          exact_mod_cast this
        have h3 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (54 : ℤ) * 2 ^ (((0 : ℕ) : ℤ) - 1075) := by
          rw [← zpow_add₀ (by norm_num)]; norm_num
        rw [h3]
        exact mul_le_mul_of_nonneg_right h1 (h2 _).le
      have hm00 : 0 ≤ m := by rw [hm]; exact mul_nonneg (by positivity) (h2 _).le
      have hm11 : m ≤ 1 := hm1.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
      have h4 : m ^ k ≤ m ^ 2 := pow_le_pow_of_le_one hm00 hm11 hk
      have h5 : m ^ 2 ≤ (2 ^ (-1021 : ℤ)) ^ 2 := pow_le_pow_left₀ hm00 hm1 2
      have h6 : ((2 : ℝ) ^ (-1021 : ℤ)) ^ 2 = 2 ^ (-2042 : ℤ) := by
        rw [sq, ← zpow_add₀ (by norm_num)]; norm_num
      have h7 : (2 : ℝ) ^ (-2042 : ℤ) < 2 ^ (-1074 : ℤ) :=
        zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      have h8 : m ^ k = val x := by rw [hmk, ← hf, hxA]; exact hmn
      linarith only [hlo, h4, h5, h6, h7, h8]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨(-n).toNat, by omega⟩
    have hk : 1 ≤ k := by omega
    rw [zpow_neg, zpow_natCast] at hmn
    have hm0' : m ^ k ≠ 0 := by
      intro h0; rw [h0, inv_zero] at hmn; exact hpos.ne hmn
    have h1 : val x * m ^ k = 1 := by rw [← hmn, inv_mul_cancel₀ hm0']
    set f := ((eb : ℤ) - 1075) * k with hf
    have h3 : ((A * Q ^ k : ℕ) : ℝ) * 2 ^ (e + f) = 1 := by
      rw [← h1, hmk, ← hf, hxA, zpow_add₀ (by norm_num), Nat.cast_mul]; ring
    have hQk : Q ^ k = 1 := by
      rcases le_or_gt 0 (e + f) with c | c
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, e + f = j := ⟨(e + f).toNat, by omega⟩
        rw [hj, zpow_natCast] at h3
        have h4 : A * Q ^ k * 2 ^ j = 1 := by exact_mod_cast h3
        exact Nat.eq_one_of_mul_eq_one_left (Nat.eq_one_of_mul_eq_one_right h4)
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, e + f = -j := ⟨(-(e + f)).toNat, by omega⟩
        rw [hj, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_eq_one_iff_eq (by positivity)]
          at h3
        have h4 : A * Q ^ k = 2 ^ j := by exact_mod_cast h3
        have h5 : Q ^ k ∣ 2 ^ j := ⟨A, by rw [← h4, Nat.mul_comm]⟩
        exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right j (hQodd k)) h5
    have hQ1 : Q = 1 := (Nat.pow_eq_one.1 hQk).resolve_right (by omega)
    have heb : eb = 0 := by
      rcases hPeb with h52 | h0
      · have : 0 < P := lt_of_lt_of_le (by positivity) h52
        omega
      · exact h0
    have h4 : val x = 2 ^ (((1075 : ℕ) * k : ℕ) : ℤ) := by
      rw [← hmn, hmk, hQk, heb, Nat.cast_one, one_mul, ← zpow_neg]
      congr 1; push_cast; ring
    have h5 : (2 : ℝ) ^ (1074 : ℤ) < 2 ^ (((1075 : ℕ) * k : ℕ) : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    linarith only [hup, h4, h5]

/-- **No midpoint is a root**: for `|n| ≥ 2`, `a^(1/n)` is never a binary64 midpoint. -/
theorem rt_noMid {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n : ℤ} (hn : 2 ≤ |n|)
    {m : ℝ} (hm : IsMid64 m) : val x ^ ((1 : ℝ) / n) ≠ m :=
  rt_noMid_ne hx hpos (by rintro rfl; simp at hn) (by rintro rfl; simp at hn) hm

end Mathri.Rootn
