/-
The 128-bit Payne–Hanek reduction of the correctly rounded `sinf`, for `|x| ≥ 2^20`.

`|x| = m·2^(b-150)` (`m` the 24-bit significand, `b` the biased exponent). The table row
`W_b = Q_b mod 2^128`, `Q_b` within 1 of `2^(b-23)/π`, is held in four 32-bit limbs; the product
`F = m·W_b mod 2^128` is exact in 64-bit integer arithmetic:

    P3 = m·w3; P2 = m·w2 + (P3 >> 32); P1 = m·w1 + (P2 >> 32); P0 = m·w0 + (P1 >> 32)
    fhi = (P0 << 32) + (P1 mod 2^32); flo = ((P2 mod 2^32) << 32) + (P3 mod 2^32)

`F·2^-120` is `|x|·128/π` modulo 256 up to `2^-96`. The index is the top byte of `fhi`, rounded:
`r = fhi + 2^55`, `idx = r >> 56`, `rem = (r mod 2^56) - 2^55`; the reduced argument
`t = RN(cvt(rem - lb)·2^-56 + cvt(lb·2^45 + (flo >> 19))·2^-101)`, `lb = fhi mod 256`, where both
conversions and both scalings are exact: one rounding in all.
-/
import Mathri.Sin.F32.CR.Fast
import Mathri.Sin.F32.PH

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^-56`. -/
def w2m56 : Nat := 0x3c70000000000000
/-- `2^-101`. -/
def w2m101 : Nat := 0x39a0000000000000

/-- The 128-bit product `m·W_b mod 2^128`, as `(fhi, flo)`. -/
def crPHW (T0 T1 T2 T3 : List (BitVec 64)) (ux : BitVec 32) : BitVec 64 × BitVec 64 :=
  let m : BitVec 64 := ((ux &&& 0x7fffff#32) + 0x800000#32).setWidth 64
  let b : BitVec 32 := (ux >>> 23) &&& 0xff#32
  let P3 := m * T3.getD (b.toNat % T3.length) 0
  let P2 := m * T2.getD (b.toNat % T2.length) 0 + (P3 >>> 32)
  let P1 := m * T1.getD (b.toNat % T1.length) 0 + (P2 >>> 32)
  let P0 := m * T0.getD (b.toNat % T0.length) 0 + (P1 >>> 32)
  ((P0 <<< 32) + (P1 &&& 0xffffffff#64), ((P2 &&& 0xffffffff#64) <<< 32) + (P3 &&& 0xffffffff#64))

/-- The reduction: the reduced argument `t` and the table index. -/
def crPHF (T0 T1 T2 T3 : List (BitVec 64)) (ux : BitVec 32) : Binary64 × BitVec 32 :=
  let f := crPHW T0 T1 T2 T3 ux
  let r := f.1 + 0x80000000000000#64
  let rem := (r &&& 0xffffffffffffff#64) - 0x80000000000000#64
  let lb := f.1 &&& 0xff#64
  (cvt64F (rem - lb) * ExecFloat.Binary.ofNatBits w2m56 +
      cvt64F ((lb <<< 45) + (f.2 >>> 19)) * ExecFloat.Binary.ofNatBits w2m101,
    (r >>> 56).setWidth 32)

/-- The limbs of a 128-bit word. -/
def crLimbs (W : ℕ) : List ℕ := [W / 2 ^ 96 % 2 ^ 32, W / 2 ^ 64 % 2 ^ 32, W / 2 ^ 32 % 2 ^ 32, W % 2 ^ 32]

/-- A row of the tables: the limbs of `Q_b mod 2^128` (`Q_b = phQ lo (b + 32)`), and `Q_b` within 1
of `2^(b-23)/π` (`phRowOK`). -/
def crRowOK (lo hi : ℚ) (T0 T1 T2 T3 : List (BitVec 64)) (b : ℕ) : Bool :=
  let W := (phQ lo (b + 32) % 2 ^ 128).toNat
  phRowOK lo hi (b + 32) && (T0.getD b 0).toNat == W / 2 ^ 96 % 2 ^ 32 &&
    (T1.getD b 0).toNat == W / 2 ^ 64 % 2 ^ 32 && (T2.getD b 0).toNat == W / 2 ^ 32 % 2 ^ 32 &&
    (T3.getD b 0).toNat == W % 2 ^ 32

/-- The limb arithmetic. -/
theorem crLimbs_mul (q0 q1 q2 q3 : ℕ) :
    let P3 := q3
    let P2 := q2 + P3 / 2 ^ 32
    let P1 := q1 + P2 / 2 ^ 32
    let P0 := q0 + P1 / 2 ^ 32
    let fhi := (P0 * 2 ^ 32 % 2 ^ 64 + P1 % 2 ^ 32) % 2 ^ 64
    let flo := (P2 % 2 ^ 32 * 2 ^ 32 + P3 % 2 ^ 32) % 2 ^ 64
    (fhi * 2 ^ 64 + flo) % 2 ^ 128 = (q0 * 2 ^ 96 + q1 * 2 ^ 64 + q2 * 2 ^ 32 + q3) % 2 ^ 128 ∧
      fhi < 2 ^ 64 ∧ flo < 2 ^ 64 := by
  intro P3 P2 P1 P0 fhi flo
  refine ⟨?_, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩
  omega

theorem crPHW_toNat (T0 T1 T2 T3 : List (BitVec 64)) (w : ℕ) (hw : w < 2 ^ 32)
    (h0 : (T0.getD (w / 2 ^ 23 % 256 % T0.length) 0).toNat < 2 ^ 32)
    (h1 : (T1.getD (w / 2 ^ 23 % 256 % T1.length) 0).toNat < 2 ^ 32)
    (h2 : (T2.getD (w / 2 ^ 23 % 256 % T2.length) 0).toNat < 2 ^ 32)
    (h3 : (T3.getD (w / 2 ^ 23 % 256 % T3.length) 0).toNat < 2 ^ 32) :
    let m := w % 2 ^ 23 + 2 ^ 23
    let q0 := m * (T0.getD (w / 2 ^ 23 % 256 % T0.length) 0).toNat
    let q1 := m * (T1.getD (w / 2 ^ 23 % 256 % T1.length) 0).toNat
    let q2 := m * (T2.getD (w / 2 ^ 23 % 256 % T2.length) 0).toNat
    let q3 := m * (T3.getD (w / 2 ^ 23 % 256 % T3.length) 0).toNat
    let P3 := q3
    let P2 := q2 + P3 / 2 ^ 32
    let P1 := q1 + P2 / 2 ^ 32
    let P0 := q0 + P1 / 2 ^ 32
    (crPHW T0 T1 T2 T3 (BitVec.ofNat 32 w)).1.toNat = (P0 * 2 ^ 32 % 2 ^ 64 + P1 % 2 ^ 32) % 2 ^ 64 ∧
      (crPHW T0 T1 T2 T3 (BitVec.ofNat 32 w)).2.toNat =
        (P2 % 2 ^ 32 * 2 ^ 32 + P3 % 2 ^ 32) % 2 ^ 64 := by
  intro m q0 q1 q2 q3 P3 P2 P1 P0
  have hw' : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have hm : (((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64).toNat = m := by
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
  have hm24 : m < 2 ^ 24 := by omega
  have b0 : q0 < 2 ^ 56 := by
    have := Nat.mul_lt_mul'' hm24 h0; simpa [q0] using this.trans_le (by norm_num)
  have b1 : q1 < 2 ^ 56 := by
    have := Nat.mul_lt_mul'' hm24 h1; simpa [q1] using this.trans_le (by norm_num)
  have b2 : q2 < 2 ^ 56 := by
    have := Nat.mul_lt_mul'' hm24 h2; simpa [q2] using this.trans_le (by norm_num)
  have b3 : q3 < 2 ^ 56 := by
    have := Nat.mul_lt_mul'' hm24 h3; simpa [q3] using this.trans_le (by norm_num)
  have cm : (0xffffffff#64).toNat = 2 ^ 32 - 1 := rfl
  have hq0 : m * (T0.getD (w / 2 ^ 23 % 256 % T0.length) 0).toNat = q0 := rfl
  have hq1 : m * (T1.getD (w / 2 ^ 23 % 256 % T1.length) 0).toNat = q1 := rfl
  have hq2 : m * (T2.getD (w / 2 ^ 23 % 256 % T2.length) 0).toNat = q2 := rfl
  have hq3 : m * (T3.getD (w / 2 ^ 23 % 256 % T3.length) 0).toNat = q3 := rfl
  have hP2 : P2 = q2 + q3 / 2 ^ 32 := rfl
  have hP1 : P1 = q1 + P2 / 2 ^ 32 := rfl
  have hP0 : P0 = q0 + P1 / 2 ^ 32 := rfl
  have hP3 : P3 = q3 := rfl
  clear_value P0 P1 P2 P3 q0 q1 q2 q3 m
  unfold crPHW
  simp only []
  -- each product and sum, without wrapping
  have e3 : ((((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64) *
      T3.getD (((BitVec.ofNat 32 w >>> 23) &&& 0xff#32).toNat % T3.length) 0).toNat = P3 := by
    rw [BitVec.toNat_mul, hm, hb, hq3, hP3]; exact Nat.mod_eq_of_lt (by omega)
  generalize (((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64) *
      T3.getD (((BitVec.ofNat 32 w >>> 23) &&& 0xff#32).toNat % T3.length) 0 = V3 at e3 ⊢
  have e2 : ((((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64) *
      T2.getD (((BitVec.ofNat 32 w >>> 23) &&& 0xff#32).toNat % T2.length) 0 + V3 >>> 32).toNat =
      P2 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hm, hb, e3,
      Nat.shiftRight_eq_div_pow, hq2]
    omega
  generalize (((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64) *
      T2.getD (((BitVec.ofNat 32 w >>> 23) &&& 0xff#32).toNat % T2.length) 0 + V3 >>> 32 = V2
    at e2 ⊢
  have e1 : ((((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64) *
      T1.getD (((BitVec.ofNat 32 w >>> 23) &&& 0xff#32).toNat % T1.length) 0 + V2 >>> 32).toNat =
      P1 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hm, hb, e2,
      Nat.shiftRight_eq_div_pow, hq1]
    omega
  generalize (((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64) *
      T1.getD (((BitVec.ofNat 32 w >>> 23) &&& 0xff#32).toNat % T1.length) 0 + V2 >>> 32 = V1
    at e1 ⊢
  have e0 : ((((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64) *
      T0.getD (((BitVec.ofNat 32 w >>> 23) &&& 0xff#32).toNat % T0.length) 0 + V1 >>> 32).toNat =
      P0 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hm, hb, e1,
      Nat.shiftRight_eq_div_pow, hq0]
    omega
  generalize (((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).setWidth 64) *
      T0.getD (((BitVec.ofNat 32 w >>> 23) &&& 0xff#32).toNat % T0.length) 0 + V1 >>> 32 = V0
    at e0 ⊢
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_and, cm, e0, e1,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  · rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_and, cm, e2, e3,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega

/-- The words after the product: the index, the high part `rem - lb` (signed) and the low part. -/
theorem crPH_words (f1 f2 : BitVec 64) :
    let r := f1 + 0x80000000000000#64
    let rem := (r &&& 0xffffffffffffff#64) - 0x80000000000000#64
    let lb := f1 &&& 0xff#64
    ((r >>> 56).setWidth 32).toNat = (f1.toNat + 2 ^ 55) % 2 ^ 64 / 2 ^ 56 ∧
      (rem - lb).toInt = (((f1.toNat + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 : ℕ) : ℤ) - 2 ^ 55 -
        ((f1.toNat % 256 : ℕ) : ℤ) ∧
      ((lb <<< 45) + (f2 >>> 19)).toInt = ((f1.toNat % 256 * 2 ^ 45 + f2.toNat / 2 ^ 19 : ℕ) : ℤ) := by
  intro r rem lb
  have h1 := f1.isLt
  have h2 := f2.isLt
  have c55 : (0x80000000000000#64).toNat = 2 ^ 55 := rfl
  have c56 : (0xffffffffffffff#64).toNat = 2 ^ 56 - 1 := rfl
  have cff : (0xff#64).toNat = 2 ^ 8 - 1 := rfl
  have hr : r.toNat = (f1.toNat + 2 ^ 55) % 2 ^ 64 := by
    simp only [r]; rw [BitVec.toNat_add, c55]
  have hlb : lb.toNat = f1.toNat % 256 := by
    simp only [lb]; rw [BitVec.toNat_and, cff, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hr, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    have := Nat.mod_lt (f1.toNat + 2 ^ 55) (show 2 ^ 64 > 0 by norm_num)
    omega
  · have hrem : rem.toNat = ((f1.toNat + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 + (2 ^ 64 - 2 ^ 55)) % 2 ^ 64 := by
      simp only [rem]
      rw [BitVec.toNat_sub, BitVec.toNat_and, c56, c55, Nat.and_two_pow_sub_one_eq_mod, hr]
      omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, hrem, hlb]
    have ha : (f1.toNat + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by norm_num)
    have hd : f1.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
    generalize (f1.toNat + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 = a at ha ⊢
    generalize f1.toNat % 256 = d at hd ⊢
    split_ifs with h <;> push_cast <;> omega
  · have hL : ((lb <<< 45) + (f2 >>> 19)).toNat = f1.toNat % 256 * 2 ^ 45 + f2.toNat / 2 ^ 19 := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hlb,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have : f1.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
      omega
    rw [BitVec.toInt_eq_toNat_cond, hL]
    have : f1.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
    split_ifs with h
    · rfl
    · omega

/-- `rem - lb` is a multiple of 256, of at most 53 bits after the division. -/
theorem crPH_div (F1 : ℕ) : ∃ qq : ℤ,
    (((F1 + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 : ℕ) : ℤ) - 2 ^ 55 - ((F1 % 256 : ℕ) : ℤ) = qq * 256 ∧
      |qq| < 2 ^ 53 := by
  have h1 : (F1 + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 % 256 = F1 % 256 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2 ^ 56),
      Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2 ^ 64)]
    omega
  have h2 : (F1 + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by norm_num)
  have h3 : F1 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  generalize (F1 + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 = a at h1 h2 ⊢
  generalize F1 % 256 = d at h1 h3 ⊢
  refine ⟨((a : ℤ) - 2 ^ 55 - d) / 256, ?_, ?_⟩
  · omega
  · rw [abs_lt]; constructor <;> omega

theorem crPH_tc {qq : ℤ} {rr lbN F2q : ℕ} (hqq : (rr : ℤ) - 2 ^ 55 - lbN = qq * 256) :
    (qq : ℝ) * 2 ^ (-48 : ℤ) + ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-101 : ℤ) =
      ((rr : ℝ) - 2 ^ 55) / 2 ^ 56 + F2q / 2 ^ 101 := by
  have hq : (qq : ℝ) * 256 = (rr : ℝ) - 2 ^ 55 - lbN := by exact_mod_cast hqq.symm
  push_cast
  rw [show (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 by norm_num,
    show (2 : ℝ) ^ (-101 : ℤ) = 1 / 2 ^ 101 by norm_num]
  linear_combination (1 / 2 ^ 56 : ℝ) * hq

theorem crPH_low {a b : ℕ} (ha : a < 256) (hb : b < 2 ^ 45) :
    |((a * 2 ^ 45 + b : ℕ) : ℤ)| < 2 ^ 53 := by
  rw [abs_lt]; constructor <;> omega

set_option maxRecDepth 10000 in
theorem crPH_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits w2m56 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w2m56 : Binary64) = ((1 / 2 ^ 56 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits w2m101 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w2m101 : Binary64) = ((1 / 2 ^ 101 : ℚ) : ℝ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-- An integer times `2^e` is exact in binary64 when the integer has at most 53 bits. -/
theorem roundAt_int_mul (n e : ℤ) (hn : |n| < 2 ^ 53) (he : -1074 ≤ e) :
    Model.roundAt fmt ((n : ℝ) * 2 ^ e) = n * 2 ^ e :=
  roundAt_of_onGrid (onGrid_of_int n e hn he)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- The slow reduction: `t` is within `u·|T| + 2^-95` of `T = |x|·128/π - K`, `K ≡ idx (mod 256)`. -/
theorem crPH_spec {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi)
    {T0 T1 T2 T3 : List (BitVec 64)} (hl0 : T0.length = 256) (hl1 : T1.length = 256)
    (hl2 : T2.length = 256) (hl3 : T3.length = 256)
    (hrows : ∀ b, 147 ≤ b → b ≤ 254 → crRowOK lo hi T0 T1 T2 T3 b = true)
    (x : Binary32) (hx : F32.Fin32 x) (hbig : 2 ^ 20 ≤ |F32.val x|) :
    ∃ K : ℤ, ((crPHF T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.toNat : ℤ) =
        K % 256 ∧
      Fin64 (crPHF T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 ∧
      |(|F32.val x| * (128 / Real.pi) - K)| ≤ 1 / 2 + 1 / 2 ^ 50 ∧
      |val (crPHF T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 -
        (|F32.val x| * (128 / Real.pi) - K)| ≤ u * |(|F32.val x| * (128 / Real.pi) - K)| + 1 / 2 ^ 95 := by
  obtain ⟨hb0, hbx⟩ := ph_word (bmin := 147) (by norm_num) x hx (by norm_num; linarith)
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have h255 := F32.expField_ne_255 x hx
  have hval := F32.val_of_word x hx hb0
  generalize ExecFloat.Binary.toNatBits x = w at hw h255 hval hbx hb0 ⊢
  generalize hb : w / 2 ^ 23 % 256 = b at h255 hval hbx hb0
  have hb254 : b ≤ 254 := by omega
  -- the row
  have hrow := hrows b hbx hb254
  simp only [crRowOK, Bool.and_eq_true, beq_iff_eq] at hrow
  obtain ⟨⟨⟨⟨hrowOK, hr0⟩, hr1⟩, hr2⟩, hr3⟩ := hrow
  set Q := phQ lo (b + 32) with hQ
  set W := (Q % 2 ^ 128).toNat with hW
  have hWlt : W < 2 ^ 128 := by
    have := Int.emod_lt_of_pos Q (by norm_num : (0 : ℤ) < 2 ^ 128)
    have := Int.emod_nonneg Q (by norm_num : (2 : ℤ) ^ 128 ≠ 0)
    omega
  have hWQ : (W : ℤ) = Q % 2 ^ 128 := by
    rw [hW, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  have hidx : ∀ (T : List (BitVec 64)), T.length = 256 → w / 2 ^ 23 % 256 % T.length = b := by
    intro T hT; rw [hT, hb]; omega
  -- the product
  have hP := crPHW_toNat T0 T1 T2 T3 w hw
    (by rw [hidx T0 hl0, hr0]; omega) (by rw [hidx T1 hl1, hr1]; omega)
    (by rw [hidx T2 hl2, hr2]; omega) (by rw [hidx T3 hl3, hr3]; omega)
  simp only [hidx T0 hl0, hidx T1 hl1, hidx T2 hl2, hidx T3 hl3, hr0, hr1, hr2, hr3] at hP
  obtain ⟨hF1, hF2⟩ := hP
  set mN := w % 2 ^ 23 + 2 ^ 23 with hmN
  have hm24 : mN < 2 ^ 24 := by omega
  have hL := crLimbs_mul (mN * (W / 2 ^ 96 % 2 ^ 32)) (mN * (W / 2 ^ 64 % 2 ^ 32))
    (mN * (W / 2 ^ 32 % 2 ^ 32)) (mN * (W % 2 ^ 32))
  simp only [] at hL
  rw [← hF1, ← hF2] at hL
  obtain ⟨hLm, -, -⟩ := hL
  have hWsplit : mN * (W / 2 ^ 96 % 2 ^ 32) * 2 ^ 96 + mN * (W / 2 ^ 64 % 2 ^ 32) * 2 ^ 64 +
      mN * (W / 2 ^ 32 % 2 ^ 32) * 2 ^ 32 + mN * (W % 2 ^ 32) = mN * W := by
    have : W = W / 2 ^ 96 % 2 ^ 32 * 2 ^ 96 + W / 2 ^ 64 % 2 ^ 32 * 2 ^ 64 +
        W / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 + W % 2 ^ 32 := by omega
    conv_rhs => rw [this]
    ring
  rw [hWsplit] at hLm
  -- the words after the product
  set f := crPHW T0 T1 T2 T3 (BitVec.ofNat 32 w)
  obtain ⟨hidxw, hremw, hlow⟩ := crPH_words f.1 f.2
  generalize hF1v : f.1.toNat = F1 at hidxw hremw hlow hLm
  generalize hF2v : f.2.toNat = F2 at hlow hLm
  have hF1lt : F1 < 2 ^ 64 := hF1v ▸ f.1.isLt
  have hF2lt : F2 < 2 ^ 64 := hF2v ▸ f.2.isLt
  set J := mN * W / 2 ^ 128 with hJ
  have hmW : mN * W = F1 * 2 ^ 64 + F2 + J * 2 ^ 128 := by
    have : (F1 * 2 ^ 64 + F2) % 2 ^ 128 = F1 * 2 ^ 64 + F2 := Nat.mod_eq_of_lt (by
      have : F1 * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      omega)
    rw [this] at hLm
    have := Nat.div_add_mod (mN * W) (2 ^ 128)
    rw [hJ]; omega
  set c := (F1 + 2 ^ 55) / 2 ^ 64 with hc
  set idx := (F1 + 2 ^ 55) % 2 ^ 64 / 2 ^ 56 with hidxd
  set rr := (F1 + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 with hrr
  have hF1d : (F1 : ℤ) = idx * 2 ^ 56 + ((rr : ℤ) - 2 ^ 55) + c * 2 ^ 64 + 2 ^ 55 - 2 ^ 55 := by
    have h1 := Nat.div_add_mod (F1 + 2 ^ 55) (2 ^ 64)
    have h2 := Nat.div_add_mod ((F1 + 2 ^ 55) % 2 ^ 64) (2 ^ 56)
    omega
  set z := Q / 2 ^ 128 with hz
  have hQz : Q = W + z * 2 ^ 128 := by
    have := Int.mul_ediv_add_emod Q (2 ^ 128); rw [← hWQ] at this; linarith
  refine ⟨idx + 256 * (c + J + mN * z), ?_, ?_⟩
  · rw [show (crPHF T0 T1 T2 T3 (BitVec.ofNat 32 w)).2 =
      ((f.1 + 0x80000000000000#64) >>> 56).setWidth 32 from rfl, hidxw]
    have : idx < 256 := by
      have := Nat.mod_lt (F1 + 2 ^ 55) (show 2 ^ 64 > 0 by norm_num); omega
    omega
  -- the two parts of t, exactly
  obtain ⟨⟨h56f, h56v⟩, ⟨h101f, h101v⟩⟩ := crPH_consts
  push_cast at h56v h101v
  set lbN := F1 % 256 with hlbN
  set F2q := F2 / 2 ^ 19 with hF2q
  set F2r := F2 % 2 ^ 19 with hF2r
  have hlb : lbN < 256 := Nat.mod_lt _ (by norm_num)
  have hrrlt : rr < 2 ^ 56 := Nat.mod_lt _ (by norm_num)
  have hF2qb : F2q < 2 ^ 45 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hF2lt)
  have hF2rb : F2r < 2 ^ 19 := Nat.mod_lt _ (by norm_num)
  obtain ⟨qq, hqq, hqqb⟩ := crPH_div F1
  rw [← hrr, ← hlbN] at hqq
  set rem := ((f.1 + 0x80000000000000#64) &&& 0xffffffffffffff#64) - 0x80000000000000#64
  set lb := f.1 &&& 0xff#64
  have hA := cvt64_spec (rem - lb)
  have hB := cvt64_spec ((lb <<< 45) + (f.2 >>> 19))
  rw [hremw, hqq] at hA
  rw [hlow] at hB
  obtain ⟨hAf, hAv⟩ := hA
  obtain ⟨hBf, hBv⟩ := hB
  have hAv' : val (cvt64F (rem - lb)) = qq * 2 ^ (8 : ℤ) := by
    rw [hAv]; push_cast; rw [show ((qq : ℝ) * 256) = qq * 2 ^ (8 : ℤ) by norm_num]
    exact roundAt_int_mul qq 8 hqqb (by norm_num)
  have hLb : |((lbN * 2 ^ 45 + F2q : ℕ) : ℤ)| < 2 ^ 53 := crPH_low hlb hF2qb
  have hBv' : val (cvt64F ((lb <<< 45) + (f.2 >>> 19))) = ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (0 : ℤ) := by
    rw [hBv, zpow_zero, mul_one]
    have := roundAt_int_mul ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) 0 hLb (by norm_num)
    rw [zpow_zero, mul_one] at this; exact_mod_cast this
  have hAm : Fin64 (cvt64F (rem - lb) * ExecFloat.Binary.ofNatBits w2m56) :=
    mul_fin hAf h56f (by
      rw [hAv', h56v]; refine fin_le ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (8 : ℤ)),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 56)]
      have : |(qq : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hqqb.le
      calc |(qq : ℝ)| * 2 ^ (8 : ℤ) * (1 / 2 ^ 56) ≤ 2 ^ 53 * 2 ^ (8 : ℤ) * (1 / 2 ^ 56) := by gcongr
        _ ≤ 18446744073709551616 := by norm_num)
  have hAmv : val (cvt64F (rem - lb) * ExecFloat.Binary.ofNatBits w2m56) = qq * 2 ^ (-48 : ℤ) := by
    rw [mul_val hAm, hAv', h56v]
    rw [show (qq : ℝ) * 2 ^ (8 : ℤ) * (1 / 2 ^ 56) = qq * 2 ^ (-48 : ℤ) by norm_num; ring]
    exact roundAt_int_mul qq (-48) hqqb (by norm_num)
  have hBm : Fin64 (cvt64F ((lb <<< 45) + (f.2 >>> 19)) * ExecFloat.Binary.ofNatBits w2m101) :=
    mul_fin hBf h101f (by
      rw [hBv', h101v]; refine fin_le ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (0 : ℤ)),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 101)]
      have : |(((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hLb.le
      calc |(((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) : ℝ)| * 2 ^ (0 : ℤ) * (1 / 2 ^ 101) ≤
            2 ^ 53 * 2 ^ (0 : ℤ) * (1 / 2 ^ 101) := by gcongr
        _ ≤ 18446744073709551616 := by norm_num)
  have hBmv : val (cvt64F ((lb <<< 45) + (f.2 >>> 19)) * ExecFloat.Binary.ofNatBits w2m101) =
      ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-101 : ℤ) := by
    rw [mul_val hBm, hBv', h101v]
    rw [show (((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) : ℝ) * 2 ^ (0 : ℤ) * (1 / 2 ^ 101) =
      ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-101 : ℤ) by norm_num]
    exact roundAt_int_mul _ (-101) hLb (by norm_num)
  obtain ⟨Tc, hTc⟩ : ∃ Tc : ℝ,
      Tc = qq * 2 ^ (-48 : ℤ) + ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-101 : ℤ) := ⟨_, rfl⟩
  have hTc' : Tc = ((rr : ℝ) - 2 ^ 55) / 2 ^ 56 + F2q / 2 ^ 101 := hTc.trans (crPH_tc hqq)
  have hTcb : |Tc| ≤ 1 / 2 + 1 / 2 ^ 56 := by
    rw [hTc']
    have h1 : (rr : ℝ) < 2 ^ 56 := by exact_mod_cast hrrlt
    have h2 : (F2q : ℝ) < 2 ^ 45 := by exact_mod_cast hF2qb
    have h3 : (0 : ℝ) ≤ rr := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ F2q := Nat.cast_nonneg _
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ F2q / 2 ^ 101 := by positivity
      have : -(1 / 2 : ℝ) ≤ ((rr : ℝ) - 2 ^ 55) / 2 ^ 56 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    · have : ((rr : ℝ) - 2 ^ 55) / 2 ^ 56 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have : (F2q : ℝ) / 2 ^ 101 ≤ 1 / 2 ^ 56 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  have htf : Fin64 (cvt64F (rem - lb) * ExecFloat.Binary.ofNatBits w2m56 +
      cvt64F ((lb <<< 45) + (f.2 >>> 19)) * ExecFloat.Binary.ofNatBits w2m101) :=
    add_fin hAm hBm (by rw [hAmv, hBmv, ← hTc]; exact fin_le (by linarith))
  have hte : |val (cvt64F (rem - lb) * ExecFloat.Binary.ofNatBits w2m56 +
      cvt64F ((lb <<< 45) + (f.2 >>> 19)) * ExecFloat.Binary.ofNatBits w2m101) - Tc| ≤
      u * |Tc| + η := by
    rw [add_val htf, hAmv, hBmv, ← hTc]; exact roundAt_err _
  have hdef : (crPHF T0 T1 T2 T3 (BitVec.ofNat 32 w)).1 =
      cvt64F (rem - lb) * ExecFloat.Binary.ofNatBits w2m56 +
        cvt64F ((lb <<< 45) + (f.2 >>> 19)) * ExecFloat.Binary.ofNatBits w2m101 := rfl
  rw [hdef]
  refine ⟨htf, ?_⟩
  generalize val (cvt64F (rem - lb) * ExecFloat.Binary.ofNatBits w2m56 +
      cvt64F ((lb <<< 45) + (f.2 >>> 19)) * ExecFloat.Binary.ofNatBits w2m101) = t at hte ⊢
  -- the real identity: T - Tc = (F2 mod 2^19 + m·ε)·2^-120
  have hnear := phQ_near hlo hhi hrowOK
  rw [← hQ] at hnear
  set P : ℝ := 2 ^ (((b + 32 : ℕ) : ℤ) - 55)
  have hπ := Real.pi_pos
  have habs : |F32.val x| = mN * (P / 2 ^ 127) := by
    rw [hval, abs_mul, abs_mul]
    have hs : |(if w / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    have hp : (2 : ℝ) ^ ((b : ℤ) - 150) = P / 2 ^ 127 := by
      rw [show (b : ℤ) - 150 = (((b + 32 : ℕ) : ℤ) - 55) + (-127) by push_cast; ring,
        zpow_add₀ two_ne_zero]
      norm_num [P]; ring
    rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity), hp, hmN]
    push_cast; ring
  have key : ((mN : ℤ) : ℝ) * Q = (((idx : ℤ) * 2 ^ 56 + ((rr : ℤ) - 2 ^ 55) + (c : ℤ) * 2 ^ 64) *
      2 ^ 64 + ((F2q * 2 ^ 19 + F2r : ℕ) : ℤ) + ((J : ℤ) + mN * z) * 2 ^ 128 : ℤ) := by
    have h1 : (mN : ℤ) * Q = (((mN * W : ℕ) : ℤ)) + mN * z * 2 ^ 128 := by
      push_cast; rw [hQz]; ring
    have h2 : F2q * 2 ^ 19 + F2r = F2 := Nat.div_add_mod' F2 (2 ^ 19)
    have h3 : (F1 : ℤ) = idx * 2 ^ 56 + ((rr : ℤ) - 2 ^ 55) + c * 2 ^ 64 := by linarith [hF1d]
    have hZ : (mN : ℤ) * Q = (((idx : ℤ) * 2 ^ 56 + ((rr : ℤ) - 2 ^ 55) + (c : ℤ) * 2 ^ 64) *
        2 ^ 64 + ((F2q * 2 ^ 19 + F2r : ℕ) : ℤ) + ((J : ℤ) + mN * z) * 2 ^ 128 : ℤ) := by
      rw [h1, hmW, h2]; push_cast
      linear_combination (2 ^ 64 : ℤ) * h3
    rw [← Int.cast_mul, hZ]
  set K : ℤ := idx + 256 * (c + J + mN * z) with hK
  have e : |F32.val x| * (128 / Real.pi) - K - Tc = ((F2r : ℝ) + mN * (P / Real.pi - Q)) / 2 ^ 120 := by
    rw [habs, hTc']
    push_cast at key ⊢
    rw [hK]; push_cast
    linear_combination (1 / 2 ^ 120 : ℝ) * key
  have hε : |(F2r : ℝ) + mN * (P / Real.pi - Q)| ≤ 2 ^ 19 + 2 ^ 24 := by
    have h1 : (0 : ℝ) ≤ F2r := Nat.cast_nonneg _
    have h2 : (F2r : ℝ) < 2 ^ 19 := by exact_mod_cast hF2rb
    have h3 : |(mN : ℝ) * (P / Real.pi - Q)| ≤ 2 ^ 24 := by
      rw [abs_mul, Nat.abs_cast, abs_sub_comm]
      have : (mN : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm24.le
      calc (mN : ℝ) * |(Q : ℝ) - P / Real.pi| ≤ 2 ^ 24 * 1 :=
            mul_le_mul this hnear (abs_nonneg _) (by positivity)
        _ = 2 ^ 24 := by ring
    have := abs_add_le (F2r : ℝ) (mN * (P / Real.pi - Q))
    rw [abs_of_nonneg h1] at this
    linarith
  have hd : |(|F32.val x| * (128 / Real.pi) - K) - Tc| ≤ (2 ^ 19 + 2 ^ 24) / 2 ^ 120 := by
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)]
    exact div_le_div_of_nonneg_right hε (by positivity)
  generalize |F32.val x| * (128 / Real.pi) - K = T at hd ⊢
  have hu : u = 1 / 9007199254740992 := by norm_num
  have hη : η ≤ 1 / 2 ^ 200 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hTT : |Tc| ≤ |T| + (2 ^ 19 + 2 ^ 24) / 2 ^ 120 := by
    have := abs_sub_abs_le_abs_sub Tc T; rw [abs_sub_comm] at hd; linarith
  constructor
  · have := abs_sub_abs_le_abs_sub T Tc
    have : (2 ^ 19 + 2 ^ 24 : ℝ) / 2 ^ 120 + 1 / 2 ^ 56 ≤ 1 / 2 ^ 50 := by norm_num
    linarith
  · have e2 : t - T = (t - Tc) - (T - Tc) := by ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [hu] at hte ⊢
    have h1 : 1 / 9007199254740992 * |Tc| ≤
        1 / 9007199254740992 * (|T| + (2 ^ 19 + 2 ^ 24) / 2 ^ 120) :=
      mul_le_mul_of_nonneg_left hTT (by norm_num)
    have : (1 : ℝ) / 9007199254740992 * ((2 ^ 19 + 2 ^ 24) / 2 ^ 120) + 1 / 2 ^ 200 +
        (2 ^ 19 + 2 ^ 24) / 2 ^ 120 ≤ 1 / 2 ^ 95 := by norm_num
    linarith

end Mathri.Sin
