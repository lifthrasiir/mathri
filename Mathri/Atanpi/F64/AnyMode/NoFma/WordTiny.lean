/-
A strict truncation of a tiny odd arc divided by π. With 2^52 ≤ M < 2^53,
the high word of (M << 11) · ceil(2^65 / π) locates the answer to within
two units of the last place of the product. Test the low ten bits before
discarding ten or eleven, according to the leading bit.
-/
module

public import Mathri.Atanpi.F64.TnSpec
public import Mathri.Atan.F64.CR.Fn
public import Mathri.F64.InShellM
public import Mathri.F64.EndsZ
import Mathri.Real.PiBounds
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.WordTiny

open Mathri.IR Mathri.F64 Mathri.Atanpi FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option maxRecDepth 2000
set_option exponentiation.threshold 2000

/-- The high word for the normalized significand M. -/
def prod (M : ℕ) : ℕ := M * 11743562013128004906 / 2 ^ 53

/-- The distance from a multiple of 1024 also suffices for multiples of 2048. -/
def clear (p : ℕ) : Prop := 1 ≤ p % 1024 ∧ p % 1024 ≤ 1022

def digits (p : ℕ) : ℕ := if p < 2 ^ 63 then p / 1024 else p / 2048 + 2 ^ 52

private theorem coefficient :
    11743562013128004905 + 1 / 2 < (2 : ℝ) ^ 65 / π ∧
    (2 : ℝ) ^ 65 / π < 11743562013128004906 := by
  rw [lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor
  · linarith only [pi_lt_d20]
  · linarith only [pi_gt_d20]

private theorem range {M : ℕ} (h0 : 2 ^ 52 ≤ M) (h1 : M < 2 ^ 53) :
    2 ^ 62 ≤ prod M ∧ prod M < 2 ^ 64 := by
  unfold prod
  omega

/-- In units U/4096, truncating the product loses less than one and rounding
the constant up gains less than 1/2. The nonlinear part costs less than 1/2. -/
private theorem near {G : ℝ → ℝ} (hg : TnReal G) {M : ℕ} (h0 : 2 ^ 52 ≤ M) (h1 : M < 2 ^ 53)
    {U : ℝ} (hu : 0 < U) (small : (M : ℝ) * U ≤ 1 / 2 ^ 32) :
    (prod M : ℝ) * U / 4096 - U / 4096 < G (M * U) ∧
      G (M * U) < (prod M : ℝ) * U / 4096 + 2 * U / 4096 := by
  have m0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have m1 : (M : ℝ) < 2 ^ 53 := by exact_mod_cast h1
  have he := hg ((M : ℝ) * U) (by rwa [abs_of_pos (by positivity)])
  rw [abs_of_pos (show 0 < (M : ℝ) * U by positivity), abs_le] at he
  have pl : (prod M : ℝ) * 2 ^ 53 ≤ M * 11743562013128004906 := by
    exact_mod_cast (show prod M * 2 ^ 53 ≤ M * 11743562013128004906 by unfold prod; omega)
  have pu : (M : ℝ) * 11743562013128004906 < (prod M + 1 : ℝ) * 2 ^ 53 := by
    exact_mod_cast (show M * 11743562013128004906 < (prod M + 1) * 2 ^ 53 by unfold prod; omega)
  have l := mul_lt_mul_of_pos_left coefficient.1 m0
  have h := mul_lt_mul_of_pos_left coefficient.2 m0
  simp only [div_eq_mul_inv] at l h
  have t : (prod M : ℝ) - 1 / 2 < (M : ℝ) * 4096 * π⁻¹ ∧
      (M : ℝ) * 4096 * π⁻¹ < (prod M : ℝ) + 1 := by
    constructor <;> linarith only [l, h, pl, pu, m1]
  have ts := mul_lt_mul_of_pos_right t.1 hu
  have te := mul_lt_mul_of_pos_right t.2 hu
  rw [one_div] at he
  have mm := mul_lt_mul_of_pos_right m1 hu
  constructor
  · linarith only [ts, he.1, mm]
  · linarith only [te, he.2, mm, hu]

private theorem word (e m : ℕ) (e1 : 1 ≤ e) (m0 : 2 ^ 52 ≤ m) (m1 : m ≤ 2 ^ 53) :
    wordAbs ((e - 1) * 2 ^ 52 + m) = m * (2 : ℝ) ^ ((e : ℤ) - 1075) := by
  unfold wordAbs
  rcases m1.eq_or_lt with eq | lt
  · subst m
    rw [show ((e - 1) * 2 ^ 52 + 2 ^ 53) / 2 ^ 52 = e + 1 by omega,
      show ((e - 1) * 2 ^ 52 + 2 ^ 53) % 2 ^ 52 = 0 by omega]
    push_cast
    rw [show (e : ℤ) + 1 - 1075 = (e : ℤ) - 1075 + 1 by omega, zpow_add₀ (by norm_num)]
    ring
  rw [show ((e - 1) * 2 ^ 52 + m) / 2 ^ 52 = e by omega,
    show 2 ^ 52 + ((e - 1) * 2 ^ 52 + m) % 2 ^ 52 = m by omega]

private theorem bounds {G : ℝ → ℝ} (hg : TnReal G) {M E : ℕ} (h0 : 2 ^ 52 ≤ M)
    (h1 : M < 2 ^ 53) (he : 5 ≤ E) (hh : E ≤ 990)
    (hc : clear (prod M)) :
    let a := (E - 3) * 2 ^ 52 + digits (prod M)
    let v := G ((M : ℝ) * 2 ^ ((E : ℤ) - 1075))
    2 ^ 52 ≤ a ∧ a + 1 < 0x7ff0000000000000 ∧ wordAbs a < v ∧ v < wordAbs (a + 1) := by
  dsimp only
  let U : ℝ := 2 ^ ((E : ℤ) - 1075)
  have hu : 0 < U := two_zpow_pos _
  have s : (M : ℝ) * U ≤ 1 / 2 ^ 32 := by
    have m : (M : ℝ) < 2 ^ 53 := by exact_mod_cast h1
    have e : U ≤ (2 : ℝ) ^ (-85 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (mul_le_mul m.le e hu.le (by positivity)).trans (by norm_num)
  obtain ⟨lo, hi⟩ := near hg h0 h1 hu s
  obtain ⟨hp, hq⟩ := range h0 h1
  unfold clear at hc
  generalize prod M = p at *
  unfold digits
  split_ifs with h
  · have b : 2 ^ 52 ≤ p / 1024 := by omega
    have c : p / 1024 + 1 ≤ 2 ^ 53 := by omega
    refine ⟨by omega, by omega, ?_⟩
    have l : ((p / 1024 : ℕ) : ℝ) * 1024 + 1 ≤ p := by exact_mod_cast (show p / 1024 * 1024 + 1 ≤ p by omega)
    have u : (p : ℝ) + 2 ≤ (((p / 1024 + 1 : ℕ) : ℝ)) * 1024 := by
      exact_mod_cast (show p + 2 ≤ (p / 1024 + 1) * 1024 by omega)
    have sc : (2 : ℝ) ^ (((E - 2 : ℕ) : ℤ) - 1075) = U / 4 := by
      rw [show ((E - 2 : ℕ) : ℤ) - 1075 = (E : ℤ) - 1075 - 2 by omega, zpow_sub₀ (by norm_num)]
      norm_num [U]
    rw [show E - 3 = E - 2 - 1 by omega, Nat.add_assoc, word _ _ (by omega) b (by omega),
      word _ _ (by omega) (by omega) c, sc]
    exact ⟨lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_right l hu.le]) lo,
      lt_of_lt_of_le hi (by linarith only [mul_le_mul_of_nonneg_right u hu.le])⟩
  have b : 2 ^ 52 ≤ p / 2048 := by omega
  have c : p / 2048 + 1 ≤ 2 ^ 53 := by omega
  refine ⟨by omega, by omega, ?_⟩
  have l : ((p / 2048 : ℕ) : ℝ) * 2048 + 1 ≤ p := by
    exact_mod_cast (show p / 2048 * 2048 + 1 ≤ p by omega)
  have u : (p : ℝ) + 2 ≤ (((p / 2048 + 1 : ℕ) : ℝ)) * 2048 := by
    exact_mod_cast (show p + 2 ≤ (p / 2048 + 1) * 2048 by omega)
  have sc : (2 : ℝ) ^ (((E - 1 : ℕ) : ℤ) - 1075) = U / 2 := by
    rw [show ((E - 1 : ℕ) : ℤ) - 1075 = (E : ℤ) - 1075 - 1 by omega, zpow_sub₀ (by norm_num)]
    norm_num [U]
  rw [show (E - 3) * 2 ^ 52 + (p / 2048 + 2 ^ 52) = (E - 1 - 1) * 2 ^ 52 + p / 2048 by omega,
    Nat.add_assoc, word _ _ (by omega) b (by omega), word _ _ (by omega) (by omega) c, sc]
  exact ⟨lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_right l hu.le]) lo,
    lt_of_lt_of_le hi (by linarith only [mul_le_mul_of_nonneg_right u hu.le])⟩

/-- The product of the normalized input with a fixed reciprocal of π. -/
def top (w : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (((w <<< 11 ||| 0x8000000000000000#64).toNat * 11743562013128004906) / 2 ^ 64)

def answer (w p : BitVec 64) : Binary64 :=
  d64 (((w &&& 0xfff0000000000000#64) - 0x0030000000000000#64) +
    if p.toNat < 2 ^ 63 then p >>> 10 else (p >>> 11) + 0x0010000000000000#64).toNat

private theorem mask (w : BitVec 64) :
    (w &&& 0x000fffffffffffff#64).toNat = w.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and, show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem top_eq (w : BitVec 64) :
    (top w).toNat = prod (2 ^ 52 + w.toNat % 2 ^ 52) := by
  have hm : (w <<< 11 ||| 0x8000000000000000#64) =
      ((w &&& 0x000fffffffffffff#64) + 0x0010000000000000#64) <<< 11 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ (by
      rw [BitVec.and_assoc, show 0x000fffffffffffff#64 &&& 0x0010000000000000#64 = 0#64 from rfl]
      simp)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  have hp := (range (M := 2 ^ 52 + w.toNat % 2 ^ 52) (by omega) (by omega)).2
  unfold prod at hp ⊢
  rw [top, hm, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_add, mask,
    show (0x0010000000000000#64).toNat = 2 ^ 52 by rfl, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show w.toNat % 2 ^ 52 + 2 ^ 52 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (w.toNat % 2 ^ 52 + 2 ^ 52) * 2 ^ 11 < 2 ^ 64 by omega)]
  rw [show (w.toNat % 2 ^ 52 + 2 ^ 52) * 2 ^ 11 * 11743562013128004906 =
      2 ^ 11 * ((2 ^ 52 + w.toNat % 2 ^ 52) * 11743562013128004906) by ring,
    show (2 : ℕ) ^ 64 = 2 ^ 11 * 2 ^ 53 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num)]
  exact Nat.mod_eq_of_lt hp

private theorem val_at {a : ℕ} (h : 2 ^ 52 ≤ a) (hu : a < 0x7ff0000000000000) :
    val (d64 a) = wordAbs a := by
  have b : ExecFloat.Binary.toNatBits (d64 a) = a := toNatBits_ofNatBits_lt _ (by omega)
  have f : Fin64 (d64 a) := by rw [Fin64, fin_iff_word64, b]; omega
  rw [sp64_val_sign f (by rw [b]; omega), b, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)]

private theorem join (w u v : BitVec 64) (h : u &&& v = 0#64) :
    (w &&& u) + (w &&& v) = w &&& (u ||| v) := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ ?_, ← BitVec.and_or_distrib_left]
  rw [BitVec.and_comm w u, BitVec.and_assoc, ← BitVec.and_assoc w w, BitVec.and_self,
    BitVec.and_comm w v, ← BitVec.and_assoc, h]
  simp

private theorem base_add (w : BitVec 64) :
    (w &&& 0xfff0000000000000#64) - 0x0030000000000000#64 =
    (w &&& wSgn64) + (((w &&& 0x7fffffffffffffff#64) -
      ((w &&& 0x7fffffffffffffff#64) &&& 0x000fffffffffffff#64)) -
      0x0030000000000000#64) := by
  have splitWord : (w &&& 0x7fffffffffffffff#64) -
      ((w &&& 0x7fffffffffffffff#64) &&& 0x000fffffffffffff#64) =
      w &&& 0x7ff0000000000000#64 := by
    rw [BitVec.and_assoc, BitVec.sub_eq_iff_eq_add, join _ _ _ rfl]
    rfl
  rw [splitWord, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, ← BitVec.add_assoc,
    join _ _ _ rfl]
  rfl

private theorem signed_add (w v : BitVec 64) :
    v ^^^ (w &&& wSgn64) = v + (w &&& wSgn64) := by
  unfold wSgn64
  by_cases hw : w < 0x8000000000000000#64
  · rw [and_sign_lt w hw]
    simp
  apply BitVec.eq_of_toNat_eq
  rw [and_sign_ge w hw, toNat_xor_sign64, BitVec.toNat_add]
  rfl

private theorem rest (a : BitVec 64) (E : ℕ) (h : E = a.toNat / 2 ^ 52) (he : 5 ≤ E) :
    a - (a &&& 0x000fffffffffffff#64) - 0x0030000000000000#64 =
      BitVec.ofNat 64 ((E - 3) * 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  have l : (a &&& 0x000fffffffffffff#64) ≤ a := by
    rw [BitVec.le_def, mask]; exact Nat.mod_le _ _
  have z : (a - (a &&& 0x000fffffffffffff#64)).toNat = E * 2 ^ 52 := by
    rw [BitVec.toNat_sub_of_le l, mask]; omega
  have small : 0x0030000000000000#64 ≤ a - (a &&& 0x000fffffffffffff#64) := by
    rw [BitVec.le_def, z]
    change 3 * 2 ^ 52 ≤ E * 2 ^ 52
    omega
  have hE : E * 2 ^ 52 < 2 ^ 64 := by rw [← z]; exact BitVec.isLt _
  have k : (E - 3) * 2 ^ 52 < 2 ^ 64 :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ 3)).trans_lt hE
  rw [BitVec.toNat_sub_of_le small, z, show (0x0030000000000000#64).toNat = 3 * 2 ^ 52 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt k, Nat.sub_mul]

private theorem norm (p : BitVec 64) :
    (if p.toNat < 2 ^ 63 then p >>> 10 else (p >>> 11) + 0x0010000000000000#64) =
      BitVec.ofNat 64 (digits p.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h := p.isLt
  unfold digits
  split
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt h)).symm
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0x0010000000000000#64).toNat = 2 ^ 52 by rfl, BitVec.toNat_ofNat]

private theorem answer_eq (x : Binary64) (p : BitVec 64) {E : ℕ}
    (hE : E = ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52)
    (he : 5 ≤ E) (hh : E ≤ 990) :
    answer (bits64 x) p = a64Sgn (d64 ((E - 3) * 2 ^ 52 + digits p.toNat)) x := by
  let a := (E - 3) * 2 ^ 52 + digits p.toNat
  have ph := p.isLt
  have ha : a < 2 ^ 63 := by dsimp only [a, digits]; split <;> omega
  have ba : ExecFloat.Binary.toNatBits (d64 a) = a := toNatBits_ofNatBits_lt _ (by omega)
  have bd := rest (absW x) E (by rw [sp64_absW, hE]) he
  change answer (bits64 x) p = a64Sgn (d64 a) x
  unfold answer a64Sgn
  have b : bits64 (d64 a) = BitVec.ofNat 64 a := by rw [bits64, ba]
  rw [base_add, norm, b, signed_add]
  unfold absW at bd
  rw [bd, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm]
private theorem from_pos {k : ℕ} {v : ℝ} (l : 2 ^ 52 ≤ k) (u : k + 1 < 0x7ff0000000000000)
    (vl : wordAbs k < v) (vh : v < wordAbs (k + 1)) : TruncOK (d64 k) v := by
  have ha : adjW k (k + 1) = true := by
    simp only [adjW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact .inl ⟨⟨⟨by omega, by omega⟩, trivial⟩, u⟩
  have tr := truncOK_of_adjW ha ((val_at l (by omega)).trans_lt vl)
    (vh.trans_eq (val_at (show 2 ^ 52 ≤ k + 1 by omega) u).symm)
  rwa [zW, ite_eq_left (by omega)] at tr


/-- The word result is a strict truncation on either sign of the input. -/
theorem strict {G : ℝ → ℝ} (hg : TnReal G) (odd : ∀ t, G (-t) = -G t) {x : Binary64}
    (hd : tnDom x) (hc : clear (top (bits64 x)).toNat) :
    TruncOK (answer (bits64 x) (top (bits64 x))) (G (val x)) := by
  have fx := (tnDom_in hd).1
  let a := ExecFloat.Binary.toNatBits x % 2 ^ 63
  let E := a / 2 ^ 52
  let M := 2 ^ 52 + a % 2 ^ 52
  have sub : ((absW x) - 0x0050000000000000#64).toNat < 0x3da0000000000000 := hd
  rw [BitVec.toNat_sub, sp64_absW, show (0x0050000000000000#64).toNat = 22517998136852480 by rfl] at sub
  have he : 5 ≤ E ∧ E ≤ 990 := by dsimp only [E, a]; omega
  have m0 : 2 ^ 52 ≤ M := by unfold M; omega
  have m1 : M < 2 ^ 53 := by unfold M; omega
  have ht : (top (bits64 x)).toNat = prod M := by
    rw [top_eq, show (bits64 x).toNat = ExecFloat.Binary.toNatBits x from word64_toNat x]
    unfold M a
    rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  rw [ht] at hc
  rw [answer_eq x _ rfl he.1 he.2, ht]
  let k := (E - 3) * 2 ^ 52 + digits (prod M)
  obtain ⟨hl, hh, vl, vh⟩ := bounds hg m0 m1 he.1 he.2 hc
  have heq : G (wordAbs a) = G ((M : ℝ) * 2 ^ ((E : ℤ) - 1075)) := rfl
  have hv : TruncOK (d64 k) (G (wordAbs a)) := by
    rw [heq]
    exact from_pos hl hh vl vh
  have hn : 2 ^ 52 ≤ a := by unfold E at he; omega
  rw [sp64_sgn, sp64_val_sign fx hn]
  split
  · rw [one_mul]; exact hv
  · rw [neg_one_mul, odd]; exact truncOK_neg hv

/-- Reject remainders zero and 1023 modulo 1024. -/
def apart (p : BitVec 64) : Bool :=
  decide (((p - 1#64) &&& 1023#64).toNat < (1022#64).toNat)

theorem apart_clear (w : BitVec 64) (hp : apart (top w) = true) :
    clear (top w).toNat := by
  have lo : 2 ^ 62 ≤ (top w).toNat := by
    rw [top_eq]; exact (range (by omega) (by omega)).1
  rw [apart, decide_eq_true_eq, BitVec.toNat_and, show (1023#64).toNat = 2 ^ 10 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, show (1#64).toNat = 1 by rfl]; omega),
    show (1#64).toNat = 1 by rfl, show (1022#64).toNat = 1022 by rfl] at hp
  unfold clear
  omega

/-- The domain of the small-arc estimate, tested on a word. -/
def domain (w : BitVec 64) : Bool :=
  decide (((w &&& 0x7fffffffffffffff#64) - 0x0050000000000000#64).toNat < (0x3da0000000000000#64).toNat)

/-- Use the product if its low bits settle the question. -/
def pick (w : BitVec 64) (slow : Binary64) : Binary64 :=
  if (if domain w then apart (top w) else false) then
    answer w (top w)
  else slow

/-- Either use the old truncation, or establish strictness directly from the product. -/
theorem pick_ok {G : ℝ → ℝ} (hg : TnReal G) (odd : ∀ t, G (-t) = -G t)
    (x : Binary64) (slow : Binary64) :
    pick (bits64 x) slow = slow ∨ TruncOK (pick (bits64 x) slow) (G (val x)) := by
  have e : domain (bits64 x) = true ↔ tnDom x := decide_eq_true_iff
  by_cases q : apart (top (bits64 x)) = true
  · by_cases ht : tnDom x
    · have t := e.2 ht
      right
      have h := strict hg odd ht (apart_clear _ q)
      rw [pick, ite_eq_left t, ite_eq_left q]
      exact h
    have nt := mt e.1 ht
    left
    rw [pick, ite_eq_right nt, ite_eq_right (by decide)]
  left
  cases h : domain (bits64 x) <;>
    simp only [pick, h, Bool.false_eq_true, ite_false, ite_true, q]

/-- On a normal input, p is approximately M·4096/π in the notation above.
A remainder of zero or 1023 asks for the old accurate path. -/
def fastIR (inside : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .let_ "m" (.note (.rem "Use the high word of the normalized significand times ceil(2^65/pi).") <|
    .or (.shl (v# 1) 11) (.word 0x8000000000000000#64))
  (.let_ "p" (.umulhi (v# 0) (.word 0xa2f9836e4e44152a#64))
  (let h := Exp.ult (.and (.isub (v# 0) (.word 1#64)) (.word 1023#64)) (.word 1022#64)
   let dom := Exp.ult (.isub (v# 2) (.word 0x0050000000000000#64)) (.word 0x3da0000000000000#64)
   let slow := truncEndsIR (.let_ "ux" (v# 3) (acc _))
   let ans := truncEndsIR
     (.let_ "b" (.isub (.and (v# 3) (.word 0xfff0000000000000#64)) (.word 0x0030000000000000#64)) <|
      .ofBits64 (.iadd (v# 0) (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.shr (v# 1) 10) (.iadd (.shr (v# 1) 11) (.word 0x0010000000000000#64)))))
   .ite (.expect (if inside then h else .ite dom h (.bconst false)) true) ans slow))

theorem fastIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (ha : Mathri.Atan.ArcAccIR acc accF) (x : Binary64)
    (inside : Bool) (hin : inside = true → tnDom x) :
    (fastIR inside acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      let y := truncEnds (pick (bits64 x) (accF (bits64 x)))
      (y.1, y.2, ()) := by
  let w := bits64 x
  have hd : inside = true → domain w = true :=
    fun h => decide_eq_true (hin h)
  let c := if domain w then apart (top w) else false
  have he : (if inside then apart (top w) else c) = c := by
    split_ifs with h
    · simp only [c, hd h, ite_true]
    · rfl
  unfold fastIR
  rw [Mathri.Atan.a64let_eval, Mathri.Atan.a64let_eval]
  dsimp only [pick]
  cases hc : c
  · rw [ite_eq_right (show ¬ c = true by rw [hc]; decide)]
    refine (Mathri.Atan.a64ite_F _ ?_).trans ?_
    · cases inside <;> exact he.trans hc
    refine truncEndsIR_eval _ _ ?_
    rw [Mathri.Atan.a64let_eval]
    exact ha _ _ _
  · rw [ite_eq_left hc]
    refine (Mathri.Atan.a64ite_T _ ?_).trans ?_
    · cases inside <;> exact he.trans hc
    refine truncEndsIR_eval _ _ ?_
    simp only [Exp.evalP, Env.get, env3, answer, decide_eq_true_eq]
    rfl

end Mathri.Atanpi.F64.AnyMode.WordTiny
