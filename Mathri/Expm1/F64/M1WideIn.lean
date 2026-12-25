/-
The neighbour test of `Mathri.Expm1.F64.M1Wide` (`m1WIn_spec`), for `D` above the kernel's error and the
rounding of `t·q`, where `D·t` is below a quarter of half a unit of `t - 1`; and that condition, or the
one of `m1WP_faithful`, from a lower bound on `|Y|` (`m1W_small`, `m1W_sub`). `m1Shell2`: the inputs of
a fast path with two upper limits.
-/
module

public import Mathri.Expm1.F64.M1End
public import Mathri.Expm1.F64.M1WideEnd
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.NbrS
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The neighbour test**: the ends enclose strictly when they pass. -/
theorem m1WIn_spec (fma : Bool) {D : ℕ} {d ε : ℚ} (hD : decodes D d = true)
    (hd : ε + macβ fma / 2 ^ 53 ≤ d) (hd2 : d ≤ 1 / 2 ^ 59) {t q : Binary64} {Y : ℝ}
    (h : M1W t q Y ε) (hA : d * val t ≤ 2498 / 10000 / 2 ^ 54 * |val t - 1|)
    (hn : nbrOKS (m1WIn fma D t q).1 (m1WIn fma D t q).2) :
    EnclX (m1WIn fma D t q).1 (m1WIn fma D t q).2 Y := by
  obtain ⟨ht0, hε⟩ := ε_nn h
  obtain ⟨ft, fq, -, t2, hq, hV⟩ := h
  have hd' : (ε : ℝ) + macβ fma / 2 ^ 53 ≤ d := by
    have := (Rat.cast_le (K := ℝ)).2 hd; push_cast at this; exact this
  have β0 : (679 : ℝ) / 10 ^ 6 ≤ macβ fma := by cases fma <;> unfold macβ <;> norm_num
  have hd1 : 679 / 10 ^ 6 / 2 ^ 53 ≤ (d : ℝ) := by
    have := div_le_div_of_nonneg_right β0 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    linarith only [this, hd', hε]
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd1
    exact_mod_cast this
  obtain ⟨fA, fe, hAe, he, hA61⟩ := m1E_spec ft ht0 t2
  obtain ⟨fd, ed⟩ := m1W_prodD hD hd0 hd2 ft ht0 t2
  have hdt0 : 0 < (d : ℝ) * val t := mul_pos (by exact_mod_cast hd0) ht0
  have hN : 4 * (2 : ℝ) ^ 1000 + 4 ≤ 2 ^ 1010 := by norm_num
  have hN1 : (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hη2 := η_le
  -- `|t - 1|` against `t` and `|A|`
  have hT1 : 4071 / 10 ^ 6 * val t ≤ |val t - 1| := by
    have := mul_le_mul_of_nonneg_right hd1 ht0.le
    norm_num at this hA ⊢; linarith only [this, hA, ht0]
  have hT0 : 1 / 1000 ≤ |val t - 1| := by
    rcases le_total (val t) (1 / 2) with h1 | h1
    · refine le_trans ?_ (neg_le_abs _); linarith only [h1]
    · linarith only [hT1, h1]
  have hη : 1 / 2 ^ 200 ≤ |val t - 1| / 2 ^ 180 := by norm_num at hT0 ⊢; linarith only [hT0]
  have hTA : |val t - 1| ≤ |val (t + d64 wM1)| + |val (m1E t (t + d64 wM1))| := by
    rw [← hAe]; exact abs_add_le _ _
  unfold m1WIn at hn ⊢
  dsimp only at hn ⊢
  set A := t + d64 wM1
  set e := m1E t A
  set g := t * d64 D
  have hT2 : |val t - 1| ≤ (1 + 1 / 2 ^ 50) * |val A| := by
    norm_num at he hTA hη ⊢; linarith only [he, hTA, hη, hT0]
  have hAt : 407 / 10 ^ 5 * val t ≤ |val A| := by
    norm_num at hT1 hT2 ⊢; linarith only [hT1, hT2, ht0]
  have hA0 : 1 / 2000 ≤ |val A| := by norm_num at hT0 hT2 ⊢; linarith only [hT0, hT2]
  obtain ⟨fw0, i, vw0, i1, i2⟩ := nbrHalf_spec (K := wNbrMW) (D := 16) (by decide) (by norm_num)
    (by norm_num) fA (by
      have : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-70 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith only [this, hA0])
  have hi := two_zpow_pos i
  push_cast at vw0
  set I : ℝ := 2 ^ i with hI
  have hdt : d * val t ≤ 2499 / 10000 * I := by
    norm_num at hA hT2 i2 ⊢; linarith only [hA, hT2, i2, hi]
  have hIt : I ≤ (val t + 1) / 2 ^ 52 := by
    have a1 : |val A| ≤ |val t - 1| + |val e| := by
      rw [← hAe]; have := abs_add_le (val A + val e) (-val e)
      rwa [add_neg_cancel_right, abs_neg] at this
    have a2 := t_abs ht0
    norm_num at a1 a2 he i1 hη ⊢; linarith only [a1, a2, he, i1, hη, ht0]
  have hIA : I ≤ |val A| / 2 ^ 53 := by norm_num at i1 ⊢; linarith only [i1]
  have hηI : (1 : ℝ) / 2 ^ 200 ≤ I / 2 ^ 70 := by
    norm_num at i2 hA0 ⊢; linarith only [i2, hA0]
  have heI : |val e| ≤ 201 / 100 * I := by
    norm_num at he hT2 i2 hηI ⊢; linarith only [he, hT2, i2, hηI, hi]
  -- `w`
  obtain ⟨e1, e2⟩ := abs_le.1 ed
  have hga : |val g| ≤ I := by
    rw [abs_le]; constructor <;> norm_num at e1 e2 hdt hηI ⊢ <;>
      linarith only [e1, e2, hdt, hdt0, hηI, hi]
  have hw0a : |val (nbrHalf wNbrMW A)| ≤ I := by
    rw [vw0, abs_of_nonneg (mul_nonneg hi.le (by norm_num))]
    norm_num; linarith only [hi]
  have hI10 : 4 * I ≤ 2 ^ 1000 := by
    generalize (2 : ℝ) ^ 1000 = N at t2 hN1
    norm_num at hIt t2 hN1 ⊢; linarith only [hIt, t2, hN1]
  have hI11 : 4 * I ≤ 2 ^ 1010 := by linarith only [hI10, hN, hN1, pow_pos (by norm_num : (0 : ℝ) < 2) 1000]
  obtain ⟨fw, ew⟩ := rnW_sub fw0 fd hw0a hga (by linarith only [hI11, hi])
  rw [vw0] at ew
  have hw1 : |I * (1 - 16 / 2 ^ 53) - val g| ≤ I := by
    rw [abs_le]; constructor <;> norm_num at e1 e2 hdt hηI ⊢ <;>
      linarith only [e1, e2, hdt, hdt0, hηI, hi]
  have ew : |val (nbrHalf wNbrMW A - g) - (I * (1 - 16 / 2 ^ 53) - d * val t)| ≤
      I / 2 ^ 53 * (3 / 2) := by
    obtain ⟨w1, w2⟩ := abs_le.1 ew
    rw [abs_le]; constructor <;> norm_num at w1 w2 e1 e2 hw1 hηI hdt hη2 ⊢ <;>
      linarith only [w1, w2, e1, e2, hw1, hηI, hdt, hη2, hi]
  set w := nbrHalf wNbrMW A - g
  obtain ⟨w1, w2⟩ := abs_le.1 ew
  have hwa : |val w| ≤ 101 / 100 * I := by
    rw [abs_le]; constructor <;> norm_num at w1 w2 hdt ⊢ <;> linarith only [w1, w2, hdt, hdt0, hi]
  -- `e ∓ w`
  have hS : 201 / 100 * I + 101 / 100 * I ≤ 2 ^ 1010 := by linarith only [hI11, hi]
  obtain ⟨fm, em⟩ := rnW_sub fe fw heI hwa hS
  obtain ⟨fa, ea⟩ := rnW_add fe fw heI hwa hS
  have s1 := (abs_sub (val e) (val w)).trans (add_le_add heI hwa)
  have s2 := (abs_add_le (val e) (val w)).trans (add_le_add heI hwa)
  have c1 : |val (e - w)| ≤ 303 / 100 * I := by
    have := abs_le_of_sub em; norm_num at this s1 hηI hη2 ⊢; linarith only [this, s1, hηI, hη2, hi]
  have c2 : |val (e + w)| ≤ 303 / 100 * I := by
    have := abs_le_of_sub ea; norm_num at this s2 hηI hη2 ⊢; linarith only [this, s2, hηI, hη2, hi]
  have hc : 303 / 100 * I ≤ 2 ^ 1000 := by linarith only [hI10, hi]
  obtain ⟨ff, ef⟩ := m1Mac_spec fma ft fq fm ht0 t2 hq (c1.trans hc)
  obtain ⟨fg, eg⟩ := m1Mac_spec fma ft fq fa ht0 t2 hq (c2.trans hc)
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have βt : (macβ fma : ℝ) * val t ≤ 13583 / 10 ^ 7 * val t :=
    mul_le_mul_of_nonneg_right (mac_nn fma).2 ht0.le
  have big : ∀ c : Binary64, |val c| ≤ 303 / 100 * I →
      |val (m1Mac fma t q c) - (val t * val q + val c)| ≤ (macβ fma * val t + |val c|) / 2 ^ 53 + 1 / 2 ^ 198 →
      |val (m1Mac fma t q c)| ≤ 68 / 10 ^ 5 * val t + 304 / 100 * I := fun c h1 h2 => by
    have k1 := abs_le_of_sub h2
    have k2 := abs_add_le (val t * val q) (val c)
    norm_num at k1 k2 h1 hm βt hηI ⊢; linarith only [k1, k2, h1, hm, βt, hηI, ht0, hi]
  have hf := big _ c1 ef
  have hg := big _ c2 eg
  have ef : |val (m1Mac fma t q (e - w)) - (val t * val q + val e - (I * (1 - 16 / 2 ^ 53) - d * val t))| ≤
      macβ fma * val t / 2 ^ 53 + I / 2 ^ 53 * 8 := by
    obtain ⟨x1, x2⟩ := abs_le.1 ef
    obtain ⟨y1, y2⟩ := abs_le.1 em
    rw [abs_le]; constructor <;> norm_num at x1 x2 y1 y2 w1 w2 s1 c1 hηI hη2 ⊢ <;>
      linarith only [x1, x2, y1, y2, w1, w2, s1, c1, hηI, hη2, hi]
  have eg : |val (m1Mac fma t q (e + w)) - (val t * val q + val e + (I * (1 - 16 / 2 ^ 53) - d * val t))| ≤
      macβ fma * val t / 2 ^ 53 + I / 2 ^ 53 * 8 := by
    obtain ⟨x1, x2⟩ := abs_le.1 eg
    obtain ⟨y1, y2⟩ := abs_le.1 ea
    rw [abs_le]; constructor <;> norm_num at x1 x2 y1 y2 w1 w2 s2 c2 hηI hη2 ⊢ <;>
      linarith only [x1, x2, y1, y2, w1, w2, s2, c2, hηI, hη2, hi]
  set f := m1Mac fma t q (e - w)
  set g' := m1Mac fma t q (e + w)
  have hB : 2 ^ 1001 + (68 / 10 ^ 5 * val t + 304 / 100 * I) ≤ (2 : ℝ) ^ 1010 := by
    rw [pow_succ]
    generalize (2 : ℝ) ^ 1000 = N at t2 hN hI10
    norm_num at t2 ⊢; linarith only [t2, hN, hI10, hi, ht0]
  obtain ⟨fl, el⟩ := rnW_add fA ff hA61 hf hB
  obtain ⟨fh, -⟩ := rnW_add fA fg hA61 hg hB
  refine (nbrS_core (V := val t * val q + (val A + val e)) (w := I * (1 - 16 / 2 ^ 53) - d * val t)
    (δ := 16 / 2 ^ 53 + d * val t / I) (e := ε * val t) (i := i)
    (ε := macβ fma * val t / 2 ^ 53 + I / 2 ^ 53 * 8)
    fl fh ?_ hn (add_val fl) (add_val fh) ?_ ?_ ?_ ?_ ?_ ?_).1
  · have h1 := abs_sub_abs_le_abs_sub (val A) (-val f)
    rw [abs_neg, sub_neg_eq_add] at h1
    have h2 := abs_sub_abs_le_abs_sub (val A + val f) (val (A + f))
    rw [abs_sub_comm] at h2
    have h3 := abs_add_le (val A) (val f)
    have h5 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-80 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at h1 h2 h3 h5 hAt hf hIA el ⊢
    linarith only [h1, h2, h3, h5, hAt, hf, hIA, hA0, el, hi]
  · rw [show val A + val f - (val t * val q + (val A + val e) - (I * (1 - 16 / 2 ^ 53) - d * val t)) =
      val f - (val t * val q + val e - (I * (1 - 16 / 2 ^ 53) - d * val t)) by ring]
    exact ef
  · rw [show val A + val g' - (val t * val q + (val A + val e) + (I * (1 - 16 / 2 ^ 53) - d * val t)) =
      val g' - (val t * val q + val e + (I * (1 - 16 / 2 ^ 53) - d * val t)) by ring]
    exact eg
  · change _ = I * _
    field_simp; ring
  · have : d * val t / I ≤ 2499 / 10000 := (div_le_iff₀ hi).2 hdt
    norm_num at this ⊢; linarith only [this]
  · rw [hAe, show val t * val q + (val t - 1) - Y = val t * val q + val t - (Y + 1) by ring]
    exact hV
  · have e : (16 / 2 ^ 53 + d * val t / I) * I = I * (16 / 2 ^ 53) + d * val t := by field_simp
    change _ < _ * I
    rw [e]
    have k := mul_le_mul_of_nonneg_right hd' ht0.le
    norm_num at k ⊢; linarith only [k, hi]

/-! ## The condition on `|Y|` -/

/-- `a·t ≤ b·|Y|` wherever `|Y| ≥ c`, from the numbers at `c`. -/
theorem m1W_small {t q : Binary64} {Y ε a b c : ℝ} (h : M1W t q Y ε) (hε : ε ≤ 1 / 2 ^ 50)
    (hc : c ≤ |Y|) (hc0 : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * (1001 / 1000) * (1 + c) ≤ b * c) : a * val t ≤ b * |Y| := by
  have ht0 := (ε_nn h).1
  obtain ⟨-, -, -, -, hq, hV⟩ := h
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have hε' := mul_le_mul_of_nonneg_right hε ht0.le
  have ht : val t ≤ 1001 / 1000 * (Y + 1) := by
    have h1 := (abs_le.1 hm).1
    have h2 := (abs_le.1 hV).2
    norm_num at h1 h2 hε' ⊢; linarith only [h1, h2, hε', ht0]
  have h1 := mul_le_mul_of_nonneg_left ht ha
  refine h1.trans ?_
  rcases le_abs.1 hc with h2 | h2
  · rw [abs_of_nonneg (hc0.le.trans h2)]
    have hk : 0 ≤ b - a * (1001 / 1000) := by
      by_contra hk
      have := mul_neg_of_neg_of_pos (not_le.1 hk) hc0
      linarith only [this, hab, ha]
    have := mul_le_mul_of_nonneg_left h2 hk
    linarith only [this, hab]
  · have h3 : a * (1001 / 1000 * (Y + 1)) ≤ a * (1001 / 1000) := by
      have := mul_nonneg ha (by linarith only [h2, hc0] : 0 ≤ -Y)
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left hc hb
    have h5 := mul_nonneg ha hc0.le
    linarith only [h3, h4, hab, h5]

/-- `|t - 1|` against `|Y|`. -/
theorem m1W_sub {t q : Binary64} {Y ε : ℝ} (h : M1W t q Y ε) (hε : ε ≤ 1 / 2 ^ 50) :
    |Y| - 7 / 10 ^ 4 * val t ≤ |val t - 1| := by
  have ht0 := (ε_nn h).1
  obtain ⟨-, -, -, -, hq, hV⟩ := h
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have hε' := mul_le_mul_of_nonneg_right hε ht0.le
  have h1 : |Y| ≤ |val t - 1| + |val t * val q| + |val t * val q + val t - (Y + 1)| := by
    have a1 := abs_add_le ((val t - 1) + val t * val q) (-(val t * val q + val t - (Y + 1)))
    have a2 := abs_add_le (val t - 1) (val t * val q)
    rw [abs_neg, show (val t - 1) + val t * val q + -(val t * val q + val t - (Y + 1)) = Y by ring]
      at a1
    linarith only [a1, a2]
  linarith only [h1, hm, hε', hV, ht0]

/-- `t` against `b^x = Y + 1`. -/
theorem m1W_ge {t q : Binary64} {Y ε : ℝ} (h : M1W t q Y ε) (hε : ε ≤ 1 / 2 ^ 50) :
    Y + 1 ≤ 1001 / 1000 * val t := by
  have ht0 := (ε_nn h).1
  obtain ⟨-, -, -, -, hq, hV⟩ := h
  have hm := mul_le_mul_of_nonneg_left (abs_le.1 hq).2 ht0.le
  have hε' := mul_le_mul_of_nonneg_right hε ht0.le
  have := (abs_le.1 hV).1
  norm_num at hm hε' ⊢; linarith only [this, hm, hε', ht0]

/-- The shell with two upper limits: `fast` on `Lo ≤ |x| < Hi` where a negative `x` is above `-Hn`,
or `slow`. -/
theorem m1Shell2 {α : Type} {lo hi hn : BitVec 64} {Lo Hi Hn : ℝ} (R : M1Rng lo hi Lo Hi)
    (R' : M1Rng lo hn Lo Hn) (hH : Hn ≤ Hi) (fast slow : Binary64 → α) (x : Binary64) :
    Fin64 x ∧ Lo ≤ |val x| ∧ |val x| < Hi ∧ -Hn < val x ∧ m1Shell2F lo hi hn fast slow x = fast x ∨
      m1Shell2F lo hi hn fast slow x = slow x := by
  by_cases c : (0x7fffffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat
  · have e : m1Shell2F lo hi hn fast slow x = quickShellF lo hn fast slow x := by
      unfold m1Shell2F quickShellF; rw [ite_eq_left c]
    rw [e]
    exact (m1Shell R' fast slow x).imp (fun ⟨a, b, d, f⟩ => ⟨a, b, d.trans_le hH, (abs_lt.1 d).1, f⟩) id
  · have e : m1Shell2F lo hi hn fast slow x = quickShellF lo hi fast slow x := by
      unfold m1Shell2F quickShellF; rw [ite_eq_right c]
    rw [e]
    refine (m1Shell R fast slow x).imp (fun ⟨a, b, d, f⟩ => ⟨a, b, d, ?_, f⟩) id
    have hw := toNatBits_lt64 x
    rw [show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]] at c
    have h0 := (val_word_sign x a).1 (by
      have : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
      omega)
    have h1 : 0 < Hn := by
      obtain ⟨h1, h2, h3, -, hh⟩ := R'
      rw [← hh]
      unfold wordAbs; positivity
    linarith only [h0, h1]

theorem m1Shell2_out {α : Type} {lo hi hn : BitVec 64} {Lo Hi Hn : ℝ} (R : M1Rng lo hi Lo Hi)
    (R' : M1Rng lo hn Lo Hn) (hH : Hn ≤ Hi) (fast slow : Binary64 → α) {x : Binary64}
    (hx : Fin64 x → |val x| < Lo ∨ Hi ≤ |val x|) : m1Shell2F lo hi hn fast slow x = slow x :=
  (m1Shell2 R R' hH fast slow x).resolve_left fun h =>
    (hx h.1).elim (fun a => absurd h.2.1 (not_le.2 a)) (fun a => absurd h.2.2.1 (not_lt.2 a))

/-- `-1 + 2^-60` rounds to `-1`. -/
theorem m1Neg_one : d64 wM1 + d64 wM60 = d64 wM1 := by decide +kernel

/-- A binary64 that is not finite and not NaN is an infinity. -/
private theorem nonfin_cases {x : Binary64} (hf : ¬ Fin64 x) (hn : ExecFloat.Binary.isNaN x = false) :
    x = inf64 ∨ x = ninf64 := by
  have hw := toNatBits_lt64 x
  have h1 := mt (fin_iff_word64 x).2 hf
  have h2 := word_not_nan hn
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
      ExecFloat.Binary.toNatBits x = 0xfff0000000000000) with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl

/-- `m1NegFn`, for the word `wn` of `-Hn`: `-1` on `x < -Hn` and at `-∞`, or `slow`. -/
theorem m1Neg_spec {wn : ℕ} {h : ℚ} (hD : decodes wn (-h) = true) (hI : ¬ inf64 < d64 wn) (slow : Fn1D) (x : Binary64) :
    (Fin64 x ∧ val x < -h ∨ x = ninf64) ∧ (m1NegFn wn slow).run x = d64 wM1 ∨
      (m1NegFn wn slow).run x = slow.run x := by
  obtain ⟨fw, vw⟩ := of_decodes hD
  have vw : val (d64 wn) = -h := by have : val (d64 wn) = ((-h : ℚ) : ℝ) := vw; rw [this]; push_cast; rfl
  rw [m1NegFn_run, m1Neg_one]
  split_ifs with hc
  · refine .inl ⟨?_, rfl⟩
    by_cases hf : Fin64 x
    · exact .inl ⟨hf, by rw [← vw]; exact (lt_iff hf fw).1 hc⟩
    · right
      have hn : ExecFloat.Binary.isNaN x = false := by
        by_contra h
        exact ExecFloat.Binary.not_lt_of_isNaN (.inl (by simpa using h)) hc
      rcases nonfin_cases (hf) hn with h | h
      · rw [h] at hc; exact absurd hc hI
      · exact h
  · exact .inr rfl

/-- `-1` is faithful for `Y = b^x - 1` with `0 < b^x ≤ 9/10·2^-53`. -/
theorem m1Neg_faithful {Y : ℝ} (h0 : 0 < Y + 1) (h : Y + 1 ≤ 9 / 10 / 2 ^ 53) :
    Fin64 (d64 wM1) ∧ |val (d64 wM1) - Y| ≤ ulp Y := by
  obtain ⟨f1, v1⟩ : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel); exact_mod_cast this
  refine ⟨f1, ?_⟩
  have hu := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hY : |Y| = -Y := abs_of_nonpos (by norm_num at h; linarith only [h])
  rw [hY] at hu
  rw [v1, show -1 - Y = -(Y + 1) by ring, abs_neg, abs_of_pos h0]
  norm_num at h hu ⊢; linarith only [h, hu]

end Mathri.Expm1
