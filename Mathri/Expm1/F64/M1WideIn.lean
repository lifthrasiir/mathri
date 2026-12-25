/-
The neighbour test of `Mathri.Expm1.F64.M1Wide` (`m1WIn_spec`), for `D` above the kernel's error and the
rounding of `t·q`, where `D·t` is below a quarter of half a unit of `t - 1`.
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

/-- The ends `A + (t·q + (e ∓ w))` enclose strictly when they pass, for `A + e = t - 1`, `I = 2^i` half a unit
of `A` and `w` near `I·(1 - 2^-49) - d·t`. -/
private theorem in_post (fma : Bool) {t q A e w : Binary64} {Y ε d : ℝ} {i : ℤ} (ht0 : 0 < val t)
    (ft : Fin64 t) (fq : Fin64 q) (t2 : val t ≤ 2 ^ 1000) (hq : |val q| ≤ 679 / 10 ^ 6)
    (hV : |val t * val q + val t - (Y + 1)| ≤ ε * val t) (hd' : ε + macβ fma / 2 ^ 53 ≤ d)
    (fA : Fin64 A) (fe : Fin64 e) (fw : Fin64 w) (hAe : val A + val e = val t - 1) (hA61 : |val A| ≤ 2 ^ 1001)
    (hA0 : 1 / 2000 ≤ |val A|) (hAt : 407 / 10 ^ 5 * val t ≤ |val A|) (hIA : (2 : ℝ) ^ i ≤ |val A| / 2 ^ 53)
    (hdt : d * val t ≤ 2499 / 10000 * 2 ^ i) (hηI : (1 : ℝ) / 2 ^ 200 ≤ 2 ^ i / 2 ^ 70)
    (hI10 : 4 * (2 : ℝ) ^ i ≤ 2 ^ 1000) (hI11 : 4 * (2 : ℝ) ^ i ≤ 2 ^ 1010) (heI : |val e| ≤ 201 / 100 * 2 ^ i)
    (hwa : |val w| ≤ 101 / 100 * 2 ^ i)
    (ew : |val w - (2 ^ i * (1 - 16 / 2 ^ 53) - d * val t)| ≤ 2 ^ i / 2 ^ 53 * (3 / 2))
    (hn : nbrOKS (A + m1Mac fma t q (e - w)) (A + m1Mac fma t q (e + w))) :
    EnclX (A + m1Mac fma t q (e - w)) (A + m1Mac fma t q (e + w)) Y := by
  have hi := two_zpow_pos i
  have hN : 4 * (2 : ℝ) ^ 1000 + 4 ≤ 2 ^ 1010 := by norm_num
  have hη2 := η_le
  set I : ℝ := 2 ^ i with hI
  obtain ⟨w1, w2⟩ := abs_le.1 ew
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
  exact in_post fma ht0 ft fq t2 hq hV hd' fA fe fw hAe hA61 hA0 hAt hIA hdt hηI hI10 hI11 heI hwa ew hn

end Mathri.Expm1
