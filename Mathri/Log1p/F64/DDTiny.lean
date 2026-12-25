/-
The tiers of the binary64 functions of `log(1 + x)` on a tiny `x` (`Mathri.Log1p.lpTinyF`): with `p0` the
first coefficient of the kernel's polynomial, near `-1/(2L)`,

    log(1 + x)/L = x/L + x²·p0 + O(x³)

so that `x·C0h + x²·p0`, rounded once, is faithful up to `|x| = 2^-30`, and within 4 ulp as a product and a
sum; `x·C0h` alone is faithful up to `2^-58` (`lpTinyF_spec`). Below `2^-62` the program leaves `x²·p0`
out (`lpSq0`).
-/
module

public import Mathri.Log1p.F64.DDFn
import Mathri.Log.F64.CR.FastDDErr
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.Log1p.Real
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the tiny inputs ask of an instance: the words, `C0h` near `1/L`, and `p0`. -/
structure TinyOK (e : Bool) (P : LFWords) (L : ℝ) : Prop where
  base : e = true → L = 1
  L1 : 69 / 100 ≤ L
  L2 : L ≤ 24 / 10
  c : e = false → ∃ c0h : ℝ, Fin64 (d64 P.c0h) ∧ val (d64 P.c0h) = c0h ∧ 0 ≤ c0h ∧ c0h ≤ 3 / 2 ∧
    |c0h * L - 1| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 99
  c2 : Fin64 (d64 P.c0h) ∧ Fin64 (d64 P.c0l) ∧ 4 / 10 ≤ val (d64 P.c0h) ∧ val (d64 P.c0h) ≤ 3 / 2 ∧
    |val (d64 P.c0l)| ≤ 1 / 2 ^ 53 ∧ |(val (d64 P.c0h) + val (d64 P.c0l)) * L - 1| ≤ 1 / 2 ^ 99
  p : Fin64 (d64 P.p0) ∧ |val (d64 P.p0)| ≤ 1 ∧
    ∀ v : ℝ, |v| ≤ 1 / 2 ^ 30 → |v * v * val (d64 P.p0) - lfG L v| ≤ 1 / 2 ^ 29 * (v * v)

/-- `lpTiny`, on the value. -/
theorem lpTiny_spec {w : BitVec 64} {b : ℝ} (h1 : 2 ^ 52 ≤ w.toNat) (h2 : w.toNat < 2047 * 2 ^ 52)
    (hb : wordAbs w.toNat = b) {x : Binary64} (h : lpTiny w x) : Fin64 x ∧ |val x| ≤ b := by
  unfold lpTiny at h
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  exact ⟨fx, hb ▸ ((word_cmp fx h1).1 h).le⟩

theorem wa_t54 : wordAbs (0x3c90000000000000#64).toNat = 1 / 2 ^ 54 := by
  rw [show (0x3c90000000000000#64).toNat = 0x3c90000000000000 from rfl]; unfold wordAbs; norm_num
theorem wa_t58 : wordAbs (0x3c50000000000000#64).toNat = 1 / 2 ^ 58 := by
  rw [show (0x3c50000000000000#64).toNat = 0x3c50000000000000 from rfl]; unfold wordAbs; norm_num
theorem wa_t30 : wordAbs (0x3e10000000000000#64).toNat = 1 / 2 ^ 30 := by
  rw [show (0x3e10000000000000#64).toNat = 0x3e10000000000000 from rfl]; unfold wordAbs; norm_num

theorem wa_t62 : wordAbs (0x3c10000000000000#64).toNat = 1 / 2 ^ 62 := by
  rw [show (0x3c10000000000000#64).toNat = 0x3c10000000000000 from rfl]; unfold wordAbs; norm_num

/-- The tiny inputs of a tier. -/
theorem lpTinyW_spec {e : Bool} {k : TinyK} {x : Binary64} (h : lpTiny (lpTinyW e k) x) :
    Fin64 x ∧ |val x| ≤ if k = .prod then 1 / 2 ^ 58 else 1 / 2 ^ 30 := by
  cases k <;> simp only [lpTinyW, reduceCtorEq, ↓reduceIte] at h ⊢
  all_goals first
    | exact lpTiny_spec (by decide) (by decide) wa_t30 h
    | exact lpTiny_spec (by decide) (by decide) wa_t58 h

theorem lpTinyW_lt {e : Bool} {k : TinyK} {x : Binary64} (h : lpTiny (lpTinyW e k) x) :
    Fin64 x ∧ |val x| < 1 := by
  obtain ⟨fx, hx⟩ := lpTinyW_spec h
  refine ⟨fx, hx.trans_lt ?_⟩
  split_ifs <;> norm_num

/-- The zeros go through `lpTinyF` unchanged: a check on the two words. -/
def lpZeroOK1 (e : Bool) (k : TinyK) (P : LFWords) : Bool :=
  ExecFloat.Binary.toNatBits (lpTinyF e k P (ExecFloat.Binary.ofNatBits 0)) == 0 &&
    ExecFloat.Binary.toNatBits (lpTinyF e k P (ExecFloat.Binary.ofNatBits (2 ^ 63))) == 2 ^ 63

/-- The same for the two parts of a tier. -/
def lpZeroOK (e : Bool) (k : TinyK) (P : LFWords) : Bool := lpZeroOK1 e .prod P && lpZeroOK1 e k P

theorem lpZero_spec {e : Bool} {k : TinyK} {P : LFWords} (h : lpZeroOK1 e k P = true) {x : Binary64}
    (fx : Fin64 x) (h0 : val x = 0) : lpTinyF e k P x = x := by
  simp only [lpZeroOK1, Bool.and_eq_true, beq_iff_eq] at h
  have hz := sp64_zero fx h0
  have hw := toNatBits_lt64 x
  have ex := ExecFloat.Binary.ofNatBits_toNatBits x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63) with hx | hx
  · rw [hx] at ex
    rw [← ex, ← ExecFloat.Binary.ofNatBits_toNatBits (lpTinyF e k P (ExecFloat.Binary.ofNatBits 0)), h.1]
  · rw [hx] at ex
    rw [← ex, ← ExecFloat.Binary.ofNatBits_toNatBits (lpTinyF e k P (ExecFloat.Binary.ofNatBits (2 ^ 63))), h.2]

/-- A rounding is within its argument: `0` is a binary64. -/
private theorem rn_self (z : ℝ) : |Model.roundAt fmt z - z| ≤ |z| := by
  have h := round_nearest onGrid_zero z
  rwa [zero_sub, abs_neg] at h

/-- `x²·p0`, underflow or not, within `2^-60·|x|`. -/
private theorem sq_ok {x p : Binary64} (fx : Fin64 x) (fp : Fin64 p) (hp : |val p| ≤ 1)
    (hx : |val x| ≤ 1 / 2 ^ 30) : Fin64 (x * x * p) ∧
      |val (x * x * p) - val x * val x * val p| ≤ |val x| / 2 ^ 60 ∧
      |val (x * x * p)| ≤ |val x| / 2 ^ 28 := by
  have a0 := abs_nonneg (val x)
  have hxx : |val x * val x| ≤ 1 / 2 ^ 30 * |val x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx a0
  obtain ⟨f1, v1⟩ := mul_ok fx fx (by linarith only [hxx, hx])
  have r1 := rn_err (val x * val x)
  have s1 := rn_self (val x * val x)
  rw [← v1] at r1 s1
  have t1 := abs_sub_abs_le_abs_sub (val (x * x)) (val x * val x)
  have b1 : |val (x * x) * val p| ≤ |val (x * x)| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hp (abs_nonneg (val (x * x))); linarith only [this]
  obtain ⟨f2, v2⟩ := mul_ok f1 fp (by linarith only [b1, t1, s1, hxx, hx])
  have r2 := rn_err (val (x * x) * val p)
  have s2 := rn_self (val (x * x) * val p)
  rw [← v2] at r2 s2
  have t2 := abs_sub_abs_le_abs_sub (val (x * x * p)) (val (x * x) * val p)
  have e : val (x * x * p) - val x * val x * val p =
      (val (x * x * p) - val (x * x) * val p) + (val (x * x) - val x * val x) * val p := by ring
  have u := abs_add_le (val (x * x * p) - val (x * x) * val p) ((val (x * x) - val x * val x) * val p)
  have w : |(val (x * x) - val x * val x) * val p| ≤ |val (x * x) - val x * val x| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hp (abs_nonneg (val (x * x) - val x * val x)); linarith only [this]
  refine ⟨f2, ?_, by linarith only [t2, s2, b1, t1, s1, hxx, a0]⟩
  rw [e]
  rcases le_total |val x| (1 / 2 ^ 100) with h | h
  · have hxx' : |val x * val x| ≤ 1 / 2 ^ 100 * |val x| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h a0
    linarith only [u, w, s2, b1, t1, s1, hxx', a0]
  · linarith only [u, w, r2, r1, b1, t1, hxx, h]

/-- The same with `lpSq0 x` for `x`. -/
private theorem sqz_ok {x p : Binary64} (fx : Fin64 x) (fp : Fin64 p) (hp : |val p| ≤ 1)
    (hx : |val x| ≤ 1 / 2 ^ 30) : Fin64 (lpSq0 x * lpSq0 x * p) ∧
      |val (lpSq0 x * lpSq0 x * p) - val x * val x * val p| ≤ |val x| / 2 ^ 60 ∧
      |val (lpSq0 x * lpSq0 x * p)| ≤ |val x| / 2 ^ 28 := by
  unfold lpSq0
  split_ifs with h
  · have h62 := (lpTiny_spec (by decide) (by decide) wa_t62 h).2
    obtain ⟨f0, v0⟩ := sp64_zero64
    obtain ⟨f, -, b⟩ := sq_ok f0 fp hp (by rw [v0]; norm_num)
    rw [v0, abs_zero, zero_div] at b
    have b0 := abs_eq_zero.1 (le_antisymm b (abs_nonneg _))
    have a0 := abs_nonneg (val x)
    refine ⟨f, ?_, by rw [b0, abs_zero]; positivity⟩
    rw [b0, zero_sub, abs_neg, abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hp (mul_nonneg a0 a0)
    have h2 := mul_le_mul_of_nonneg_left h62 a0
    linarith only [h1, h2, a0]
  · exact sq_ok fx fp hp hx

/-- `|Y|` against `|x|`, and `x·c + x²·p0` against `Y`. -/
private theorem tiny_real {L c x p t G : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hc : |c * L - 1| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 99) (hx : |x| ≤ 1 / 2 ^ 30)
    (hG : |x * x * p - G| ≤ 1 / 2 ^ 29 * (x * x)) (hGL : |G * L| ≤ 1 / 2 ^ 29 * |x|)
    (ht : |t - x * x * p| ≤ |x| / 2 ^ 60) :
    |x * c + t - (x / L + G)| ≤ |x / L + G| / 2 ^ 54 := by
  have hL0 : 0 < L := by linarith only [hL1]
  have a0 := abs_nonneg x
  have hxx : x * x ≤ 1 / 2 ^ 30 * |x| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hx a0
  have e : (x * c + t - (x / L + G)) * L = x * (c * L - 1) + (t - x * x * p) * L + (x * x * p - G) * L := by
    field_simp; ring
  have h1 := abs_add_le (x * (c * L - 1) + (t - x * x * p) * L) ((x * x * p - G) * L)
  have h2 := abs_add_le (x * (c * L - 1)) ((t - x * x * p) * L)
  rw [← e] at h1
  rw [abs_mul, abs_mul _ L, abs_of_pos hL0] at h2
  rw [abs_mul _ L, abs_mul _ L, abs_of_pos hL0] at h1
  have m1 := mul_le_mul_of_nonneg_left hc a0
  have m2 := mul_le_mul ht hL2 hL0.le (by positivity)
  have m3 := mul_le_mul (hG.trans (mul_le_mul_of_nonneg_left hxx (by norm_num))) hL2 hL0.le (by positivity)
  have eY : (x / L + G) * L = x + G * L := by field_simp
  have hY : (1 - 1 / 2 ^ 29) * |x| ≤ |x / L + G| * L := by
    rw [← abs_of_pos hL0, ← abs_mul, abs_of_pos hL0, eY]
    have := abs_sub_abs_le_abs_sub x (-(G * L))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith only [this, hGL]
  refine le_of_mul_le_mul_right ?_ hL0
  linarith only [h1, h2, m1, m2, m3, hY, a0]

/-- **A tier on a tiny `x`**: faithful, or within 4 ulp as a product and a sum. -/
theorem lpTinyF_spec {e : Bool} {k : TinyK} {P : LFWords} {L : ℝ} (hP : TinyOK e P L) {x : Binary64}
    (fx : Fin64 x) (hx : |val x| ≤ if k = .prod then 1 / 2 ^ 58 else 1 / 2 ^ 30) :
    Fin64 (lpTinyF e k P x) ∧ |val (lpTinyF e k P x) - Real.log (1 + val x) / L| ≤
      (if e = false ∧ k = .sum then 4 else 1) * ulp (Real.log (1 + val x) / L) := by
  obtain ⟨hb, hL1, hL2, hc, -, fp, hp, hG⟩ := hP
  have hL0 : 0 < L := by linarith only [hL1]
  have a0 := abs_nonneg (val x)
  have hx30 : |val x| ≤ 1 / 2 ^ 30 := by
    split_ifs at hx
    · exact hx.trans (by norm_num)
    · exact hx
  obtain ⟨ft, et, bt⟩ := sqz_ok fx fp hp hx30
  have hxx : val x * val x ≤ 1 / 2 ^ 30 * |val x| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hx30 a0
  have hGe : lfG L (val x) * L = Real.log (1 + val x) - val x := by
    rw [lfG, div_mul_cancel₀ _ hL0.ne']
  have hG' := hG (val x) hx30
  have hGL : |lfG L (val x) * L| ≤ 1 / 2 ^ 29 * |val x| := by
    rw [hGe]
    have hlin : |Real.log (1 + val x) - val x| ≤ 2 * val x ^ 2 := log1p_lin (hx30.trans (by norm_num))
    rw [sq] at hlin
    linarith only [hlin, hxx]
  have hY : Real.log (1 + val x) / L = val x / L + lfG L (val x) := by
    rw [lfG]; field_simp; ring
  rw [hY]
  have hu : ∀ y : ℝ, |y| / 2 ^ 53 ≤ ulp y := fun y => by
    have := ulp_ge y
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this; linarith only [this]
  have fin : ∀ {c : ℝ}, |c * L - 1| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 99 →
      |val x * c + val (lpSq0 x * lpSq0 x * d64 P.p0) - (val x / L + lfG L (val x))| ≤
        |val x / L + lfG L (val x)| / 2 ^ 54 := fun h => tiny_real hL1 hL2 h hx30 hG' hGL et
  cases e
  · obtain ⟨c0h, fc, vc, c0, c1, hcL⟩ := hc rfl
    have hz := fin hcL
    have bc : |val x * c0h| ≤ 3 / 2 * |val x| := by
      rw [abs_mul, abs_of_nonneg c0]
      have := mul_le_mul_of_nonneg_left c1 a0; linarith only [this]
    have bs := abs_add_le (val x * c0h) (val (lpSq0 x * lpSq0 x * d64 P.p0))
    have uY := hu (val x / L + lfG L (val x))
    cases k
    · -- an FMA
      have f : Fin64 (ExecFloat.Binary.fma x (d64 P.c0h) (lpSq0 x * lpSq0 x * d64 P.p0)) := fma_fin fx fc ft (big64 (by
        rw [vc]; linarith only [bs, bc, bt, hx30]))
      simp only [lpTinyF, reduceCtorEq, and_false, ↓reduceIte, one_mul]
      refine ⟨f, ?_⟩
      rw [fma_val f, vc]
      exact faithful (hz.trans (by linarith only [uY]))
    · -- a product and a sum
      obtain ⟨f1, v1⟩ := mul_ok fx fc (by rw [vc]; linarith only [bc, hx30])
      rw [vc] at v1
      have r1 := round_err (val x * c0h)
      rw [← v1] at r1
      have b1 := abs_sub_abs_le_abs_sub (val (x * d64 P.c0h)) (val x * c0h)
      have r1' := rn_err (val x * c0h)
      rw [← v1] at r1'
      have b2 := abs_add_le (val (x * d64 P.c0h)) (val (lpSq0 x * lpSq0 x * d64 P.p0))
      obtain ⟨f2, v2⟩ := add_ok f1 ft (by linarith only [b2, b1, r1', bc, bt, hx30])
      have r2 := round_err (val (x * d64 P.c0h) + val (lpSq0 x * lpSq0 x * d64 P.p0))
      rw [← v2] at r2
      simp only [lpTinyF, and_self, ↓reduceIte]
      refine ⟨f2, ?_⟩
      generalize val x / L + lfG L (val x) = Y at hz uY ⊢
      -- everything in units of `ulp Y`
      have hηu : η ≤ ulp Y / 2 := by
        have := ulp64_ge_min Y
        have e : (2 : ℝ) ^ (-1074 : ℤ) = 2 * η := by
          rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (-1074 : ℤ) = 1 + -1075 by norm_num,
            zpow_add₀ (by norm_num), zpow_one]
        rw [e] at this
        generalize η = E at this ⊢
        linarith only [this]
      rw [u_val] at r1 r2
      generalize η = E at r1 r2 hηu
      have d1 : val x * c0h + val (lpSq0 x * lpSq0 x * d64 P.p0) =
          Y + (val x * c0h + val (lpSq0 x * lpSq0 x * d64 P.p0) - Y) := by
        ring
      have b3 := abs_add_le Y (val x * c0h + val (lpSq0 x * lpSq0 x * d64 P.p0) - Y)
      rw [← d1] at b3
      have b4 := abs_sub_abs_le_abs_sub (val x * c0h) (-val (lpSq0 x * lpSq0 x * d64 P.p0))
      rw [abs_neg, sub_neg_eq_add] at b4
      have b5 : |val (lpSq0 x * lpSq0 x * d64 P.p0)| ≤ |Y| / 2 ^ 20 := by
        have hxc : 1 / 4 * |val x| ≤ |val x * c0h| := by
          rw [abs_mul, abs_of_nonneg c0]
          have : 1 / 4 ≤ c0h := by
            have h1 := (abs_le.1 hcL).1
            by_contra hh
            have := mul_le_mul (not_le.1 hh).le hL2 hL0.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
            linarith only [this, h1]
          have := mul_le_mul_of_nonneg_left this a0; linarith only [this]
        have := abs_sub_abs_le_abs_sub (val x * c0h + val (lpSq0 x * lpSq0 x * d64 P.p0)) Y
        linarith only [this, hz, b4, hxc, bt, a0, abs_nonneg Y]
      have t := abs_add_le (val (x * d64 P.c0h + lpSq0 x * lpSq0 x * d64 P.p0) -
          (val (x * d64 P.c0h) + val (lpSq0 x * lpSq0 x * d64 P.p0))) ((val (x * d64 P.c0h) - val x * c0h) +
            (val x * c0h + val (lpSq0 x * lpSq0 x * d64 P.p0) - Y))
      have t2 := abs_add_le (val (x * d64 P.c0h) - val x * c0h)
        (val x * c0h + val (lpSq0 x * lpSq0 x * d64 P.p0) - Y)
      rw [show val (x * d64 P.c0h + lpSq0 x * lpSq0 x * d64 P.p0) - 
          (val (x * d64 P.c0h) + val (lpSq0 x * lpSq0 x * d64 P.p0)) +
        ((val (x * d64 P.c0h) - val x * c0h) + (val x * c0h + val (lpSq0 x * lpSq0 x * d64 P.p0) - Y)) =
          val (x * d64 P.c0h + lpSq0 x * lpSq0 x * d64 P.p0) - Y by ring] at t
      have t3 := abs_add_le (val x * c0h + val (lpSq0 x * lpSq0 x * d64 P.p0)) (val (x * d64 P.c0h) - val x * c0h)
      rw [show val x * c0h + val (lpSq0 x * lpSq0 x * d64 P.p0) + (val (x * d64 P.c0h) - val x * c0h) =
        val (x * d64 P.c0h) + val (lpSq0 x * lpSq0 x * d64 P.p0) by ring] at t3
      linarith only [t, t2, t3, r1, r2, hz, uY, hηu, b3, b4, b5, abs_nonneg Y]
    · -- the product alone
      have hx58 : |val x| ≤ 1 / 2 ^ 58 := by simpa using hx
      obtain ⟨f1, v1⟩ := mul_ok fx fc (by rw [vc]; linarith only [bc, hx30])
      rw [vc] at v1
      simp only [lpTinyF, reduceCtorEq, and_false, ↓reduceIte, one_mul]
      refine ⟨f1, ?_⟩
      rw [v1]
      refine faithful (le_trans ?_ (show |val x / L + lfG L (val x)| / 2 ^ 54 ≤ _ by linarith only [uY]))
      have hlin : |Real.log (1 + val x) - val x| ≤ 2 * val x ^ 2 := log1p_lin (hx30.trans (by norm_num))
      have hx2 : val x ^ 2 ≤ 1 / 2 ^ 58 * |val x| := by
        rw [sq, ← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hx58 a0
      refine le_of_mul_le_mul_right ?_ hL0
      have e : (val x * c0h - (val x / L + lfG L (val x))) * L = val x * (c0h * L - 1) - lfG L (val x) * L := by
        field_simp; ring
      have eY : (val x / L + lfG L (val x)) * L = val x + lfG L (val x) * L := by field_simp
      have h1 := abs_sub (val x * (c0h * L - 1)) (lfG L (val x) * L)
      rw [← e, abs_mul _ L, abs_mul (val x), abs_of_pos hL0, hGe] at h1
      have m1 := mul_le_mul_of_nonneg_left hcL a0
      have h2 := abs_sub_abs_le_abs_sub (val x) (-(lfG L (val x) * L))
      rw [abs_neg, sub_neg_eq_add, ← eY, hGe, abs_mul _ L, abs_of_pos hL0] at h2
      linarith only [h1, m1, h2, hlin, hx2, a0]
  · have hL := hb rfl
    subst hL
    have hz := fin (c := 1) (by norm_num)
    rw [mul_one] at hz
    have bs := abs_add_le (val x) (val (lpSq0 x * lpSq0 x * d64 P.p0))
    obtain ⟨f, v⟩ := add_ok fx ft (by linarith only [bs, bt, hx30])
    have uY := hu (val x / 1 + lfG 1 (val x))
    simp only [Bool.true_eq_false, false_and, ↓reduceIte, one_mul]
    cases k
    case prod =>
      simp only [lpTinyF]
      refine ⟨fx, ?_⟩
      have hx58 : |val x| ≤ 1 / 2 ^ 58 := by simpa using hx
      have hlin : |Real.log (1 + val x) - val x| ≤ 2 * val x ^ 2 := log1p_lin (hx30.trans (by norm_num))
      have hx2 : val x ^ 2 ≤ 1 / 2 ^ 58 * |val x| := by
        rw [sq, ← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hx58 a0
      rw [← hY, div_one]
      have uZ := hu (Real.log (1 + val x))
      have h2 := abs_sub_abs_le_abs_sub (val x) (Real.log (1 + val x))
      rw [abs_sub_comm] at hlin
      linarith only [uZ, h2, hlin, hx2, a0]
    all_goals
      simp only [lpTinyF]
      refine ⟨f, ?_⟩
      rw [v]
      exact faithful (hz.trans (by linarith only [uY]))

/-- **A tier outside the kernel's domain**, `N ≥ 2` for the product and the sum. -/
theorem lpTiny_tier {e : Bool} {k : TinyK} {P : LFWords} {L : ℝ} (hP : TinyOK e P L) {N : ℤ} (hN0 : 0 ≤ N)
    (hN : e = false ∧ k = .sum → 2 ≤ N) {x : Binary64} (h : lpTiny (lpTinyW e k) x) :
    Fin64 (lpTinyF e k P x) ∧ |val (lpTinyF e k P x) - Real.log (1 + val x) / L| ≤
      2 ^ N * ulp (Real.log (1 + val x) / L) := by
  obtain ⟨fx, hx⟩ := lpTinyW_spec h
  obtain ⟨f, b⟩ := lpTinyF_spec hP fx hx
  refine ⟨f, b.trans (mul_le_mul_of_nonneg_right ?_ ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (ulp_ge _)))⟩
  split_ifs with hc
  · have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hN hc)
    rwa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at this
  · exact one_le_zpow₀ (by norm_num) hN0

end Mathri.Log1p
