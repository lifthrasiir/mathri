/-
What the programs of `sin` in every rounding mode share: the error of the kernel of
`Mathri.Sin.F64.AnyMode.Fn` at a row (`anKer_near`) and after the reduction (`anHL_near`), the conditions on
the word of `|x|`, `|sin x|` from below, the tiny inputs, and the promise of a `_pN` that runs another program outside round-to-nearest
(`sin_alt64_le`).
-/
module

public import Mathri.Sin.F64.AnyMode.Fn
public import Mathri.Sin.F64.Table
public import Mathri.Sin.F64.CR.FastTable
public import Mathri.Sin.Promise
public import Mathri.Promise.Alt64
import Mathri.Sin.F64.CR.Quick
import Mathri.Sin.F64.RelLower
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **The row and the kernel in any mode**, for `s = sin(K·π/128 + r)` and the reduced argument
`rh + rl ≈ r`: `h + l` within `336·2^-69·|s|` of `s`. -/
theorem anKer_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (f : Bool) {i : BitVec 32} {K : ℤ}
    {rh rl : Binary64} {r s : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl)
    (hs : s = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hρ1 : |val rh + val rl| ≤ 1 / 81) (hred : |val rh + val rl - r| ≤ 8 / 2 ^ 69 * |s|)
    (hL : |val rl| ≤ 1 / 2 ^ 15 * |s|) (hs1 : 1 / 2 ^ 70 ≤ |s|) :
    Fin64 (anKer T.ws m f i rh rl).1 ∧ Fin64 (anKer T.ws m f i rh rl).2 ∧
      |val (anKer T.ws m f i rh rl).1 + val (anKer T.ws m f i rh rl).2 - s| ≤ 336 / 2 ^ 69 * |s| ∧
      |val (anKer T.ws m f i rh rl).2| ≤ 1 / 4000 * |s| := by
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hsb : |s| ≤ 1 := by rw [hs]; exact Real.abs_sin_le_one _
  obtain ⟨sh, sl, ch, cl, ⟨w0, w1, w2, w3⟩, ⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, hsh0, -⟩,
    ⟨hCH, hCL, hch0, -⟩, tS, tC⟩ := qk_row hok hcr hi
  unfold anKer
  dsimp only
  rw [w0, w1, w2, w3]
  have hl2 : |val rl| ≤ 1 / 2 := by linarith only [hL, hsb]
  obtain ⟨fr, vr⟩ := addM_err m frh frl (by linarith only [hρ1, big])
  obtain ⟨fv, fc, c1, c2, v1, v2⟩ := anPoly_spec m f fr frl hρ1 (hl2.trans (by norm_num)) (by
    have := weakenM vr
    linarith only [this, abs_nonneg (val rh + val rl)])
  obtain ⟨g1, g2, e1, e2⟩ := anSide_spec m f f0 f1 f2 f3 frh fv fc (Real.abs_sin_le_one _)
    (Real.abs_cos_le_one _) hSH hCH hSL hCL tS tC hch0 hsh0 hh hrh0 rfl hρ1 hl2 c1 c2 v1 v2
  subst hs
  exact ⟨g1, g2, an_rel e1 e2 rfl hr hρ1 hred hL hs1⟩

/-- **`h + l` in any mode**, against `s = sin(x + off·π/128)`, for an `s` that is not small beside `x`. -/
theorem anHL_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) (off : BitVec 32)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 29)
    (hs1 : 1 / 2 ^ 70 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)|)
    (hs2 : |val x| ≤ 2 ^ 84 * |Real.sin (val x + off.toNat * Real.pi / 128)|) :
    Fin64 (anHL T.ws m x off).1 ∧ Fin64 (anHL T.ws m x off).2 ∧
      |val (anHL T.ws m x off).1 + val (anHL T.ws m x off).2 -
          Real.sin (val x + off.toNat * Real.pi / 128)| ≤
        336 / 2 ^ 69 * |Real.sin (val x + off.toNat * Real.pi / 128)| ∧
      |val (anHL T.ws m x off).2| ≤ 1 / 4000 * |Real.sin (val x + off.toNat * Real.pi / 128)| := by
  -- the integer
  obtain ⟨-, -, ⟨fMK, vMK⟩, -⟩ := crRed_consts
  push_cast at vMK
  obtain ⟨fC, vC⟩ := wSh36_val
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hp : |val x * (5734161139222659 / 140737488355328)| ≤ 2 ^ 35 - 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)]
    linarith only [hhi]
  obtain ⟨fs, vs⟩ := fmaM_val m hx fMK fC (by
    rw [vMK, vC]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 103079215104)]; linarith only [hp, big])
  rw [vMK, vC] at vs
  obtain ⟨K, hidx, fk, vk, hKp, hKb⟩ := near36_spec m fs hp vs
  obtain ⟨frh, frl, hr, hh, hrh0, hρ1, hL, hred⟩ := anRR_spec m hx hhi hlo fk vk hKb hKp
  -- `|K|` and the rest beside `s`
  have hKx : |(K : ℝ)| ≤ 82 * |val x| := by
    by_cases hK0 : K = 0
    · rw [hK0, Int.cast_zero, abs_zero]; positivity
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
    have h := abs_sub_abs_le_abs_sub (K : ℝ) (val x * (5734161139222659 / 140737488355328))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h
    linarith only [h, hKp, hK1]
  have hX : Real.sin (val x + off.toNat * Real.pi / 128) =
      Real.sin (((K + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128)) := by
    congr 1; push_cast; ring
  have hge := qk_sin_ge (K + off.toNat) hr
  rw [← hX] at hge
  set s := Real.sin (val x + off.toNat * Real.pi / 128)
  have hs0 := abs_nonneg s
  have hL1 : |val (anRR m (near36K m (anS m x)) x).2| ≤ 1 / 2 ^ 15 * |s| := by
    unfold anS; linarith only [hL, hge, hKx, hs1, hs2, hs0]
  have hred1 : |val (anRR m (near36K m (anS m x)) x).1 + val (anRR m (near36K m (anS m x)) x).2 -
      (val x - K * Real.pi / 128)| ≤ 8 / 2 ^ 69 * |s| := by
    unfold anS; linarith only [hred, hge, hKx, hs1, hs2, hs0]
  -- the row
  have hi : (((near36B (anS m x) >>> 16).setWidth 32 + off).toNat : ℤ) % 256 =
      (K + off.toNat) % 256 := by
    change ((near36B (anS m x) >>> 16).toNat : ℤ) % 2 ^ 32 = _ at hidx
    rw [BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  exact anKer_near hok hcr m true hi frh frl hX hr hh hrh0 hρ1 hred1 hL1 hs1

/-! ## The conditions on the word -/

/-- The word of `2^29`. -/
def wAnHi : BitVec 64 := 0x41c0000000000000#64
/-- The word of `2^-27`. -/
def wAnLo : BitVec 64 := 0x3e40000000000000#64

theorem anHi_cond {x : Binary64} (h : alt64Cond wAnHi x) : Fin64 x ∧ |val x| < 2 ^ 29 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAnHi.toNat = 1052 * 2 ^ 52 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have := abs_lt_of_word hf (T := 1052) (by norm_num) (by omega)
  rw [show ((1052 : ℕ) : ℤ) - 1023 = 29 by norm_num] at this
  exact ⟨hf, by exact_mod_cast this⟩

theorem anLo_cond {x : Binary64} (hx : Fin64 x) : (alt64Cond wAnLo x → |val x| < 1 / 2 ^ 27) ∧
    (¬ alt64Cond wAnLo x → 1 / 2 ^ 27 ≤ |val x|) := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wAnLo.toNat = 996 * 2 ^ 52 from rfl]
  have hw := toNatBits_lt64 x
  have e : (2 : ℝ) ^ (((996 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 27 := by norm_num
  constructor
  · intro h
    have := abs_lt_of_word hx (T := 996) (by norm_num) (by omega)
    rwa [e] at this
  · intro h
    have := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rwa [e] at this

/-! ## `sin` -/

/-- `|sin x|` from below, beside `|x|`, for `2^-27 ≤ |x| < 2^29`. -/
theorem sin_low_rel {x : ℝ} (hg : OnGrid x) (hlo : 1 / 2 ^ 27 ≤ |x|) (hhi : |x| < 2 ^ 29) :
    1 / 2 ^ 70 ≤ |Real.sin x| ∧ |x| ≤ 2 ^ 84 * |Real.sin x| := by
  rcases lt_or_ge |x| 1 with h | h
  · have h1 := Real.sin_ge_sub_cube (abs_nonneg x)
    have h2 : |x| ^ 3 ≤ |x| := by
      calc |x| ^ 3 ≤ |x| ^ 1 := pow_le_pow_of_le_one (abs_nonneg x) h.le (by norm_num)
        _ = |x| := pow_one _
    have h3 : Real.sin |x| ≤ |Real.sin x| := by
      rcases abs_choice x with e | e <;> rw [e]
      · exact le_abs_self _
      · rw [Real.sin_neg]; exact neg_le_abs _
    constructor <;> linarith only [h1, h2, h3, hlo]
  · have h1 := sc_lower_rel hg h (hhi.trans (by norm_num))
    have h2 := mul_le_of_le_one_right (abs_nonneg (Real.sin x)) (Real.abs_cos_le_one x)
    refine ⟨(by norm_num : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61).trans (d1_sin_lower hg
      (le_trans (by norm_num) h) (hhi.trans ?_)), by linarith only [h1, h2, abs_nonneg x]⟩
    rw [show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) by norm_cast]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

/-- Below `2^-27`, `x` is within an ulp of `sin x`. -/
theorem sin_tiny_ulp {x : Binary64} (hb : |val x| < 1 / 2 ^ 27) :
    |val x - Real.sin (val x)| ≤ ulp (Real.sin (val x)) := by
  refine le_trans ?_ (ulp_ge _)
  have key : ∀ y : ℝ, 0 ≤ y → y < 1 / 2 ^ 27 → |y - Real.sin y| ≤ 1 / 2 ^ 54 * |Real.sin y| := by
    intro y h0 h1
    have h2 := Real.sin_ge_sub_cube h0
    have h3 := Real.sin_le h0
    have h4 : y ^ 3 ≤ 1 / 2 ^ 54 * y := by
      have : y * y ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := mul_le_mul h1.le h1.le h0 (by norm_num)
      calc y ^ 3 = y * y * y := by ring
        _ ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) * y := mul_le_mul_of_nonneg_right this h0
        _ = _ := by norm_num
    have h5 : 0 ≤ Real.sin y := by linarith only [h2, h4, h0]
    rw [abs_of_nonneg (by linarith only [h3]), abs_of_nonneg h5]
    linarith only [h2, h4, h0]
  have k : |val x - Real.sin (val x)| ≤ 1 / 2 ^ 54 * |Real.sin (val x)| := by
    rcases le_total 0 (val x) with h0 | h0
    · rw [abs_of_nonneg h0] at hb; exact key _ h0 hb
    · rw [abs_of_nonpos h0] at hb
      have := key (-val x) (by linarith only [h0]) hb
      rwa [Real.sin_neg, abs_neg, show -val x - -Real.sin (val x) = -(val x - Real.sin (val x)) by ring,
        abs_neg] at this
  refine k.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  norm_num

/-- A program of `sin` within `2^p` ulp, run outside round-to-nearest as `g` where `|x|`'s word is
below `b`, `g` within `2^q` ulp there, `q ≤ p` (`Mathri.AltMode64`). -/
theorem sin_alt64_le {f g : Fn1D} {p q : ℤ} (hp : q ≤ p) (hf : SinSpec64 f.run p) {b : BitVec 64} {m : Mode}
    (hm : m.InC) (hg : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, alt64Cond b x →
      Fin64 x ∧ Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.sin (val x)| ≤ 2 ^ q * ulp (Real.sin (val x)) ∧
        (val x = 0 → g.runM m x = x)) : SinSpec64 (f.runAlt64 g b m) p := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key : ∀ x, f.runAlt64 g b m x = f.run x ∨
      (alt64Cond b x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g b m x = g.runM m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, rfl⟩
    · exact .inl rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨-, g1, g2, -⟩ := hg hd hc
      refine ⟨g1, g2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp) ?_)⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rcases key x with h | ⟨hc, hd, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd (hg hd hc).1 hx
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h3 x hx h0
    · exact (hg hd hc).2.2.2 h0

/-- A program of `sin` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `g` where `|x|`'s word is
below `b`, `g` faithful there (`Mathri.AltMode64`). -/
theorem sin_alt64_of {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : SinSpec64 f.run p) {b : BitVec 64} {m : Mode}
    (hm : m.InC) (hg : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, alt64Cond b x →
      Fin64 x ∧ Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.sin (val x)| ≤ ulp (Real.sin (val x)) ∧
        (val x = 0 → g.runM m x = x)) : SinSpec64 (f.runAlt64 g b m) p :=
  sin_alt64_le hp hf hm fun hd x hc => by
    rw [zpow_zero, one_mul]; exact hg hd hc

end Mathri.Sin
