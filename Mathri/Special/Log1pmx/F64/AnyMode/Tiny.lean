/-
`-x²/2` in the directed modes for `|x| ≤ 2^-64`, against `log(1 + x) - x`: from `2^-110` on as a double-double ended
by `Mathri.F64.fixDD` (`midM_spec`), below as `(-x/2)·x` (`tinyM_spec`), which may be subnormal. One directed rounding of
a value next to the exact one may end an ulp and a bit from it, when a binary64 lies between the two. Here none does:
`x²/2` has at most 106 bits, so it is a binary64 or at least `2^-106·x²/2` from any, and the exact value is nearer.
-/
module

public import Mathri.F64.Mode
public import Mathri.Special.Log1pmx.Spec
public import Mathri.F64.ModeDD
import Mathri.Special.Log1pmx.Real
import Mathri.F64.ModeFix
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Log1pmx.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics FloatLib.Floats.Formats.Flocq

set_option exponentiation.threshold 2000

/-- `(-x/2)·x`. -/
def tinyM (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.mul (d64 0xbfe0000000000000) x m) x m

private theorem err_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z

/-- A directed rounding of `S < 0` is within an ulp of `F`, near it, with no grid point from `S`, excluded, to `F`. -/
private theorem round_near {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {S F : ℝ} (hS : S ≤ 0)
    (hF : F ≤ 0) (hd : |S - F| ≤ ulp F)
    (free : ∀ g, OnGrid g → (S < g ∧ g ≤ F ∨ F ≤ g ∧ g < S) → False) :
    |Model.roundAt fmt S m - F| ≤ ulp F := by
  have e := err_ulp m F
  obtain ⟨e1, e2⟩ := abs_le.1 e
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have gF := onGrid_roundAtM m F
  have dn : Model.roundAt fmt S m ≤ S → Model.roundAt fmt F m ≤ F → |Model.roundAt fmt S m - F| ≤ ulp F := by
    intro a b
    rcases le_or_gt S F with h | h
    · have h1 := Model.roundAt_mono fmt h m
      have h2 : Model.roundAt fmt F m ≤ S := by
        by_contra c; exact free _ gF (.inl ⟨not_le.1 c, b⟩)
      have h3 := Model.roundAt_mono fmt h2 m
      rw [roundAtM_of_onGrid m gF] at h3
      rw [le_antisymm h1 h3]; exact e
    · have h1 := Model.roundAt_mono fmt h.le m
      rw [abs_le]; constructor <;> linarith only [h1, a, e1, d2]
  have up : S ≤ Model.roundAt fmt S m → F ≤ Model.roundAt fmt F m → |Model.roundAt fmt S m - F| ≤ ulp F := by
    intro a b
    rcases le_or_gt S F with h | h
    · have h1 := Model.roundAt_mono fmt h m
      rw [abs_le]; constructor <;> linarith only [h1, a, e2, d1]
    · have h1 := Model.roundAt_mono fmt h.le m
      have h2 : S ≤ Model.roundAt fmt F m := by
        by_contra c; exact free _ gF (.inr ⟨b, not_le.1 c⟩)
      have h3 := Model.roundAt_mono fmt h2 m
      rw [roundAtM_of_onGrid m gF] at h3
      rw [le_antisymm h3 h1]; exact e
  rcases hm with rfl | rfl | rfl
  · exact dn (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) S).2.1
      (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) F).2.1
  · exact up (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) S).2.1
      (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) F).2.1
  · exact up ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) S).2 hS).2.1
      ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) F).2 hF).2.1

/-- A grid point other than `-M²·2^(2e-1)` and near it is at least `2^-106` of it away. -/
private theorem apart {M e : ℤ} {g : ℝ} (hM : |M| < 2 ^ 53) (hg : OnGrid g)
    (hne : g ≠ -((M : ℝ) * 2 ^ e) ^ 2 / 2) (hn : ((M : ℝ) * 2 ^ e) ^ 2 / 4 ≤ |g|) :
    ((M : ℝ) * 2 ^ e) ^ 2 / 2 ^ 107 ≤ |g - -((M : ℝ) * 2 ^ e) ^ 2 / 2| := by
  obtain ⟨N, f, rfl, hN, -⟩ := hg
  have p2e := two_zpow_pos (e + e - 1)
  have eS : ((M : ℝ) * 2 ^ e) ^ 2 = 2 * ((M * M : ℤ) * 2 ^ (e + e - 1)) := by
    rw [zpow_sub_one₀ (by norm_num), zpow_add₀ (by norm_num)]; push_cast; ring
  have hMM : ((M * M : ℤ) : ℝ) ≤ 2 ^ 106 := by
    have h1 : |(M : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hM.le
    have h2 := mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
    rw [abs_mul_abs_self] at h2
    push_cast; refine h2.trans (by norm_num)
  have hNr : |(N : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hN.le
  rw [eS] at hne hn ⊢
  rw [show -(2 * (((M * M : ℤ) : ℝ) * 2 ^ (e + e - 1))) / 2 = -(((M * M : ℤ) : ℝ) * 2 ^ (e + e - 1)) by ring] at hne ⊢
  -- a nonzero multiple of `2^w` with `2^w` large enough
  have mult : ∀ (w : ℤ) (k : ℤ), (N : ℝ) * 2 ^ f - -(((M * M : ℤ) : ℝ) * 2 ^ (e + e - 1)) = k * 2 ^ w →
      2 * (((M * M : ℤ) : ℝ) * 2 ^ (e + e - 1)) / 2 ^ 107 ≤ 2 ^ w →
      2 * (((M * M : ℤ) : ℝ) * 2 ^ (e + e - 1)) / 2 ^ 107 ≤
        |(N : ℝ) * 2 ^ f - -(((M * M : ℤ) : ℝ) * 2 ^ (e + e - 1))| := by
    intro w k hk hw
    have k0 : k ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, zero_mul] at hk
      exact hne (by linarith only [hk])
    have k1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs k0
    rw [hk, abs_mul, abs_of_pos (two_zpow_pos w)]
    exact hw.trans (le_mul_of_one_le_left (two_zpow_pos w).le k1)
  rcases le_total (e + e - 1) f with h | h
  · refine mult (e + e - 1) (N * 2 ^ (f - (e + e - 1)).toNat + M * M) ?_ ?_
    · have : (2 : ℝ) ^ f = 2 ^ (f - (e + e - 1)).toNat * 2 ^ (e + e - 1) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      rw [this]; push_cast; ring
    · rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hMM p2e.le
      rw [show (2 : ℝ) ^ (e + e - 1) * 2 ^ 107 = 2 * (2 ^ 106 * 2 ^ (e + e - 1)) by ring]
      linarith only [this]
  · refine mult f (N + M * M * 2 ^ ((e + e - 1) - f).toNat) ?_ ?_
    · have : (2 : ℝ) ^ (e + e - 1) = 2 ^ ((e + e - 1) - f).toNat * 2 ^ f := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      rw [this]; push_cast; ring
    · have p2f := two_zpow_pos f
      rw [abs_mul, abs_of_pos p2f] at hn
      have h1 := mul_le_mul_of_nonneg_right hNr p2f.le
      rw [div_le_iff₀ (by positivity)]
      linarith only [hn, h1, p2f]

/-- `-x²/2` as a double-double, corrected. -/
noncomputable def midM (m : Mode) (x : Binary64) : Binary64 :=
  fixDD m (tinyM m x) (ExecFloat.Binary.fma (ExecFloat.Binary.mul (d64 0xbfe0000000000000) x m) x (-tinyM m x) m)

/-- `-x/2` is exact from `2^-900` on. -/
private theorem half (m : Mode) {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 64) :
    Fin64 (ExecFloat.Binary.mul (d64 0xbfe0000000000000) x m) ∧
      |val (ExecFloat.Binary.mul (d64 0xbfe0000000000000) x m)| ≤ |val x| ∧
      val (ExecFloat.Binary.mul (d64 0xbfe0000000000000) x m) * val x ≤ 0 ∧
      (1 / 2 ^ 900 ≤ |val x| → val (ExecFloat.Binary.mul (d64 0xbfe0000000000000) x m) = -(val x / 2)) := by
  obtain ⟨fn, vn⟩ := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  have vn' : val (d64 0xbfe0000000000000) = -1 / 2 := vn.trans (by push_cast; norm_num)
  have h0 := abs_nonneg (val x)
  have e : val (d64 0xbfe0000000000000) * val x = -(val x / 2) := by rw [vn']; ring
  have b : |val (d64 0xbfe0000000000000) * val x| ≤ |val x| := by
    rw [e, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [h0]
  obtain ⟨f, v⟩ := mulM_spec m fn fx (b.trans (h.trans (le_trans (by norm_num)
    (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023)))))
  refine ⟨f, ?_, ?_, fun hl => ?_⟩
  · have g : OnGrid |val x| := by
      rcases abs_choice (val x) with k | k <;> rw [k]
      exacts [onGrid_val fx, onGrid_neg (onGrid_val fx)]
    obtain ⟨b1, b2⟩ := abs_le.1 b
    have := roundAtM_between m (onGrid_neg g) g b1 b2
    rw [v]; exact abs_le.2 this
  · have gx := onGrid_neg (onGrid_val fx)
    rw [v, e]
    rcases le_total 0 (val x) with k | k
    · have := (roundAtM_between m gx onGrid_zero (z := -(val x / 2)) (by linarith only [k]) (by linarith only [k])).2
      exact mul_nonpos_of_nonpos_of_nonneg this k
    · have := (roundAtM_between m onGrid_zero gx (z := -(val x / 2)) (by linarith only [k]) (by linarith only [k])).1
      exact mul_nonpos_of_nonneg_of_nonpos this k
  · rw [v, e]
    refine roundAtM_of_onGrid m (onGrid_neg (onGrid_half (onGrid_val fx) (le_trans ?_ hl)))
    rw [show (1 : ℝ) / 2 ^ 900 = 2 ^ (-900 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The result against `-x²/2`. -/
private theorem res {x : ℝ} (h : |x| ≤ 1 / 2 ^ 64) :
    |log1pmxR x + x ^ 2 / 2| ≤ x ^ 2 * (|x| / 2) ∧ log1pmxR x ≤ 0 ∧ 4 / 10 * x ^ 2 ≤ |log1pmxR x| := by
  have h16 : |x| ≤ 1 / 16 := h.trans (by norm_num)
  have g := sq_near h16
  have h2 := sq_nonneg x
  have k := mul_le_mul_of_nonneg_left (show |x| / 2 ≤ 1 / 32 by linarith only [h16]) h2
  have := (abs_le.1 g).2
  exact ⟨g, by linarith only [this, k, h2], le_trans (by linarith only [this, k, h2]) (neg_le_abs _)⟩

/-- **A small `x`** in the directed modes: faithful. -/
theorem midM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x)
    (h1 : 1 / 2 ^ 110 ≤ |val x|) (h : |val x| ≤ 1 / 2 ^ 64) :
    Fin64 (midM m x) ∧ |val (midM m x) - log1pmxR (val x)| ≤ ulp (log1pmxR (val x)) := by
  obtain ⟨fh, -, -, vh⟩ := half m fx h
  have vh := vh (le_trans (by norm_num) h1)
  obtain ⟨g, -, r⟩ := res h
  have hx2 := sq_nonneg (val x)
  have lo : (1 / 2 ^ 110) ^ 2 ≤ val x ^ 2 := by
    rw [← sq_abs (val x)]; exact pow_le_pow_left₀ (by positivity) h1 2
  have hi : val x ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have one : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have one' : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  set a := ExecFloat.Binary.mul (d64 0xbfe0000000000000) x m with ha
  have e : val a * val x = -(val x ^ 2 / 2) := by rw [vh]; ring
  have ab : |val a * val x| = val x ^ 2 / 2 := by rw [e, abs_neg, abs_of_nonneg (by positivity)]
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 * (1 / 2 ^ 110) ^ 2 := by
    rw [show (1 : ℝ) / 10 * (1 / 2 ^ 110) ^ 2 = 1 / 10 * 2 ^ (-220 : ℤ) by norm_num]
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-224 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine this.trans (by norm_num)
  have pr := mulM_spec m fh fx (by rw [ab]; linarith only [hi, one'])
  have rr := roundAtM_relErr m (z := val a * val x) (by
    rw [ab]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (this.trans small).trans (by linarith only [lo, hx2]))
  rw [← pr.2, show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num, ab] at rr
  have gerr : OnGrid (val a * val x - val (ExecFloat.Binary.mul a x m)) := by
    have e111 : (2 : ℝ) ^ (-111 : ℤ) = 1 / 2 ^ 110 / 2 := by norm_num
    have := mul_err_onGridM m (onGrid_val fh) (onGrid_val fx) (Ea := -111) (Eb := -111) (by
      rw [e111, vh, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right h1 (by norm_num)) (by
      rw [e111]; refine le_trans ?_ h1; norm_num) (by norm_num)
    rw [← pr.2] at this
    have := onGrid_neg this; rwa [neg_sub] at this
  obtain ⟨r1, r2⟩ := abs_le.1 rr
  norm_num at r1 r2
  have ah : 4 / 10 * val x ^ 2 ≤ |val (ExecFloat.Binary.mul a x m)| ∧ |val (ExecFloat.Binary.mul a x m)| ≤ val x ^ 2 := by
    rw [e] at r1 r2
    constructor
    · refine le_trans ?_ (neg_le_abs _); linarith only [r2, hx2]
    · rw [abs_le]; constructor <;> linarith only [r1, r2, hx2]
  obtain ⟨fl, vl⟩ : Fin64 (ExecFloat.Binary.fma a x (-ExecFloat.Binary.mul a x m) m) ∧
      val (ExecFloat.Binary.fma a x (-ExecFloat.Binary.mul a x m) m) =
        val a * val x - val (ExecFloat.Binary.mul a x m) := by
    have en : val a * val x + val (-ExecFloat.Binary.mul a x m) = val a * val x - val (ExecFloat.Binary.mul a x m) := by
      rw [val_neg pr.1, sub_eq_add_neg]
    obtain ⟨f, v⟩ := fmaM_val m fh fx (neg_fin pr.1) (by
      rw [en, abs_sub_comm]
      refine le_trans ?_ one'
      rw [abs_le]; constructor <;> linarith only [r1, r2, hi, hx2])
    rw [en, roundAtM_of_onGrid m gerr] at v
    exact ⟨f, v⟩
  unfold midM tinyM
  rw [← ha]
  refine fixDD_faithful hm pr.1 fl ?_ ?_ ?_ ?_ ?_
  · exact small.trans (by linarith only [ah.1, lo, hx2])
  · exact ah.2.trans (hi.trans one)
  · rw [vl]
    refine le_trans ?_ (div_le_div_of_nonneg_right ah.1 (by norm_num))
    rw [abs_sub_comm, abs_le]; norm_num; constructor <;> linarith only [r1, r2, hx2]
  · exact small.trans (by linarith only [r, lo, hx2])
  · rw [vl, e, show val (ExecFloat.Binary.mul a x m) + (-(val x ^ 2 / 2) - val (ExecFloat.Binary.mul a x m)) -
      log1pmxR (val x) = -(log1pmxR (val x) + val x ^ 2 / 2) by ring, abs_neg]
    refine g.trans (le_trans ?_ (mul_le_mul_of_nonneg_left r (by norm_num)))
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)) hx2
    norm_num at this ⊢; linarith only [this, hx2]

/-- **A tiny `x`** in the directed modes: faithful. -/
theorem tinyM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x)
    (h : |val x| ≤ 1 / 2 ^ 110) :
    Fin64 (tinyM m x) ∧ |val (tinyM m x) - log1pmxR (val x)| ≤ ulp (log1pmxR (val x)) := by
  have h64 : |val x| ≤ 1 / 2 ^ 64 := h.trans (by norm_num)
  obtain ⟨fh, bh, np, vh⟩ := half m fx h64
  obtain ⟨g, neg, -⟩ := res h64
  have hx2 := sq_nonneg (val x)
  have hi : val x ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have one' : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have pb : |val (ExecFloat.Binary.mul (d64 0xbfe0000000000000) x m) * val x| ≤ val x ^ 2 := by
    rw [abs_mul, ← sq_abs (val x), sq]; exact mul_le_mul_of_nonneg_right bh (abs_nonneg _)
  obtain ⟨fp, vp⟩ := mulM_spec m fh fx (pb.trans (hi.trans one'))
  refine ⟨fp, ?_⟩
  unfold tinyM
  rw [vp]
  have close : |-(val x ^ 2 / 2) - log1pmxR (val x)| ≤ val x ^ 2 / 2 ^ 111 := by
    rw [show -(val x ^ 2 / 2) - log1pmxR (val x) = -(log1pmxR (val x) + val x ^ 2 / 2) by ring, abs_neg]
    refine g.trans ?_
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)) hx2
    norm_num at this ⊢; linarith only [this]
  obtain ⟨c1, c2⟩ := abs_le.1 close
  norm_num at c1 c2
  have hu := ulp_ge (log1pmxR (val x))
  by_cases hs : 1 / 2 ^ 900 ≤ |val x|
  · have vh := vh hs
    rw [show val (ExecFloat.Binary.mul (d64 0xbfe0000000000000) x m) * val x = -(val x ^ 2 / 2) by rw [vh]; ring]
    refine round_near hm (by linarith only [hx2]) neg ?_ ?_
    · refine close.trans (le_trans ?_ hu)
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_nonpos neg]
      norm_num; linarith only [c1, c2, hx2]
    · obtain ⟨M, e, hM, hMb, -⟩ := onGrid_val fx
      have pos : 0 < val x ^ 2 := by
        have : 0 < |val x| := lt_of_lt_of_le (by positivity) hs
        rw [← sq_abs]; positivity
      intro q gq hq
      have hb : |q - -(val x ^ 2 / 2)| ≤ val x ^ 2 / 2 ^ 111 := by
        rw [abs_le]; norm_num
        rcases hq with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith only [a, b, c1, c2, hx2]
      have ne : q ≠ -(val x ^ 2 / 2) := by
        rintro rfl
        rcases hq with ⟨a, -⟩ | ⟨-, a⟩ <;> exact lt_irrefl _ a
      obtain ⟨b1, b2⟩ := abs_le.1 hb
      norm_num at b1 b2
      have k := apart (M := M) (e := e) hMb gq (by rw [← hM, neg_div]; exact ne) (by
        rw [← hM]; refine le_trans ?_ (neg_le_abs _); linarith only [b2, hx2])
      rw [← hM, neg_div] at k
      have := k.trans hb
      norm_num at this; linarith only [this, pos]
  · -- the product is below the least subnormal
    have t : val x ^ 2 ≤ 2 ^ (-1074 : ℤ) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (not_le.1 hs).le 2
      rw [sq_abs] at h1
      refine h1.trans ?_
      rw [show ((1 : ℝ) / 2 ^ 900) ^ 2 = 2 ^ (-1800 : ℤ) by rw [zpow_neg, one_div, inv_pow, ← pow_mul]; norm_cast]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have gm : OnGrid ((2 : ℝ) ^ (-1074 : ℤ)) := by
      have := onGrid_of_int 1 (-1074) (by norm_num) le_rfl; rwa [Int.cast_one, one_mul] at this
    have b := roundAtM_between m (onGrid_neg gm) onGrid_zero (by linarith only [(abs_le.1 pb).1, t]) np
    refine le_trans ?_ (ulp64_ge_min _)
    rw [abs_le]; constructor <;> linarith only [b.1, b.2, c1, c2, hx2, t, neg]

end Mathri.Special.Log1pmx.F64.AnyMode
