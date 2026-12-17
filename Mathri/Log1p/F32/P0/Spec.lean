/-
The binary32 `log1p` `p0` programs are faithful in every rounding mode, with no axiom, around any
binary64 `log2` kernel of `Mathri.Asinh.LKerOK` (`log1pfGB_faithful`): around the kernel with FMA
they are `mathri_log1pf_p0` (`log1pfFnFma_faithful`), around the FMA-free kernel its FMA-free
variant (`log1pfFnB_faithful`).

* `|x| < 2^-25`: `x` itself, within `x²` of `log(1 + x)`, less than an ulp (`tiny_faithful`);
* `|x| < 2^-13`: the small path (`smallM_spec`), within `2^-28·|log(1 + x)|`;
* otherwise `L(u)` (`Mathri.Asinh.lpGM_spec`) on the argument of `argM_spec`, within
  `2^-30 + 3·2^-52`, with the sign of `x`.
-/
module

public import Mathri.Log1p.F32.P0.Small
public import Mathri.Log1p.Spec
public import Mathri.Log1p.F32.Word
import Mathri.F32.EFT
import Mathri.Log1p.Real
import Mathri.F32.Grid
import Mathri.Sin.F32.P0.CW
import Mathri.Asinh.F32.Core

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nan32 nan32_isNaN sgnOr wordOf)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

/-- A binary64 within `2^-28·|F|` of `F`, `|F| ≤ 2^7`, rounded by `rndBF m`: within an ulp. -/
theorem rndB_near (m : Mode) {K : Binary64} {F : ℝ} (hK : Fin64 K)
    (hb : |val K - F| ≤ |F| / 2 ^ 28) (hF : |F| ≤ 2 ^ 7) :
    F32.Fin32 (F32.rndBF m K) ∧ |F32.val (F32.rndBF m K) - F| ≤ F32.ulp F := by
  have hKa : |val K| ≤ 2 ^ 8 := by
    have := abs_sub_abs_le_abs_sub (val K) F
    linarith only [this, hb, hF]
  obtain ⟨f, hw⟩ := F32.rndBF_spec m hK (hKa.trans (by rw [F32.posMax_eq]; norm_num))
  have hu := F32.half_ulp_rel F
  have h1 : |F| / 2 ^ 28 ≤ 2 ^ (-25 : ℤ) * |F| := by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]; linarith only [abs_nonneg F]
  exact ⟨f, F32.faithful_of_le hw (hb.trans (h1.trans hu))⟩

/-- **`x` itself below `2^-25`.** -/
theorem tiny_faithful {x : ℝ} (ht : |x| < 1 / 2 ^ 25) :
    |x - Real.log (1 + x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (Real.log (1 + x)) := by
  rw [zpow_zero, one_mul]
  have hs := log1p_ser (x := x) (by linarith only [ht])
  set a := |x|
  have ha0 : 0 ≤ a := abs_nonneg x
  have ha2 : a ^ 2 ≤ a * (1 / 2 ^ 25) := by nlinarith only [ht, ha0]
  have ha3 : a ^ 3 ≤ a * (1 / 2 ^ 50) := by
    have : a ^ 2 ≤ 1 / 2 ^ 50 := by nlinarith only [ht, ha0]
    nlinarith only [this, ha0]
  have ha4 : a ^ 4 ≤ a * (1 / 2 ^ 75) := by
    have : a ^ 3 ≤ 1 / 2 ^ 75 := by
      have : a ^ 2 ≤ 1 / 2 ^ 50 := by nlinarith only [ht, ha0]
      nlinarith only [this, ha0, ht]
    nlinarith only [this, ha0]
  have hx2 : x ^ 2 = a ^ 2 := (sq_abs x).symm
  have hx3 : |x ^ 3| = a ^ 3 := by rw [abs_pow]
  have e3 := abs_le.1 (show |x ^ 3 / 3| ≤ a ^ 3 by
    rw [abs_div, hx3, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [pow_nonneg ha0 3])
  have hd : |x - Real.log (1 + x)| ≤ a * (1 / 2 ^ 26 + 1 / 2 ^ 49) := by
    have := abs_le.1 hs
    rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, e3.1, e3.2, hx2, ha2, ha3, ha4]
  have hF : a * (1 - 1 / 2 ^ 25) ≤ |Real.log (1 + x)| := by
    have := abs_sub_abs_le_abs_sub x (Real.log (1 + x))
    have hax : |x| = a := rfl
    linarith only [this, hd, hax, ha0]
  have hu := F32.half_ulp_rel (Real.log (1 + x))
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hu
  nlinarith only [hu, hF, hd, ha0]

/-- **The main path**: `L` on the argument, within `2^-28·|log(1 + x)|`. -/
theorem kerG_ok (m : Mode) {K : Binary64 → Binary64 → Binary64 × Binary64} (hK : LKerOK K)
    {x : Binary32} (hx : F32.Fin32 x) (ht : 1 / 2 ^ 13 ≤ |F32.val x|) (h1 : -1 < F32.val x) :
    Fin64 (log1pKerGM m K (wordOf x)) ∧
      |val (log1pKerGM m K (wordOf x)) - (|Real.log (1 + F32.val x)|)| ≤
        |Real.log (1 + F32.val x)| / 2 ^ 28 ∧
      |Real.log (1 + F32.val x)| ≤ 2 ^ 7 := by
  obtain ⟨fu, u0, u1, eu⟩ := argM_spec m hx ht h1
  obtain ⟨fy, ey⟩ := lpGM_spec m hK fu u0 u1
  unfold log1pKerGM
  have hL := log_le_100 (le_trans (by norm_num) u0) u1
  set G := |Real.log (1 + F32.val x)|
  have hG : 0 ≤ G := abs_nonneg _
  have e1 := abs_le.1 ey
  have e2 := abs_le.1 eu
  refine ⟨fy, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith only [e1.1, e1.2, e2.1, e2.2, hG, hL]
  · nlinarith only [e2.1, e2.2, hG, hL]

/-! ## The shell -/

private theorem ifT {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ifF {c : Prop} [Decidable c] (h : ¬ c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem wd_lt (x : Binary32) (c : ℕ) (hc : c < 2 ^ 32) :
    (wordOf x).toNat < (BitVec.ofNat 32 c).toNat ↔ ExecFloat.Binary.toNatBits x < c := by
  rw [F32.wordOf_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

private theorem ax_lt (x : Binary32) (c : ℕ) (hc : c < 2 ^ 32) :
    (wordOf x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 c).toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < c := by
  rw [F32.ax_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-- The model on the words. -/
theorem log1pfGB_eq (m : Mode) (ker : BitVec 32 → Binary64) (x : Binary32) :
    log1pfGB m ker x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39000000 then
        if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000 then x
        else F32.rndBF m (smallM m (extM m x))
      else if ExecFloat.Binary.toNatBits x < 0xbf800000 then
        if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 then
          sgnOr (ExecFloat.Binary.abs (F32.rndBF m (ker (wordOf x)))) (wordOf x)
        else if ExecFloat.Binary.toNatBits x = 0x7f800000 then ExecFloat.Binary.ofNatBits 0x7f800000
        else nan32
      else if ExecFloat.Binary.toNatBits x = 0xbf800000 then ExecFloat.Binary.ofNatBits 0xff800000
      else nan32 := by
  unfold log1pfGB
  simp only [ax_lt x 0x39000000 (by norm_num), ax_lt x 0x33000000 (by norm_num),
    ax_lt x 0x7f800000 (by norm_num), wd_lt x 0xbf800000 (by norm_num),
    wordOf_eq_iff x 0x7f800000 (by norm_num), wordOf_eq_iff x 0xbf800000 (by norm_num)]

private theorem ends (m : Mode) (ker : BitVec 32 → Binary64) : Log1pEnds32 (log1pfGB m ker) := by
  refine ⟨?_, ?_, fun x h hi => ?_, fun x hx h0 => ?_⟩
  · unfold log1pfGB; simp +decide only [ite_true, ite_false]
  · unfold log1pfGB; simp +decide only [ite_true, ite_false]
  · obtain ⟨ha, hc⟩ := off_dom h hi
    rw [log1pfGB_eq, ifF (by omega)]
    rcases hc with ⟨k1, k2, k3⟩ | k
    · rw [ifT k1, ifF (by omega), ifF k3]; exact nan32_isNaN
    · rw [ifF (by omega), ifF (by omega)]; exact nan32_isNaN
  · have := zero_ax hx h0
    rw [log1pfGB_eq, ifT (by omega), ifT (by omega)]

/-- **`log1pf` in any mode**, faithful, around a kernel within `2^-28` from `2^-13` up. -/
theorem log1pfGB_faithful (m : Mode) {ker : BitVec 32 → Binary64}
    (hk : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 13 ≤ |F32.val x| → -1 < F32.val x →
      Fin64 (ker (wordOf x)) ∧
        |val (ker (wordOf x)) - (|Real.log (1 + F32.val x)|)| ≤
          |Real.log (1 + F32.val x)| / 2 ^ 28 ∧ |Real.log (1 + F32.val x)| ≤ 2 ^ 7) :
    Log1pSpec32 (log1pfGB m ker) 0 := by
  refine ⟨fun x hx h1 => ?_, ends m ker⟩
  have w13 : F32.wordAbs32 0x39000000 = 1 / 2 ^ 13 := by unfold F32.wordAbs32; norm_num
  have w25 : F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
  rw [log1pfGB_eq]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39000000
  · rw [ifT hs]
    have hs' := (ax_lt_iff hx (by norm_num)).1 hs
    rw [w13] at hs'
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
    · rw [ifT ht]
      have ht' := (ax_lt_iff hx (by norm_num)).1 ht
      rw [w25] at ht'
      exact ⟨hx, tiny_faithful ht'⟩
    · rw [ifF ht]
      have ht' := not_lt.1 (mt (ax_lt_iff hx (by norm_num)).2 ht)
      rw [w25] at ht'
      obtain ⟨fX, vX⟩ := extM_spec m hx
      obtain ⟨fy, ey⟩ := smallM_spec m fX (by rw [vX]; exact ht') (by rw [vX]; exact hs')
      rw [vX] at ey
      have hF : |Real.log (1 + F32.val x)| ≤ 2 ^ 7 := by
        have hb := log1p_ser (x := F32.val x) (by linarith only [hs'])
        have := abs_sub_abs_le_abs_sub (Real.log (1 + F32.val x)) (F32.val x - F32.val x ^ 2 / 2 + F32.val x ^ 3 / 3)
        have hx4 : |F32.val x| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith only [hs'])
        have hp : |F32.val x - F32.val x ^ 2 / 2 + F32.val x ^ 3 / 3| ≤ 3 := by
          have h2 : |F32.val x| ≤ 1 := by linarith only [hs']
          have a1 := abs_le.1 h2
          rw [abs_le]; constructor <;> nlinarith only [a1.1, a1.2]
        linarith only [this, hb, hx4, hp]
      rw [zpow_zero, one_mul]
      exact rndB_near m fy ey hF
  · rw [ifF hs]
    have hs' := not_lt.1 (mt (ax_lt_iff hx (by norm_num)).2 hs)
    rw [w13] at hs'
    rw [ifT (dom_lt hx h1), ifT (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
    obtain ⟨fK, eK, hF⟩ := hk x hx hs' h1
    obtain ⟨f, e⟩ := rndB_near m fK (by rw [abs_abs]; exact eK) (by rw [abs_abs]; exact hF)
    have fa := F32.abs_fin f
    have va := F32.val_abs f
    rw [F32.sgnOr_eq, zpow_zero, one_mul]
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
    have ea : |F32.val (ExecFloat.Binary.abs (F32.rndBF m (ker (wordOf x)))) -
        (|Real.log (1 + F32.val x)|)| ≤ F32.ulp (|Real.log (1 + F32.val x)|) := by
      rw [va]
      refine le_trans ?_ e
      have := abs_abs_sub_abs_le (F32.val (F32.rndBF m (ker (wordOf x)))) (|Real.log (1 + F32.val x)|)
      rwa [abs_abs] at this
    split_ifs with hc
    · have hp := hs0 hc
      rw [abs_of_nonneg (Real.log_nonneg (by linarith only [hp]))] at ea
      exact ⟨fa, ea⟩
    · have hn := hs1 (by omega)
      have hL : Real.log (1 + F32.val x) ≤ 0 := Real.log_nonpos (by linarith only [h1])
        (by linarith only [hn])
      rw [abs_of_nonpos hL] at ea
      refine ⟨F32.neg_fin fa, ?_⟩
      rw [F32.val_neg fa, ← Mathri.Sin.ulp_neg, show
        -F32.val (ExecFloat.Binary.abs (F32.rndBF m (ker (wordOf x)))) - Real.log (1 + F32.val x) =
          -(F32.val (ExecFloat.Binary.abs (F32.rndBF m (ker (wordOf x)))) - -Real.log (1 + F32.val x))
        by ring, abs_neg]
      exact ea

/-! ## The programs -/

section
open Mathri.Log2 (L64Words L64Inst l64PolyOK7)
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
  (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
  (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (name : String)
include hI hP

/-- **`mathri_log1pf_p0` in every mode.** -/
theorem log1pfFnFma_faithful (m : Mode) : Log1pSpec32 ((log1pfFnFma W name).runM m) 0 := by
  rw [show (log1pfFnFma W name).runM m = log1pfGB m (log1pKerGM m (l64fKerM m W)) from
    funext (log1pfFnFma_runM m W name)]
  exact log1pfGB_faithful m (fun x hx ht h1 => kerG_ok m (l64fKerM_ok m hI hP) hx ht h1)

/-- **The FMA-free `mathri_log1pf_p0` in every mode.** -/
theorem log1pfFnB_faithful (m : Mode) : Log1pSpec32 ((log1pfFnB W name).runM m) 0 := by
  rw [show (log1pfFnB W name).runM m = log1pfGB m (log1pKerGM m (l64nKerM m W)) from
    funext (log1pfFnB_runM m W name)]
  exact log1pfGB_faithful m (fun x hx ht h1 => kerG_ok m (l64nKerM_ok m hI hP) hx ht h1)

end

/-- A program run in round-to-nearest is the program. -/
theorem fn1_rn {S : (Binary32 → Binary32) → Prop} {f : Fn1} (h : S (f.runM .nearest)) :
    S f.run := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Log1p
