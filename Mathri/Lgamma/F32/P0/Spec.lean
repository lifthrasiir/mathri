/-
`mathri_lgammaf_p0` (`Mathri.Lgamma.lgP0Fn`) in every rounding mode: within an ulp
(`LgammaSpec32 _ 0`), under the axiom `Mathri.TMD.lgammaf_cell`, with the checks of an instance
(`LgP0OK`). Below `x₀ = 0x1.895f1cp121` the binary64 `y` of the paths, within `lgB` of
`l = log |Γ(x)|` (`Mathri.Lgamma.core_err`), is rounded on its words (`Mathri.F32.rndBF`): a
binary32 at least as close to `y` as `RN(y)`, so within an ulp of `l` when `|y - l| ≤ ulp(l)/2`
(`Mathri.F32.faithful_of_le`). That holds

* for an input the axiom does not list: `y` and `l` lie in one cell of the 25-bit grid, half an
  ulp wide;
* for a listed input with `|l| ≥ 81/(2^27 - 32)` (from its cell, `lgFar`): there
  `lgB ≤ (32·|l| + 81)·2^-52 ≤ 2^-25·|l|`.

The other listed inputs, near the zeros of `log |Γ|`, are exceptions, each with a binary64 in its
listed cell. From `x₀` on, `rnd(2^200)`; `1`, `2`, the poles, `±∞` and NaN as `endsF`.
-/
module

public import Mathri.Lgamma.F32.Fn
public import Mathri.Lgamma.F32.Err
public import Mathri.Lgamma.F32.Exc
public import Mathri.Lgamma.F32.CR.TMD
import Mathri.Lgamma.F32.Ends
import Mathri.Tgamma.F32.Ovf
import Mathri.Tgamma.F32.Close
import Mathri.F32.CellNeg
import Mathri.F32.Cell
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.Real (TMod)
open Mathri.Tgamma (TgWords PolyOK TinyOK EndsOK Ovf)
open Mathri.TMD (lgB LgammafCell)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- Every listed input is an exception or has `|l| ≥ 81/(2^27 - 32)`, by its cell. -/
def lgFar (near : List (ℕ × ℕ × Bool)) (X : List (ℕ × ℕ)) : Bool :=
  near.all fun p => (X.map Prod.fst).contains p.1 || decide (81 / (2 ^ 27 - 32) ≤ g25Q p.2.1)

/-- The checks of one instance of `mathri_lgammaf_p0`, beside the axiom. -/
structure LgP0OK (W : CPWords) (c2 c3 c4 c5 c6 c7 : ℚ) (TW : TgWords) (cs : List ℚ) (E : ℚ)
    (G : TMod) (X : List (ℕ × ℕ)) (near : List (ℕ × ℕ × Bool)) : Prop where
  words : CPWordsFacts W c2 c3 c4 c5 c6 c7
  cpoly : CPPolyOK c2 c3 c4 c5 c6 c7
  poly : PolyOK TW cs E
  tiny : TinyOK G
  ends : EndsOK cs E
  far : lgFar near X = true
  excOK : lgExcOK X near = true

/-! ## Lemmas -/

/-- A cell of the 25-bit grid is half an ulp wide at the reals it holds. -/
private theorem cell_width {n : ℕ} {v : ℝ} (h1 : F32.g25 n < |v|) :
    F32.g25 (n + 1) - F32.g25 n ≤ F32.ulp v / 2 := by
  obtain ⟨N, K, hK, hN, hNK, -, hg⟩ := F32.g25_scale n
  have g0 := hg 0 (by norm_num) (by omega)
  simp only [Nat.add_zero] at g0
  have g1 := hg 1 (by norm_num) (by omega)
  rw [g0, g1]
  simp only [Nat.cast_add, Nat.cast_one]
  have hw : ((N : ℝ) + 1) * 2 ^ K - N * 2 ^ K = 2 ^ K := by ring
  rw [hw]
  rcases hNK with hK150 | hN24
  · obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
    rw [hu]
    have h2 : (2 : ℝ) ^ (K + 1) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num), zpow_one] at h2
    linarith only [h2]
  · have hE : (2 : ℝ) ^ (K + 24) ≤ |v| := by
      rw [zpow_add₀ (by norm_num)]
      have : (2 : ℝ) ^ (24 : ℤ) ≤ N := by
        rw [show ((2 : ℝ) ^ (24 : ℤ)) = ((2 ^ 24 : ℕ) : ℝ) by norm_num]; exact_mod_cast hN24
      rw [g0] at h1
      have := mul_le_mul_of_nonneg_right this (two_zpow_pos K).le
      linarith only [this, h1]
    have := F32.ulp_ge_pow hE
    rw [show K + 24 - 23 = K + 1 by ring, zpow_add₀ (by norm_num), zpow_one] at this
    linarith only [this]

theorem lgB_le (x l : ℝ) : lgB x l ≤ (32 * |l| + 81) / 2 ^ 52 := by
  unfold lgB
  have := abs_nonneg l
  split_ifs <;> linarith only [this]

/-- `|l| ≤ maxR` from a binary64 within `lgB` of it, at most `maxR - 2^100`. -/
private theorem l_le_max {x y l : ℝ} (e : |y - l| ≤ lgB x l) (hy : |y| ≤ F32.maxR - 2 ^ 100) :
    |l| ≤ F32.maxR := by
  have hb := lgB_le x l
  have := abs_sub_abs_le_abs_sub l y
  have h3 : |l - y| = |y - l| := abs_sub_comm _ _
  have hm : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  rw [hm] at hy ⊢
  have hl : |l| ≤ 2 ^ 129 := by
    by_contra hc; push Not at hc
    have : (32 * |l| + 81) / 2 ^ 52 ≤ |l| / 2 := by
      rw [div_le_iff₀ (by norm_num)]; linarith only [hc]
    linarith only [this, hb, e, hy, h3, ‹|l| - |y| ≤ |l - y|›, hc]
  have : (32 * |l| + 81) / 2 ^ 52 ≤ 2 ^ 99 := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [hl]
  linarith only [this, hb, e, hy, h3, ‹|l| - |y| ≤ |l - y|›]

/-- `|y - l| ≤ ulp(l)/2`: the rounding on the words is within an ulp. -/
private theorem close_of_half {m : Mode} {y : Binary64} {l : ℝ} (yf : Fin64 y)
    (hy : |val y| ≤ F32.maxR) (h : |val y - l| ≤ F32.ulp l / 2) :
    F32.Fin32 (F32.rndBF m y) ∧ |F32.val (F32.rndBF m y) - l| ≤ 2 ^ (0 : ℤ) * F32.ulp l := by
  obtain ⟨rf, rv⟩ := F32.rndBF_spec m yf (by rw [F32.maxR] at hy; exact hy)
  exact ⟨rf, by rw [zpow_zero, one_mul]; exact F32.faithful_of_le rv h⟩

/-- `isOvf` is false below `x₀`. -/
private theorem isOvf_false {x : Binary32} (hx : F32.Fin32 x) (hq : F32.val x < (q0 : ℝ)) :
    isOvf (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = false := by
  have hw := F32.bits32_lt x
  have hs : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    F32.word32_toNat x
  have ha := F32.word_abs_toNat _ hw
  obtain ⟨hs1, -, -, -⟩ := F32.val_word_sign x hx
  unfold isOvf
  rw [hs, ha, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
    show (BitVec.ofNat 32 wX0).toNat = wX0 from rfl]
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · rw [ite_eq_left hp]
    have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wX0 := by
      by_contra hc; push Not at hc
      have h1 : F32.wordAbs32 wX0 ≤ |F32.val x| := by
        rcases hc.eq_or_lt with h' | h'
        · exact ((F32.word_cmp32 hx (c := wX0) (by unfold wX0; norm_num)).2.1 h'.symm).ge
        · exact ((F32.word_cmp32 hx (c := wX0) (by unfold wX0; norm_num)).2.2 h').le
      rw [abs_of_nonneg (hs1 hp), show F32.wordAbs32 wX0 = ((q0 : ℚ) : ℝ) by
        unfold F32.wordAbs32 wX0 q0; norm_num] at h1
      linarith only [h1, hq]
    rw [ite_eq_left this]
  · rw [ite_eq_right hp]

/-! ## Within an ulp -/

/-- **Every finite non-pole input**: within an ulp, or an overflow past the largest finite
binary32, in any mode. -/
theorem lgP0F_close {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {TW : TgWords} {cs : List ℚ}
    {E : ℚ} {G : TMod} {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)}
    (h : LgP0OK W c2 c3 c4 c5 c6 c7 TW cs E G X near) (hax : LgammafCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    (|lgam (F32.val x)| ≤ F32.maxR →
      F32.Fin32 (lgP0F m W TW X x) ∧
        |F32.val (lgP0F m W TW X x) - lgam (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (lgam (F32.val x))) ∧
    (F32.maxR < |lgam (F32.val x)| → Ovf (lgam (F32.val x)) (lgP0F m W TW X x)) := by
  have hw := F32.bits32_lt x
  unfold lgP0F
  dsimp only
  -- `1` and `2`
  by_cases h1 : F32.val x = 1
  · have hu := word_one hx h1
    rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits one32) by rw [hu]; rfl,
      cpExc_nokey h.excOK m _ (by decide), endsF_const.2.2.2.2.1]
    rw [h1, show lgam 1 = 0 by unfold lgam; simp]
    exact Mathri.Tgamma.isRound_close m (isRound_zero m)
  by_cases h2 : F32.val x = 2
  · have hu := word_two hx h2
    rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits two32) by rw [hu]; rfl,
      cpExc_nokey h.excOK m _ (by decide), endsF_const.2.2.2.2.2]
    rw [h2, show lgam 2 = 0 by unfold lgam; simp]
    exact Mathri.Tgamma.isRound_close m (isRound_zero m)
  rw [endsF_reg hx hreg h1 h2]
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) with hux
  set l := lgam (F32.val x)
  -- the overflow
  by_cases ho : ((q0 : ℚ) : ℝ) ≤ F32.val x
  · have hX0 : 0 < F32.val x := lt_of_lt_of_le (by norm_num [q0]) ho
    obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
    have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra hc; push Not at hc; have := hs2 hc; linarith only [this, hX0]
    have hge : wX0 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra hc; push Not at hc
      have hc' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wX0 := by
        rw [Nat.mod_eq_of_lt hpos]; exact hc
      have := (F32.word_cmp32 hx (c := wX0) (by unfold wX0; norm_num)).1 hc'
      rw [abs_of_pos hX0, show F32.wordAbs32 wX0 = ((q0 : ℚ) : ℝ) by
        unfold F32.wordAbs32 wX0 q0; norm_num] at this
      linarith only [this, ho]
    have hk : keyOK ux.toNat = false := by
      rw [hux, F32.word32_toNat]
      unfold keyOK
      simp only [hpos, hge, decide_true, Bool.true_and, Bool.not_true, Bool.and_false,
        Bool.false_and]
    have hov : isOvf ux = true := by
      unfold isOvf
      rw [hux, F32.word32_toNat, F32.word_abs_toNat _ hw, Nat.mod_eq_of_lt hpos,
        show (0x80000000#32).toNat = 2 ^ 31 from rfl, show (BitVec.ofNat 32 wX0).toNat = wX0 from rfl,
        ite_eq_left hpos, ite_eq_right (not_lt.2 hge)]
    rw [cpExc_nokey h.excOK m _ hk, hov, ite_eq_left rfl, core_ovf m W TW hx ho]
    exact Mathri.Tgamma.isRound_close m (Mathri.Tgamma.huge_isRound m (lgam_ovf ho))
  push Not at ho
  rw [isOvf_false hx ho, ite_eq_right (by decide)]
  have hq : F32.val x < 0x1895f1c * 2 ^ 97 := by
    have : ((q0 : ℚ) : ℝ) = 0x1895f1c * 2 ^ 97 := by unfold q0; push_cast; ring
    linarith only [ho, this]
  have hc := hax x hx hq hreg h1 h2
  obtain ⟨yf, ye, ym⟩ := core_err m h.words h.cpoly h.poly h.tiny h.ends hx hreg ho
  set y := coreM m W TW ux with hyd
  have hlm := l_le_max ye ym
  have hym : |val y| ≤ F32.maxR := ym.trans (sub_le_self _ (by norm_num))
  refine ⟨fun _ => ?_, fun h' => absurd h' (not_lt.2 hlm)⟩
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hc
    obtain ⟨n, c1, c2⟩ := hc
    rw [cpExc_unlisted h.excOK m hl]
    obtain ⟨y1, y2, y0, ys⟩ := cell_of_close c1 c2 ye
    refine close_of_half yf hym ?_
    have hb0 : 0 ≤ lgB (F32.val x) l := by
      unfold lgB; have := abs_nonneg l; split_ifs <;> positivity
    have l1 : F32.g25 n < |l| := by linarith only [c1, hb0]
    have l2 : |l| < F32.g25 (n + 1) := by linarith only [c2, hb0]
    have hwid := cell_width l1
    have hd : |val y - l| ≤ abs (|val y| - |l|) := by
      have hl0 : l ≠ 0 := by
        intro h0; rw [h0, abs_zero] at l1; exact absurd l1 (not_lt.2 (g25_nonneg n))
      rcases lt_or_gt_of_ne hl0 with hn | hp
      · have := ys.2 hn
        rw [abs_of_neg this, abs_of_neg hn]
        rw [show val y - l = -(-val y - -l) by ring, abs_neg]
      · have : 0 < val y := lt_of_le_of_ne (not_lt.1 fun h' => absurd (ys.1 h') (not_lt.2 hp.le))
          (Ne.symm y0)
        rw [abs_of_pos this, abs_of_pos hp]
    refine hd.trans ?_
    rw [abs_le]; constructor <;> linarith only [y1, y2, l1, l2, hwid]
  | some v =>
    obtain ⟨n, s⟩ := v
    rw [hl] at hc
    obtain ⟨c1, c2, cs⟩ := hc
    rcases cpExc_cases m X ux (F32.rndBF m y) with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
    · -- not an exception: far from the zeros
      rw [hk]
      have hmem := lookup_mem hl
      have hfar := List.all_eq_true.1 h.far _ hmem
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_map] at hfar
      rcases hfar with ⟨q, hqX, hq1⟩ | hT
      · exact absurd (by rw [hux, hq1]) (hnone q hqX)
      · refine close_of_half yf hym ?_
        have hT' : (81 : ℝ) / (2 ^ 27 - 32) ≤ F32.g25 n := by
          rw [← g25Q_eq]; exact_mod_cast hT
        have hlT : (81 : ℝ) ≤ (2 ^ 27 - 32) * |l| := by
          have : (81 : ℝ) / (2 ^ 27 - 32) < |l| := lt_of_le_of_lt hT' c1
          rw [div_lt_iff₀ (by norm_num)] at this; linarith only [this]
        have hb := lgB_le (F32.val x) l
        have hr := F32.half_ulp_rel l
        have h25 : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
        rw [h25] at hr
        have : (32 * |l| + 81) / 2 ^ 52 ≤ 1 / 2 ^ 25 * |l| := by
          rw [div_le_iff₀ (by norm_num)]; linarith only [hlT]
        linarith only [ye, hb, this, hr]
    · -- an exception
      rw [hres]
      have hp := List.all_eq_true.1 h.excOK p hpE
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨⟨hp32, -⟩, hpc⟩ := hp
      have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
        have := congrArg BitVec.toNat hpu
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
          Nat.mod_eq_of_lt hp32] at this
      rw [← hpx, hl] at hpc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      have hz0 : val (f64w p.2) ≠ 0 := by
        intro hz; rw [hz, abs_zero] at z1
        exact absurd z1 (not_lt.2 (g25_nonneg n))
      exact (Mathri.Tgamma.isRound_close m
        (F32.isRound_of_cell_signed m n zf hz0 (zs.trans cs.symm) zmax z1 z2 c1 c2)).1 hlm

/-- **`mathri_lgammaf_p0` in every mode**, from the checks and the axiom's statement. -/
theorem lgP0Fn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {TW : TgWords} {cs : List ℚ}
    {E : ℚ} {G : TMod} {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)}
    (h : LgP0OK W c2 c3 c4 c5 c6 c7 TW cs E G X near) (hax : LgammafCell near) {H : ExHash}
    (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    LgammaSpec32 ((lgP0Fn W TW X H name).runM m) 0 := by
  rw [show (lgP0Fn W TW X H name).runM m = lgP0F m W TW X from
    funext (lgP0Fn_runM m W TW hH name)]
  exact ⟨fun x hx hreg => lgP0F_close h hax m hx hreg,
    excEnds h.excOK m (fun ux => if isOvf ux then rndM m (coreM m W TW ux)
      else F32.rndBF m (coreM m W TW ux))⟩

end Mathri.Lgamma
