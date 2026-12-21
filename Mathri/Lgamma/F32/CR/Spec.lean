/-
`mathri_lgammaf_cr` (`Mathri.Lgamma.lgCRFn`) in every rounding mode, from the axiom
`Mathri.TMD.lgammaf_cell` and the checks of an instance (`LgCROK`):

* below `x₀ = 0x1.895f1cp121`: an exception's binary64 for the inputs the axiom lists (in the
  listed cell, of the listed sign), else the binary64 of the paths within `lgB` of
  `l = log |Γ(x)|` (`Mathri.Lgamma.core_err`), so in the cell of `l`
  (`Mathri.F32.isRound_of_cell_signed`);
* from `x₀` on, `rnd(2^200)`, which rounds as `l > 2^128 - 2^103` does (`Mathri.Lgamma.lgam_ovf`);
* `1` and `2` give `+0`, `±0`, `±∞` and the negative integers `+∞`, NaN NaN (`endsF`).
-/
module

public import Mathri.Lgamma.F32.Fn
public import Mathri.Lgamma.F32.Err
public import Mathri.Lgamma.F32.CR.TMD
public import Mathri.Lgamma.F32.Exc
public import Mathri.F32.CellPoly
public import Mathri.F32.CellSign
public import Mathri.F32.Directed
import Mathri.Lgamma.F32.Ends
import Mathri.Tgamma.F32.Ovf
import Mathri.Tgamma.F32.Ends
import Mathri.Pow.F32.Word
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Grid
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.Real (TMod)
open Mathri.F32 (inf32 ninf32 zero32)
open Mathri.Pow (yIntW)
open Mathri.Tgamma (TgWords PolyOK TinyOK EndsOK nzero32 Reg)
open Mathri.TMD (lgB LgammafCell)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- The listed inputs are exceptions. -/
def lgCover (near : List (ℕ × ℕ × Bool)) (X : List (ℕ × ℕ)) : Bool :=
  (near.map Prod.fst).all fun w => (X.map Prod.fst).contains w

/-- The cover from the lists of keys, equal (linear, where `lgCover` is quadratic in the kernel). -/
theorem lgCover_of_eq {near : List (ℕ × ℕ × Bool)} {X : List (ℕ × ℕ)}
    (h : near.map Prod.fst = X.map Prod.fst) : lgCover near X = true := by
  unfold lgCover; rw [h, List.all_eq_true]
  intro w hw; exact List.contains_iff_mem.2 hw

/-- The checks of one instance of `mathri_lgammaf_cr`, beside the axiom. -/
structure LgCROK (W : CPWords) (c2 c3 c4 c5 c6 c7 : ℚ) (TW : TgWords) (cs : List ℚ) (E : ℚ)
    (G : TMod) (X : List (ℕ × ℕ)) (near : List (ℕ × ℕ × Bool)) : Prop where
  words : CPWordsFacts W c2 c3 c4 c5 c6 c7
  cpoly : CPPolyOK c2 c3 c4 c5 c6 c7
  poly : PolyOK TW cs E
  tiny : TinyOK G
  ends : EndsOK cs E
  cover : lgCover near X = true
  excOK : lgExcOK X near = true

/-! ## The rounding -/

/-- **The overflow's words are no exception's key.** -/
theorem keyOK_ovf {x : Binary32} (hx : F32.Fin32 x) (ho : ((q0 : ℚ) : ℝ) ≤ F32.val x) :
    keyOK (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = false := by
  have hw := F32.bits32_lt x
  have hX0 : 0 < F32.val x := lt_of_lt_of_le (by norm_num [q0]) ho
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
  rw [F32.word32_toNat]
  unfold keyOK
  simp only [hpos, hge, decide_true, Bool.true_and, Bool.not_true, Bool.and_false,
    Bool.false_and]

/-- **Every finite non-pole input**: the program's result in the mode `m` is the rounding of
`log |Γ(x)|` in `m`. -/
theorem lgCRF_isRound {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {TW : TgWords} {cs : List ℚ}
    {E : ℚ} {G : TMod} {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)}
    (h : LgCROK W c2 c3 c4 c5 c6 c7 TW cs E G X near) (hax : LgammafCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    F32.IsRound m (lgam (F32.val x)) (lgCRF m W TW X x) := by
  have hw := F32.bits32_lt x
  unfold lgCRF
  dsimp only
  -- `1` and `2`
  by_cases h1 : F32.val x = 1
  · have hu := word_one hx h1
    rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits one32) by rw [hu]; rfl,
      cpExc_nokey h.excOK m _ (by decide), endsF_const.2.2.2.2.1]
    rw [h1, show lgam 1 = 0 by unfold lgam; simp]
    exact isRound_zero m
  by_cases h2 : F32.val x = 2
  · have hu := word_two hx h2
    rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits two32) by rw [hu]; rfl,
      cpExc_nokey h.excOK m _ (by decide), endsF_const.2.2.2.2.2]
    rw [h2, show lgam 2 = 0 by unfold lgam; simp]
    exact isRound_zero m
  rw [endsF_reg hx hreg h1 h2]
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) with hux
  set l := lgam (F32.val x)
  -- the overflow
  by_cases ho : ((q0 : ℚ) : ℝ) ≤ F32.val x
  · have hk : keyOK ux.toNat = false := keyOK_ovf hx ho
    rw [cpExc_nokey h.excOK m _ hk, core_ovf m W TW hx ho]
    exact Mathri.Tgamma.huge_isRound m (lgam_ovf ho)
  push Not at ho
  have hq : F32.val x < 0x1895f1c * 2 ^ 97 := by
    have : ((q0 : ℚ) : ℝ) = 0x1895f1c * 2 ^ 97 := by unfold q0; push_cast; ring
    linarith only [ho, this]
  have hc := hax x hx hq hreg h1 h2
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hc
    obtain ⟨n, c1, c2⟩ := hc
    rw [cpExc_unlisted h.excOK m hl]
    obtain ⟨yf, ye, ym⟩ := core_err m h.words h.cpoly h.poly h.tiny h.ends hx hreg ho
    obtain ⟨y1, y2, y0, ys⟩ := cell_of_close c1 c2 ye
    exact F32.isRound_of_cell_signed m n yf y0 ys (ym.trans (sub_le_self _ (by norm_num))) y1 y2
      (by linarith only [c1, lgB_nonneg (F32.val x) l])
      (by linarith only [c2, lgB_nonneg (F32.val x) l])
  | some v =>
    obtain ⟨n, s⟩ := v
    rw [hl] at hc
    obtain ⟨c1, c2, cs⟩ := hc
    -- the key is an exception
    have hmem := lookup_mem hl
    have hcov := List.all_eq_true.1 h.cover (ExecFloat.Binary.toNatBits x)
      (List.mem_map_of_mem (f := Prod.fst) hmem)
    simp only [List.contains_iff_mem, List.mem_map] at hcov
    obtain ⟨q, hqX, hq1⟩ := hcov
    rcases cpExc_cases m X ux (rndM m (coreM m W TW ux)) with ⟨_, hnone⟩ | ⟨p, hpE, hpu, hres⟩
    · exact absurd (by rw [hux, ← hq1]) (hnone q hqX)
    · rw [hres]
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
      exact F32.isRound_of_cell_signed m n zf hz0 (zs.trans cs.symm) zmax z1 z2 c1 c2

/-- **`mathri_lgammaf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem lgCRFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {TW : TgWords} {cs : List ℚ}
    {E : ℚ} {G : TMod} {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)}
    (h : LgCROK W c2 c3 c4 c5 c6 c7 TW cs E G X near) (hax : LgammafCell near) {H : ExHash2}
    {K : List (BitVec 32)} {V : List (BitVec 64)} (hH : H.ok X K V = true) (name : String) (m : Mode) :
    LgammaSpec32RM m ((lgCRFn W TW H K V name).runM m) := by
  rw [show (lgCRFn W TW H K V name).runM m = lgCRF m W TW X from
    funext (lgCRFn_runM m W TW hH name)]
  exact ⟨fun x hx hreg => lgCRF_isRound h hax m hx hreg, excEnds h.excOK m (fun ux => rndM m (coreM m W TW ux))⟩

end Mathri.Lgamma
