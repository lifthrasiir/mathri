/-
`asecf_cr` and `asecf_in` against their promises (`asecCR_spec`, `asecIn_spec`), from the cell of
`asec x` (`Mathri.Special.Asec.asec_cell`): a binary64 in that cell rounds to nearest like `asec x`, and its
ends enclose `asec x` strictly.
-/
module

public import Mathri.Special.Asec.F32.Cell
import Mathri.Special.Asec.F32.Spec
import Mathri.Special.Sech.F32.CR.Spec
import Mathri.Special.F32.Via64
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Asec

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64
open Mathri.TMD (AsecCell)
open Mathri.Special.Sech (zOf cell_rn word_fin word_nan word_lo32 ax_eq fw range_word)

/-- The program, but for NaN. -/
private theorem crF_num (X : List (ℕ × ℕ)) (g : Binary64 → Binary64) (x : Binary32)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x7f800000) :
    asecCRF X g x =
      rndF (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (g (extF x))) := by
  unfold asecCRF
  dsimp only
  rw [word_lo32, ite_eq_right (by exact not_lt.2 h)]
  rfl

/-- Off the searched range the program rounds the kernel. -/
private theorem crF_off {X near : List (ℕ × ℕ)} (ok : AsecOK X near) (g : Binary64 → Binary64)
    (x : Binary32) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000 ∨
      0x4c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h' : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x7f800000) :
    asecCRF X g x = rndF (g (extF x)) := by
  rw [crF_num X g x h', zOf_off ok x h]

/-- The word of a finite `|x| < 1`. -/
private theorem word_lt_one {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 1) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
  by_contra hc
  exact absurd ((range_word hx (c := 0x3f800000) (q := 1) (by norm_num)
    (by unfold F32.wordAbs32; norm_num)).2 (not_lt.1 hc)) (not_le.2 h)

theorem asecCR_spec {X near : List (ℕ × ℕ)} (ok : AsecOK X near) (hax : AsecCell near)
    {g : Binary64 → Binary64} (hg : AsecSpec64 g 0) : AsecSpec32CR (asecCRF X g) := by
  obtain ⟨-, e1, e2, e3, e4, e5⟩ := asecf_ok (by norm_num) hg
  refine ⟨fun x hx h1 hne => ?_, ?_, ?_, ?_,
    fun x hx h => ?_, fun x hx => ?_⟩
  · rw [crF_num X g x (word_fin hx).le]; exact cell_rn (asec_cell ok hax hg hx h1 hne).1
  · rw [crF_off ok g _ (by decide) (by decide)]; exact e1
  · rw [crF_off ok g _ (by decide) (by decide)]; exact e2
  · rw [crF_off ok g _ (by decide) (by decide)]; exact e3
  · have hw := word_lt_one hx h
    rw [crF_off ok g x (.inl hw.le) (by omega)]; exact e4 x hx h
  · have hw := word_nan hx
    unfold asecCRF
    dsimp only
    rw [word_lo32, ite_eq_left (by exact hw)]
    decide

theorem asecIn_spec {X near : List (ℕ × ℕ)} (ok : AsecOK X near) (hax : AsecCell near)
    {g : Binary64 → Binary64} (hg : AsecSpec64 g 0) :
    AsecSpec32In (fun x => ((asecInF X g x).1, (asecInF X g x).2.1)) := by
  have n0 : ExecFloat.Binary.isNaN (fw 0x7fc00000#32) = true := by decide
  refine ⟨fun x hx h1 hne => ?_, ?_, ?_, ?_, fun x hx h => ?_, fun x hx => ?_⟩
  · have hw := word_fin hx
    have w1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := fun hc =>
      absurd ((range_word hx (c := 0x3f800000) (q := 1) (by norm_num)
        (by unfold F32.wordAbs32; norm_num)).1 hc) (not_lt.2 h1)
    obtain ⟨c, l⟩ := asec_cell ok hax hg hx h1 hne
    have n1 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ 0x3f800000#32 := fun hc => by
      have e := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x)] at e
      have e' : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e]; rfl
      have v := (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
      rw [← e'] at v
      exact hne (by rw [v]; norm_num)
    unfold asecInF
    dsimp only
    rw [word_lo32, ite_eq_left (by exact hw), ite_eq_right (by exact w1), ite_eq_right n1]
    refine c.enclX2 .nearest ?_
    refine le_trans ?_ (l.trans (le_abs_self _))
    norm_num
  · unfold asecInF F32.zero32 fw; simp +decide only [ite_true, ite_false]
  · unfold asecInF F32.inf32 fw; simp +decide only [ite_true, ite_false]
  · unfold asecInF F32.ninf32 fw; simp +decide only [ite_true, ite_false]
  · have hw := word_lt_one hx h
    have hw' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by omega
    unfold asecInF
    dsimp only
    rw [word_lo32, ite_eq_left (by exact hw'), ite_eq_left (by exact hw)]
    exact ⟨n0, n0⟩
  · have hw := word_nan hx
    unfold asecInF
    dsimp only
    rw [word_lo32, ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (by rw [ax_eq, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega)]
    exact ⟨n0, n0⟩

end Mathri.Special.Asec
