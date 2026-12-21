/-
`mathri_lgammaf_in` (`Mathri.Lgamma.lgInFn`) keeps its promise in every rounding mode
(`lgInFn_spec`), under the axiom of `mathri_lgammaf_cr` (`Mathri.TMD.lgammaf_cell`) and the checks
of its instance (`LgCROK`, `lgNearBig`):

* below `x₀ = 0x1.895f1cp121` and off the specials, the binary64 `y` is an exception's, in the
  listed cell of the listed sign, or the paths' (`Mathri.Lgamma.core_err`: within `lgB` of
  `l = log |Γ(x)|`, so in the cell of `l`); either way `y` and `l` lie in one cell of the 25-bit
  grid, of one sign, and `|l| ≥ 2^-149`, so the ends of `y` are those of `l`
  (`Mathri.F32.tail2M_enclX_cell_signed`);
* from `x₀` on, `l > 2^128 - 2^103` (`Mathri.Lgamma.lgam_ovf`) and the ends are
  `[max finite, +∞]`;
* `1` and `2` give `[+0, +0]`, `±0`, the negative integers and `±∞` `[+∞, +∞]`, NaN `[NaN, NaN]`.
-/
module

public import Mathri.Lgamma.F32.IN.Fn
public import Mathri.Lgamma.F32.CR.Spec
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F32.Ends
import Mathri.Lgamma.F32.Ovf
import Mathri.F32.EndsX
import Mathri.F32.EndsEx
import Mathri.F32.CellSign
import Mathri.F32.CellInSigned
import Mathri.F32.Grid
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Ends32 endsW tail2FM inf32 ninf32 zero32 cpLook_some' cpLook_none' encl_max)
open Mathri.Real (TMod)
open Mathri.Tgamma (TgWords negInt nzero32)
open Mathri.TMD (lgB LgammafCell)

/-- Every listed cell is at least the second: there `|l| > 2^-149`. -/
def lgNearBig (near : List (ℕ × ℕ × Bool)) : Bool := near.all fun p => decide (2 ≤ p.2.1)

/-! ## The ends of the overflow -/

private theorem tail2_huge (m : Mode) :
    tail2FM m (f64w Tgamma.wHuge) = endsW 0x7f7fffff#32 0x7f800000#32 := by
  cases m <;> float_decide [tail2FM, rndM, extM, f64w, Tgamma.wHuge, endsW]

private theorem tail2_top (m : Mode) :
    tail2FM m (f64w wTop) = endsW 0x7f7fffff#32 0x7f800000#32 := by
  cases m <;> float_decide [tail2FM, rndM, extM, f64w, wTop, endsW]

/-- `[largest finite, +∞]` encloses strictly what lies above the overflow threshold. -/
private theorem enclX_max {f : ℝ} (h : 2 ^ 128 - 2 ^ 103 < f) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000)
      f := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have hlt : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) < f := by
    rw [hMv]; push_cast; linarith only [h]
  have hE := encl_max hlt.le
  refine F32.enclX_pos hE (lt_trans ?_ hlt) fun _ => F32.encl_ne hE (.inr ⟨hMf, hlt⟩) (.inl rfl)
  rw [hMv]; push_cast
  exact lt_of_le_of_lt (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by norm_num)

/-! ## The exceptions -/

/-- No exception for a word that is no key. -/
theorem lgInV_nokey {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)} (hX : lgExcOK X near = true)
    (ux : BitVec 32) (hk : keyOK ux.toNat = false) (y : Binary64) : lgInV X ux y = y := by
  unfold lgInV
  cases hz : cpLook X ux with
  | none => rfl
  | some z =>
    exfalso
    obtain ⟨p, hp, hpu, -⟩ := cpLook_some' hz
    have := List.all_eq_true.1 hX p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨hp32, hko⟩, -⟩ := this
    have hux : ux.toNat = p.1 := by rw [← hpu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
    rw [hux] at hk
    rw [hk] at hko
    exact Bool.false_ne_true hko

/-- No exception for a word not listed in `near`. -/
theorem lgInV_unlisted {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)}
    (hX : lgExcOK X near = true) {x : Binary32}
    (hl : near.lookup (ExecFloat.Binary.toNatBits x) = none) (y : Binary64) :
    lgInV X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y = y := by
  have hw := F32.bits32_lt x
  unfold lgInV
  cases hz : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | none => rfl
  | some z =>
    exfalso
    obtain ⟨p, hp, hpu, -⟩ := cpLook_some' hz
    have := List.all_eq_true.1 hX p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨hp32, -⟩, hc⟩ := this
    have hpx : p.1 = ExecFloat.Binary.toNatBits x := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw] at this
    rw [hpx, hl] at hc
    exact Bool.false_ne_true hc

private theorem g25_ge {n : ℕ} (hn : 2 ≤ n) : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.g25 n := by
  unfold F32.g25
  split_ifs with h
  · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have e : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · have hr : (0 : ℝ) ≤ (n % 2 ^ 24 : ℕ) := Nat.cast_nonneg _
    have h1 : (2 : ℝ) ^ 24 ≤ ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) := by
      push_cast; linarith only [hr]
    have hk : (1 : ℤ) ≤ ((n / 2 ^ 24 : ℕ) : ℤ) := by
      have : 1 ≤ n / 2 ^ 24 := (Nat.one_le_div_iff (by positivity)).2 (not_lt.1 h)
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ 24 * 2 ^ (-150 : ℤ) := by norm_num
    exact h3.trans (mul_le_mul h1 h2 (by positivity) (by positivity))

/-! ## The enclosure -/

private theorem lgam_one : lgam 1 = 0 := by unfold lgam; simp

private theorem enclX_zero0 : F32.EnclX (ExecFloat.Binary.ofNatBits 0)
    (ExecFloat.Binary.ofNatBits 0) 0 := by
  obtain ⟨hzf, hzv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  have := F32.enclX_self hzf
  rwa [hzv, Rat.cast_zero] at this

/-- **`mathri_lgammaf_in` on the finite non-poles**: a strict enclosure of `log |Γ(x)|`. -/
theorem lgInF_enclX {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {TW : TgWords} {cs : List ℚ} {E : ℚ}
    {G : TMod} {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)}
    (h : LgCROK W c2 c3 c4 c5 c6 c7 TW cs E G X near) (hax : LgammafCell near)
    (hbig : lgNearBig near = true) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    F32.EnclX (lgInF m W TW X x).1 (lgInF m W TW X x).2.1 (lgam (F32.val x)) := by
  by_cases h1 : F32.val x = 1
  · have hu := word_one hx h1
    have e : lgInF m W TW X x = endsW 0#32 0#32 := by
      unfold lgInF
      dsimp only
      rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 by rw [hu]]
      simp +decide only [ite_true, ite_false]
    rw [e, h1, lgam_one]
    exact enclX_zero0
  by_cases h2 : F32.val x = 2
  · have hu := word_two hx h2
    have e : lgInF m W TW X x = endsW 0#32 0#32 := by
      unfold lgInF
      dsimp only
      rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x40000000#32 by rw [hu]]
      simp +decide only [ite_true, ite_false]
    rw [e, h2, show lgam 2 = 0 by unfold lgam; simp]
    exact enclX_zero0
  obtain ⟨c1, c2, c3, c4, c5⟩ := reg_conds hx hreg h1 h2
  have hrun : lgInF m W TW X x = tail2FM m (lgInV X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (coreM m W TW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) := by
    unfold lgInF
    dsimp only
    rw [ite_eq_left c1, ite_eq_right c2, ite_eq_right (by rw [c3]; decide), ite_eq_right c4,
      ite_eq_right c5]
  rw [hrun]
  by_cases ho : ((q0 : ℚ) : ℝ) ≤ F32.val x
  · rw [lgInV_nokey h.excOK _ (keyOK_ovf hx ho), core_ovf' m W TW hx ho]
    have e : tail2FM m (if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) =
        BitVec.ofNat 32 wX0 then f64w wTop else f64w Tgamma.wHuge) =
        endsW 0x7f7fffff#32 0x7f800000#32 := by
      split_ifs
      · exact tail2_top m
      · exact tail2_huge m
    rw [e]
    exact enclX_max (lgam_ovf ho)
  push Not at ho
  have hq : F32.val x < 0x1895f1c * 2 ^ 97 := by
    have : ((q0 : ℚ) : ℝ) = 0x1895f1c * 2 ^ 97 := by unfold q0; push_cast; ring
    linarith only [ho, this]
  have hc := hax x hx hq hreg h1 h2
  set l := lgam (F32.val x) with hld
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hc
    obtain ⟨n, d1, d2⟩ := hc
    rw [lgInV_unlisted h.excOK hl]
    obtain ⟨yf, ye, ym⟩ := core_err m h.words h.cpoly h.poly h.tiny h.ends hx hreg ho
    obtain ⟨y1, y2, y0, ys⟩ := cell_of_close d1 d2 ye
    have hB := lgB_nonneg (F32.val x) l
    have hg := g25_nonneg n
    have hf : (2 : ℝ) ^ (-149 : ℤ) ≤ |l| := by
      by_cases hr : 574097 / 16384 ≤ F32.val x ∨ F32.val x < -85 / 2
      · exact lgam_rel_ge h.words h.cpoly h.poly hx hreg hr
      · push Not at hr
        have hb : 21 / 2 ^ 52 ≤ lgB (F32.val x) l := by
          have habs := abs_nonneg l
          unfold lgB
          rw [ite_eq_right (not_le.2 hr.1), ite_eq_right (not_lt.2 hr.2)]
          split_ifs <;> linarith only [habs]
        have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 21 / 2 ^ 52 := by norm_num
        have h21 : 21 / 2 ^ 52 ≤ |l| := by linarith only [d1, hb, hg]
        exact h149.trans h21
    have hmax : |val (coreM m W TW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))| ≤
        F32.maxR := by
      have : (0 : ℝ) ≤ 2 ^ 100 := by positivity
      linarith only [ym, this]
    exact F32.tail2M_enclX_cell_signed m yf hmax hf ys y1 y2
      (by linarith only [d1, hB]) (by linarith only [d2, hB])
  | some v =>
    obtain ⟨n, s⟩ := v
    rw [hl] at hc
    obtain ⟨d1, d2, cs⟩ := hc
    have hmem := lookup_mem hl
    have hn2 : 2 ≤ n := by
      have := List.all_eq_true.1 hbig _ hmem
      simpa using this
    have hf : (2 : ℝ) ^ (-149 : ℤ) ≤ |l| := (g25_ge hn2).trans d1.le
    have hcov := List.all_eq_true.1 h.cover (ExecFloat.Binary.toNatBits x)
      (List.mem_map_of_mem (f := Prod.fst) hmem)
    simp only [List.contains_iff_mem, List.mem_map] at hcov
    obtain ⟨q, hqX, hq1⟩ := hcov
    cases hz : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
    | none => exact absurd (by rw [hq1]) (cpLook_none' hz q hqX)
    | some z =>
      obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some' hz
      have hp := List.all_eq_true.1 h.excOK p hpE
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨⟨hp32, -⟩, hpc⟩ := hp
      have hpx : p.1 = ExecFloat.Binary.toNatBits x := by
        have := congrArg BitVec.toNat hpu
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
          Nat.mod_eq_of_lt (F32.bits32_lt x)] at this
      rw [hpx, hl] at hpc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      have e : lgInV X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
          (coreM m W TW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) = f64w p.2 := by
        unfold lgInV; rw [hz, hpz]
      rw [e]
      exact F32.tail2M_enclX_cell_signed m zf zmax hf (zs.trans cs.symm) z1 z2 d1 d2

/-! ## The promise -/

/-- **`mathri_lgammaf_in` keeps its promise in every rounding mode**, from the checks, the
axiom's statement and the check of the listed cells. -/
theorem lgInFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {TW : TgWords} {cs : List ℚ} {E : ℚ}
    {G : TMod} {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)}
    (h : LgCROK W c2 c3 c4 c5 c6 c7 TW cs E G X near) (hax : LgammafCell near)
    (hbig : lgNearBig near = true) {H : ExHash2} {K : List (BitVec 32)} {V : List (BitVec 64)}
    (hH : H.ok X K V = true) (name : String) (m : Mode) :
    LgammaSpec32In ((lgInFn W TW H K V name).runM m) := by
  have hrun := lgInFn_runM m W TW hH name
  refine ⟨fun x hx hreg => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [hrun]; exact lgInF_enclX h hax hbig m hx hreg
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have ha := F32.word_abs_toNat _ (F32.bits32_lt x)
    rw [hrun]
    unfold lgInF
    dsimp only
    rw [ite_eq_right (by rw [ha, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (by
        intro hh; have := congrArg BitVec.toNat hh
        rw [ha, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
    decide
  · rw [hrun]; unfold lgInF zero32 inf32 endsW; simp +decide only [ite_true, ite_false]
  · rw [hrun]; unfold lgInF nzero32 inf32 endsW; simp +decide only [ite_true, ite_false]
  · rw [hrun]; unfold lgInF inf32 endsW; simp +decide only [ite_true, ite_false]
  · rw [hrun]; unfold lgInF ninf32 inf32 endsW; simp +decide only [ite_true, ite_false]
  · obtain ⟨c1, c2, c3⟩ := pole_conds hx hn hv
    rw [hrun]
    unfold lgInF
    dsimp only
    rw [ite_eq_left c1, ite_eq_right c2, ite_eq_left c3]
    rfl

end Mathri.Lgamma
