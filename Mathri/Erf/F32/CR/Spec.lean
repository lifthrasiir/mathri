/-
`mathri_erff_cr` (`Mathri.Erf.erfCRFn`) in every rounding mode, from the axiom
`Mathri.TMD.erff_cell` and the checks of an instance (`ErfCROK`):

* for `0 < |x| < 0x1.f64p1`, an exception's binary64 (`erfExcOK`: in the cell that the axiom lists
  for `|x|`, of the sign of `x`), and otherwise the rounded kernel with the sign of `x`, within
  `2^-50·|erf x|` of `erf x` (`Mathri.Erf.ker_spec`), so in the cell of `erf x`
  (`Mathri.F32.isRound_of_cell_signed`);
* from `0x1.f64p1` on, `rnd(±(1 - 2^-40))`: `|erf x|` and `1 - 2^-40` lie in the cell
  `(1 - 2^-25, 1)` (`Mathri.Erf.erf_big32`);
* `±0` give `±0` (checked by evaluation in each mode), NaN NaN, `±∞` `±1`.
-/
module

public import Mathri.Erf.F32.Kernel
public import Mathri.Erf.F32.Range
public import Mathri.Erf.F32.CR.TMD
public import Mathri.Erf.Spec
public import Mathri.F32.CellPoly
public import Mathri.F32.CellSign
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.IR (Mode ExHash)
open Mathri.F32 (inf32 ninf32)
open Mathri.Erf.F32.Data (words)

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- Every exception `(w, z)` is a binary32 word whose magnitude is listed in `near` with a cell `n`
that holds `|z|`, `z` of the sign of `w`. -/
def erfExcOK (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup (p.1 % 2 ^ 31) with
    | some n => cpInCellS (decide (2 ^ 31 ≤ p.1)) n (f64w p.2)
    | none => false

/-- Both signs of every listed input are exceptions. -/
def erfCover (near X : List (ℕ × ℕ)) : Bool :=
  near.all fun p => (X.map Prod.fst).contains p.1 && (X.map Prod.fst).contains (p.1 + 2 ^ 31)

/-- The checks of one instance of `mathri_erff_cr`, beside the axiom and the kernel's, for the
Horner scheme `HM`. -/
structure ErfCROKG (HM : Mode → Binary64 → List Nat → Binary64) (X near : List (ℕ × ℕ)) :
    Prop where
  near_lt : near.all (fun p => decide (p.1 < 2 ^ 31)) = true
  cover : erfCover near X = true
  excOK : erfExcOK X near = true
  zeros : ∀ m : Mode,
    erfCRG HM m words X (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
    erfCRG HM m words X (ExecFloat.Binary.ofNatBits 0x80000000) =
      ExecFloat.Binary.ofNatBits 0x80000000

/-- The checks of one instance of `mathri_erff_cr`, beside the axiom and the kernel's. -/
abbrev ErfCROK (X near : List (ℕ × ℕ)) : Prop := ErfCROKG Mathri.Exp10m1.hornerM X near

/-! ## The kernel path -/

/-- The sign of a finite binary32 from its word. -/
theorem neg_iff_word {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
  obtain ⟨h1, h2, -, -⟩ := F32.val_word_sign x hx
  constructor
  · intro h; by_contra h'; have := h1 (by omega); linarith only [h, this]
  · intro h; exact lt_of_le_of_ne (h2 h) h0

/-- `erf` of `|x|`. -/
theorem erf_abs (a : ℝ) : erf |a| = |erf a| := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    rcases h.eq_or_lt with h' | h'
    · rw [← h', erf_zero]
    · exact (erf_pos h').le
  · rw [abs_of_neg h, erf_neg, abs_of_neg]
    have := erf_pos (neg_pos.2 h); rw [erf_neg] at this; linarith

/-- The signed kernel: within `2^-50·|erf x|` of `erf x`, of its sign. -/
theorem sgn_specG {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig) :
    Fin64 (erfSgnG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (erfSgnG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        erf (F32.val x)| ≤ erfB * |erf (F32.val x)| ∧
      (val (erfSgnG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) < 0 ↔
        F32.val x < 0) := by
  have hw := F32.bits32_lt x
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  have hab := F32.toNatBits_abs32 x
  have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact abs_pos.2 h0
  obtain ⟨kf, ke⟩ := ker_specG hHM m haf hap (by rw [hab]; exact hhi)
  rw [hab, hav, erf_abs] at ke
  rw [hab] at kf
  have hmask : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat]
    omega
  set y := erfKerG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))
  have hB : erfB * |erf (F32.val x)| < |erf (F32.val x)| := by
    have : 0 < |erf (F32.val x)| := by rw [← erf_abs]; exact erf_pos (abs_pos.2 h0)
    unfold erfB; push_cast; linarith
  have hy0 : 0 < val y := by
    have := (abs_le.1 ke).1; linarith
  unfold erfSgnG
  rw [hmask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hs]
    have hxp : 0 ≤ F32.val x := by
      by_contra h; push Not at h; have := (neg_iff_word hx h0).1 h; omega
    have hxe : |erf (F32.val x)| = erf (F32.val x) := by
      rw [← erf_abs, abs_of_nonneg hxp]
    rw [hxe] at ke
    refine ⟨kf, by rw [hxe]; exact ke, ?_⟩
    constructor
    · intro h; linarith
    · intro h; linarith
  · rw [ite_eq_right hs]
    have hxn : F32.val x < 0 := (neg_iff_word hx h0).2 (by omega)
    have hxe : |erf (F32.val x)| = -erf (F32.val x) := by
      rw [← erf_abs, abs_of_neg hxn, erf_neg]
    refine ⟨neg_fin kf, ?_, ?_⟩
    · rw [val_neg kf, show -val y - erf (F32.val x) = -(val y - |erf (F32.val x)|) by rw [hxe]; ring,
        abs_neg]
      exact ke
    · rw [val_neg kf]; constructor
      · intro _; exact hxn
      · intro _; linarith

/-- The signed kernel: within `2^-50·|erf x|` of `erf x`, of its sign. -/
theorem sgn_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig) :
    Fin64 (erfSgnM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (erfSgnM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
        erf (F32.val x)| ≤ erfB * |erf (F32.val x)| ∧
      (val (erfSgnM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) < 0 ↔
        F32.val x < 0) :=
  sgn_specG hornerM_HornerErr m hx h0 hhi

/-- What the axiom says of `erf x` for `0 < |x| < 0x1.f64p1`: `|erf x|` is in `(0, 1)`, has the
sign of `x`, and lies in the cell of its input (strictly inside a cell with the margin, or in the
listed cell). -/
theorem erf_cell_facts {near : List (ℕ × ℕ)} (hax : Mathri.TMD.ErffCell near)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig) :
    0 < |erf (F32.val x)| ∧ |erf (F32.val x)| < 1 ∧ (erf (F32.val x) < 0 ↔ F32.val x < 0) ∧
      match near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
      | some n => F32.g25 n < |erf (F32.val x)| ∧ |erf (F32.val x)| < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < |erf (F32.val x)| - 1 / 2 ^ 50 * |erf (F32.val x)| ∧
          |erf (F32.val x)| + 1 / 2 ^ 50 * |erf (F32.val x)| < F32.g25 (n + 1) := by
  set F := erf (F32.val x) with hFd
  set wa := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hwad
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  have hab : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = wa := F32.toNatBits_abs32 x
  have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact abs_pos.2 h0
  have hFa : erf (F32.val (ExecFloat.Binary.abs x)) = |F| := by rw [hav, erf_abs]
  have hF0 : 0 < |F| := by rw [← hFa]; exact erf_pos hap
  have hF1 : |F| < 1 := by rw [← hFa]; exact erf_lt_one _
  have hlt : F32.val (ExecFloat.Binary.abs x) < 2009 / 512 := by
    have hc := (F32.word_cmp32 haf (c := wBig) (by unfold wBig; norm_num)).1
    have hv : F32.wordAbs32 wBig = 2009 / 512 := by unfold F32.wordAbs32 wBig; norm_num
    rw [hv, abs_of_pos hap, hab] at hc
    exact hc (by rw [Nat.mod_eq_of_lt (by unfold wBig at hhi; omega)]; exact hhi)
  have hc := hax _ haf hap hlt
  rw [hab, hFa] at hc
  have hsF : F < 0 ↔ F32.val x < 0 := by
    constructor
    · intro h; by_contra h'; push Not at h'
      rcases h'.eq_or_lt with h'' | h''
      · exact h0 h''.symm
      · linarith [erf_pos h'']
    · intro h; have := erf_pos (neg_pos.2 h); rw [erf_neg] at this; linarith
  exact ⟨hF0, hF1, hsF, hc⟩

/-- **The kernel path**: for `0 < |x| < 0x1.f64p1`, the exceptions around the rounded signed kernel
give the rounding of `erf x` in `m`. -/
theorem erfCR_mainG {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    {X near : List (ℕ × ℕ)} (h : ErfCROKG HM X near) (hax : Mathri.TMD.ErffCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig) :
    F32.IsRound m (erf (F32.val x))
      (cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (rndM m (erfSgnG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) := by
  set F := erf (F32.val x) with hFd
  set wa := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hwad
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  have hab : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = wa := F32.toNatBits_abs32 x
  have hap : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [hav]; exact abs_pos.2 h0
  obtain ⟨hF0, hF1, hsF, hc⟩ := erf_cell_facts hax hx h0 hhi
  have hmaxF : |F| + |F| ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; have : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith
  -- a listed magnitude is an exception
  have hcov : ∀ v, (wa, v) ∈ near → ∃ p ∈ X, p.1 = ExecFloat.Binary.toNatBits x := by
    intro v hv
    have := List.all_eq_true.1 h.cover _ hv
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at this
    have hwa : wa < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · obtain ⟨p, hp, hp1⟩ := this.1
      exact ⟨p, hp, by rw [hp1, hwad, Nat.mod_eq_of_lt hs]⟩
    · obtain ⟨p, hp, hp1⟩ := this.2
      exact ⟨p, hp, by rw [hp1, hwad]; omega⟩
  rcases cpExc_cases m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (rndM m (erfSgnG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    have hnotX : ∀ p ∈ X, p.1 ≠ ExecFloat.Binary.toNatBits x := fun p hp hpx =>
      hnone p hp (by rw [hpx])
    have hl : near.lookup wa = none := by
      cases hl : near.lookup wa with
      | none => rfl
      | some v =>
        obtain ⟨p, hp, hpx⟩ := hcov v (mem_of_lookup hl)
        exact absurd hpx (hnotX p hp)
    rw [hl] at hc
    obtain ⟨n, h1, h2⟩ := hc
    obtain ⟨hyf, hyF, hys⟩ := sgn_specG hHM m hx h0 hhi
    set y := erfSgnG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    have hb : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
    rw [hb] at hyF
    have hya : |F| - 1 / 2 ^ 50 * |F| ≤ |val y| ∧ |val y| ≤ |F| + 1 / 2 ^ 50 * |F| := by
      constructor
      · have := abs_sub_abs_le_abs_sub F (val y)
        have h2 : |F - val y| = |val y - F| := abs_sub_comm _ _
        linarith only [hyF, this, h2]
      · have := abs_sub_abs_le_abs_sub (val y) F; linarith only [hyF, this]
    have hy0 : val y ≠ 0 := by
      intro hy; rw [hy, abs_zero] at hya; linarith [hya.1]
    have hsm : 0 ≤ 1 / 2 ^ 50 * |F| := by positivity
    have hsm' : 1 / 2 ^ 50 * |F| ≤ |F| := mul_le_of_le_one_left hF0.le (by norm_num)
    exact F32.isRound_of_cell_signed m n hyf hy0 (hys.trans hsF.symm)
      (by linarith only [hya.2, hsm', hmaxF]) (by linarith only [hya.1, h1])
      (by linarith only [hya.2, h2]) (by linarith only [h1, hsm]) (by linarith only [h2, hsm])
  · -- an exception
    rw [hres]
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32] at this
    rw [← hpx, ← hwad] at hpc
    cases hl : near.lookup wa with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc
      rw [hl] at hc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      obtain ⟨hv1, hv2⟩ := hc
      have hz0 : val (f64w p.2) ≠ 0 := by
        intro hz; rw [hz, abs_zero] at z1
        exact absurd z1 (not_lt.2 (g25_nonneg n))
      have hs : val (f64w p.2) < 0 ↔ F < 0 := by
        rw [zs, hsF, neg_iff_word hx h0]; simp
      exact F32.isRound_of_cell_signed m n zf hz0 hs zmax z1 z2 hv1 hv2

/-! ## The shell -/

/-- From `0x1.f64p1` on: `rnd(±(1 - 2^-40))` rounds like `erf x`. -/
theorem erf_big_isRound (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hbig : 2009 / 512 ≤ |F32.val x|) :
    F32.IsRound m (erf (F32.val x))
      (rndM m (if ExecFloat.Binary.toNatBits x < 0x80000000 then f64w wOneM else f64w wMOneM)) := by
  obtain ⟨b1, b2⟩ := erf_big32 hbig
  rw [erf_abs] at b1 b2
  have g1 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
  have hsF : erf (F32.val x) < 0 ↔ F32.val x < 0 := by
    constructor
    · intro h; by_contra h'; push Not at h'
      rcases h'.eq_or_lt with h'' | h''
      · exact h0 h''.symm
      · linarith [erf_pos h'']
    · intro h; have := erf_pos (neg_pos.2 h); rw [erf_neg] at this; linarith
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hs]
    obtain ⟨zf, zv⟩ := of_decodes (w := wOneM) (q := 1 - 1 / 2 ^ 40) (by decide +kernel)
    push_cast at zv
    have hz : |val (f64w wOneM)| = 1 - 1 / 2 ^ 40 := by
      unfold f64w; rw [zv, abs_of_pos (by norm_num)]
    have hxp : ¬ F32.val x < 0 := fun h => by have := (neg_iff_word hx h0).1 h; omega
    exact F32.isRound_of_cell_signed m _ zf (by rw [zv]; norm_num)
      (by rw [hsF, zv]; constructor <;> intro h <;> [norm_num at h; exact absurd h hxp])
      (by rw [hz, F32.maxR, F32.posMax_eq]; norm_num)
      (by rw [hz, g1]; norm_num) (by rw [hz, g2]; norm_num) (by rw [g1]; exact b1)
      (by rw [g2]; exact b2)
  · rw [ite_eq_right hs]
    obtain ⟨zf, zv⟩ := of_decodes (w := wMOneM) (q := -(1 - 1 / 2 ^ 40)) (by decide +kernel)
    push_cast at zv
    have hz : |val (f64w wMOneM)| = 1 - 1 / 2 ^ 40 := by
      unfold f64w; rw [zv, abs_of_neg (by norm_num)]; ring
    have hxn : F32.val x < 0 := (neg_iff_word hx h0).2 (by omega)
    exact F32.isRound_of_cell_signed m _ zf (by rw [zv]; norm_num)
      (by rw [hsF, zv]; constructor <;> intro _ <;> [exact hxn; norm_num])
      (by rw [hz, F32.maxR, F32.posMax_eq]; norm_num)
      (by rw [hz, g1]; norm_num) (by rw [hz, g2]; norm_num) (by rw [g1]; exact b1)
      (by rw [g2]; exact b2)

/-- **Every finite nonzero input**: the program's result in the mode `m` is the rounding of
`erf x` in `m`. -/
theorem erfCRG_isRound {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    {X near : List (ℕ × ℕ)} (h : ErfCROKG HM X near)
    (hax : Mathri.TMD.ErffCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) : F32.IsRound m (erf (F32.val x)) (erfCRG HM m words X x) := by
  have hw := F32.bits32_lt x
  unfold erfCRG
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig % 2 ^ 32
  · rw [ite_eq_left hb]
    exact erfCR_mainG hHM h hax m hx h0 (by unfold wBig at hb ⊢; omega)
  · rw [ite_eq_right hb, show (0x80000000#32).toNat = 0x80000000 from rfl]
    refine erf_big_isRound m hx h0 ?_
    have hc := F32.word_cmp32 hx (c := wBig) (by unfold wBig; norm_num)
    have hv : F32.wordAbs32 wBig = 2009 / 512 := by unfold F32.wordAbs32 wBig; norm_num
    rw [hv] at hc
    unfold wBig at hb hc
    rcases Nat.lt_or_ge 0x407b2000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc.2.2 h').le
    · exact (hc.2.1 (by omega)).ge

/-- The non-finite inputs: NaN to NaN, `+∞` to `1`, `-∞` to `-1`. -/
theorem erfCRG_special {HM : Mode → Binary64 → List Nat → Binary64} (m : Mode) (W : ErfWords)
    (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (erfCRG HM m W X x) = true) ∧
    erfCRG HM m W X inf32 = one32 ∧ erfCRG HM m W X ninf32 = mone32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold erfCRG
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold erfCRG inf32 one32; simp +decide only [ite_true, ite_false]
  · unfold erfCRG ninf32 mone32; simp +decide only [ite_true, ite_false]

/-- The zeros of a finite binary32. -/
private theorem zero_cases {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have hw := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
  rcases this with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

/-- **The model of `mathri_erff_cr` in every mode**, from the checks and the axiom's statement, for
any Horner scheme `HM` with the promise `HornerErr`. -/
theorem erfCRG_spec {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    {X near : List (ℕ × ℕ)} (h : ErfCROKG HM X near) (hax : Mathri.TMD.ErffCell near)
    (m : Mode) : ErfSpec32RM m (erfCRG HM m words X) := by
  obtain ⟨s1, s2, s3⟩ := erfCRG_special (HM := HM) m words X
  refine ⟨fun x hx h0 => erfCRG_isRound hHM h hax m hx h0, s1, s2, s3, fun x hx h0 => ?_⟩
  rcases zero_cases hx h0 with rfl | rfl
  · exact (h.zeros m).1
  · exact (h.zeros m).2

/-- **`mathri_erff_cr` in every mode**, from the checks and the axiom's statement. -/
theorem erfCRFn_spec {X near : List (ℕ × ℕ)} (h : ErfCROK X near) (hax : Mathri.TMD.ErffCell near)
    {H : ExHash} (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    ErfSpec32RM m ((erfCRFn words X H name).runM m) := by
  rw [show (erfCRFn words X H name).runM m = erfCRF m words X from
    funext (erfCRFn_runM m words hH name)]
  exact erfCRG_spec hornerM_HornerErr h hax m

/-- **Round to nearest**: `ErfSpec32CR`. -/
theorem erfSpec32CR_of_RM {f : Binary32 → Binary32} (h : ErfSpec32RM .nearest f) :
    ErfSpec32CR f := by
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h1 : Model.roundAt F32.fmt (1 : ℝ) .nearest = 1 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨1, 0, by norm_num, by norm_num, by norm_num⟩) _
  have hm1 : Model.roundAt F32.fmt (-1 : ℝ) .nearest = -1 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-1, 0, by norm_num, by norm_num, by norm_num⟩) _
  obtain ⟨hr, he⟩ := h
  refine ⟨fun x hx => ?_, he⟩
  by_cases h0 : F32.val x = 0
  · rw [he.2.2.2 x hx h0]
    refine ⟨hx, ?_⟩
    rw [h0, erf_zero, hz]
  · have r1 : Model.roundAt F32.fmt (erf (F32.val x)) .nearest ≤ 1 :=
      h1 ▸ Model.roundAt_mono F32.fmt (erf_lt_one _).le _
    have r2 : -1 ≤ Model.roundAt F32.fmt (erf (F32.val x)) .nearest := by
      have : -1 ≤ erf (F32.val x) := by
        have := erf_lt_one (-F32.val x); rw [erf_neg] at this; linarith
      exact hm1 ▸ Model.roundAt_mono F32.fmt this _
    have hr' := hr x hx h0
    unfold F32.IsRound at hr'
    rw [ite_eq_left (by
      rw [abs_le]
      have : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
      constructor <;> linarith only [r1, r2, this])] at hr'
    exact ⟨hr'.1, hr'.2.1⟩

end Mathri.Erf
