/-
`mathri_erff_in` on the kernel of `mathri_erff_cr` in every rounding mode (`erfInFn_spec`), for any
Horner scheme `HM` with the promise `HornerErr`: the same checks (`ErfCROKG`) and the axiom
`Mathri.TMD.erff_cell` as for `mathri_erff_cr` (`Mathri.Erf.F32.CR.Spec`).

For `0 < |x| < 0x1.f64p1` the binary64 that `Mathri.F32.cpTail2FM` takes the ends of, the signed
kernel or the one listed for the word of `x`, has the sign of `erf x` and its magnitude lies in the
cell of `|erf x|` on the 25-bit grid, as `Mathri.Erf.erfCR_mainG` shows, so its ends are those of
`erf x` (`Mathri.F32.tail2M_enclX_cell_signed`). From `0x1.f64p1` on, `|erf x|` lies in
`(1 - 2^-25, 1)`, between the binary32 neighbours `1 - 2^-24` and `1` of `1 - 2^-40`, the binary64
that `mathri_erff_cr` rounds (`Mathri.Erf.erf_big_isRound`), whose ends in every mode are those
(`bigEnds`).
-/
module

public import Mathri.Erf.F32.IN.CellFn
public import Mathri.Erf.F32.CR.Spec
public import Mathri.Erf.Spec
public import Mathri.F32.EndsSel
import Mathri.Erf.F32.IN.Lower
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.EndsX
import Mathri.F32.InTiny
import Mathri.F32.Special
import Mathri.F32.Dual
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Numerics
open Mathri.F32 (cpTail2FM tail2FM endsW cpLook_some' cpLook_none')
open Mathri.Erf.F32.Data (words)

set_option exponentiation.threshold 2000

/-! ## The kernel path -/

/-- A binary64 in the cell of `f`, of the sign of `f`, has the ends of `f`. -/
theorem ends_cell {m : Mode} {a : Binary64} (ha : Fin64 a) {F : ℝ} {n : ℕ}
    (hs : val a < 0 ↔ F < 0) (hF : (2 : ℝ) ^ (-149 : ℤ) ≤ |F|) (ha1 : F32.g25 n < |val a|)
    (ha2 : |val a| < F32.g25 (n + 1)) (hmax : |val a| ≤ F32.maxR) (hv1 : F32.g25 n < |F|)
    (hv2 : |F| < F32.g25 (n + 1)) :
    F32.EnclX (tail2FM m a).1 (tail2FM m a).2.1 F :=
  F32.tail2M_enclX_cell_signed m ha hmax hF hs ha1 ha2 hv1 hv2

/-- **The kernel path, interval form**: for `0 < |x| < 0x1.f64p1` the ends of the exception's
binary64 or of the signed kernel are those of `erf x` in `m`. -/
theorem erfIn_mainG {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    {X near : List (ℕ × ℕ)} (h : ErfCROKG HM X near) (hax : Mathri.TMD.ErffCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig) :
    F32.EnclX (cpTail2FM m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (erfSgnG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
      (cpTail2FM m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (erfSgnG HM m words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2.1
      (erf (F32.val x)) := by
  set F := erf (F32.val x) with hFd
  set wa := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hwad
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  obtain ⟨hF0, hF1, hsF, hc⟩ := erf_cell_facts hax hx h0 hhi
  have hF149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |F| := by
    rw [hFd, ← erf_abs]; exact erf_ge149 (F32.min_le_abs_val hx h0)
  have hmaxF : |F| + |F| ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; have : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [hF1, this]
  unfold cpTail2FM
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some' hL
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hp1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw] at this
      exact this.symm
    rw [← hpx, ← hwad] at hpc
    cases hl : near.lookup wa with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc hc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      rw [← hp2]
      have hs : val (f64w p.2) < 0 ↔ F < 0 := by
        rw [zs, hsF, neg_iff_word hx h0, hpx]; simp
      exact ends_cell zf hs hF149 z1 z2 zmax hc.1 hc.2
  | none =>
    simp only
    have hnone := cpLook_none' hL
    have hcov : near.lookup wa = none := by
      cases hl : near.lookup wa with
      | none => rfl
      | some v =>
        exfalso
        have := List.all_eq_true.1 h.cover _ (mem_of_lookup hl)
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at this
        by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
        · obtain ⟨p, hp, hp1⟩ := this.1
          exact hnone p hp (by rw [hp1, hwad, Nat.mod_eq_of_lt hs])
        · obtain ⟨p, hp, hp1⟩ := this.2
          exact hnone p hp (by rw [hp1, hwad]; congr 1; omega)
    rw [hcov] at hc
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
    have hsm : 0 ≤ 1 / 2 ^ 50 * |F| := by positivity
    have hsm' : 1 / 2 ^ 50 * |F| ≤ |F| := mul_le_of_le_one_left hF0.le (by norm_num)
    exact ends_cell hyf (hys.trans hsF.symm) hF149 (by linarith only [hya.1, h1])
      (by linarith only [hya.2, h2]) (by linarith only [hya.2, hsm', hmaxF])
      (by linarith only [h1, hsm]) (by linarith only [h2, hsm])

/-! ## The shell -/

set_option maxRecDepth 100000 in
/-- The ends of `1 - 2^-40`, the binary64 `mathri_erff_cr` rounds from `0x1.f64p1` on, in every
mode. -/
theorem tail2_one (m : Mode) : tail2FM m (f64w wOneM) = endsW 0x3f7fffff#32 0x3f800000#32 := by
  cases m <;> float_decide [tail2FM, rndM, extM, f64w, endsW, wOneM]

set_option maxRecDepth 100000 in
/-- The ends of `-(1 - 2^-40)` in every mode. -/
theorem tail2_mone (m : Mode) : tail2FM m (f64w wMOneM) = endsW 0xbf800000#32 0xbf7fffff#32 := by
  cases m <;> float_decide [tail2FM, rndM, extM, f64w, endsW, wMOneM]

/-- From `0x1.f64p1` on: the ends `[1 - 2^-24, 1]` or `[-1, -(1 - 2^-24)]` enclose `erf x`. -/
theorem erfIn_big (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hbig : 2009 / 512 ≤ |F32.val x|) :
    F32.EnclX (if ExecFloat.Binary.toNatBits x < 0x80000000 then
        endsW 0x3f7fffff#32 0x3f800000#32 else endsW 0xbf800000#32 0xbf7fffff#32).1
      (if ExecFloat.Binary.toNatBits x < 0x80000000 then
        endsW 0x3f7fffff#32 0x3f800000#32 else endsW 0xbf800000#32 0xbf7fffff#32).2.1
      (erf (F32.val x)) := by
  obtain ⟨b1, b2⟩ := erf_big32 hbig
  rw [erf_abs] at b1 b2
  have g1 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
  have hF149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |erf (F32.val x)| := by
    rw [← erf_abs]; exact erf_ge149 (F32.min_le_abs_val hx h0)
  have hsF : erf (F32.val x) < 0 ↔ F32.val x < 0 := erf_neg_iff
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hs, ← tail2_one m]
    obtain ⟨zf, zv⟩ := of_decodes (w := wOneM) (q := 1 - 1 / 2 ^ 40) (by decide +kernel)
    push_cast at zv
    have hz : |val (f64w wOneM)| = 1 - 1 / 2 ^ 40 := by
      unfold f64w; rw [zv, abs_of_pos (by norm_num)]
    have hxp : ¬ F32.val x < 0 := fun h => by have := (neg_iff_word hx h0).1 h; omega
    exact ends_cell zf
      (by rw [hsF, zv]; constructor <;> intro h <;> [norm_num at h; exact absurd h hxp])
      hF149 (by rw [hz, g1]; norm_num) (by rw [hz, g2]; norm_num)
      (by rw [hz, F32.maxR, F32.posMax_eq]; norm_num) (by rw [g1]; exact b1)
      (by rw [g2]; exact b2)
  · rw [ite_eq_right hs, ← tail2_mone m]
    obtain ⟨zf, zv⟩ := of_decodes (w := wMOneM) (q := -(1 - 1 / 2 ^ 40)) (by decide +kernel)
    push_cast at zv
    have hz : |val (f64w wMOneM)| = 1 - 1 / 2 ^ 40 := by
      unfold f64w; rw [zv, abs_of_neg (by norm_num)]; ring
    have hxn : F32.val x < 0 := (neg_iff_word hx h0).2 (by omega)
    exact ends_cell zf (by rw [hsF, zv]; constructor <;> intro _ <;> [exact hxn; norm_num])
      hF149 (by rw [hz, g1]; norm_num) (by rw [hz, g2]; norm_num)
      (by rw [hz, F32.maxR, F32.posMax_eq]; norm_num) (by rw [g1]; exact b1)
      (by rw [g2]; exact b2)

/-- The signed zeros give `[x, x]`. -/
theorem erfInG_zero (HM : Mode → Binary64 → List Nat → Binary64) (m : Mode) (W : ErfWords)
    (X : List (ℕ × ℕ)) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    erfInG HM m W X x = (x, x, ()) := by
  have hw := F32.bits32_lt x
  have hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 :=
    BitVec.eq_of_toNat_eq (by rw [F32.word_abs_toNat _ hw, F32.word_zero hx h0]; rfl)
  unfold erfInG
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    show (BitVec.ofNat 32 wBig).toNat = wBig by unfold wBig; decide,
    ite_eq_left (by rw [F32.word_zero hx h0]; unfold wBig; decide), ite_eq_left hz]

/-- **Every finite input**: the ends of the model enclose `erf x`. -/
theorem erfInG_enclX {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    {X near : List (ℕ × ℕ)} (h : ErfCROKG HM X near) (hax : Mathri.TMD.ErffCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (erfInG HM m words X x).1 (erfInG HM m words X x).2.1 (erf (F32.val x)) := by
  have hw := F32.bits32_lt x
  by_cases h0 : F32.val x = 0
  · rw [erfInG_zero HM m words X hx h0]
    show F32.EnclX x x _
    have := F32.enclX_self hx
    rw [h0, erf_zero]
    rwa [h0] at this
  unfold erfInG
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
  rw [show (BitVec.ofNat 32 wBig).toNat = wBig by unfold wBig; decide]
  have hz' : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact F32.word_nonzero hx h0 this
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig
  · rw [ite_eq_left hb, ite_eq_right hz']
    exact erfIn_mainG hHM h hax m hx h0 hb
  · rw [ite_eq_right hb, F32.word32_toNat, show (0x80000000#32).toNat = 0x80000000 from rfl]
    refine erfIn_big m hx h0 ?_
    have hc := F32.word_cmp32 hx (c := wBig) (by unfold wBig; norm_num)
    have hv : F32.wordAbs32 wBig = 2009 / 512 := by unfold F32.wordAbs32 wBig; norm_num
    rw [hv] at hc
    unfold wBig at hb hc
    rcases Nat.lt_or_ge 0x407b2000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc.2.2 h').le
    · exact (hc.2.1 (by omega)).ge

/-- The non-finite inputs: NaN to NaN, `+∞` to `[1, 1]`, `-∞` to `[-1, -1]`. -/
theorem erfInG_special (HM : Mode → Binary64 → List Nat → Binary64) (m : Mode) (W : ErfWords)
    (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (erfInG HM m W X x).1 = true ∧
        ExecFloat.Binary.isNaN (erfInG HM m W X x).2.1 = true) ∧
    erfInG HM m W X F32.inf32 = (one32, one32, ()) ∧
    erfInG HM m W X F32.ninf32 = (mone32, mone32, ()) := by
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
    unfold erfInG
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold erfInG F32.inf32 one32 endsW; simp +decide only [ite_true, ite_false]
  · unfold erfInG F32.ninf32 mone32 endsW; simp +decide only [ite_true, ite_false]

/-- **`mathri_erff_in` in every mode**, from the checks and the axiom's statement, for any Horner
scheme `HM` with the promise `HornerErr`: the model's ends. -/
theorem erfInG_spec {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    {X near : List (ℕ × ℕ)} (h : ErfCROKG HM X near) (hax : Mathri.TMD.ErffCell near)
    (m : Mode) :
    ErfSpec32In (fun x => ((erfInG HM m words X x).1, (erfInG HM m words X x).2.1)) := by
  obtain ⟨s1, s2, s3⟩ := erfInG_special HM m words X
  refine ⟨fun x hx => erfInG_enclX hHM h hax m hx, ?_, ?_, s1, fun x hx h0 => ?_⟩
  · simp only [s2]
  · simp only [s3]
  · simp only [erfInG_zero HM m words X hx h0]

/-- **`mathri_erff_in` in every mode**: the program with the signed kernel `sgn`. -/
theorem erfInFn_spec {HM : Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    {X near : List (ℕ × ℕ)} (h : ErfCROKG HM X near) (hax : Mathri.TMD.ErffCell near)
    {H : ExHash} (hH : cpHashOK H X = true) {sgn : Exp [.u32, .f32] .f64}
    (hs : ∀ (m : Mode) (ux : BitVec 32) (x : Binary32),
      sgn.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
        erfSgnG HM m words ux)
    (name : String) (m : Mode) : ErfSpec32In ((erfInFn X H sgn name).runM m) := by
  have e : (erfInFn X H sgn name).runM m =
      fun x => ((erfInG HM m words X x).1, (erfInG HM m words X x).2.1) :=
    funext (erfInFn_runM m HM words hH (hs m) name)
  rw [e]
  exact erfInG_spec hHM h hax m

end Mathri.Erf
