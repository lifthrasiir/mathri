/-
**`atan2f_in` encloses `atan2` strictly** (`Mathri.Atan2.atan2fGI_spec`, axiom
`Mathri.TMD.atan2f_in_tmd`). On finite nonzero `y`, `x` the magnitude `G = |atan2(y, x)|`:

* the tiny branch: the ends from the binary64 below `q0` (`tinyIn_enclX`, no axiom);
* elsewhere `r` lies within `12·2^-53·G` of `G`; when the gate passes, the ends from `r`
  (`gate_enclX`); otherwise the truncated word of the accurate path and the next one, which the
  axiom puts strictly around `G` (`arcOut32T_enclX`). The clamp (`a/b < 2^-61`, `r = π/2` or
  `π`) always passes the gate, which the instance decides.

The sign of `y` negates and swaps the ends (`enclX_neg`).
-/
module

public import Mathri.Atan2.F32.IN.Fn
import Mathri.Atan2.F32.IN.Tiny
import Mathri.Atan2.F32.IN.TMD
public import Mathri.Atan2.F32.CR.Spec
public import Mathri.Atan2.F32.Spec
import Mathri.F32.InShellSpec
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.F32 (Ends32 endsW)
open Mathri.F32 (wordOf)
open Mathri.Atan (AtWords AtInst ArcAccData ArcAccInst ArcLinOK atB pos_ge)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

local notation "pool₀" => (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32)

/-! ## Negation -/

private theorem signBit_neg {z : Binary32} (h : F32.signBit z = false) : F32.signBit (-z) = true := by
  have hw := F32.bits32_lt z
  have h31 : ExecFloat.Binary.toNatBits z < 2 ^ 31 := by
    unfold F32.signBit at h; simpa using h
  rw [← F32.ofNatBits_xor_sign z]
  unfold F32.signBit
  rw [F32.toNatBits_ofNatBits32 _ (by rw [Mathri.F32.toNat_xor_sign h31]; omega),
    Mathri.F32.toNat_xor_sign h31]
  simp

/-- **The ends of `-v`** for `v > 0`: negated and swapped. -/
private theorem enclX_neg {lo hi : Binary32} {v : ℝ} (h : F32.EnclX lo hi v) (hv : 0 < v) :
    F32.EnclX (-hi) (-lo) (-v) := by
  obtain ⟨he, hs, hz, -⟩ := h
  refine ⟨F32.encl_neg he, fun hne z fz e => ?_, fun h => absurd h (by linarith),
    fun _ hf h0 => ?_⟩
  · refine hs (fun e' => hne (by rw [e'])) (-z) (F32.neg_fin fz) ?_
    rw [F32.val_neg fz, e, neg_neg]
  · have fl : F32.Fin32 lo := by
      have := hf; unfold F32.Fin32 at this ⊢; rwa [ExecFloat.Binary.isFinite_neg] at this
    have hl0 : F32.val lo = 0 := by rw [F32.val_neg fl] at h0; linarith
    exact signBit_neg (hz hv fl hl0)

/-- `negEnds` is the negation of both ends, swapped. -/
private theorem negEnds_eq (e : Ends32) : negEnds e = (-e.2.1, -e.1, ()) := by
  unfold negEnds endsW
  rw [F32.ofNatBits_xor_sign, F32.ofNatBits_xor_sign]

/-! ## The magnitude -/

/-- The axiom on the magnitude `G`. -/
private theorem tmdIn_G {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0)
    (hx0 : F32.val x ≠ 0) (h27 : 0 < F32.val x → 1 / 2 ^ 27 ≤ |F32.val y| / |F32.val x|) :
    ∀ z : Binary32, F32.Fin32 z →
      a2fF (F32.val y) (F32.val x) / 2 ^ 86 < |F32.val z - a2fF (F32.val y) (F32.val x)| := by
  intro z hz
  have h0 := (a2fF_bnd (F32.val y) (F32.val x)).1
  have hs := atan2R_sgn hy hy0 hx0
  split_ifs at hs with hp
  · have h := Mathri.TMD.atan2f_in_tmd y x hy hx hy0 hx0 h27 z hz
    rwa [hs, one_mul, abs_of_nonneg h0] at h
  · have h := Mathri.TMD.atan2f_in_tmd y x hy hx hy0 hx0 h27 (-z) (F32.neg_fin hz)
    rwa [hs, F32.val_neg hz, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg h0,
      show -F32.val z - -1 * a2fF (F32.val y) (F32.val x) =
        -(F32.val z - a2fF (F32.val y) (F32.val x)) by ring, abs_neg] at h

/-- The truncated word and the next as ends. -/
private theorem endsW_trunc {n : ℕ} (hn : n + 1 < 2 ^ 32) :
    endsW (BitVec.ofNat 32 n) (BitVec.ofNat 32 n + 1#32) =
      (ExecFloat.Binary.ofNatBits n, ExecFloat.Binary.ofNatBits (n + 1), ()) := by
  unfold endsW
  congr 2
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · have h1 : (BitVec.ofNat 32 n + 1#32).toNat = n + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega),
        show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hn]
    rw [h1]

/-- **The general case of `atan2f_in`** on finite nonzero `x`, `y`: strict ends around the
magnitude `G`. -/
private theorem a2fGenIn_enclX {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {D : ArcAccData} (hD : ArcAccInst D) (hDL : ArcLinOK D = true)
    (hZ : ∀ xpos inv : Bool, (xpos = true → inv = true) → a2fGate (a2fR W xpos inv (f64w 0)) = true)
    {y x : Binary32} (hy : F32.Fin32 y) (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0)
    (hx0 : F32.val x ≠ 0) :
    let e := a2fGenA W a2fTinyIn (a2fTailIn pool₀ D) (wordOf x) (wordOf x &&& 0x7fffffff#32)
      (wordOf y &&& 0x7fffffff#32)
    F32.EnclX e.1 e.2.1 (a2fF (F32.val y) (F32.val x)) := by
  intro e
  obtain ⟨A, B, xpos, inv, hxpos, vA, vB, fA, fB, gA, gB, hA0, hAB, hB1, hG, he⟩ :=
    a2fGen_setup W a2fTinyIn (a2fTailIn pool₀ D) hx hy hx0 hy0
  have hB0 : 0 < val B := lt_of_lt_of_le hA0 hAB
  simp only [e, he]
  rw [← hG]
  rcases a2fBodyA_cases hI a2fTinyIn (a2fTailIn pool₀ D) fA fB gA hA0 hB1 hAB xpos inv with
    ⟨hxp, hiv, hQ26, hQlo, hqf, hqv, hw, ht⟩ | ⟨r, rf, re, rq, r27, rt⟩
  · -- the tiny branch
    subst hxp hiv
    rw [ht]
    unfold a2fTinyIn
    rw [pred_word hw]
    simp only [a2fG, ite_true, Bool.false_eq_true, ite_false]
    exact tinyIn_enclX gA gB hA0 hB0 hQ26 hQlo hqf hqv
  · rw [rt]
    have hQ0 : 0 < val A / val B := div_pos hA0 hB0
    have hQ1 : val A / val B ≤ 1 := (div_le_one hB0).2 hAB
    obtain ⟨hG0, hG4⟩ := a2fG_bnd hQ0 hQ1 r27
    unfold a2fTailIn
    by_cases hg : a2fGate r = true
    · rw [ite_eq_left hg]
      exact gate_enclX rf re hG0 hG4 hg
    · rw [ite_eq_right hg]
      dsimp only
      -- the accurate path: away from the clamp
      have hQ61 : 1 / 2 ^ 61 ≤ val A / val B := by
        by_cases hti : xpos = true ∧ inv = false
        · exact le_trans (by norm_num) (r27 hti.1 hti.2)
        · rcases rq with h | h
          · exact h
          · refine absurd (h ▸ hZ xpos inv fun h1 => ?_) hg
            cases inv
            · exact absurd ⟨h1, rfl⟩ hti
            · rfl
      have ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val A := le_trans (by norm_num) (pos_ge gA hA0)
      obtain ⟨hpre, hf0, hf1, hV⟩ := a2fV_spec hD fA fB ha hAB hQ61 xpos inv r27
      have hT := tmdIn_G hy hx hy0 hx0 fun hpos => by
        have hX := abs_pos.2 hx0
        cases inv
        · simp only [Bool.false_eq_true, ite_false] at vA vB
          rw [← vA, ← vB]; exact r27 (hxpos.2 hpos) rfl
        · simp only [ite_true] at vA vB
          rw [vA, vB] at hAB
          exact le_trans (by norm_num) ((one_le_div hX).2 hAB)
      rw [← hG] at hT
      obtain ⟨w0, w1, w2, w3⟩ := accEnv_words A B xpos inv
      have ea : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits A)).toNat = ExecFloat.Binary.toNatBits A := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 A)]
      have eb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits B)).toNat = ExecFloat.Binary.toNatBits B := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 B)]
      have hev := a2fAccIRG_eval outT pool₀ (G := arcOut32T) (fun ρ₀ => outT_spec ρ₀)
        (fun _ hlo hhi => by have := (arcOut32T_spec hlo hhi).2.2.2.2.2; omega) hDL
        (accEnv A B xpos inv) w0 w1 w2 w3 (by rw [ea, eb]; exact hpre)
      rw [ea, eb] at hev
      rw [hev]
      have hlo := hpre.2.2.2.1
      have hhi := hpre.2.2.2.2
      have hlt := (arcOut32T_spec hlo hhi).2.2.2.2.2
      rw [endsW_trunc (by omega)]
      exact arcOut32T_enclX (K := 86) (by norm_num) hf0 hf1 hV hT

/-! ## The shell -/

section
variable (gen : BitVec 32 → BitVec 32 → BitVec 32 → Ends32)

/-- The shell on non-NaN words: the magnitude ends, negated and swapped for a negative `y`. -/
private theorem atan2fGI_num {y x : Binary32} (hy : ExecFloat.Binary.isNaN y = false)
    (hx : ExecFloat.Binary.isNaN x = false) :
    atan2fGI gen y x =
      let M := a2fMagI gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32)
      if ExecFloat.Binary.toNatBits y < 2 ^ 31 then M else negEnds M := by
  have h1 := F32.word_not_nan hy
  have h2 := F32.word_not_nan hx
  unfold atan2fGI
  rw [ite_eq_left (by rw [ax_nat]; simp only [BitVec.toNat_ofNat]; omega),
    ite_eq_left (by rw [ax_nat]; simp only [BitVec.toNat_ofNat]; omega), ux_nat]
  rfl

private theorem atan2fGI_nan : ∀ y x : Binary32,
    (ExecFloat.Binary.isNaN y = true ∨ ExecFloat.Binary.isNaN x = true) →
      ExecFloat.Binary.isNaN (atan2fGI gen y x).1 = true ∧
        ExecFloat.Binary.isNaN (atan2fGI gen y x).2.1 = true := by
  intro y x h
  have hn : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by
    decide +kernel
  unfold atan2fGI
  rcases h with h | h
  · rw [ite_eq_right (F32.nan_ax h)]; exact ⟨hn, hn⟩
  · dsimp only
    by_cases h1 : (wordOf y &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat
    · rw [ite_eq_left h1, ite_eq_right (F32.nan_ax h)]; exact ⟨hn, hn⟩
    · rw [ite_eq_right h1]; exact ⟨hn, hn⟩

/-- The magnitude ends of `a2fMagI` on the numbers of `ux`, `ax`, `ay`, around `g`. -/
def magIN (g : Ends32) (ux ax ay : ℕ) : Ends32 :=
  if ay < 2139095040 then
    if ax < 2139095040 then
      if ay < 1 then (if ux < 2147483648 then endsW 0#32 0#32 else endsBelow wPIf)
      else if ax < 1 then endsBelow wPI2f else g
    else (if ux < 2147483648 then endsW 0#32 0#32 else endsBelow wPIf)
  else if ax < 2139095040 then endsBelow wPI2f
  else (if ux < 2147483648 then endsBelow wPI4f else endsBelow wPI34f)

private theorem magI_eq (y x : Binary32) :
    a2fMagI gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
      magIN (gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32))
        (ExecFloat.Binary.toNatBits x) (ExecFloat.Binary.toNatBits x % 2147483648)
        (ExecFloat.Binary.toNatBits y % 2147483648) := by
  have h32 : ExecFloat.Binary.toNatBits x % 4294967296 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (F32.bits32_lt x)
  unfold a2fMagI magIN
  simp only [ax_nat, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, h32]

/-- Constant magnitude ends with the sign of `y`. -/
private theorem sg_ends (y : Binary32) (l h : ℕ) (hl : l < 2 ^ 31) (hh : h < 2 ^ 31) :
    (if ExecFloat.Binary.toNatBits y < 2 ^ 31 then endsW (BitVec.ofNat 32 l) (BitVec.ofNat 32 h)
      else negEnds (endsW (BitVec.ofNat 32 l) (BitVec.ofNat 32 h))) =
      if decide (0x80000000 ≤ ExecFloat.Binary.toNatBits y) then
        (ExecFloat.Binary.ofNatBits (h + 0x80000000), ExecFloat.Binary.ofNatBits (l + 0x80000000), ())
      else (ExecFloat.Binary.ofNatBits l, ExecFloat.Binary.ofNatBits h, ()) := by
  have el : (BitVec.ofNat 32 l).toNat = l := by rw [BitVec.toNat_ofNat]; omega
  have eh : (BitVec.ofNat 32 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  by_cases hs : ExecFloat.Binary.toNatBits y < 2 ^ 31
  · have : ¬ 0x80000000 ≤ ExecFloat.Binary.toNatBits y := by omega
    simp only [hs, ite_true, this, decide_false, Bool.false_eq_true, ite_false, endsW, el, eh]
  · have : 0x80000000 ≤ ExecFloat.Binary.toNatBits y := by omega
    simp only [hs, ite_false, this, decide_true, ite_true, negEnds, endsW, el, eh]
    rw [F32.toNatBits_ofNatBits32 _ (by omega), F32.toNatBits_ofNatBits32 _ (by omega),
      Mathri.F32.toNat_xor_sign hh, Mathri.F32.toNat_xor_sign hl]
    rfl

end

/-- **`atan2f_in`**: strict ends on finite nonzero `y`, `x`, and the special ends. -/
theorem atan2fGI_spec {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {D : ArcAccData} (hD : ArcAccInst D) (hDL : ArcLinOK D = true)
    (hZ : ∀ xpos inv : Bool, (xpos = true → inv = true) → a2fGate (a2fR W xpos inv (f64w 0)) = true) :
    Atan2Spec32In (fun y x =>
      ((atan2fGI (a2fGenA W a2fTinyIn (a2fTailIn pool₀ D)) y x).1,
        (atan2fGI (a2fGenA W a2fTinyIn (a2fTailIn pool₀ D)) y x).2.1)) := by
  set gen := a2fGenA W a2fTinyIn (a2fTailIn pool₀ D) with hgen
  have ePI : endsBelow wPIf = endsW (BitVec.ofNat 32 0x40490fda) (BitVec.ofNat 32 0x40490fdb) := rfl
  have ePI2 : endsBelow wPI2f = endsW (BitVec.ofNat 32 0x3fc90fda) (BitVec.ofNat 32 0x3fc90fdb) := rfl
  have ePI4 : endsBelow wPI4f = endsW (BitVec.ofNat 32 0x3f490fda) (BitVec.ofNat 32 0x3f490fdb) := rfl
  have ePI34 : endsBelow wPI34f = endsW (BitVec.ofNat 32 0x4016cbe3) (BitVec.ofNat 32 0x4016cbe4) := rfl
  have key : ∀ (y x : Binary32) (l h : ℕ), l < 2 ^ 31 → h < 2 ^ 31 →
      ExecFloat.Binary.isNaN y = false → ExecFloat.Binary.isNaN x = false →
      a2fMagI gen (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
        endsW (BitVec.ofNat 32 l) (BitVec.ofNat 32 h) →
      (((atan2fGI gen y x).1, (atan2fGI gen y x).2.1) : Binary32 × Binary32) =
        if decide (0x80000000 ≤ ExecFloat.Binary.toNatBits y) then
          (ExecFloat.Binary.ofNatBits (h + 0x80000000), ExecFloat.Binary.ofNatBits (l + 0x80000000))
        else (ExecFloat.Binary.ofNatBits l, ExecFloat.Binary.ofNatBits h) := by
    intro y x l h hl hh hyn hxn hM
    have e := sg_ends y l h hl hh
    rw [atan2fGI_num gen hyn hxn]
    simp only []
    rw [hM, e]
    split_ifs <;> rfl
  unfold Atan2Spec32In
  simp only []
  refine ⟨?_, atan2fGI_nan gen, ?_, ?_, ?_, ?_⟩
  · -- finite nonzero `y`, `x`
    intro y x hy hx hy0 hx0
    have h1 := F32.word_fin hy
    have h2 := F32.word_nonzero hy hy0
    have h3 := F32.word_fin hx
    have h4 := F32.word_nonzero hx hx0
    have hY1 : ExecFloat.Binary.toNatBits y % 2147483648 < 2139095040 := by omega
    have hY2 : ¬ ExecFloat.Binary.toNatBits y % 2147483648 < 1 := by omega
    have hX1 : ExecFloat.Binary.toNatBits x % 2147483648 < 2139095040 := by omega
    have hX2 : ¬ ExecFloat.Binary.toNatBits x % 2147483648 < 1 := by omega
    rw [atan2fGI_num gen (F32.not_nan_of_fin hy) (F32.not_nan_of_fin hx)]
    simp only [magI_eq, magIN, hY1, hY2, hX1, hX2, ite_true, ite_false]
    have hE := a2fGenIn_enclX hI hD hDL hZ hy hx hy0 hx0
    simp only [← hgen] at hE
    have hF0 : 0 < a2fF (F32.val y) (F32.val x) := by
      have hq : 0 < |F32.val y| / |F32.val x| := div_pos (abs_pos.2 hy0) (abs_pos.2 hx0)
      have h0 := Real.arctan_pos.2 hq
      have h1 := Real.arctan_lt_pi_div_two (|F32.val y| / |F32.val x|)
      have hp := Real.pi_pos
      unfold a2fF; split_ifs <;> linarith
    rw [atan2R_sgn hy hy0 hx0]
    split_ifs with hs
    · rw [one_mul]; exact hE
    · rw [negEnds_eq, neg_one_mul]; exact enclX_neg hE hF0
  · -- `y = ±0`
    intro y x hyf hy0 hxn
    have hw := F32.word_zero hyf hy0
    have hY : ExecFloat.Binary.toNatBits y % 2147483648 = 0 := by omega
    have hly := F32.bits32_lt y
    have hyn := F32.not_nan_of_fin hyf
    by_cases hs : ExecFloat.Binary.toNatBits x < 2147483648
    · have : ¬ (0x80000000 ≤ ExecFloat.Binary.toNatBits x) := by omega
      rw [key y x 0 0 (by norm_num) (by norm_num) hyn hxn (by
        rw [magI_eq, hY]; simp [magIN, hs])]
      simp only [this, decide_false, Bool.false_eq_true, ite_false]
      by_cases hsy : 0x80000000 ≤ ExecFloat.Binary.toNatBits y
      · have e : ExecFloat.Binary.toNatBits y = 0x80000000 := by omega
        simp only [hsy, decide_true, ite_true, zero_add]
        rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
      · have e : ExecFloat.Binary.toNatBits y = 0 := by omega
        simp only [hsy, decide_false, Bool.false_eq_true, ite_false]
        rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]
    · have : 0x80000000 ≤ ExecFloat.Binary.toNatBits x := by omega
      rw [key y x 0x40490fda 0x40490fdb (by norm_num) (by norm_num) hyn hxn (by
        rw [magI_eq, hY]; simp [magIN, hs]; exact ePI)]
      simp only [this, decide_true, ite_true]
  · -- finite `y ≠ 0`, `x = ±0`
    intro y x hyf hy0 hxf hx0
    have h1 := F32.word_fin hyf
    have h2 := F32.word_nonzero hyf hy0
    have h3 := F32.word_zero hxf hx0
    have hX : ExecFloat.Binary.toNatBits x % 2147483648 = 0 := by omega
    have hY1 : ExecFloat.Binary.toNatBits y % 2147483648 < 2139095040 := by omega
    have hY2 : ¬ ExecFloat.Binary.toNatBits y % 2147483648 < 1 := by omega
    rw [key y x 0x3fc90fda 0x3fc90fdb (by norm_num) (by norm_num) (F32.not_nan_of_fin hyf)
      (F32.not_nan_of_fin hxf) (by rw [magI_eq, hX]; simp [magIN, hY1, hY2]; exact ePI2)]
  · -- finite `y ≠ 0`, `x = ±∞`
    intro y x hyf hy0 ⟨hxf, hxn⟩
    have h1 := F32.word_fin hyf
    have h3 := F32.word_inf hxf hxn
    have hX : ExecFloat.Binary.toNatBits x % 2147483648 = 2139095040 := by omega
    have hY1 : ExecFloat.Binary.toNatBits y % 2147483648 < 2139095040 := by omega
    have hyn := F32.not_nan_of_fin hyf
    by_cases hs : ExecFloat.Binary.toNatBits x < 2147483648
    · have : ¬ (0x80000000 ≤ ExecFloat.Binary.toNatBits x) := by omega
      rw [key y x 0 0 (by norm_num) (by norm_num) hyn hxn (by
        rw [magI_eq, hX]; simp [magIN, hY1, hs])]
      simp only [this, decide_false, Bool.false_eq_true, ite_false]
    · have : 0x80000000 ≤ ExecFloat.Binary.toNatBits x := by omega
      rw [key y x 0x40490fda 0x40490fdb (by norm_num) (by norm_num) hyn hxn (by
        rw [magI_eq, hX]; simp [magIN, hY1, hs]; exact ePI)]
      simp only [this, decide_true, ite_true]
  · -- `y = ±∞`
    intro y x ⟨hyf, hyn⟩ hxn
    have h1 := F32.word_inf hyf hyn
    have hY : ExecFloat.Binary.toNatBits y % 2147483648 = 2139095040 := by omega
    by_cases hxf : ExecFloat.Binary.isFinite x = true
    · have h2 := F32.word_fin hxf
      have hX1 : ExecFloat.Binary.toNatBits x % 2147483648 < 2139095040 := by omega
      rw [key y x 0x3fc90fda 0x3fc90fdb (by norm_num) (by norm_num) hyn hxn (by
        rw [magI_eq, hY]; simp [magIN, hX1]; exact ePI2)]
      simp only [hxf, ite_true]
    · have hxf' : ExecFloat.Binary.isFinite x = false := by simpa using hxf
      have h2 := F32.word_inf hxf' hxn
      have hX : ExecFloat.Binary.toNatBits x % 2147483648 = 2139095040 := by omega
      by_cases hs : ExecFloat.Binary.toNatBits x < 2147483648
      · have : ¬ (0x80000000 ≤ ExecFloat.Binary.toNatBits x) := by omega
        rw [key y x 0x3f490fda 0x3f490fdb (by norm_num) (by norm_num) hyn hxn (by
          rw [magI_eq, hY, hX]; simp [magIN, hs]; exact ePI4)]
        simp only [hxf', this, decide_false, Bool.false_eq_true, ite_false]
      · have : 0x80000000 ≤ ExecFloat.Binary.toNatBits x := by omega
        rw [key y x 0x4016cbe3 0x4016cbe4 (by norm_num) (by norm_num) hyn hxn (by
          rw [magI_eq, hY, hX]; simp [magIN, hs]; exact ePI34)]
        simp only [hxf', this, decide_true, ite_true, Bool.false_eq_true, ite_false]

end Mathri.Atan2
