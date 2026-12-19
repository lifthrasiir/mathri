/-
`atanf_in` on the kernel of `atanf_cr`, in every rounding mode (`atInCPFn_spec`): the interval
shell `atInMF` around the ends of the kernel's binary64 with the sign of `x`, or of a listed one.

For `2^-12 ≤ |x| < ∞` the signed kernel has the sign of `arctan x` and its magnitude lies in the
cell of `|arctan x|` on the 25-bit grid in every mode (as `Mathri.Atan.acp_main` shows for
`atanf_cr`): far from the grid by the axiom `Mathri.TMD.atanf_cell`, near it by the rational check
of `ACPOK`. The exceptions of `atanf_cr` and the inputs whose check it skips (its hard inputs,
`x > 0`) are listed in `Ein` by the word of `x` with a binary64 strictly inside the cell, of the
sign of `x` (`acpExcOK`). A binary64 in the cell of `f`, with the sign of `f`, has the ends of `f`
in every mode (`Mathri.F32.tail2M_enclX_cell_signed`). Below `2^-12` the ends `[x⁻, x]` come from
integer steps (`Mathri.F32.tinyBelow_enclX`). No other axiom.
-/
module

public import Mathri.Atan.F32.IN.CellFn
public import Mathri.Atan.F32.CR.CellPoly.Spec
public import Mathri.Atan.Spec
public import Mathri.F32.EndsSel
public import Mathri.F32.InTiny
import Mathri.Real.ArcTiny
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.InShellSpec
import Mathri.Atan.F32.AtanKer

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real
open Mathri.F32 (endsW endsW_eq word32_toNat wordOf tinyBelowF tinyBelow_enclX tiny_test
  word_and_abs cpLook_some' cpLook_none')

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-! ## The words (as in `Mathri.Atan.F32.CR.CellPoly.Spec`) -/

private theorem at_abs_arctan (v : ℝ) : |arctan v| = arctan |v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]
  · rw [abs_of_neg h, abs_of_neg (arctan_lt_zero.2 h), arctan_neg]

private theorem at_pos {w : ℕ} (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = (acpAQ w : ℝ) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w := by
  have e : w = (if (false : Bool) then 2 ^ 31 else 0) + w / 2 ^ 23 * 2 ^ 23 + w % 2 ^ 23 := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
  obtain ⟨hf, hv⟩ := F32.val32_ofNatBits_normal false (w / 2 ^ 23) (w % 2 ^ 23) (by omega)
    (by omega) (Nat.mod_lt _ (by norm_num))
  rw [← e] at hf hv
  refine ⟨hf, ?_, F32.bits_lt32 w (by omega)⟩
  rw [hv, acpAQ]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  push_cast; ring

private theorem at_abs {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    |F32.val x| = (acpAQ (ExecFloat.Binary.toNatBits x % 2 ^ 31) : ℝ) := by
  rw [abs_of_word hx (by omega), acpAQ]
  have e1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23 = ExecFloat.Binary.toNatBits x % 2 ^ 23 := by
    omega
  have e2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 / 2 ^ 23 =
      ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 := by omega
  rw [e1, e2]; push_cast; ring

private theorem at_lo {w : ℕ} (hw0 : 0x39800000 ≤ w) : 1 / 2 ^ 12 ≤ (acpAQ w : ℝ) := by
  have h := (acpAQ_mem w).1
  have hE : (-12 : ℤ) ≤ ((w / 2 ^ 23 : ℕ) : ℤ) - 127 := by omega
  have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hE
  rw [show (2 : ℝ) ^ (-12 : ℤ) = 1 / 2 ^ 12 by norm_num] at this
  linarith only [this, h]

private theorem at_ax_some {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AtanfCell near) {w n : ℕ}
    (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) (hl : near.lookup w = some n) :
    F32.g25 n < arctan (acpAQ w) ∧ arctan (acpAQ w) < F32.g25 (n + 1) := by
  obtain ⟨f, v, b⟩ := at_pos hw0 hw1
  have h := hax _ f (by rw [v]; exact at_lo hw0)
  rw [b, hl, v] at h
  exact h

private theorem at_ax_none {near : List (ℕ × ℕ)} (hax : Mathri.TMD.AtanfCell near) {w : ℕ}
    (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) (hl : near.lookup w = none) :
    ∃ n : ℕ, F32.g25 n < arctan (acpAQ w) - 1 / 2 ^ 50 * arctan (acpAQ w) ∧
      arctan (acpAQ w) + 1 / 2 ^ 50 * arctan (acpAQ w) < F32.g25 (n + 1) := by
  obtain ⟨f, v, b⟩ := at_pos hw0 hw1
  have h := hax _ f (by rw [v]; exact at_lo hw0)
  rw [b, hl] at h
  unfold Mathri.TMD.atanfCellB at h
  rw [v] at h
  exact h

/-- `arctan a ≥ 2^-149` for `a ≥ 2^-12`. -/
private theorem at_149 {a : ℝ} (ha : 1 / 2 ^ 12 ≤ a) : (2 : ℝ) ^ (-149 : ℤ) ≤ arctan a := by
  have h1 := (Mathri.Real.arctan_tiny (t := 1 / 8192) (by norm_num) (by norm_num)).1
  have h2 := arctan_strictMono.monotone (show (1 / 8192 : ℝ) ≤ a by linarith only [ha])
  have h3 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 8192 - (1 / 8192) ^ 3 / 2 := by norm_num
  exact le_trans h3 (le_trans h1.le h2)

/-! ## The body -/

set_option maxHeartbeats 1000000 in
/-- **The ends of `atanf_in`'s body** in the mode `m`, for `2^-12 ≤ |x| < ∞`. -/
theorem atInCP_body {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near Ein : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ACPOK W c2 c4 c6 d E near hard)
    (hax : Mathri.TMD.AtanfCell near) (hexc : acpExcOK Ein near = true)
    (hcov : (hard.map Prod.fst ++ E.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    F32.EnclX (F32.cpTail2FM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (acpSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
          (acpKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))))).1
      (F32.cpTail2FM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (acpSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
          (acpKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))))).2.1
      (arctan (F32.val x)) := by
  have habs := at_abs hx hw0
  have hsg := F32.val_word_sign x hx
  have hin : ∀ v, (hard.map Prod.fst ++ E.map Prod.fst).contains v = true → ∃ p ∈ Ein, p.1 = v :=
    fun v hv => by simpa using List.all_eq_true.1 hcov _ (List.contains_iff_mem.1 hv)
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  have hu32 : u < 2 ^ 32 := hu ▸ F32.bits32_lt x
  rw [hu] at hw0 hw1 habs hsg ⊢
  obtain ⟨w, hwd⟩ : ∃ w, u % 2 ^ 31 = w := ⟨_, rfl⟩
  rw [hwd] at hw0 hw1 habs ⊢
  set A := arctan (acpAQ w : ℝ) with hAdef
  obtain ⟨fy, hA, hyA⟩ := acpKer_acc m h.inst h.poly hw0 hw1
  rw [← hAdef] at hA hyA
  have hax0 : (0 : ℝ) < acpAQ w := lt_of_lt_of_le (by norm_num) (at_lo hw0)
  have hx0 : F32.val x ≠ 0 := by
    intro e; rw [e, abs_zero] at habs; linarith only [habs, hax0]
  have hvabs : |arctan (F32.val x)| = A := by rw [at_abs_arctan, habs]
  have hf149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |arctan (F32.val x)| := by
    rw [hvabs]; exact at_149 (at_lo hw0)
  have hneg : arctan (F32.val x) < 0 ↔ 2 ^ 31 ≤ u := by
    rw [arctan_lt_zero]
    constructor
    · intro hl; by_contra hc; have := hsg.1 (by omega); linarith only [this, hl]
    · intro hc; exact lt_of_le_of_ne (hsg.2.1 hc) hx0
  set y := acpKerM m W (BitVec.ofNat 32 w)
  have hy := abs_le.1 hyA
  have hy0 : 0 < val y := by
    have : 1 / 2 ^ 50 * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right (by norm_num) hA.le
    linarith only [hy.1, this, hA]
  have hA2 : A < 2 := by
    have := arctan_lt_pi_div_two (acpAQ w : ℝ); have p := pi_lt_d2; linarith only [this, p]
  have hymax : val y ≤ F32.maxR := by
    have hM : (4 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have : 1 / 2 ^ 50 * A ≤ A := by linarith only [hA]
    linarith only [hy.2, this, hA2, hM]
  have c31 : (0x80000000#32).toNat = 2 ^ 31 := rfl
  have hu' : (BitVec.ofNat 32 u).toNat = u := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  have hsF : Fin64 (acpSgn (BitVec.ofNat 32 u) y) ∧ |val (acpSgn (BitVec.ofNat 32 u) y)| = val y ∧
      (val (acpSgn (BitVec.ofNat 32 u) y) < 0 ↔ 2 ^ 31 ≤ u) := by
    unfold acpSgn
    rw [hu', c31]
    by_cases hn : u < 2 ^ 31
    · rw [ite_eq_left hn]
      exact ⟨fy, abs_of_pos hy0, ⟨fun hl => absurd hl (not_lt.2 hy0.le), fun hc => by omega⟩⟩
    · rw [ite_eq_right hn, val_neg fy]
      exact ⟨neg_fin fy, by rw [abs_neg, abs_of_pos hy0],
        ⟨fun _ => by omega, fun _ => by linarith only [hy0]⟩⟩
  obtain ⟨sf, sabs, ssg⟩ := hsF
  have fin : ∀ n : ℕ, F32.g25 n < val y → val y < F32.g25 (n + 1) → F32.g25 n < A →
      A < F32.g25 (n + 1) →
      F32.EnclX (F32.tail2FM m (acpSgn (BitVec.ofNat 32 u) y)).1
        (F32.tail2FM m (acpSgn (BitVec.ofNat 32 u) y)).2.1 (arctan (F32.val x)) :=
    fun n a1 a2 v1 v2 => F32.tail2M_enclX_cell_signed m sf (by rw [sabs]; exact hymax) hf149
      (ssg.trans hneg.symm) (by rw [sabs]; exact a1) (by rw [sabs]; exact a2)
      (by rw [hvabs]; exact v1) (by rw [hvabs]; exact v2)
  unfold F32.cpTail2FM
  cases hL : cpLook Ein (BitVec.ofNat 32 u) with
  | some z =>
    -- a listed input: its binary64 lies in the cell of `|arctan x|`, with the sign of `x`
    obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some' hL
    rw [← hpz]
    have hp := List.all_eq_true.1 hexc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hp32, -⟩, -⟩, hpc⟩ := hp
    have hpx : u = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32,
        Nat.mod_eq_of_lt hp32, eq_comm] at this
    rw [← hpx, hwd] at hpc
    cases hl : near.lookup w with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc
      simp only at hpc
      obtain ⟨zf, zs, -, z1, z2, zmax⟩ := acpInCellS_spec hpc
      obtain ⟨hv1, hv2⟩ := at_ax_some hax hw0 hw1 hl
      refine F32.tail2M_enclX_cell_signed m zf zmax hf149 ?_ z1 z2 (by rw [hvabs]; exact hv1)
        (by rw [hvabs]; exact hv2)
      rw [zs, hneg, decide_eq_true_eq]
  | none =>
    have hnone := cpLook_none' hL
    have hnot : ∀ v, v = u → (hard.map Prod.fst ++ E.map Prod.fst).contains v = false := by
      intro v hv
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨p, hp, e⟩ := hin v hc
      exact hnone p hp (by rw [e, hv])
    cases hl : near.lookup w with
    | none =>
      obtain ⟨n, h1, h2⟩ := at_ax_none hax hw0 hw1 hl
      have hb0 : 0 < 1 / 2 ^ 50 * A := by positivity
      exact fin n (by linarith only [h1, hy.1]) (by linarith only [h2, hy.2])
        (by linarith only [h1, hb0]) (by linarith only [h2, hb0])
    | some n =>
      obtain ⟨hv1, hv2⟩ := at_ax_some hax hw0 hw1 hl
      have hskip : acpSkip E hard w = false := by
        unfold acpSkip
        rw [Bool.and_eq_false_iff]
        by_cases hpos : u < 2 ^ 31
        · left
          have h' := hnot w (by omega)
          rw [List.contains_append, Bool.or_eq_false_iff] at h'
          rw [Bool.or_eq_false_iff]
          exact h'
        · right
          have h' := hnot (w + 2 ^ 31) (by omega)
          rw [List.contains_append, Bool.or_eq_false_iff] at h'
          exact h'.2
      have hc := acpNearOK_spec h.inst h.nearOK (mem_of_lookup hl) hskip
        (acpKer_spec m h.inst hw0 hw1).2
      exact fin n hc.1 hc.2 hv1 hv2

/-! ## `atanf_in` -/

/-- **`atanf_in` in every mode**: the strict enclosure of `arctan x`, from the checks of
`atanf_cr`, the axiom of `atanf_cr`, and the listed inputs `Ein`. -/
theorem atInCPFn_spec {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} {E near Ein : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : ACPOK W c2 c4 c6 d E near hard)
    (hax : Mathri.TMD.AtanfCell near) (hexc : acpExcOK Ein near = true)
    (hcov : (hard.map Prod.fst ++ E.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    {H : ExHash} (hH : cpHashOK H Ein = true) (name : String) (m : Mode) :
    AtanSpec32In ((atInCPFn W Ein H name).runM m) := by
  have hrun := atInCPFn_runM m W hH name
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hrun]
    have hfw := (F32.fin_iff_word x).1 hx
    have hfin : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by omega
    by_cases ht : |F32.val x| < 1 / 4096
    · have ht' := (tiny_test hx).2 ht
      unfold atInMF
      rw [ite_eq_left ht']
      exact tinyBelow_enclX arctan_neg (fun t h0 h1 =>
        ⟨(Mathri.Real.arctan_tiny h0 h1).1.le, (Mathri.Real.arctan_tiny h0 h1).2⟩) hx ht
    · have ht' : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat :=
        fun h => ht ((tiny_test hx).1 h)
      have hw0 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        rw [F32.ax_toNat] at ht'; exact not_lt.1 ht'
      unfold atInMF
      rw [ite_eq_right ht', ite_eq_left (by rw [F32.ax_toNat]; exact hfin)]
      have he : (wordOf x &&& 0x7fffffff#32) =
          BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
        apply BitVec.eq_of_toNat_eq
        rw [F32.ax_toNat, BitVec.toNat_ofNat]; omega
      dsimp only
      rw [he]
      exact atInCP_body h hax hexc hcov m hx hw0 hfin
  · rw [hrun]; unfold atInMF atanInfF; simp +decide only [ite_true, ite_false, endsW]
  · rw [hrun]; unfold atInMF atanInfF; simp +decide only [ite_true, ite_false, endsW]
  · rw [hrun]
    have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    unfold atInMF
    rw [F32.ax_toNat, show (0x39800000#32).toNat = 0x39800000 from rfl,
      show (0x7f800000#32).toNat = 0x7f800000 from rfl, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun e => by
        have := congrArg BitVec.toNat e
        rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this
        omega)]
    decide
  · rw [hrun]
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
    unfold atInMF
    rw [ite_eq_left (by rw [F32.ax_toNat, hz]; decide)]
    unfold tinyBelowF
    rw [F32.ax_toNat, hz]
    simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, wordOf,
      word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.Atan
