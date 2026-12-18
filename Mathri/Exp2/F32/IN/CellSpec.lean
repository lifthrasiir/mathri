/-
`exp2f_in` on the kernel of `exp2f_cr`, in every rounding mode (`e2InCPFn_spec`): the interval
shell `e2InMF` (`e2InMF_enclX`, `e2InMF_special`) around the ends of the kernel's binary64, or of a
listed one.

The kernel's binary64 lies in the cell of `2^x` on the 25-bit grid in every mode
(`e2InCP_cell`, as `Mathri.Exp2.e2CP_main` shows for `exp2f_cr`): far from the grid by the axiom
`Mathri.TMD.exp2f_cell`, near it by the rational checks of `CPOK`. The exceptions of `exp2f_cr`
and its hard inputs, whose results lie elsewhere or on an end of the cell, are listed in `Ein`
with a binary64 inside the cell (`cpExcOK`). At an integer `x` the kernel is exact. A binary64 in
the cell of `2^x` has the ends of `2^x` in every mode (`Mathri.F32.tailM_enclX_cell`). No other
axiom: the strict axiom of `exp2f_in` is not used.
-/
module

public import Mathri.Exp2.F32.IN.CellFn
public import Mathri.Exp2.F32.CR.Spec
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.Exp2.F32.Spec
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (endsW endsW_eq word32_toNat inf32 ninf32 zero32)

set_option maxRecDepth 8000

/-! ## The shell -/

/-- **The strict enclosure on finite inputs**, from the family's strict facts and the body's
ends, for a positive `F`. -/
theorem e2InMF_enclX {hi lo : ℕ} {body : BitVec 32 → Binary32 → F32.Ends32} {F : ℝ → ℝ}
    (hHf : F32.Fin32 (ExecFloat.Binary.ofNatBits hi : Binary32))
    (hLf : F32.Fin32 (ExecFloat.Binary.ofNatBits lo : Binary32))
    (hFhi : ∀ x : Binary32, F32.Fin32 x →
      F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) ≤ F32.val x →
      F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) < F (F32.val x))
    (hFlo : ∀ x : Binary32, F32.Fin32 x →
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) →
      0 < F (F32.val x) ∧ F (F32.val x) < 2 ^ (-149 : ℤ))
    (hTiny : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 2 ^ (-24 : ℤ) →
      (F32.val x = 0 → F (F32.val x) = 1) ∧
      (0 < F32.val x → 1 < F (F32.val x) ∧ F (F32.val x) < 1 + 2 ^ (-23 : ℤ)) ∧
      (F32.val x < 0 → 1 - 2 ^ (-24 : ℤ) < F (F32.val x) ∧ F (F32.val x) < 1))
    (hBody : ∀ x : Binary32, F32.Fin32 x →
      F32.val (ExecFloat.Binary.ofNatBits lo : Binary32) ≤ F32.val x →
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32) →
      2 ^ (-24 : ℤ) ≤ |F32.val x| →
      F32.EnclX (body (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x).1
        (body (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x).2.1 (F (F32.val x)))
    (x : Binary32) (hx : F32.Fin32 x) :
    F32.EnclX (e2InMF hi lo body x).1 (e2InMF hi lo body x).2.1 (F (F32.val x)) := by
  by_cases h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits hi : Binary32)
  swap
  · have : ¬ x < (ExecFloat.Binary.ofNatBits hi : Binary32) := by rwa [F32.lt_iff hx hHf]
    unfold e2InMF
    simp only [e2_finlt hx, this, ite_true, ite_false, endsW_eq]
    exact enclX_max (hFhi x hx (not_lt.1 h1))
  have h1' : x < (ExecFloat.Binary.ofNatBits hi : Binary32) := (F32.lt_iff hx hHf).2 h1
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits lo : Binary32)
  · unfold e2InMF
    simp only [e2_finlt hx, h1', (F32.lt_iff hx hLf).2 h2, ite_true, endsW_eq]
    obtain ⟨a, b⟩ := hFlo x hx h2
    exact enclX_zero a b
  have h2' : ¬ x < (ExecFloat.Binary.ofNatBits lo : Binary32) := by rwa [F32.lt_iff hx hLf]
  obtain ⟨htf, htv⟩ := F32.of_decodes (w := 0x33800000) (q := 1 / 2 ^ 24) (by decide +kernel)
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = ((1 / 2 ^ 24 : ℚ) : ℝ) := by norm_num
  by_cases h3 : |F32.val x| < 2 ^ (-24 : ℤ)
  · have h3' : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x33800000 : Binary32) := by
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv, ← e24]; exact h3
    unfold e2InMF
    simp only [e2_finlt hx, h1', h2', h3', ite_true, ite_false]
    obtain ⟨t0, tp, tn⟩ := hTiny x hx h3
    exact tiny_enclX hx t0 tp tn
  have h3' : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x33800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv, ← e24]; exact h3
  push Not at h2 h3
  unfold e2InMF
  simp only [e2_finlt hx, h1', h2', h3', ite_true, ite_false]
  exact hBody x hx h2 h1 h3

/-- The special inputs. -/
theorem e2InMF_special (hi lo : ℕ) (body : BitVec 32 → Binary32 → F32.Ends32) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e2InMF hi lo body x).1 = true ∧
        ExecFloat.Binary.isNaN (e2InMF hi lo body x).2.1 = true) ∧
    e2InMF hi lo body inf32 = endsW 0x7f800000#32 0x7f800000#32 ∧
    e2InMF hi lo body ninf32 = endsW 0#32 0#32 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hnf : ¬ F32.Fin32 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hlt : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x7f800000#32).toNat := by
      have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
        by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
      rw [F32.word_abs_toNat _ (hw x), hinf]; have := hw x; omega
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e2InMF
    simp only [hlt, hne 0x7f800000#32 (by decide), hne 0xff800000#32 (by decide), ite_false]
    decide
  · unfold e2InMF inf32; simp +decide only [ite_true, ite_false]
  · unfold e2InMF ninf32; simp +decide only [ite_true, ite_false]

/-! ## The kernel's binary64 in the cell of `2^x` -/

private theorem err_total' {Q y X : ℝ} (hX : 0 < X) (hQ : |Q - X| ≤ 19 / 2 ^ 54 * X)
    (hy : |y - Q| ≤ 1 / 2 ^ 51 * Q) : |y - X| ≤ 7 / 2 ^ 52 * X := by
  have hQ1 := (abs_le.1 hQ).2
  have h1 : 1 / 2 ^ 51 * Q ≤ 1 / 2 ^ 51 * (X + 19 / 2 ^ 54 * X) := by
    have : Q ≤ X + 19 / 2 ^ 54 * X := by linarith only [hQ1]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have e : |y - X| ≤ |y - Q| + |Q - X| := by
    rw [show y - X = (y - Q) + (Q - X) by ring]; exact abs_add_le _ _
  have h2 : 1 / 2 ^ 51 * (X + 19 / 2 ^ 54 * X) + 19 / 2 ^ 54 * X ≤ 7 / 2 ^ 52 * X := by
    have : (1 / 2 ^ 51 * (1 + 19 / 2 ^ 54) + 19 / 2 ^ 54 : ℝ) ≤ 7 / 2 ^ 52 := by norm_num
    nlinarith only [this, hX]
  linarith only [e, hy, hQ, h1, h2]

private theorem cpLook_none {E : List (ℕ × ℕ)} {a : BitVec 32} (h : cpLook E a = none) :
    ∀ p ∈ E, BitVec.ofNat 32 p.1 ≠ a := by
  induction E with
  | nil => simp
  | cons q r ih =>
    by_cases hw : a = BitVec.ofNat 32 q.1
    · simp [cpLook, hw] at h
    · simp only [cpLook, hw, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact fun e => hw e.symm
      · exact ih h p hp

private theorem cpLook_some {E : List (ℕ × ℕ)} {a : BitVec 32} {z : ℕ} (h : cpLook E a = some z) :
    ∃ p ∈ E, BitVec.ofNat 32 p.1 = a ∧ p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons q r ih =>
    by_cases hw : a = BitVec.ofNat 32 q.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨q, List.mem_cons_self .., hw.symm, h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q', hq', e⟩ := ih h
      exact ⟨q', List.mem_cons_of_mem _ hq', e⟩

/-- `2^N` for an integer `N ≥ -149` is a binary32 value (below `2^128`). -/
private theorem onGrid_two_zpow (N : ℤ) (hN : -149 ≤ N) : F32.OnGrid ((2 : ℝ) ^ N) :=
  ⟨1, N, by simp, by norm_num, hN⟩

/-- **The ends of `exp2f_in`'s body** in the mode `m`, for `-149 ≤ x < 128` and
`2^-24 ≤ |x|`. -/
theorem e2InCP_body {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} {E near Ein : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)}
    (h : CPOK W c1 c2 c3 c4 c5 E near hard) (hax : Mathri.TMD.Exp2fCell near)
    (hexc : cpExcOK Ein near = true)
    (hcov : (hard.map Prod.fst ++ E.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : -149 ≤ F32.val x) (hhi : F32.val x < 128)
    (hn : 2 ^ (-24 : ℤ) ≤ |F32.val x|) :
    F32.EnclX (F32.cpTailFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (e2KerM m W x)).1
      (F32.cpTailFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (e2KerM m W x)).2.1
      ((2 : ℝ) ^ F32.val x) := by
  have hX0 := Mathri.Real.two_rpow_pos (F32.val x)
  have hf149 := two_rpow_ge_m149 (X := F32.val x) hlo
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hn26 : (2 : ℝ) ^ (-26 : ℤ) ≤ |F32.val x| :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hn
  have hn26' : 1 / 2 ^ 26 ≤ |F32.val x| := by
    rw [show (1 : ℝ) / 2 ^ 26 = 2 ^ (-26 : ℤ) by norm_num]; exact hn26
  have hlt : -150 < F32.val x := by linarith only [hlo]
  unfold F32.cpTailFM
  cases hl : cpLook Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    -- a listed input: its binary64 lies in the cell of `2^x`
    obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some hl
    have hp := List.all_eq_true.1 hexc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hp32, hpni⟩, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32,
        eq_comm] at this
    rw [← hpx] at hpni hpc
    rw [← hpz]
    have hni := cpNonInt_spec hpni
    cases hnl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hnl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hnl] at hpc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      have hc := hax x hx hlt hhi hn26' hni
      rw [hnl] at hc
      exact F32.tailM_enclX_cell m zf zmax hf149 z1 z2 hc.1 hc.2
  | none =>
    have hnotin : (hard.map Prod.fst ++ E.map Prod.fst).contains
        (ExecFloat.Binary.toNatBits x) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have hm := List.all_eq_true.1 hcov _ (List.contains_iff_mem.1 hc)
      obtain ⟨p, hp, e⟩ : ∃ p ∈ Ein, p.1 = ExecFloat.Binary.toNatBits x := by
        simpa using hm
      exact cpLook_none hl p hp (by rw [e])
    obtain ⟨k, -, -, hkfc, hkX, hyf, hyQ, hyex⟩ := e2CPKer_spec m h.inst hx (by linarith only [hlo])
      hhi hn26
    set y := e2KerM m W x
    have hyX := err_total' hX0 (e2CPQ_acc h.inst h.poly hkX) hyQ
    have hmax' : |val y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
      have h45 : |val y - (2 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 45 * (2 : ℝ) ^ F32.val x :=
        hyX.trans (mul_le_mul_of_nonneg_right (by norm_num) hX0.le)
      exact e2_range45 (f32_lt_128 hx hhi) h45
    have hmax : val y ≤ F32.maxR := (le_abs_self _).trans hmax'
    by_cases hint : ∃ N : ℤ, F32.val x = N
    · -- an integer: the kernel is exact, `2^x` a binary32
      obtain ⟨N, hN⟩ := hint
      have h64 : 64 * F32.val x = ((64 * N : ℤ) : ℝ) := by rw [hN]; push_cast; ring
      have hk64 : k = 64 * N := by
        rcases hkfc with e | e
        · rw [e, h64, Int.floor_intCast]
        · rw [e, h64, Int.ceil_intCast]
      have hxk : F32.val x = k / 64 := by rw [hk64, hN]; push_cast; ring
      have hQv : e2CPQ W c1 c2 c3 c4 c5 k 0 = (2 : ℝ) ^ F32.val x := by
        have hj : (k % 64).toNat = 0 := by rw [hk64]; omega
        have he : k / 64 = N := by rw [hk64]; omega
        have hT : e2TabV W 0 = 1 := by
          unfold e2TabV; rw [(of_decodes h.one).2]; norm_num
        unfold e2CPQ; rw [hj, he, hT, hN, Mathri.Real.two_rpow_int]
        simp [e2PolyR]
      have hyv : val y = (2 : ℝ) ^ F32.val x := (hyex hxk).trans hQv
      have hN149 : -149 ≤ N := by
        have : (-149 : ℝ) ≤ N := hN ▸ hlo
        exact_mod_cast this
      have hg : F32.OnGrid (val y) := by
        rw [hyv, hN, Mathri.Real.two_rpow_int]; exact onGrid_two_zpow N hN149
      obtain ⟨hc, hcv⟩ := F32.rndM_roundAt m hyf hmax'
      have hcy : F32.val (rndM m y) = val y := by
        rw [hcv]; exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
      have := F32.tailM_exact m hyf hc hcv hg (by
        rw [hcy, sub_self, abs_zero]; positivity)
      rwa [hyv] at this
    · push Not at hint
      cases hnl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none =>
        -- far from the grid: the axiom's cell holds `2^x ± 2^-49·2^x`, and with it `y`
        have hc := hax x hx hlt hhi hn26' hint
        rw [hnl] at hc
        obtain ⟨n, h1, h2⟩ := hc
        unfold Mathri.TMD.exp2fCellB at h1 h2
        have hb : 7 / 2 ^ 52 * (2 : ℝ) ^ F32.val x < 1 / 2 ^ 49 * (2 : ℝ) ^ F32.val x :=
          mul_lt_mul_of_pos_right (by norm_num) hX0
        have hb0 : 0 < 1 / 2 ^ 49 * (2 : ℝ) ^ F32.val x := by positivity
        have hy := abs_le.1 hyX
        exact F32.tailM_enclX_cell m hyf hmax hf149 (n := n) (by linarith only [h1, hy.1, hb])
          (by linarith only [h2, hy.2, hb]) (by linarith only [h1, hb0])
          (by linarith only [h2, hb0])
      | some n =>
        have hc := hax x hx hlt hhi hn26' hint
        rw [hnl] at hc
        have hy := cpNearOK_spec h.nearOK (mem_of_lookup hnl) hnotin hkfc hyQ
        exact F32.tailM_enclX_cell m hyf hmax hf149 hy.1 hy.2 hc.1 hc.2

/-- The special inputs, for any shell `e2InMF` run as `f`. -/
theorem in_specialM {f : Binary32 → Binary32 × Binary32} {hi lo : ℕ}
    {body : BitVec 32 → Binary32 → F32.Ends32}
    (hf : ∀ x, f x = ((e2InMF hi lo body x).1, (e2InMF hi lo body x).2.1)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
    f inf32 = (inf32, inf32) ∧ f ninf32 = (zero32, zero32) := by
  obtain ⟨hn, hi', hni⟩ := e2InMF_special hi lo body
  refine ⟨fun x hx => by rw [hf]; exact hn x hx, ?_, ?_⟩
  · rw [hf, hi']; rfl
  · rw [hf, hni]; rfl

/-! ## `exp2f_in` -/

/-- **The strict enclosure of `2^x` in every mode**, from the checks of `exp2f_cr`, the axiom of
`exp2f_cr`, and the exceptions `Ein`. -/
theorem e2InCPFn_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} {E near Ein : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)}
    (h : CPOK W c1 c2 c3 c4 c5 E near hard) (hax : Mathri.TMD.Exp2fCell near)
    (hexc : cpExcOK Ein near = true)
    (hcov : (hard.map Prod.fst ++ E.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    {H : ExHash} (hH : cpHashOK H Ein = true) (name : String) (m : Mode) :
    Exp2Spec32In ((e2InCPFn W Ein H name).runM m) := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := F32.of_decodes (w := wLoI32) (q := -149) (by decide +kernel)
  push_cast at hLv
  have hrun := e2InCPFn_runM m W hH name
  refine ⟨fun x hx => ?_, in_specialM hrun⟩
  rw [hrun]
  refine e2InMF_enclX (F := fun X => (2 : ℝ) ^ X) hHf hLf
    (fun x _ h => max_lt_two_rpow (by rw [hHv] at h; exact h))
    (fun x _ h => two_rpow_lt_m149 (by rw [hLv] at h; exact h))
    (fun x _ h => ?_) (fun x hx h2 h1 h3 => ?_) x hx
  · have hX := Mathri.Real.two_rpow_pos (F32.val x)
    simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have l1 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have ht : |Real.log 2 * F32.val x| < 2 ^ (-24 : ℤ) := by
      rw [abs_mul, abs_of_pos l0]
      nlinarith [abs_nonneg (F32.val x)]
    obtain ⟨t0, tp, tn⟩ := exp_tiny_lt ht
    exact ⟨fun h => t0 (by rw [h, mul_zero]), fun h => tp (mul_pos l0 h),
      fun h => tn (mul_neg_of_pos_of_neg l0 h)⟩
  · rw [hLv] at h2; rw [hHv] at h1
    exact e2InCP_body h hax hexc hcov m hx h2 h1 h3

end Mathri.Exp2
