/-
`log2f_in` on the kernel of `log2f_cr`, in every rounding mode (`l2InCPFn_spec`): the interval
shell `l2InMF` (`l2InMF_enclX`, `l2InMF_ends`) around the ends of the kernel's binary64, or of a
listed one.

The kernel's binary64 has the sign of `log2 x` and its magnitude lies in the cell of `|log2 x|` on
the 25-bit grid in every mode (as `Mathri.Log2.lcp_main` shows for `log2f_cr`): far from the grid
by the axiom `Mathri.TMD.log2f_cell`, near it by the rational check of `LCPOK`. The exceptions of
`log2f_cr` and the inputs it evaluates in each mode are listed in `Ein` with a binary64 strictly
inside the cell (`lcpExcOK`, whose round-to-nearest case is the open cell). At a power of two the
kernel is exact. A binary64 in the cell of `f`, with the sign of `f`, has the ends of `f` in every
mode (`Mathri.F32.tailM_enclX_cell_signed`). No other axiom: the strict axiom of `log2f_in` is not
used.
-/
module

public import Mathri.Log2.F32.IN.CellFn
public import Mathri.Log2.F32.CR.CellPoly.Spec
public import Mathri.Log2.Spec
public import Mathri.F32.CellInSigned
import Mathri.Log2.F32.Spec
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (endsW endsW_eq word32_toNat inf32 ninf32 cpLook_some' notin_of_cover)

set_option maxRecDepth 8000

/-! ## The shell -/

/-- The only binary32 of value `1`. -/
private theorem val_one_eq' {x : Binary32} (hx : F32.Fin32 x) (h1 : F32.val x = 1) :
    x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
  obtain ⟨hof, hov⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  have sx := (F32.word_pos hx (by rw [h1]; norm_num)).2
  have so := (F32.word_pos hof (by rw [hov]; norm_num)).2
  have e1 := F32.val_eq_wordVal hx (by omega)
  have e2 := F32.val_eq_wordVal hof (by omega)
  have hw : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x)
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) with h | h | h
    · have := F32.wordVal_lt h; rw [← e1, ← e2, h1, hov] at this; norm_num at this
    · exact h
    · have := F32.wordVal_lt h; rw [← e1, ← e2, h1, hov] at this; norm_num at this
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hw, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The strict enclosure on finite positive inputs**, from the body's ends off `x = 1`, for an
`F` with `F 1 = 0`. -/
theorem l2InMF_enclX {body : BitVec 32 → Binary32 → F32.Ends32} {F : ℝ → ℝ} (hF1 : F 1 = 0)
    (hBody : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x ≠ 1 →
      F32.EnclX (body (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x).1
        (body (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x).2.1 (F (F32.val x)))
    (x : Binary32) (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    F32.EnclX (l2InMF body x).1 (l2InMF body x).2.1 (F (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have ht := (l2Test _ hw).2 (word_pos hx hpos)
  by_cases h1 : F32.val x = 1
  · have hu : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 := by
      rw [val_one_eq' hx h1]; decide +kernel
    unfold l2InMF
    simp only [hu, ite_true, endsW_eq]
    rw [h1, hF1]
    obtain ⟨hzf, hzv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    have := F32.enclX_self hzf
    rwa [hzv, Rat.cast_zero] at this
  · have hu : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 := by
      intro e
      apply h1
      have e2 : ExecFloat.Binary.toNatBits x = 0x3f800000 := by
        have := congrArg BitVec.toNat e; rwa [word32_toNat] at this
      have hx' : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
        rw [← e2, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [hx', (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2]
      norm_num
    unfold l2InMF
    simp only [ht, hu, ite_true, ite_false]
    exact hBody x hx hpos h1

/-- The special inputs, for any shell `l2InMF` run as `f`. -/
theorem l2InMF_ends {f : Binary32 → Binary32 × Binary32} {body : BitVec 32 → Binary32 → F32.Ends32}
    (hf : ∀ x, f x = ((l2InMF body x).1, (l2InMF body x).2.1)) :
    Log2SpecEnds32In f := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hmain : ∀ x : Binary32,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000) →
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat :=
    fun x h h' => h ((l2Test _ (hw x)).1 h')
  have hne : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ∀ c : BitVec 32,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
      ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
    intro x hx c hc hxc
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this, hc] at hx; exact Bool.false_ne_true hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨-, -, h3, -⟩ := F32.val_word_sign x hx
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra h; exact h3 h h0
    have ht := hmain x (by omega)
    have ha : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [F32.word_abs_toNat _ (hw x), hz]; decide
    rw [hf]; unfold l2InMF; simp only [ht, ha, ite_false, ite_true]; rfl
  · intro x hx hneg
    obtain ⟨h1, -, h3, h4⟩ := F32.val_word_sign x hx
    have hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; push Not at h; linarith [h1 h]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
      intro h; linarith [h4 h]
    have ht := hmain x (by omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [F32.word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    have hi : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [word32_toNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    rw [hf]; unfold l2InMF; simp only [ht, ha, hi, ite_false]; decide
  · intro x hx
    have hnf : ¬ F32.Fin32 x := by
      intro hf'
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf')
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hnf ((F32.fin_iff_word x).2 h)
    have ht := hmain x (by have := hw x; omega)
    have ha : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (1#32).toNat := by
      rw [F32.word_abs_toNat _ (hw x)]; simp only [BitVec.toNat_ofNat]; omega
    rw [hf]; unfold l2InMF
    simp only [ht, ha, hne x hx 0x7f800000#32 (by decide), ite_false]
    decide
  · rw [hf]; unfold l2InMF inf32; simp +decide only [ite_true, ite_false]
  · rw [hf]; unfold l2InMF ninf32; simp +decide only [ite_false]

/-! ## The listed inputs -/

/-- The open cell of `cpInCellMS` in round-to-nearest. -/
theorem cpInCellMS_nearest {n : ℕ} {neg : Bool} {z : Binary64}
    (h : cpInCellMS .nearest n neg z = true) :
    Fin64 z ∧ (val z < 0 ↔ neg = true) ∧ |val z| ≤ F32.maxR ∧ F32.g25 n < |val z| ∧
      |val z| < F32.g25 (n + 1) := by
  unfold cpInCellMS at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    obtain ⟨fz, vz⟩ := of_toRat? hq
    have t0 : F32.towardZeroMag .nearest neg = false := by cases neg <;> rfl
    have a0 : F32.awayMag .nearest neg = false := by cases neg <;> rfl
    simp only [t0, a0, Bool.and_false, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨-, hsg⟩, hlo⟩, hhi⟩, hmx⟩ := h
    refine ⟨fz, ?_, ?_, ?_, ?_⟩
    · rw [vz, ← hsg]; simp
    · have e : ((16777215 * 2 ^ 104 : ℚ) : ℝ) = F32.maxR := by
        rw [F32.maxR, F32.posMax_eq]; push_cast; norm_num
      rw [vz, ← e]; exact_mod_cast hmx
    · rw [vz, ← g25Q_eq]; exact_mod_cast hlo
    · rw [vz, ← g25Q_eq]; exact_mod_cast hhi

/-- A listed input: the ends of its binary64 enclose `g x` strictly in every mode, for a `g` with
the sign of `log x` whose magnitude, at least `2^-149`, lies in the listed cell. -/
theorem lcpIn_exc {Ein near : List (ℕ × ℕ)} (hE : lcpExcOK Ein near = true) (m : Mode)
    {g : ℝ → ℝ}
    (hcell : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → (∀ k : ℤ, F32.val x ≠ 2 ^ k) →
      ∀ n, near.lookup (ExecFloat.Binary.toNatBits x) = some n →
        F32.g25 n < |g (F32.val x)| ∧ |g (F32.val x)| < F32.g25 (n + 1))
    (hsg : ∀ X : ℝ, 0 < X → (g X < 0 ↔ X < 1))
    (h149 : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x ≠ 1 →
      2 ^ (-149 : ℤ) ≤ |g (F32.val x)|)
    {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ Ein)
    (hpx : BitVec.ofNat 32 p.1 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) :
    F32.EnclX (F32.tailFM m (f64w p.2)).1 (F32.tailFM m (f64w p.2)).2.1 (g (F32.val x)) := by
  unfold lcpExcOK at hE
  have h := List.all_eq_true.1 hE p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp32, hnp⟩, hc⟩ := h
  have hxw : ExecFloat.Binary.toNatBits x = p.1 := by
    have := congrArg BitVec.toNat hpx
    rwa [word32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32, eq_comm] at this
  rw [← hxw] at hnp hc
  obtain ⟨hx, hpos, hnp'⟩ := cpNotPow2_spec hnp
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at hc
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none => rw [hl] at hc; exact absurd hc (by simp)
  | some n =>
  cases hq : ExecFloat.Binary.toRat? x with
  | none => rw [hl, hq] at hc; exact absurd hc (by simp)
  | some q =>
  rw [hl, hq] at hc
  have hxq : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
  have hm := List.all_eq_true.1 hc .nearest (mem_allModes .nearest)
  obtain ⟨fz, zs, zmax, z1, z2⟩ := cpInCellMS_nearest hm
  obtain ⟨c1, c2⟩ := hcell x hx hpos hnp' n hl
  have hx1 : F32.val x ≠ 1 := fun e => hnp' 0 (by rw [e]; norm_num)
  refine F32.tailM_enclX_cell_signed m fz zmax (h149 x hx hpos hx1) ?_ z1 z2 c1 c2
  rw [zs, hsg _ hpos, hxq, decide_eq_true_iff]; norm_cast

/-! ## `log2f_in` on the kernel of `log2f_cr` -/

set_option maxHeartbeats 1000000 in
/-- **The ends of `log2f_in`'s body** in the mode `m`, for a finite `x > 0` other than `1`. -/
theorem l2InCP_body {W : L2Words} {C : CPWords} {c : CPC} {E near Ein : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} (h : LCPOK W C c E near red hard)
    (hax : Mathri.TMD.Log2fCell near) (hexc : lcpExcOK Ein near = true)
    (hcov : (hard.map Prod.fst ++ E.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) (hx1 : F32.val x ≠ 1) :
    F32.EnclX (F32.cpTailFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (lcpKerM m W C x)).1
      (F32.cpTailFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (lcpKerM m W C x)).2.1
      (Real.logb 2 (F32.val x)) := by
  have h149 : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x ≠ 1 →
      (2 : ℝ) ^ (-149 : ℤ) ≤ |Real.logb 2 (F32.val x)| := fun x hx hpos hx1 =>
    le_trans (by norm_num) ((logb2_ok x hx hpos).2.2 hx1)
  have hmaxR : (151 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have h150 := abs_logb2_le hx hpos
  unfold F32.cpTailFM
  cases hl : cpLook Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some' hl
    rw [← hpz]
    refine lcpIn_exc hexc m (fun x hx hpos hnp n hl => ?_) (fun X hX => logb2_neg_iff hX) h149
      hpE hpu
    have := hax x hx hpos hnp
    rw [hl] at this; exact this
  | none =>
  have hnotin := notin_of_cover hcov hl
  by_cases hp2 : ∃ k : ℤ, F32.val x = 2 ^ k
  · -- a power of two: the kernel is exact
    obtain ⟨k, hk⟩ := hp2
    obtain ⟨fy, vy⟩ := lcpKerM_pow2 m h.tab h.inst hx hk
    have hlk : Real.logb 2 (F32.val x) = k := by rw [hk, logb2_zpow]
    rw [hlk] at h150 ⊢
    rw [← vy]
    have hk1 := abs_le.1 h150
    have hk2 : (-150 : ℤ) ≤ k := by exact_mod_cast hk1.1
    have hk3 : k ≤ 150 := by exact_mod_cast hk1.2
    have hg : F32.OnGrid (val (lcpKerM m W C x)) := by
      rw [vy]
      refine ⟨k, 0, by simp, ?_, by norm_num⟩
      rw [abs_lt]; constructor <;> norm_num <;> omega
    obtain ⟨hc, hcv⟩ := F32.rndM_roundAt m fy (by rw [vy]; linarith only [h150, hmaxR])
    have hcy : F32.val (rndM m (lcpKerM m W C x)) = val (lcpKerM m W C x) := by
      rw [hcv]; exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
    exact F32.tailM_exact m fy hc hcv hg (by rw [hcy, sub_self, abs_zero]; positivity)
  push Not at hp2
  set f := Real.logb 2 (F32.val x) with hfd
  set y := lcpKerM m W C x with hyd
  have hax' := hax x hx hpos hp2
  have hf149 := h149 x hx hpos hx1
  cases hn : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hn] at hax'
    obtain ⟨n, h1, h2⟩ := hax'
    obtain ⟨fy, ey⟩ := lcpKerM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    have hf26 := (logb2_ok x hx hpos).2.2 hx1
    rw [← hfd] at hf26 ey h1 h2
    have hη : 16 * η ≤ 16 / 2 ^ 200 := by
      have := η_le; linarith
    have hf0 := abs_nonneg f
    set b := Mathri.TMD.log2fCellB (F32.val x) with hbd
    have hb : |val y - f| < b := by
      rw [hbd, Mathri.TMD.log2fCellB, ← hfd]
      split_ifs at ey ⊢ with hn
      · have : (16 : ℝ) / 2 ^ 200 < (1 / 2 ^ 48 - 107 / 10 / 2 ^ 52) * (1 / 2 ^ 26) := by norm_num
        have h2 := mul_le_mul_of_nonneg_left hf26 (show (0 : ℝ) ≤ 1 / 2 ^ 48 - 107 / 10 / 2 ^ 52 by
          norm_num)
        nlinarith only [ey, hη, this, h2]
      · have : (16 : ℝ) / 2 ^ 200 < (1 / 2 ^ 50 - 19 / 8 / 2 ^ 52) * (1 / 2 ^ 26) := by norm_num
        have h2 := mul_le_mul_of_nonneg_left hf26 (show (0 : ℝ) ≤ 1 / 2 ^ 50 - 19 / 8 / 2 ^ 52 by
          norm_num)
        nlinarith only [ey, hη, this, h2]
    have hbf : b ≤ |f| := by
      rw [hbd, Mathri.TMD.log2fCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0]
    have hb150 : |f| + b ≤ 151 := by
      rw [hbd, Mathri.TMD.log2fCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0, h150]
    exact F32.enclX_of_margin m fy hb hbf (by linarith only [hb150, hmaxR]) hf149 h1 h2
  | some n =>
    rw [hn] at hax'
    obtain ⟨hv1, hv2⟩ := hax'
    obtain ⟨k, j, z, hj, hz1, hz2, hzx, -, hQ⟩ := lcpKerM_Q m h.tab h.inst hx hpos
    obtain ⟨fy, -⟩ := lcpKerM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    obtain ⟨-, hysg, hy1, hy2, hymax⟩ :=
      lcpNearOK_spec h.nearOK hn hnotin hj hz1 hz2 hzx (lcpE_none hQ)
    exact F32.tailM_enclX_cell_signed m fy hymax hf149 (hysg.trans (logb2_neg_iff hpos).symm)
      hy1 hy2 hv1 hv2

/-- **The strict enclosure of `log2 x` in every mode**, from the checks of `log2f_cr`, the axiom
of `log2f_cr`, and the listed inputs `Ein`. -/
theorem l2InCPFn_spec {W : L2Words} {C : CPWords} {c : CPC} {E near Ein : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} (h : LCPOK W C c E near red hard)
    (hax : Mathri.TMD.Log2fCell near) (hexc : lcpExcOK Ein near = true)
    (hcov : (hard.map Prod.fst ++ E.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    {H : ExHash} (hH : Ein = [] ∨ cpHashOK H Ein = true) (name : String) (m : Mode) :
    Log2Spec32In ((l2InCPFn W C Ein H name).runM m) := by
  have hrun := l2InCPFn_runM m W C hH name
  refine ⟨fun x hx hpos => ?_, l2InMF_ends hrun⟩
  rw [hrun]
  exact l2InMF_enclX Real.logb_one (fun x hx hpos hx1 => l2InCP_body h hax hexc hcov m hx hpos hx1)
    x hx hpos

end Mathri.Log2
