/-
The kernel of `Mathri.Pi.F64.RowKernel` with every operation in the rounding mode `m` (`rowKerM`): `h + l` within
`336·2^-69` of `sin(a + πt)`, relatively, in every mode (`rowKerM_rel`), so that the endings of
`Mathri.Sin.F64.AnyMode.Kernel` apply. The argument `t` is exact, as in round-to-nearest.
-/
module

public import Mathri.Pi.F64.RowKernel
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.Pi.F64.AnyMode.RowKerReal
import Mathri.Sin.F64.AnyMode.Kernel
import Mathri.Sin.F64.Kernel
import Mathri.Sin.F64.CR.QuickKernel
import Mathri.F64.MulAddM
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `rowPoly` in the mode `m`. -/
noncomputable def rowPolyM (m : Mode) (s : Binary64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (d64 wkC2) (d64 wkC1) m) (d64 wkC0) m,
    ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (d64 wkD2) (d64 wkD1) m) (d64 wkD0) m)

/-- `rowSide` in the mode `m`. -/
noncomputable def rowSideM (m : Mode) (sh sl ph pl t s c d : Binary64) : Binary64 × Binary64 :=
  let u := ExecFloat.Binary.mul ph t m
  let u' := ExecFloat.Binary.fma ph t (-u) m
  let h := ExecFloat.Binary.add sh u m
  let h' := ExecFloat.Binary.add (ExecFloat.Binary.sub sh h m) u m
  (h, ExecFloat.Binary.fma s (ExecFloat.Binary.fma u d (ExecFloat.Binary.mul sh c m) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.add h' sl m) (ExecFloat.Binary.fma pl t u' m) m) m)

/-- `rowKer` in the mode `m`. -/
noncomputable def rowKerM (W : List (BitVec 64)) (m : Mode) (i : BitVec 32) (t : Binary64) : Binary64 × Binary64 :=
  rowSideM m (rowW W i 0#32) (rowW W i 1#32) (rowW W i 2#32) (rowW W i 3#32) t (ExecFloat.Binary.mul t t m)
    (rowPolyM m (ExecFloat.Binary.mul t t m)).1 (rowPolyM m (ExecFloat.Binary.mul t t m)).2

theorem rowKerIR_evalM (W : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (i : BitVec 32) (t : Binary64) :
    (rowKerIR W).evalM m pool (.cons t (.cons i .nil)) = ((rowKerM W m i t).1, (rowKerM W m i t).2, ()) := by
  simp only [rowKerIR, Exp.evalM, Env.get, rowKerM, rowSideM, rowPolyM, rowW, BitVec.add_zero]

private theorem rowPolyM_spec (m : Mode) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256) :
    Fin64 (rowPolyM m (ExecFloat.Binary.mul t t m)).1 ∧ Fin64 (rowPolyM m (ExecFloat.Binary.mul t t m)).2 ∧
      |(val t * val t) * val (rowPolyM m (ExecFloat.Binary.mul t t m)).1 - (Real.cos (val t * Real.pi) - 1)| ≤
        89 / 10 * (1 / 4503599627370496) * (val t * val t) ∧
      |val t * Real.pi * (val t * val t) * val (rowPolyM m (ExecFloat.Binary.mul t t m)).2 -
          (Real.sin (val t * Real.pi) - val t * Real.pi)| ≤
        46 / 10 * (1 / 4503599627370496) * (|val t * Real.pi| * (val t * val t)) ∧
      |val (rowPolyM m (ExecFloat.Binary.mul t t m)).1| ≤ 49401 / 10000 ∧
      |val (rowPolyM m (ExecFloat.Binary.mul t t m)).2| ≤ 16463 / 10000 := by
  have hX0 := mul_self_nonneg (val t)
  have hX1 : |val t * val t| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fs, es, -⟩ := rm_mul m ft ft ht ht (by norm_num)
  have ds : |val (ExecFloat.Binary.mul t t m) - val t * val t| ≤ 1 / 2 ^ 67 := by
    have := weakenM es
    linarith only [this, hX1]
  have cst : ∀ {w : Nat} {q : ℚ}, Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) → |val (d64 w) - q| ≤ 0 := fun h => by
    rw [h.2, sub_self, abs_zero]
  have C0 := of_decodes (w := wkC0) (q := kC0) (by decide +kernel)
  have C1 := of_decodes (w := wkC1) (q := kC1) (by decide +kernel)
  have C2 := of_decodes (w := wkC2) (q := kC2) (by decide +kernel)
  have D0 := of_decodes (w := wkD0) (q := kD0) (by decide +kernel)
  have D1 := of_decodes (w := wkD1) (q := kD1) (by decide +kernel)
  have D2 := of_decodes (w := wkD2) (q := kD2) (by decide +kernel)
  have b0 : |(kC0 : ℝ)| ≤ 494 / 100 := by unfold kC0; push_cast; norm_num [abs_le]
  have b1 : |(kC1 : ℝ)| ≤ 407 / 100 := by unfold kC1; push_cast; norm_num [abs_le]
  have b2 : |(kC2 : ℝ)| ≤ 134 / 100 := by unfold kC2; push_cast; norm_num [abs_le]
  have a0 : |(kD0 : ℝ)| ≤ 165 / 100 := by unfold kD0; push_cast; norm_num [abs_le]
  have a1 : |(kD1 : ℝ)| ≤ 82 / 100 := by unfold kD1; push_cast; norm_num [abs_le]
  have a2 : |(kD2 : ℝ)| ≤ 20 / 100 := by unfold kD2; push_cast; norm_num [abs_le]
  have sum : ∀ {a b c A B C : ℝ}, |a| ≤ A → |b| ≤ B → |c| ≤ C → |a * b + c| ≤ A * B + C :=
    fun h1 h2 h3 => (abs_add_le _ _).trans (add_le_add (pm h1 h2) h3)
  have m1 := (sum hX1 b2 b1).trans (by norm_num : _ ≤ (408 / 100 : ℝ))
  have k1 := (sum hX1 a2 a1).trans (by norm_num : _ ≤ (83 / 100 : ℝ))
  obtain ⟨g1, e1⟩ := maME m true fs C2.1 C1.1 ds (cst C2) (cst C1) hX1 b2 b1 (by norm_num)
  obtain ⟨g2, e2⟩ := maME m true fs g1 C0.1 ds (e1.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 49)) (cst C0) hX1 m1 b0
    (by norm_num)
  obtain ⟨h1, d1⟩ := maME m true fs D2.1 D1.1 ds (cst D2) (cst D1) hX1 a2 a1 (by norm_num)
  obtain ⟨h2, d2⟩ := maME m true fs h1 D0.1 ds (d1.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 51)) (cst D0) hX1 k1 a0
    (by norm_num)
  change Fin64 (rowPolyM m (ExecFloat.Binary.mul t t m)).1 at g2
  change Fin64 (rowPolyM m (ExecFloat.Binary.mul t t m)).2 at h2
  change |val (rowPolyM m (ExecFloat.Binary.mul t t m)).1 - _| ≤ _ at e2
  change |val (rowPolyM m (ExecFloat.Binary.mul t t m)).2 - _| ≤ _ at d2
  generalize (rowPolyM m (ExecFloat.Binary.mul t t m)).1 = c at *
  generalize (rowPolyM m (ExecFloat.Binary.mul t t m)).2 = d at *
  have e2' := e2.trans (by norm_num : _ ≤ (499 / 100 * (1 / 4503599627370496) : ℝ))
  have d2' := d2.trans (by norm_num : _ ≤ (17 / 10 * (1 / 4503599627370496) : ℝ))
  generalize hX : val t * val t = X at *
  obtain ⟨r1, r2, r3, r4⟩ := rowPoly_real (c := X * (X * kC2 + kC1) + kC0) (d := X * (X * kD2 + kD1) + kD0)
    hX.symm ht (by rw [sub_self, abs_zero]; positivity) (by rw [sub_self, abs_zero]; positivity)
  have q1 := pm (le_of_eq (abs_of_nonneg hX0)) e2'
  have hB : |val t * Real.pi * X| = |val t * Real.pi| * X := by rw [abs_mul, abs_of_nonneg hX0]
  have hB0 : 0 ≤ |val t * Real.pi| * X := mul_nonneg (abs_nonneg _) hX0
  have q2 := pm (le_of_eq hB) d2'
  refine ⟨g2, h2, ?_, ?_, ?_, ?_⟩
  · have := abs_add_le (X * (val c - (X * (X * kC2 + kC1) + kC0)))
      (X * (X * (X * kC2 + kC1) + kC0) - (Real.cos (val t * Real.pi) - 1))
    rw [show X * (val c - (X * (X * kC2 + kC1) + kC0)) + (X * (X * (X * kC2 + kC1) + kC0) -
      (Real.cos (val t * Real.pi) - 1)) = X * val c - (Real.cos (val t * Real.pi) - 1) by ring] at this
    linarith only [this, q1, r1, hX0]
  · have := abs_add_le (val t * Real.pi * X * (val d - (X * (X * kD2 + kD1) + kD0)))
      (val t * Real.pi * X * (X * (X * kD2 + kD1) + kD0) - (Real.sin (val t * Real.pi) - val t * Real.pi))
    rw [show val t * Real.pi * X * (val d - (X * (X * kD2 + kD1) + kD0)) + (val t * Real.pi * X *
      (X * (X * kD2 + kD1) + kD0) - (Real.sin (val t * Real.pi) - val t * Real.pi)) =
        val t * Real.pi * X * val d - (Real.sin (val t * Real.pi) - val t * Real.pi) by ring] at this
    linarith only [this, q2, r2, hB0]
  · have := abs_le_of_sub e2'; linarith only [this, r3]
  · have := abs_le_of_sub d2'; linarith only [this, r4]

/-- **The kernel at a row in any mode**, in the form `an_rel` asks. -/
private theorem rowKerM_spec (m : Mode) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256)
    (ht0 : val t = 0 ∨ 1 / 2 ^ 200 ≤ |val t|) :
    Fin64 (rowKerM W m i t).1 ∧ Fin64 (rowKerM W m i t).2 ∧
      |val (rowKerM W m i t).1 + val (rowKerM W m i t).2 -
          (Real.sin (K * Real.pi / 128) * Real.cos (val t * Real.pi) +
            Real.cos (K * Real.pi / 128) * Real.sin (val t * Real.pi))| ≤
        1 / 4503599627370496 * (614 / 100 * (|Real.sin (K * Real.pi / 128)| *
          ((val t * Real.pi) * (val t * Real.pi))) +
          258 / 100 * (|val t * Real.pi| * ((val t * Real.pi) * (val t * Real.pi))) +
          511 / 100 * |(0 : ℝ)|) + 1 / 2 ^ 94 * (|Real.sin (K * Real.pi / 128)| + |val t * Real.pi|) +
          1 / 2 ^ 170 ∧
      |val (rowKerM W m i t).2| ≤ 502 / 1000 * (|Real.sin (K * Real.pi / 128)| *
          ((val t * Real.pi) * (val t * Real.pi))) +
        168 / 1000 * (|val t * Real.pi| * ((val t * Real.pi) * (val t * Real.pi))) +
        101 / 100 * |(0 : ℝ)| +
        1 / 2 ^ 45 * (|Real.sin (K * Real.pi / 128)| + |val t * Real.pi|) + 1 / 2 ^ 170 := by
  obtain ⟨⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, hsh0, -⟩, tS, hph0, hph, hpl, tP⟩ := row_spec hok hcr hW hi
  have hpl : |val (rowW W i 3#32)| ≤ 1 / 2 ^ 51 := hpl.trans (by norm_num)
  obtain ⟨fc, fd, kc, kd, bc, bd⟩ := rowPolyM_spec m ft ht
  unfold rowKerM
  generalize rowW W i 0#32 = sh at *
  generalize rowW W i 1#32 = sl at *
  generalize rowW W i 2#32 = ph at *
  generalize rowW W i 3#32 = pl at *
  generalize (rowPolyM m (ExecFloat.Binary.mul t t m)).1 = c at *
  generalize (rowPolyM m (ExecFloat.Binary.mul t t m)).2 = d at *
  dsimp only [rowSideM]
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hph' : |val ph| ≤ 316 / 100 := by
    have h1 := pm (le_of_eq (abs_of_pos Real.pi_pos)) (Real.abs_cos_le_one (K * Real.pi / 128))
    have h2 := abs_le_of_sub tP
    have h3 : |val ph| ≤ |val ph + val pl| + |val pl| := by
      have := abs_sub (val ph + val pl) (val pl); rwa [add_sub_cancel_right] at this
    linarith only [h1, h2, h3, hpl, Real.pi_lt_d4]
  have bt : |val t| ≤ 1 := ht.trans (by norm_num)
  have bsl : |val sl| ≤ 1 := by linarith only [hSL, hSH]
  have bpl : |val pl| ≤ 1 := hpl.trans (by norm_num)
  have bc' : |val c| ≤ 5 := bc.trans (by norm_num)
  have bd' : |val d| ≤ 2 := bd.trans (by norm_num)
  have hpt : |val ph * val t| ≤ 1 / 80 := (pm hph' ht).trans (by norm_num)
  have low : ∀ {x : ℝ}, 1 / 2 ^ 200 ≤ |x| → (2 : ℝ) ^ (-484 : ℤ) ≤ |x| := fun h =>
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-484 : ℤ) ≤ -200)).trans (le_trans (by norm_num) h)
  have up : ∀ {x : ℝ}, |x| ≤ 4 → |x| ≤ (2 : ℝ) ^ (500 : ℤ) := fun h => h.trans (by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fs, es, bs⟩ := rm_mul m ft ft bt bt (by norm_num)
  obtain ⟨fu, eu, bu⟩ := rm_mul m f2 ft hph bt (by norm_num)
  obtain ⟨-, fu', hpe⟩ := peM_spec m true f2 ft (hph0.imp_right fun h => low (le_trans (by norm_num) h)) (up hph)
    (ht0.imp_right low) (up (bt.trans (by norm_num)))
  change Fin64 (ExecFloat.Binary.fma ph t (-ExecFloat.Binary.mul ph t m) m) at fu'
  change val (ExecFloat.Binary.fma ph t (-ExecFloat.Binary.mul ph t m) m) = _ at hpe
  obtain ⟨-, vu⟩ := mulM_spec m f2 ft (by linarith only [hpt, big])
  set w := ExecFloat.Binary.mul ph t m
  have bw : |val w| ≤ 1 / 64 := by
    have := abs_le_of_sub (weakenM eu); linarith only [this, hpt]
  have bu' : |val (ExecFloat.Binary.fma ph t (-w) m)| ≤ 10 := by
    rw [hpe]; refine (abs_sub _ _).trans ?_; linarith only [bw, hpt]
  obtain ⟨fh, eh, bh⟩ := rm_add m f0 fu hSH bw (by norm_num)
  obtain ⟨-, vh⟩ := addM_spec m f0 fu (by
    have := abs_add_le (val sh) (val w); linarith only [this, hSH, bw, big])
  obtain ⟨fk, vk⟩ := subM_exact m f0 fh (by
      have := abs_sub (val sh) (val (ExecFloat.Binary.add sh w m)); linarith only [this, hSH, bh, big]) (by
    rw [vh]
    rcases hsh0 with h0 | h1
    · rw [h0, zero_add, roundAtM_of_onGrid m (onGrid_val fu), zero_sub]; exact onGrid_neg (onGrid_val fu)
    · refine f2s_first_onGrid m (onGrid_val f0) (onGrid_val fu) (bw.trans h1) (le_trans ?_ h1)
      exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -6)).trans (by norm_num))
  have bk : |val (ExecFloat.Binary.sub sh (ExecFloat.Binary.add sh w m) m)| ≤ 10 := by
    rw [vk]; refine (abs_sub _ _).trans ?_; linarith only [hSH, bh]
  obtain ⟨fh', eh', bh'⟩ := rm_add m fk fu bk bw (by norm_num)
  rw [vk, show val sh - val (ExecFloat.Binary.add sh w m) + val w =
    val sh + val w - val (ExecFloat.Binary.add sh w m) by ring] at eh'
  obtain ⟨fg, eg, bg⟩ := rm_mul m f0 fc hSH bc' (by norm_num)
  obtain ⟨ff, ef, bf⟩ := rm_fma m fu fd fg bw bd' bg (by norm_num)
  obtain ⟨g1, e1, b1⟩ := rm_add m fh' f1 bh' bsl (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rm_fma m f3 ft fu' bpl bt bu' (by norm_num)
  obtain ⟨gm, em, bm⟩ := rm_add m g1 g2 b1 b2 (by norm_num)
  obtain ⟨gl, el, -⟩ := rm_fma m fs ff gm bs bf bm (by norm_num)
  exact ⟨fh, gl, rowKerM_real rfl rfl rfl ht (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSL tS hpl tP
    (weakenM es) kc kd bc bd (weakenM eu) hpe (weakenM eh) rfl (weakenM eh') (weakenM eg) (weakenM ef)
    (weakenM e1) (weakenM e2) (weakenM em) (weakenM el)⟩

/-- **The kernel's error in any mode, relative**: `h + l` is within `336·2^-69` of `v = sin(Kπ/128 + πt)`. -/
theorem rowKerM_rel (m : Mode) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 256)
    (ht0 : val t = 0 ∨ 1 / 2 ^ 200 ≤ |val t|) {v : ℝ}
    (hv : v = Real.sin (K * Real.pi / 128 + val t * Real.pi)) (hlow : 1 / 2 ^ 70 ≤ |v|) :
    Fin64 (rowKerM W m i t).1 ∧ Fin64 (rowKerM W m i t).2 ∧
      |val (rowKerM W m i t).1 + val (rowKerM W m i t).2 - v| ≤ 336 / 2 ^ 69 * |v| ∧
      |val (rowKerM W m i t).2| ≤ 1 / 4000 * |v| := by
  obtain ⟨f1, f2, e1, e2⟩ := rowKerM_spec m hok hcr hW hi ft ht ht0
  have hr : |val t * Real.pi| ≤ Real.pi / 256 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right ht Real.pi_pos.le; linarith only [this]
  have hr1 : |val t * Real.pi| ≤ 1 / 81 := by linarith only [hr, Real.pi_lt_d4]
  subst hv
  obtain ⟨r1, r2⟩ := an_rel (X := K * Real.pi / 128 + val t * Real.pi) e1 e2 rfl
    (by linarith only [hr, Real.pi_pos]) hr1 (by rw [sub_self, abs_zero]; positivity)
    (by rw [abs_zero]; positivity) hlow
  exact ⟨f1, f2, r1, r2⟩

end Mathri.Pi
