/-
The arguments of the kernel `Mathri.Special.Ndtri.F64.AnyMode.Row.kerFM` in every rounding mode: the row of `z²`
(`cenM_cell`), and the pair of `-ln u` less the middle of its cell (`lnM_pair`, `lnM_arg`).
-/
module

public import Mathri.Special.Ndtri.F64.AnyMode.Row.Model
import Mathri.Log.F64.AnyMode.NoFma.Spec
import Mathri.Log.F64.AnyMode.NoFma.Inst
import Mathri.F64.Near
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode.Row

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.Row FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num

theorem η_tiny : η ≤ 1 / 2 ^ 300 := by
  rw [show (1 : ℝ) / 2 ^ 300 = 2 ^ (-300 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem le_big20 {x : ℝ} (h : x ≤ 2 ^ 20) : x ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (2 : ℝ) ^ 20 = 2 ^ (20 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A difference of near values is on the grid. -/
theorem grid_sub {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h1 : val b ≤ 2 * val a) (h2 : val a ≤ 2 * val b) :
    OnGrid (val a - val b) := by
  rw [← sterbenz (onGrid_val fa) (onGrid_val fb) (by linarith only [h2]) (by linarith only [h1])]
  exact onGrid_roundAt _

private theorem mask45 (W : BitVec 64) : (W &&& 0xffffe00000000000#64).toNat = W.toNat / 2 ^ 45 * 2 ^ 45 := by
  have e : W &&& 0xffffe00000000000#64 = (W >>> 45) <<< 45 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h : ∀ i : Fin 64, (0xffffe00000000000#64).getLsbD i = decide (45 ≤ i.val) := by decide
    have := h ⟨i, hi⟩
    simp only at this
    rw [BitVec.getLsbD_and, this, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hk : 45 ≤ i
    · simp [hk, hi, Nat.not_lt.2 hk, Nat.add_sub_cancel' hk]
    · simp [hk, Nat.lt_of_not_le hk]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := W.isLt
  omega

private theorem one_val : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- **The row of `z²`.** -/
theorem cenM_cell (m : Mode) {z : Binary64} (fz : Fin64 z) (h : |val z| ≤ 1 / 2) :
    ∃ j : ℕ, j ≤ 32 ∧ cenW m z >>> 45 &&& 63#64 = BitVec.ofNat 64 j ∧
      |val z ^ 2 - (j : ℝ) / 128| ≤ (rc : ℝ) ∧ Fin64 (cenTM m z) ∧
      |val (cenTM m z) - (val z ^ 2 - (j : ℝ) / 128)| ≤ 1626 / 100 / 2 ^ 58 ∧ |val (cenTM m z)| ≤ (rc : ℝ) := by
  have hη := η_tiny
  have hη' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 80 := by norm_num
  have hzz : |val z * val z| ≤ 1 / 4 := by have := pm h h; linarith only [this]
  have hs0 : 0 ≤ val z * val z := mul_self_nonneg _
  have big : ∀ x : ℝ, x ≤ 4 → x ≤ 2 ^ (1023 : ℤ) := fun x hx => le_big20 (hx.trans (by norm_num))
  obtain ⟨fq, vq⟩ := mulM_spec m fz fz (big _ (by linarith only [hzz]))
  have eq := roundAtM_err m (val z * val z)
  rw [← vq, hu] at eq
  rw [abs_of_nonneg hs0] at eq hzz
  have g4 : OnGrid (1 / 4 : ℝ) := ⟨1, -2, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨hq0, hQ1⟩ := roundAtM_between m onGrid_zero g4 hs0 hzz
  rw [← vq] at hq0 hQ1
  unfold cenTM cenW
  change Fin64 (mul64M m z z) at fq
  change |val (mul64M m z z) - _| ≤ _ at eq
  change 0 ≤ val (mul64M m z z) at hq0
  change val (mul64M m z z) ≤ _ at hQ1
  generalize mul64M m z z = q at *
  set Q := val q with hQ
  obtain ⟨fB, vB⟩ := of_decodes (w := wB1) (q := 257 / 256) (by decide +kernel)
  have vB' : val (f64w wB1) = 257 / 256 := by rw [vB]; norm_num
  obtain ⟨fs, es⟩ := addM_err m fq fB (big _ (by
    rw [vB', ← hQ, abs_of_nonneg (by linarith only [hq0])]; linarith only [hQ1]))
  rw [vB', ← hQ, abs_of_nonneg (by linarith only [hq0] : 0 ≤ Q + 257 / 256), hu] at es
  change Fin64 (add64M m q (f64w wB1)) at fs
  change |val (add64M m q (f64w wB1)) - _| ≤ _ at es
  generalize add64M m q (f64w wB1) = s at *
  have es' : |val s - (Q + 257 / 256)| ≤ 1 / 2 ^ 51 := by linarith only [es, hQ1, hη, hη']
  obtain ⟨e1, e2⟩ := abs_le.1 es'
  -- its word
  have hSp : 1 < val s := by linarith only [e1, hq0]
  set W := ExecFloat.Binary.toNatBits s with hW
  have hlt := toNatBits_lt64 s
  have hsg : W < 2 ^ 63 := by
    by_contra hge
    have := (val_word_sign s fs).2.1 (by omega)
    linarith only [this, hSp]
  have hmod : W % 2 ^ 63 = W := Nat.mod_eq_of_lt hsg
  have hab : |val s| = val s := abs_of_pos (by linarith only [hSp])
  have w0 : 0x3ff0000000000000 ≤ W := by
    by_contra hge
    have := (word_cmp fs (c := 0x3ff0000000000000) (by norm_num)).1 (by rw [hmod]; omega)
    have e : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
    rw [e, hab] at this; linarith only [this, hSp]
  have w1 : W < 0x4000000000000000 := by
    by_contra hge
    have := word_ge fs (c := 0x4000000000000000) (by norm_num) (by rw [hmod]; exact hge)
    have e : wordAbs 0x4000000000000000 = 2 := by unfold wordAbs; norm_num
    rw [e, hab] at this; linarith only [this, e2, hQ1]
  have hv := val_word fs (by rw [hmod]; omega)
  rw [hmod, ite_eq_left hsg, one_mul] at hv
  obtain ⟨F, hF⟩ : ∃ F, F = W % 2 ^ 52 := ⟨_, rfl⟩
  have hSF : val s = (2 ^ 52 + (F : ℝ)) / 2 ^ 52 := by
    refine hv.trans ?_
    unfold wordAbs
    rw [show W / 2 ^ 52 = 1023 by omega, ← hF]
    push_cast; norm_num; ring
  obtain ⟨j, hj⟩ : ∃ j, j = F / 2 ^ 45 := ⟨_, rfl⟩
  have j1 : (j : ℝ) * 2 ^ 45 ≤ F := by exact_mod_cast (by omega : j * 2 ^ 45 ≤ F)
  have j2 : (F : ℝ) ≤ ((j : ℝ) + 1) * 2 ^ 45 := by exact_mod_cast (by omega : F ≤ (j + 1) * 2 ^ 45)
  have hj32 : j ≤ 32 := by
    have : (j : ℝ) < 33 := by linarith only [hSF, e2, hQ1, j1]
    have : j < 33 := by exact_mod_cast this
    omega
  have hjr : (j : ℝ) ≤ 32 := by exact_mod_cast hj32
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjQ : |Q - (j : ℝ) / 128| ≤ 1 / 256 + 1 / 2 ^ 51 := by
    rw [hSF] at e1 e2
    rw [abs_le]; constructor
    · linarith only [e2, j1]
    · linarith only [e1, j2]
  -- the multiple of 1/128
  have hw : (bits64 s &&& 0xffffe00000000000#64).toNat =
      (if false = true then 2 ^ 63 else 0) + 1023 * 2 ^ 52 + j * 2 ^ 45 := by
    rw [mask45, sp64_bits, ← hW, ite_eq_right (by simp)]; omega
  obtain ⟨fc, vc⟩ := val_ofNatBits_normal false 1023 (j * 2 ^ 45) (by omega) (by omega) (by omega)
  rw [← hw] at fc vc
  have vc' : val (d64 (bits64 s &&& 0xffffe00000000000#64).toNat) = 1 + (j : ℝ) / 128 := by
    refine vc.trans ?_
    push_cast; norm_num; ring
  change Fin64 (d64 (bits64 s &&& 0xffffe00000000000#64).toNat) at fc
  generalize d64 (bits64 s &&& 0xffffe00000000000#64).toNat = c at *
  obtain ⟨f1, v1⟩ := one_val
  have gj : OnGrid ((j : ℝ) / 128) :=
    ⟨j, -7, by norm_num; ring, by rw [Nat.abs_cast]; exact_mod_cast (by omega : j < 2 ^ 53), by norm_num⟩
  obtain ⟨fd, vd⟩ := subM_exact m fc f1 (by
    rw [vc', v1, add_sub_cancel_left, abs_of_nonneg (by positivity)]; exact big _ (by linarith only [hjr]))
    (by rw [vc', v1, add_sub_cancel_left]; exact gj)
  rw [vc', v1, add_sub_cancel_left] at vd
  obtain ⟨ft, et⟩ := subM_err m fq fd (by rw [vd, ← hQ]; exact big _ (by linarith only [hjQ]))
  rw [vd, ← hQ, hu] at et
  have hX : |val z ^ 2 - (j : ℝ) / 128| ≤ 1 / 256 + 1 / 2 ^ 50 := by
    have := abs_sub_le (val z ^ 2) Q ((j : ℝ) / 128)
    rw [abs_sub_comm (val z ^ 2) Q, pow_two] at this
    rw [pow_two]
    linarith only [this, eq, hzz, hjQ, hη, hη']
  have hrc : ((rc : ℚ) : ℝ) = 1 / 2 ^ 8 * (1 + 1 / 2 ^ 20) := by unfold rc; push_cast; ring
  have hd : |val (sub64M m q (sub64M m c (f64w wOne64))) - (val z ^ 2 - (j : ℝ) / 128)| ≤ 1626 / 100 / 2 ^ 58 := by
    have := abs_sub_le (val (sub64M m q (sub64M m c (f64w wOne64)))) (Q - (j : ℝ) / 128) (val z ^ 2 - (j : ℝ) / 128)
    rw [sub_sub_sub_cancel_right, pow_two] at this
    rw [pow_two]
    have et' : |val (sub64M m q (sub64M m c (f64w wOne64))) - (Q - (j : ℝ) / 128)| ≤ _ := et
    linarith only [this, eq, et', hjQ, hzz, hη, hη']
  refine ⟨j, hj32, ?_, ?_, ft, hd, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, sp64_bits, ← hW, BitVec.toNat_ofNat]
    omega
  · rw [hrc]; exact hX.trans (by norm_num)
  · have := abs_sub_abs_le_abs_sub (val (sub64M m q (sub64M m c (f64w wOne64)))) (val z ^ 2 - (j : ℝ) / 128)
    rw [hrc]; linarith only [this, hd, hX]

/-- The pair `-ln u`. -/
theorem lnM_pair (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x < 1 / 2 ^ 22) :
    Fin64 (lnHM m x) ∧ Fin64 (lnLM m x) ∧ |val (lnLM m x)| ≤ 1 ∧ 152 / 10 ≤ -Real.log (val x) ∧
      -Real.log (val x) ≤ 709 ∧
      |val (lnHM m x) + val (lnLM m x) - -Real.log (val x)| ≤ 1 / 2 ^ 54 * -Real.log (val x) := by
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  have h3 : val x ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  obtain ⟨E, hV⟩ := lna_end m Mathri.Log.F64.CR.FastData.poly Mathri.Log.F64.AnyMode.NoFma.Inst.hcE
    (lna_front m Mathri.Log.F64.AnyMode.NoFma.Inst.hP (e := true) (fun _ => rfl) fx h0 h3).1
  have hV := hV (by push_cast; norm_num)
  rw [div_one] at hV
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have a1 : 152 / 10 ≤ -Real.log (val x) := by
    have := Real.log_le_log hp h1.le
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith only [this, l1]
  have a2 : -Real.log (val x) ≤ 709 := by
    have := Real.log_le_log (two_zpow_pos _) h0
    rw [Real.log_zpow] at this
    push_cast at this; linarith only [this, l2]
  have fh := E.fh
  have fl := E.fl
  have hl := E.hl
  change Fin64 (lnaH m true LP LN x) at fh
  change Fin64 (lnaL m true LP LN x) at fl
  change |val (lnaL m true LP LN x)| ≤ 1 at hl
  change |val (lnaH m true LP LN x) + val (lnaL m true LP LN x) - _| ≤ _ at hV
  refine ⟨neg_fin fh, neg_fin fl, ?_, a1, a2, ?_⟩
  · unfold lnLM; rw [val_neg fl, abs_neg]; exact hl
  · unfold lnHM lnLM
    rw [val_neg fh, val_neg fl]
    rw [abs_of_neg (by linarith only [a1] : Real.log (val x) < 0)] at hV
    rw [show ∀ a b c : ℝ, -a + -b - -c = -(a + b - c) by intros; ring, abs_neg]
    exact hV.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [a1]))

/-- The argument of a row of `-ln u`: the subtraction of the middle `c`, which is exact, then the addition of `l`. -/
theorem lnM_arg (m : Mode) {h l c : Binary64} {S C R : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fc : Fin64 c)
    (vc : val c = C) (hl : |val l| ≤ 1) (hS0 : 0 ≤ S) (hS : S ≤ 709) (he : |val h + val l - S| ≤ 1 / 2 ^ 54 * S)
    (hR0 : 1 / 2 ≤ R) (hR : R ≤ 100) (hRC : 16 * R ≤ C)
    (q1 : |val (add64M m h l) - (val h + val l)| ≤ 2 * u * |val h + val l| + 2 * η)
    (hq : |val (add64M m h l) - C| ≤ R) :
    |S - C| ≤ R * (1 + 1 / 2 ^ 20) ∧ Fin64 (add64M m (sub64M m h c) l) ∧
      |val (add64M m (sub64M m h c) l)| ≤ R * (1 + 1 / 2 ^ 20) ∧
      |val (add64M m (sub64M m h c) l) - (S - C)| ≤ (C + R * (1 + 1 / 2 ^ 20)) / 2 ^ 54 +
        (2 * (R * (1 + 1 / 2 ^ 20)) + 3 / 2) / 2 ^ 53 := by
  have hη := η_tiny
  have hη' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 80 := by norm_num
  rw [hu] at q1
  have b1 : |val h + val l| ≤ 710 := by
    have := abs_sub_abs_le_abs_sub (val h + val l) S
    rw [abs_of_nonneg hS0] at this; linarith only [this, he, hS]
  have b2 : |val h + val l - C| ≤ R + 1 / 2 ^ 42 := by
    have := abs_sub_le (val h + val l) (val (add64M m h l)) C
    rw [abs_sub_comm (val h + val l) (val (add64M m h l))] at this
    linarith only [this, q1, b1, hq, hη, hη']
  have b3 : |val h - C| ≤ R + 1 + 1 / 2 ^ 42 := by
    have := abs_sub (val h + val l - C) (val l)
    rw [show val h + val l - C - val l = val h - C by ring] at this
    linarith only [this, b2, hl]
  obtain ⟨b4, b5⟩ := abs_le.1 b3
  obtain ⟨fa, va⟩ := subM_exact m fh fc (by rw [vc]; exact le_big20 (by linarith only [b3, hR]))
    (grid_sub fh fc (by rw [vc]; linarith only [b4, hRC, hR0]) (by rw [vc]; linarith only [b5, hRC, hR0]))
  rw [vc] at va
  obtain ⟨ft, et⟩ := addM_err m fa fl (by
    rw [va, show val h - C + val l = val h + val l - C by ring]
    exact le_big20 (by linarith only [b2, hR]))
  rw [va, show val h - C + val l = val h + val l - C by ring, hu] at et
  have g1 : |val (add64M m (sub64M m h c) l) - (val h + val l - C)| ≤ (2 * R + 1 / 10) / 2 ^ 53 := by
    have : |val (add64M m (sub64M m h c) l) - (val h + val l - C)| ≤ _ := et
    linarith only [this, b2, hη, hη']
  have g2 : |S - C| ≤ R + 1 / 2 ^ 41 := by
    have := abs_sub_le S (val h + val l) C
    rw [abs_sub_comm S (val h + val l)] at this
    linarith only [this, he, hS, b2]
  have g3 : S ≤ C + R + 1 / 2 ^ 41 := by have := (abs_le.1 g2).2; linarith only [this]
  refine ⟨by linarith only [g2, hR0], ft, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (add64M m (sub64M m h c) l)) (val h + val l - C)
    linarith only [this, g1, b2, hR0, hR]
  · have := abs_add_le (val (add64M m (sub64M m h c) l) - (val h + val l - C)) (val h + val l - S)
    rw [show val (add64M m (sub64M m h c) l) - (val h + val l - C) + (val h + val l - S) =
      val (add64M m (sub64M m h c) l) - (S - C) by ring] at this
    linarith only [this, g1, he, g3, hR0]

end Mathri.Special.Ndtri.F64.AnyMode.Row
