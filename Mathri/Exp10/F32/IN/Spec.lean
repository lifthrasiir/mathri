/-
`mathri_exp10f_in` (`Mathri.Exp10.e10fInFn`) keeps `Exp10Spec32In` in every rounding mode
(`e10fInFn_spec`), on the axiom of `mathri_exp10f_cr`, `Mathri.TMD.exp10f_cell`, alone.

* The body (`e10fIn_body`), for `2^-27 ≤ |x|` between `-149·log10 2` and `128·log10 2`: an input
  listed by the axiom is listed in `Ein` with a binary64 strictly inside the cell of `10^x`
  (`e10CPExcOK`, as the exceptions of `mathri_exp10f_cr`), whose ends are those of `10^x`
  (`Mathri.F32.tailM_enclX_cell`); an integer `1 … 10` is listed with `10^x` itself, a binary32,
  whose ends are `[10^x, 10^x]` (`Mathri.F32.tailM_exact`); every other input is far from the
  25-bit grid by the axiom, and the kernel's binary64, within `6·2^-52·10^x` of `10^x`, lies in the
  same cell, so its ends by `tail2FM` are those of `10^x` (`Mathri.F32.enclX2_of_margin`).
* Near `0`, `10^x` lies strictly between `1` and its neighbour on the side of `x`; from the upper
  threshold up above the largest finite binary32; below the lower one strictly between `0` and
  `2^-149`.
-/
module

public import Mathri.Exp10.F32.IN.Fn
public import Mathri.Exp10.F32.CR.Spec
public import Mathri.Exp10.Spec
import Mathri.Exp10.F32.CR.FastSpec
import Mathri.Exp10.F32.Ends
import Mathri.Exp2.F32.IN.Spec
import Mathri.Exp2.F32.Spec
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Ends32 endsW endsW_eq cpTailXFM inf32 ninf32 zero32)

set_option maxRecDepth 8000

/-! ## The lower threshold -/

theorem wLoI10_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wLoI10 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wLoI10 : Binary32) = -11758067 / 2 ^ 18 := by
  have := Mathri.F32.of_decodes (w := wLoI10) (q := -11758067 / 2 ^ 18) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Below the lower threshold, `x·log2 10 < -149`. -/
private theorem e10_loI {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoI10 : Binary32)) :
    F32.val x * (Real.log 10 / Real.log 2) < -149 := by
  rw [wLoI10_spec.2] at h
  have h1 := f32_succ18 hx (m := 11758067) (by norm_num) (by push_cast; linarith only [h])
  obtain ⟨l1, -⟩ := log2_10_lohi
  have : -(11758067 + 1 : ℝ) / 2 ^ 18 * (((ln10Lo / Mathri.Real.ln2Hi : ℚ) : ℝ)) < -149 := by
    unfold ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num
  push_cast at h1
  have hx0 : F32.val x ≤ 0 := by linarith only [h1]
  nlinarith

/-- From the lower threshold up, `x·log2 10 > -149`. -/
private theorem e10_loI' {x : Binary32}
    (h : F32.val (ExecFloat.Binary.ofNatBits wLoI10 : Binary32) ≤ F32.val x) :
    -149 < F32.val x * (Real.log 10 / Real.log 2) := by
  rw [wLoI10_spec.2] at h
  obtain ⟨-, l2⟩ := log2_10_lohi
  have hL0 : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos
  have : -149 < (-11758067 : ℝ) / 2 ^ 18 * (((ln10Hi / Mathri.Real.ln2Lo : ℚ) : ℝ)) := by
    unfold ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num
  by_cases hs : 0 ≤ F32.val x
  · nlinarith
  · push Not at hs
    nlinarith

/-! ## The body -/

/-- `10^n` for `n ≤ 10` is a binary32 value. -/
private theorem onGrid_ten_pow (n : ℕ) (h : n ≤ 10) : F32.OnGrid ((10 : ℝ) ^ n) := by
  refine ⟨5 ^ n, n, ?_, ?_, by omega⟩
  · push_cast
    rw [zpow_natCast, ← mul_pow]; norm_num
  · have : (5 : ℤ) ^ n ≤ 5 ^ 10 := pow_le_pow_right₀ (by norm_num) h
    rw [abs_of_pos (by positivity)]
    calc (5 : ℤ) ^ n ≤ 5 ^ 10 := this
      _ < 2 ^ 24 := by norm_num

/-- **The ends of the body** in the mode `m`, for `2^-27 ≤ |x|` between the thresholds, for a
kernel `K` within `6·2^-52·10^x` of `10^x`. -/
theorem e10fIn_body {K : Binary32 → Binary64} {near Ein : List (ℕ × ℕ)}
    {exact : List (ℕ × ℕ × ℕ)}
    (hker : ∀ x : Binary32, F32.Fin32 x → -150 < F32.val x * (Real.log 10 / Real.log 2) →
      F32.val x * (Real.log 10 / Real.log 2) < 129 →
      Fin64 (K x) ∧ |val (K x) - (10 : ℝ) ^ F32.val x| ≤ 6 / 2 ^ 52 * (10 : ℝ) ^ F32.val x)
    (hax : Mathri.TMD.Exp10fCell near) (hexc : e10CPExcOK Ein near exact = true)
    (hexact : e10ExactOK exact = true) (hcovE : e10ExactCover Ein = true)
    (hcovN : (near.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : F32.val (ExecFloat.Binary.ofNatBits wLoI10 : Binary32) ≤ F32.val x)
    (hhi : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32))
    (hn : 1 / 2 ^ 27 ≤ |F32.val x|) :
    F32.EnclX (cpTailXFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (K x)).1
      (cpTailXFM m Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (K x)).2.1
      ((10 : ℝ) ^ F32.val x) := by
  have hB0 := exp10_pos (F32.val x)
  have hlo1 := e10_loI' hlo
  have hhi1 := e10_hi hx hhi
  have hlo2 : -150 * Real.log 2 < F32.val x * Real.log 10 := by
    by_contra hc
    push Not at hc
    have := mul_log10_le_iff.1 hc
    linarith
  have hhi2 : F32.val x * Real.log 10 < 128 * Real.log 2 :=
    mul_log10_lt_iff.2 (by linarith)
  have hf149 : (2 : ℝ) ^ (-149 : ℤ) ≤ (10 : ℝ) ^ F32.val x := by
    rw [exp10_eq_two_rpow]; exact two_rpow_ge_m149 hlo1.le
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  unfold cpTailXFM
  cases hl : cpLook Ein (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    obtain ⟨p, hpE, hpu, hpz⟩ := F32.cpLook_some' hl
    have hp := List.all_eq_true.1 hexc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32,
        eq_comm] at this
    rw [← hpx] at hpc
    rw [← hpz]
    cases hnl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n =>
      -- listed by the axiom: the binary64 lies in the cell of `10^x`
      rw [hnl] at hpc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpc
      obtain ⟨hex, hpc⟩ := hpc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      have hc := hax x hx hlo2 hhi2 hn hex
      rw [hnl] at hc
      exact F32.tailM_enclX_cell m zf zmax hf149 z1 z2 hc.1 hc.2
    | none =>
      -- an integer `1 … 10`: the binary64 is `10^x`, a binary32
      rw [hnl] at hpc
      obtain ⟨t, ht, hte⟩ := List.any_eq_true.1 hpc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hte
      obtain ⟨h1, h2⟩ := hte
      rw [← h2]
      have h := List.all_eq_true.1 hexact t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨-, h10⟩, hxw⟩, hzw⟩ := h
      obtain ⟨-, hxv⟩ := Mathri.F32.of_decodes hxw
      obtain ⟨hzf, hzv⟩ := of_decodes hzw
      have hxe : (ExecFloat.Binary.ofNatBits t.2.1 : Binary32) = x := by
        rw [h1, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [hxe] at hxv
      push_cast at hxv hzv
      have hv : (10 : ℝ) ^ F32.val x = val (f64w t.2.2) := by
        rw [hxv, Real.rpow_natCast, hzv]
      have hmax : |val (f64w t.2.2)| ≤ (Model.posMaxFinite F32.fmt).toReal := by
        rw [hzv, F32.posMax_eq, abs_of_pos (by positivity)]
        calc (10 : ℝ) ^ t.1 ≤ 10 ^ 10 := pow_le_pow_right₀ (by norm_num) h10
          _ ≤ _ := by norm_num
      obtain ⟨hc, hcv⟩ := F32.rndM_roundAt m hzf hmax
      have hg : F32.OnGrid (val (f64w t.2.2)) := by rw [hzv]; exact onGrid_ten_pow _ h10
      have hcy : F32.val (rndM m (f64w t.2.2)) = val (f64w t.2.2) := by
        rw [hcv]; exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
      have := F32.tailM_exact m hzf hc hcv hg (by rw [hcy, sub_self, abs_zero]; positivity)
      rwa [← hv] at this
  | none =>
    -- unlisted: far from the grid, and the kernel's binary64 in the cell of `10^x`
    have hnl : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
      cases hq : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rfl
      | some n =>
        have := F32.notin_of_cover hcovN hl
        rw [Bool.eq_false_iff] at this
        exact absurd (List.contains_iff_mem.2 (List.mem_map_of_mem (f := Prod.fst)
          (mem_of_lookup hq))) this
    have hex : Mathri.TMD.exp10fExact.contains (ExecFloat.Binary.toNatBits x) = false :=
      F32.notin_of_cover hcovE hl
    obtain ⟨hyf, hyX⟩ := hker x hx (by linarith only [hlo1]) (by linarith only [hhi1])
    have hc := hax x hx hlo2 hhi2 hn hex
    rw [hnl] at hc
    obtain ⟨n, h1, h2⟩ := hc
    unfold Mathri.TMD.exp10fCellB at h1 h2
    have hb : 6 / 2 ^ 52 * (10 : ℝ) ^ F32.val x < 1 / 2 ^ 49 * (10 : ℝ) ^ F32.val x :=
      mul_lt_mul_of_pos_right (by norm_num) hB0
    have hfm : (10 : ℝ) ^ F32.val x + 1 / 2 ^ 49 * (10 : ℝ) ^ F32.val x ≤ F32.maxR := by
      have h45 : |((10 : ℝ) ^ F32.val x + 1 / 2 ^ 49 * (10 : ℝ) ^ F32.val x) -
          (2 : ℝ) ^ (F32.val x * (Real.log 10 / Real.log 2))| ≤
          1 / 2 ^ 45 * (2 : ℝ) ^ (F32.val x * (Real.log 10 / Real.log 2)) := by
        rw [← exp10_eq_two_rpow, add_sub_cancel_left, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_right (by norm_num) hB0.le
      exact (le_abs_self _).trans (e10_range45 hhi1 h45)
    refine F32.enclX2_of_margin m hyf (b := 1 / 2 ^ 49 * (10 : ℝ) ^ F32.val x) (n := n)
      (hyX.trans_lt hb) ?_ (by rw [abs_of_pos hB0]; exact hfm) (by rw [abs_of_pos hB0]; exact hf149)
      (by rw [abs_of_pos hB0]; exact h1) (by rw [abs_of_pos hB0]; exact h2)
    rw [abs_of_pos hB0]
    have : (1 : ℝ) / 2 ^ 49 ≤ 1 := by norm_num
    nlinarith

/-! ## Near zero -/

private theorem ln10_lt : Real.log 10 < 231 / 100 := by
  obtain ⟨-, l2⟩ := ln10_mem
  refine l2.trans_lt ?_
  unfold ln10Hi; push_cast; norm_num

/-- `10^x` for `|x| < 2^-27`, strictly between `1` and its neighbour on the side of `x`. -/
private theorem exp10_tiny {X : ℝ} (h : |X| < 1 / 2 ^ 27) :
    (X = 0 → (10 : ℝ) ^ X = 1) ∧
      (0 < X → 1 < (10 : ℝ) ^ X ∧ (10 : ℝ) ^ X < 1 + 2 ^ (-23 : ℤ)) ∧
      (X < 0 → 1 - 2 ^ (-24 : ℤ) < (10 : ℝ) ^ X ∧ (10 : ℝ) ^ X < 1) := by
  have hL := log10_pos
  have ht : |Real.log 10 * X| < 2 ^ (-24 : ℤ) := by
    rw [abs_mul, abs_of_pos hL]
    have e : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
    rw [e]
    have := ln10_lt
    have h0 := abs_nonneg X
    calc Real.log 10 * |X| ≤ 231 / 100 * |X| := mul_le_mul_of_nonneg_right this.le h0
      _ < 231 / 100 * (1 / 2 ^ 27) := mul_lt_mul_of_pos_left h (by norm_num)
      _ ≤ 1 / 2 ^ 24 := by norm_num
  obtain ⟨t0, tp, tn⟩ := exp_tiny_lt ht
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
  exact ⟨fun h => t0 (by rw [h, mul_zero]), fun h => tp (mul_pos hL h),
    fun h => tn (mul_neg_of_pos_of_neg hL h)⟩

/-! ## The whole function -/

/-- The fast path's inputs: `2^-27 ≤ |x|` and between the thresholds of `mathri_exp10f_in`. -/
private theorem e10fIn_fast {x : Binary32} (hx : F32.Fin32 x)
    (hf : e10FastW (ExecFloat.Binary.toNatBits x) = true) :
    1 / 2 ^ 27 ≤ |F32.val x| ∧
      F32.val (ExecFloat.Binary.ofNatBits wLoI10 : Binary32) ≤ F32.val x ∧
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) := by
  obtain ⟨hn, -, hhi⟩ := e10Fast_range hx hf
  unfold e10FastW at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  have hc2 := F32.word_cmp32 hx (c := 0x421a209b) (by norm_num)
  have hv2 : F32.wordAbs32 0x421a209b = 10100891 / 2 ^ 18 := by unfold F32.wordAbs32; norm_num
  rw [hv2] at hc2
  have a1 := (abs_lt.1 (hc2.1 hf.2)).1
  rw [wLoI10_spec.2]
  exact ⟨hn, by linarith only [a1], hhi⟩

/-- **Every finite input**: the ends enclose `10^x` strictly, in the mode `m`. -/
theorem e10fInF_enclX {K : Binary32 → Binary64} {near Ein : List (ℕ × ℕ)}
    {exact : List (ℕ × ℕ × ℕ)}
    (hker : ∀ x : Binary32, F32.Fin32 x → -150 < F32.val x * (Real.log 10 / Real.log 2) →
      F32.val x * (Real.log 10 / Real.log 2) < 129 →
      Fin64 (K x) ∧ |val (K x) - (10 : ℝ) ^ F32.val x| ≤ 6 / 2 ^ 52 * (10 : ℝ) ^ F32.val x)
    (hax : Mathri.TMD.Exp10fCell near) (hexc : e10CPExcOK Ein near exact = true)
    (hexact : e10ExactOK exact = true) (hcovE : e10ExactCover Ein = true)
    (hcovN : (near.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (e10fInF m K Ein x).1 (e10fInF m K Ein x).2.1 ((10 : ℝ) ^ F32.val x) := by
  have hw := F32.bits32_lt x
  have body := e10fIn_body hker hax hexc hexact hcovE hcovN m hx
  unfold e10fInF
  dsimp only
  by_cases hf : e10FastT (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · rw [ite_eq_left hf]
    obtain ⟨hn, hlo, hhi⟩ := e10fIn_fast hx ((e10FastT_iff hw).1 hf)
    exact body hlo hhi hn
  rw [ite_eq_right hf]
  have hc := F32.word_cmp32 hx (c := 0x32000000) (by norm_num)
  have hcv : F32.wordAbs32 0x32000000 = 1 / 2 ^ 27 := by unfold F32.wordAbs32; norm_num
  rw [hcv] at hc
  have hnear : (BitVec.ofNat 32 wCPNear10).toNat = 0x32000000 := rfl
  have hfin := e2_finlt hx
  rw [F32.word_abs_toNat _ hw] at hfin
  obtain ⟨hHf, -⟩ := wHiT_spec
  obtain ⟨hLf, -⟩ := wLoI10_spec
  rw [F32.word_abs_toNat _ hw, hnear]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32000000
  · rw [ite_eq_left hs]
    obtain ⟨t0, tp, tn⟩ := exp10_tiny (hc.1 hs)
    exact tiny_enclX hx t0 tp tn
  rw [ite_eq_right hs, ite_eq_left hfin]
  have hn : 1 / 2 ^ 27 ≤ |F32.val x| := by
    rcases Nat.lt_or_ge 0x32000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc.2.2 h').le
    · exact (hc.2.1 (by omega)).ge
  by_cases h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32)
  · rw [ite_eq_left ((F32.lt_iff hx hHf).2 h1)]
    by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoI10 : Binary32)
    · rw [ite_eq_left ((F32.lt_iff hx hLf).2 h2), endsW_eq]
      have hX := e10_loI hx h2
      obtain ⟨a, b⟩ := two_rpow_lt_m149 hX
      rw [← exp10_eq_two_rpow] at a b
      exact enclX_zero a b
    · rw [ite_eq_right (fun h' => h2 ((F32.lt_iff hx hLf).1 h'))]
      exact body (not_lt.1 h2) h1 hn
  · rw [ite_eq_right (fun h' => h1 ((F32.lt_iff hx hHf).1 h')), endsW_eq]
    refine enclX_max ?_
    rw [exp10_eq_two_rpow]
    exact max_lt_two_rpow (e10_hi_ge (not_lt.1 h1))

/-- The non-finite inputs. -/
theorem e10fInF_special (m : Mode) (K : Binary32 → Binary64) (Ein : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e10fInF m K Ein x).1 = true ∧
        ExecFloat.Binary.isNaN (e10fInF m K Ein x).2.1 = true) ∧
    e10fInF m K Ein inf32 = endsW 0x7f800000#32 0x7f800000#32 ∧
    e10fInF m K Ein ninf32 = endsW 0#32 0#32 := by
  have hnear : (BitVec.ofNat 32 wCPNear10).toNat = 0x32000000 := rfl
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hw := F32.bits32_lt x
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    have hnf : ¬ e10FastT (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := fun hf => by
      have := (e10FastT_iff hw).1 hf
      unfold e10FastW e10FastLoW at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      omega
    unfold e10fInF
    dsimp only
    rw [ite_eq_right hnf, F32.word_abs_toNat _ hw, hnear, hinf]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold e10fInF inf32; simp +decide only [ite_true, ite_false]
  · unfold e10fInF ninf32; simp +decide only [ite_true, ite_false]

/-- **`mathri_exp10f_in` in every mode**, from the accuracy of its kernel, the axiom of
`mathri_exp10f_cr` and the checks of the listed inputs `Ein`. -/
theorem e10fInFn_spec {ker : Exp [.u32, .f32] .f64} {K : Mode → Binary32 → Binary64}
    (hK : ∀ m ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K m x)
    (hker : ∀ (m : Mode) (x : Binary32), F32.Fin32 x →
      -150 < F32.val x * (Real.log 10 / Real.log 2) →
      F32.val x * (Real.log 10 / Real.log 2) < 129 →
      Fin64 (K m x) ∧ |val (K m x) - (10 : ℝ) ^ F32.val x| ≤ 6 / 2 ^ 52 * (10 : ℝ) ^ F32.val x)
    {near Ein : List (ℕ × ℕ)} {exact : List (ℕ × ℕ × ℕ)}
    (hax : Mathri.TMD.Exp10fCell near) (hexc : e10CPExcOK Ein near exact = true)
    (hexact : e10ExactOK exact = true) (hcovE : e10ExactCover Ein = true)
    (hcovN : (near.map Prod.fst).all (fun w => (Ein.map Prod.fst).contains w) = true)
    {H : ExHash} (hH : cpHashOK H Ein = true) (name : String) (m : Mode) :
    Exp10Spec32In ((e10fInFn ker Ein H name).runM m) := by
  have hrun := e10fInFn_runM m (hK m) hH name
  obtain ⟨s1, s2, s3⟩ := e10fInF_special m (K m) Ein
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hrun]; exact e10fInF_enclX (hker m) hax hexc hexact hcovE hcovN m hx
  · rw [hrun]; exact s1 x hx
  · rw [hrun, s2]; rfl
  · rw [hrun, s3]; rfl

end Mathri.Exp10
