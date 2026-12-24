/-
The fast path of the correctly rounded binary64 `lgamma`, dispatch and Ziv's test:

* `lgFastP_spec`: on a finite `x` without a pole, `1` or `2`, up to `lgammaTop`, every path's sum
  `h + l` is within `|log |Γ(x)||/2^66 + |a|/2^73` of `log |Γ(x)|`, and the width `e` of the test
  covers the error;
* `lgCrM_spec`, `lgInM_spec`: the test passes only on the correct rounding, and otherwise the
  accurate path's result stands.
-/
module

public import Mathri.Lgamma.F64.CR.Fast
public import Mathri.Lgamma.F64.CR.FastPDef
public import Mathri.Lgamma.F64.CR.Bounds
public import Mathri.F64.EndsZ
public import Mathri.F64.Directed
import Mathri.Lgamma.F64.CR.FastData
import Mathri.Lgamma.F64.Data
import Mathri.Lgamma.F64.CR.FastPTiny
import Mathri.Lgamma.F64.CR.FastPMid
import Mathri.Lgamma.F64.CR.FastPZero
import Mathri.Lgamma.F64.CR.FastPStir
import Mathri.Lgamma.F64.CR.FastPRefl
import Mathri.Lgamma.F64.Mid
import Mathri.Lgamma.F64.ZOk
import Mathri.Lgamma.F64.Lower
import Mathri.Lgamma.F64.Cert.Low
import Mathri.F64.MagExact
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq erfTab)
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The zero cells -/

/-- The fast path's cells against p0's: the same centre, a radius at least p0's and below a
quarter of the centre. -/
private theorem zz_ok : ((List.range 64).all fun i =>
    let j := F64.Data.ZI.getD i 30
    let z := zf.getD j []
    let w2 := erfTab (ZTb.getD 2 []) (BitVec.ofNat 32 i)
    decide (j ≤ 30) && bif j == 30 then decodes w2 (-1) else
      (decide (erfTab (ZTb.getD 0 []) (BitVec.ofNat 32 i) = z.getD 0 0) &&
        decodes (z.getD 0 0) (dq (z.getD 0 0)) && decide (1 / 2 ≤ |dq (z.getD 0 0)|) &&
        decide (|dq (z.getD 0 0)| ≤ 64) &&
        decodes (z.getD 1 0) (dq (z.getD 1 0)) && decide (|dq (z.getD 1 0)| ≤ 2 ^ 20) &&
        decodes (z.getD 3 0) (dq (z.getD 3 0)) && decodes w2 (dq w2) &&
        decide (dq w2 ≤ dq (z.getD 3 0)) &&
        decide (4 * dq (z.getD 3 0) < |dq (z.getD 0 0)|))) = true := by
  decide +kernel

/-- What a zero cell `j < 30` of the index `i` gives. -/
private theorem zz {i : ℕ} (hi : i < 64) (hj : F64.Data.ZI.getD i 30 < 30) :
    let z := zf.getD (F64.Data.ZI.getD i 30) []
    Fin64 (fw (z.getD 0 0)) ∧ zCo 0 (BitVec.ofNat 32 i) = fw (z.getD 0 0) ∧
      1 / 2 ≤ |val (fw (z.getD 0 0))| ∧ |val (fw (z.getD 0 0))| ≤ 64 ∧
      Fin64 (fw (z.getD 1 0)) ∧ |val (fw (z.getD 1 0))| ≤ 2 ^ 20 ∧
      Fin64 (fw (z.getD 3 0)) ∧ Fin64 (zCo 2 (BitVec.ofNat 32 i)) ∧
      val (zCo 2 (BitVec.ofNat 32 i)) ≤ val (fw (z.getD 3 0)) ∧
      4 * val (fw (z.getD 3 0)) < |val (fw (z.getD 0 0))| := by
  intro z
  have h := List.all_eq_true.1 zz_ok i (List.mem_range.2 hi)
  have hne : (F64.Data.ZI.getD i 30 == 30) = false := beq_eq_false_iff_ne.2 (by omega)
  simp only [hne, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, d0⟩, c1⟩, c2⟩, d1⟩, b1⟩, d3⟩, d2⟩, le2⟩, lt4⟩⟩ := h
  obtain ⟨f0, v0⟩ := of_decodes d0
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f2, v2⟩ := of_decodes d2
  change val (fw (z.getD 0 0)) = _ at v0
  change val (fw (z.getD 1 0)) = _ at v1
  change val (fw (z.getD 3 0)) = _ at v3
  change val (zCo 2 (BitVec.ofNat 32 i)) = _ at v2
  refine ⟨f0, ?_, ?_, ?_, f1, ?_, f3, f2, ?_, ?_⟩
  · show f64w _ = fw _
    rw [h0]; rfl
  · rw [v0]
    have := (Rat.cast_le (K := ℝ)).2 c1
    push_cast at this ⊢
    exact this
  · rw [v0]
    have := (Rat.cast_le (K := ℝ)).2 c2
    push_cast at this ⊢
    exact this
  · rw [v1]
    have := (Rat.cast_le (K := ℝ)).2 b1
    push_cast at this ⊢
    exact this
  · rw [v2, v3]
    exact (Rat.cast_le (K := ℝ)).2 le2
  · rw [v0, v3]
    have := (Rat.cast_lt (K := ℝ)).2 lt4
    push_cast at this
    exact this

private theorem zz_le {i : ℕ} (hi : i < 64) : F64.Data.ZI.getD i 30 ≤ 30 := by
  have h := List.all_eq_true.1 zz_ok i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem zz_none {i : ℕ} (hi : i < 64) (hj : F64.Data.ZI.getD i 30 = 30) :
    val (zCo 2 (BitVec.ofNat 32 i)) = -1 := by
  have h := List.all_eq_true.1 zz_ok i (List.mem_range.2 hi)
  have e : (F64.Data.ZI.getD i 30 == 30) = true := beq_iff_eq.2 hj
  simp only [e, Bool.cond_true, Bool.and_eq_true] at h
  have v := (of_decodes h.2).2
  push_cast at v
  exact v

/-- A test `|RN(x - c)| ≤ R` with `R` small against `c` bounds `|x - c|` itself. -/
private theorem hit {x c : Binary64} (fx : Fin64 x) (fc : Fin64 c) (fd : Fin64 (x - c)) {R : ℝ}
    (hc : 1 / 2 ≤ |val c|) (hR : 4 * R < |val c|) (h : |val (x - c)| ≤ R) :
    |val x - val c| ≤ R := by
  have hd := sub_val fd
  rw [hd] at h
  -- `x` is within half of `c`
  have half : |val x - val c| ≤ |val c| / 2 := by
    by_contra big
    have e := roundAt_err (val x - val c)
    have big' := not_le.1 big
    generalize val x - val c = z at e h big'
    have a1 := abs_sub_abs_le_abs_sub z (Model.roundAt fmt z)
    rw [abs_sub_comm z (Model.roundAt fmt z)] at a1
    have uu : u ≤ 1 / 8 := by unfold u; norm_num
    have ee : η ≤ 1 / 100 := by
      unfold η
      rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ 7)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have m := mul_le_mul_of_nonneg_right uu (abs_nonneg z)
    generalize Model.roundAt fmt z = r at e h a1
    have k := a1.trans e
    have k3 : |z| - |r| ≤ 1 / 8 * |z| + 1 / 100 := k.trans (add_le_add m ee)
    have k2 : 7 / 8 * |z| - 1 / 100 ≤ R := by linarith only [k3, h]
    linarith only [k2, hR, hc, big']
  have mul : 0 < val x * val c ∧ |val x| ≤ 2 * |val c| ∧ |val c| ≤ 2 * |val x| := by
    have a := abs_le.1 half
    rcases abs_cases (val c) with ⟨e, hs⟩ | ⟨e, hs⟩
    · have c1 : 0 < val c := by linarith only [e, hc]
      have x1 : 0 < val x := by linarith only [a.1, e, c1]
      rw [abs_of_pos x1, e]
      exact ⟨mul_pos x1 c1, by linarith only [a.2, e, c1], by linarith only [a.1, e, c1]⟩
    · have x1 : val x < 0 := by linarith only [a.2, e, hs]
      rw [abs_of_neg x1, e]
      exact ⟨mul_pos_of_neg_of_neg x1 hs, by linarith only [a.1, e, hs],
        by linarith only [a.2, e, hs]⟩
  rwa [sterbenz_of_mul_pos (onGrid_val fx) (onGrid_val fc) mul.1 mul.2.1 mul.2.2] at h

/-! ## The dispatch -/

/-- What the path's sum `p.1` and width `p.2` satisfy for the value `L`. -/
def FastOK (p : (Binary64 × Binary64) × Binary64) (L : ℝ) : Prop :=
  Fin64 p.1.1 ∧ Fin64 p.1.2 ∧ ∃ a : ℝ, |a| ≤ 2 ^ 20 ∧
    |val p.1.1 + val p.1.2 - L| ≤ |L| / 2 ^ 66 + |a| / 2 ^ 73 ∧
    (1 / 2 ^ 900 ≤ |val p.1.1| → Fin64 p.2 ∧
      3 / 2 * (|val p.1.1| / 2 ^ 66 + |a| / 2 ^ 73) ≤ val p.2 ∧ val p.2 ≤ 2 ^ 960)

private theorem abs_top {h : Binary64} (fh : Fin64 h) : |val h| / 2 ^ 65 ≤ 2 ^ 959 := by
  have h1 := abs_val_le_fmax fh
  refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
  rw [fmax, show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast]
  rw [div_le_iff₀ (by positivity), ← pow_add]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (9007199254740991 : ℝ) ≤ 2 ^ 53 by norm_num) (by positivity)) ?_
  rw [← pow_add]

private theorem ok_ew {r : Binary64 × Binary64} {L : ℝ} (f1 : Fin64 r.1) (f2 : Fin64 r.2)
    (h : |val r.1 + val r.2 - L| ≤ |L| / 2 ^ 66) : FastOK (r, lgEW r.1) L := by
  refine ⟨f1, f2, 0, by norm_num, ?_, fun h0 => ?_⟩
  · rw [abs_zero, zero_div, add_zero]; exact h
  obtain ⟨fe, ve⟩ := lgEW_spec f1 h0
  refine ⟨fe, ?_, ?_⟩
  · rw [abs_zero, zero_div, add_zero, ← ve]
    have : (0 : ℝ) ≤ |val r.1| := abs_nonneg _
    linarith only [this]
  · rw [← ve]
    exact (abs_top f1).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem ok_ewz {r : Binary64 × Binary64} {L : ℝ} {a : Binary64} (f1 : Fin64 r.1)
    (f2 : Fin64 r.2) (fa : Fin64 a) (ha : |val a| ≤ 2 ^ 20)
    (h : |val r.1 + val r.2 - L| ≤ |L| / 2 ^ 66 + |val a| / 2 ^ 73) :
    FastOK (r, lgEWZ r.1 a) L := by
  refine ⟨f1, f2, val a, ha, h, fun h0 => ?_⟩
  have d1 : decodes 0x3be0000000000000 (1 / 2 ^ 65) = true := by decide +kernel
  have d2 : decodes 0x3b70000000000000 (1 / 2 ^ 72) = true := by decide +kernel
  obtain ⟨fE, vE⟩ := of_decodes d1
  obtain ⟨fZ, vZ⟩ := of_decodes d2
  change Fin64 lgE at fE
  change val lgE = _ at vE
  change Fin64 lgEZ at fZ
  change val lgEZ = _ at vZ
  push_cast at vE vZ
  obtain ⟨fe, ve⟩ := lgEW_spec f1 h0
  unfold lgEW at fe ve
  have big : ∀ q : ℝ, |q| ≤ 2 ^ 960 → |q| ≤ 2 ^ (1023 : ℤ) := fun q hq => by
    refine hq.trans ?_
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have va := val_abs fa
  have q0 : val (ExecFloat.Binary.abs a) * val lgEZ = |val a| / 2 ^ 72 := by rw [va, vZ]; ring
  have qb : |val a| / 2 ^ 72 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact ha.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have small : (1 : ℝ) ≤ 2 ^ 960 := one_le_pow₀ (by norm_num)
  have fq : Fin64 (ExecFloat.Binary.abs a * lgEZ) := mul_fin (abs_fin fa) fZ (big _ (by
    rw [q0, abs_of_nonneg (by positivity)]; exact qb.trans small))
  have vq : val (ExecFloat.Binary.abs a * lgEZ) = Model.roundAt fmt (|val a| / 2 ^ 72) := by
    rw [mul_val fq, q0]
  set p := val (ExecFloat.Binary.abs r.1 * lgE) with hp
  set q := val (ExecFloat.Binary.abs a * lgEZ) with hq
  have pv : p = |val r.1| / 2 ^ 65 := ve.symm
  have pt : p ≤ 2 ^ 959 := pv ▸ abs_top f1
  have p0 : 1 / 2 ^ 965 ≤ p := by
    rw [pv]
    refine le_trans ?_ (div_le_div_of_nonneg_right h0 (by positivity))
    rw [div_div, ← pow_add]
  have eq := roundAt_err (|val a| / 2 ^ 72)
  rw [← vq, abs_of_nonneg (show (0 : ℝ) ≤ |val a| / 2 ^ 72 by positivity)] at eq
  have q1 : 0 ≤ q := by
    rw [vq]
    have := Model.roundAt_mono fmt (mode := .nearest)
      (show (0 : ℝ) ≤ |val a| / 2 ^ 72 by positivity)
    rwa [Model.roundAt_zero] at this
  have q2 : q ≤ 2 := by
    have := (abs_le.1 eq).2
    have uu : u ≤ 1 / 2 := by unfold u; norm_num
    have ee : η ≤ 1 / 2 := by unfold η; norm_num
    have m := mul_le_mul uu qb (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [this, m, ee, qb]
  have s0 : 0 ≤ p + q := by
    have : (0 : ℝ) ≤ 1 / 2 ^ 965 := by positivity
    linarith only [this, p0, q1]
  have two : (2 : ℝ) ^ 960 = 2 * 2 ^ 959 := by rw [← pow_succ']
  have two' : (2 : ℝ) ≤ 2 ^ 959 := le_self_pow₀ (by norm_num) (by norm_num)
  have st : p + q ≤ 2 ^ 960 := by linarith only [pt, q2, two, two']
  have fs : Fin64 (ExecFloat.Binary.abs r.1 * lgE + ExecFloat.Binary.abs a * lgEZ) :=
    add_fin fe fq (big _ (by rw [← hp, ← hq, abs_of_nonneg s0]; exact st))
  have vs : val (ExecFloat.Binary.abs r.1 * lgE + ExecFloat.Binary.abs a * lgEZ) =
      Model.roundAt fmt (p + q) := by rw [add_val fs]
  refine ⟨fs, ?_, ?_⟩
  · show _ ≤ val (ExecFloat.Binary.abs r.1 * lgE + ExecFloat.Binary.abs a * lgEZ)
    rw [vs]
    have es := (abs_le.1 (roundAt_err (p + q))).1
    rw [abs_of_nonneg s0] at es
    have uu : u ≤ 1 / 8 := by unfold u; norm_num
    have ee : η ≤ 1 / 2 ^ 1000 := by
      unfold η
      rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have tiny : (8 : ℝ) * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 965 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have m1 := mul_le_mul_of_nonneg_right uu s0
    have m2 := (abs_le.1 eq).1
    have m3 : u * (|val a| / 2 ^ 72) ≤ 1 / 8 * (|val a| / 2 ^ 72) :=
      mul_le_mul_of_nonneg_right uu (by positivity)
    have h66 : |val r.1| / 2 ^ 66 = p / 2 := by rw [pv]; ring
    have h73 : |val a| / 2 ^ 73 = (|val a| / 2 ^ 72) / 2 := by ring
    rw [h66, h73]
    have b0 : (0 : ℝ) ≤ |val a| / 2 ^ 72 := by positivity
    set b : ℝ := |val a| / 2 ^ 72 with hb
    set R : ℝ := Model.roundAt fmt (p + q) with hR
    clear_value p q b R
    generalize u = U at es m1 m2 m3 uu
    generalize η = H at es m2 ee ⊢
    have k1 : 7 / 8 * (p + q) - H ≤ R := by linarith only [es, m1]
    have k2 : 7 / 8 * b - H ≤ q := by linarith only [m2, m3]
    have k3 : 2 * H ≤ 1 / 8 * p := by linarith only [ee, tiny, p0]
    have p00 : 0 ≤ p := le_trans (by positivity) p0
    linarith only [k1, k2, k3, b0, p00]
  · show val (ExecFloat.Binary.abs r.1 * lgE + ExecFloat.Binary.abs a * lgEZ) ≤ _
    rw [vs]
    have g : OnGrid ((2 : ℝ) ^ 960) := by
      have := onGrid_of_int_le 1 960 (by norm_num) (by norm_num)
      simpa using this
    have := Model.roundAt_mono fmt (mode := .nearest) st
    rwa [roundAt_of_onGrid g] at this

private theorem lt_word {x : Binary64} (fx : Fin64 x) {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    (fw w < x ↔ (q : ℝ) < val x) ∧ (x < fw w ↔ val x < q) := by
  obtain ⟨f, v⟩ := of_decodes h
  change Fin64 (fw w) at f
  change val (fw w) = _ at v
  exact ⟨by rw [lt_iff f fx, v], by rw [lt_iff fx f, v]⟩

/-- **The fast path** on a finite `x` that is no special value. -/
theorem lgFastP_spec (nf : Bool) {x : Binary64} (fx : Fin64 x)
    (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) (_ : val x ≠ 1) (_ : val x ≠ 2)
    (ht : val x ≤ Mathri.TMD.lgammaTop) : FastOK (lgFastP nf x) (lgam (val x)) := by
  have x0 : val x ≠ 0 := by simpa using hreg 0
  have dt : decodes 0x3c70000000000000 (1 / 2 ^ 56) = true := by decide +kernel
  have dn : decodes 0xc031800000000000 (-35 / 2) = true := by decide +kernel
  have dm : decodes 0x4021000000000000 (17 / 2) = true := by decide +kernel
  have tiny : decide (ExecFloat.Binary.abs x < fw 0x3c70000000000000) =
      decide (|val x| < 1 / 2 ^ 56) := by
    rw [decide_eq_decide, (lt_word (abs_fin fx) dt).2, val_abs fx]
    push_cast; rfl
  have e56 : (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 := by norm_num
  unfold lgFastP
  rw [tiny]
  by_cases c1 : |val x| < 1 / 2 ^ 56
  · rw [ite_eq_left (decide_eq_true c1)]
    obtain ⟨g1, g2, g3⟩ := lgFastTiny_spec nf fx x0 (e56 ▸ c1)
    exact ok_ew g1 g2 g3
  rw [ite_eq_right (by rwa [decide_eq_true_eq])]
  have big : 1 / 2 ^ 56 ≤ |val x| := not_lt.1 c1
  have neg : decide (fw 0xc031800000000000 < x) = decide (-35 / 2 < val x) := by
    rw [decide_eq_decide, (lt_word fx dn).1]; push_cast; rfl
  rw [neg]
  by_cases c2 : -35 / 2 < val x
  swap
  · rw [ite_eq_right (by rwa [decide_eq_true_eq])]
    obtain ⟨g1, g2, g3⟩ := lgFastRefl_spec nf fx (not_lt.1 c2) hreg
    exact ok_ew g1 g2 g3
  rw [ite_eq_left (decide_eq_true c2)]
  have mid : decide (x < fw 0x4021000000000000) = decide (val x < 17 / 2) := by
    rw [decide_eq_decide, (lt_word fx dm).2]; push_cast; rfl
  rw [mid]
  by_cases c3 : val x < 17 / 2
  swap
  · rw [ite_eq_right (by rwa [decide_eq_true_eq])]
    obtain ⟨g1, g2, g3⟩ := lgFastStir_spec nf fx (not_lt.1 c3) ht
    exact ok_ew g1 g2 g3
  rw [ite_eq_left (decide_eq_true c3)]
  -- the index of the zero cell
  have hxb : |val x| ≤ 2 ^ 51 := by
    rw [abs_le]
    have : (18 : ℝ) ≤ 2 ^ 51 := by norm_num
    constructor <;> linarith only [c2, c3, this]
  have hx64 : |val x| ≤ 64 := by rw [abs_le]; constructor <;> linarith only [c2, c3]
  obtain ⟨n, hn, fs, vs, fr, vr⟩ := Mathri.Tgamma.tg_rint fx hxb
  have hn' := abs_le.1 hn
  have hn1 : -17 ≤ n := by
    have : (-18 : ℝ) < n := by linarith only [c2, hn'.2]
    have : (-18 : ℤ) < n := by exact_mod_cast this
    omega
  have hn2 : n ≤ 8 := by
    have : (n : ℝ) < 9 := by linarith only [c3, hn'.1]
    have : n < 9 := by exact_mod_cast this
    omega
  set i := zIdx (val x) n with hid
  have hi : i < 64 := by rw [hid]; unfold zIdx; split_ifs <;> omega
  have hz : lgZCell x = zf.getD (F64.Data.ZI.getD i 30) [] := by
    have em : fw 0x4338000000000000 = f64w Mathri.Tgamma.wMagic := rfl
    have idx : lgZI (x + fw 0x4338000000000000)
        (decide (x < x + fw 0x4338000000000000 - fw 0x4338000000000000)) =
        BitVec.ofNat 32 i := by
      rw [em, show lgZI = lgZIdx from ?_, lgZIdx_eq fs vs hn1 hn2, hid]
      swap
      · funext s neg
        have e : BitVec.setWidth 32 (bits64 s) =
            BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s) := by
          apply BitVec.eq_of_toNat_eq
          rw [show bits64 s = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) from rfl]
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          exact Nat.mod_mod_of_dvd _ (by norm_num)
        unfold lgZI lgZIdx
        rw [e]
      unfold zIdx
      have : decide (x < x + f64w Mathri.Tgamma.wMagic - f64w Mathri.Tgamma.wMagic) =
          decide (val x < n) := by rw [decide_eq_decide, lt_iff fx fr, vr]
      rw [this]
      by_cases h : val x < n <;> simp [h]
    unfold lgZCell
    dsimp only
    rw [idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt hi]
  rw [hz]
  -- the miss: the mid path, `|log |Γ|| ≥ 1/64`
  have far : (∀ h : ¬ |val (x - zCo 0 (BitVec.ofNat 32 i))| ≤
      val (zCo 2 (BitVec.ofNat 32 i)), FastOK
        (lgFastMid nf x, lgEW (lgFastMid nf x).1) (lgam (val x))) := by
    intro h
    have hmiss := zMiss fx hx64 hn hn1 hn2 h
    have eT : (zT : ℝ) = 1 / 64 := by unfold zT; norm_num
    have hlow : 1 / 64 ≤ |lgam (val x)| := by
      rw [← eT]
      rcases lt_or_ge (-16) (val x) with h16 | h16
      · exact lower_real F64.Cert.Low.ok h16 (by linarith only [c3])
          (fun m => hreg m) hmiss
      · have h16' : val x < -16 := lt_of_le_of_ne h16 (hreg 16)
        obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fx) 4 (by
          rw [abs_of_neg (by linarith only [h16'])]; norm_num; linarith only [h16'])
        exact lower_grid (N := N) (by rw [hN]; norm_num) c2 h16' (by
          intro e; exact hreg 17 (by rw [e]; norm_num))
    obtain ⟨g1, g2, g3⟩ := lgFastMid_spec nf fx c2 c3 (e56.symm ▸ big) hreg hlow
    exact ok_ew g1 g2 g3
  have gd : ∀ c : Binary64, Fin64 c → |val c| ≤ 64 → Fin64 (x - c) := fun c fc hc =>
    sub_fin fx fc (by
      have a := abs_sub (val x) (val c)
      have b : (128 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [a, b, hc, hx64])
  by_cases hj : F64.Data.ZI.getD i 30 < 30
  swap
  · have j30 : F64.Data.ZI.getD i 30 = 30 := le_antisymm (zz_le hi) (not_lt.1 hj)
    have ez : zf.getD (F64.Data.ZI.getD i 30) [] = [] := by rw [j30]; rfl
    rw [ez]
    have d0 : decodes 0 0 = true := by decide +kernel
    obtain ⟨f0, v0⟩ := of_decodes d0
    change Fin64 (fw 0) at f0
    change val (fw 0) = _ at v0
    push_cast at v0
    have fd := gd (fw 0) f0 (by rw [v0]; norm_num)
    have t : fw (([] : List ℕ).getD 3 0) <
        ExecFloat.Binary.abs (x - fw (([] : List ℕ).getD 0 0)) := by
      show fw 0 < ExecFloat.Binary.abs (x - fw 0)
      rw [lt_iff f0 (abs_fin fd), v0, val_abs fd, sub_val fd, v0, sub_zero,
        roundAt_of_onGrid (onGrid_val fx)]
      exact abs_pos.2 x0
    rw [ite_eq_left (decide_eq_true t)]
    refine far ?_
    have h30 := zz_none hi j30
    intro h
    rw [h30] at h
    linarith only [h, abs_nonneg (val (x - zCo 0 (BitVec.ofNat 32 i)))]
  obtain ⟨f0, e0, clo, c64, f1, b1, f3, f2, le2, lt4⟩ := zz hi hj
  set z := zf.getD (F64.Data.ZI.getD i 30) [] with hzd
  have fd := gd _ f0 c64
  have test : (fw (z.getD 3 0) < ExecFloat.Binary.abs (x - fw (z.getD 0 0))) ↔
      val (fw (z.getD 3 0)) < |val (x - fw (z.getD 0 0))| := by
    rw [lt_iff f3 (abs_fin fd), val_abs fd]
  by_cases t : fw (z.getD 3 0) < ExecFloat.Binary.abs (x - fw (z.getD 0 0))
  · rw [ite_eq_left (decide_eq_true t)]
    refine far ?_
    rw [e0]
    intro h
    linarith only [h, le2, test.1 t]
  · rw [ite_eq_right (by rwa [decide_eq_true_eq])]
    have h := hit fx f0 fd clo lt4 (not_lt.1 fun c => t (test.2 c))
    have jl : F64.Data.ZI.getD i 30 < zf.length := hj
    obtain ⟨g1, g2, g3⟩ := lgFZero_spec nf jl fx h
    rw [← hzd] at g1 g2 g3
    exact ok_ewz g1 g2 f1 b1 g3

/-! ## Ziv's test -/

private theorem fmax_eq : Mathri.F64.max64 = fmax := by
  rw [Mathri.F64.max64_def, fmax, show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast,
    show (9007199254740991 : ℝ) = 2 ^ 53 - 1 by norm_num, sub_mul, one_mul, ← pow_add]

/-- **`_cr`**: the sum of Ziv's test is `log |Γ(x)|` rounded to nearest. -/
theorem lgCrM_spec (nf : Bool) {x a : Binary64} (fx : Fin64 x)
    (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) (h1 : val x ≠ 1) (h2 : val x ≠ 2)
    (ht : val x ≤ Mathri.TMD.lgammaTop)
    (ha : Fin64 a ∧ val a = Model.roundAt fmt (lgam (val x))) :
    Fin64 (lgCrM nf x a) ∧ val (lgCrM nf x a) = Model.roundAt fmt (lgam (val x)) := by
  unfold lgCrM
  dsimp only
  have ok := lgFastP_spec nf fx hreg h1 h2 ht
  set p := lgFastP nf x
  split_ifs with hz
  swap
  · exact ha
  obtain ⟨fh, fl, c, -, hv, he⟩ := ok
  have h0 : 1 / 2 ^ 900 ≤ |val p.1.1| := by
    unfold lgZiv at hz
    rw [Bool.and_eq_true] at hz
    exact (lgOK_spec fh fl hz.1).1
  obtain ⟨fe, e1, e2⟩ := he h0
  refine lgZiv_spec fh fl fe hv (fun _ => e1) e2 ?_ hz
  rw [← fmax_eq]
  exact (lg_lt_max fx hreg ht).le

/-- **`_in`**: the ends of the fast path's test enclose `log |Γ(x)|`. -/
theorem lgInM_spec (nf : Bool) {x : Binary64} {a : Binary64 × Binary64} (fx : Fin64 x)
    (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) (h1 : val x ≠ 1) (h2 : val x ≠ 2)
    (ht : val x ≤ Mathri.TMD.lgammaTop) (ha : EnclX a.1 a.2 (lgam (val x))) :
    EnclX (lgInM nf x a).1 (lgInM nf x a).2 (lgam (val x)) := by
  unfold lgInM
  dsimp only
  have ok := lgFastP_spec nf fx hreg h1 h2 ht
  set p := lgFastP nf x
  split_ifs with hz
  swap
  · exact ha
  obtain ⟨fh, fl, c, hc, hv, he⟩ := ok
  have hk : lgOK p.1.1 p.1.2 = true := by
    unfold lgNear at hz
    rw [Bool.and_eq_true] at hz
    exact hz.1
  obtain ⟨h0, Ll⟩ := lgOK_spec fh fl hk
  obtain ⟨fe, e1, e2⟩ := he h0
  have vtop : |val p.1.1 + val p.1.2| ≤ fmax := by
    rw [← fmax_eq]
    have top := lg_le_top fx hreg ht
    have a1 := abs_sub_abs_le_abs_sub (val p.1.1 + val p.1.2) (lgam (val x))
    have m1 : |lgam (val x)| ≤ 2 ^ 1024 := by
      refine top.trans ?_
      rw [Mathri.F64.max64_def]
      exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
    have m2 : |lgam (val x)| / 2 ^ 66 ≤ 2 ^ 958 := by
      rw [div_le_iff₀ (by positivity), ← pow_add]; exact m1
    have m3 : |c| / 2 ^ 73 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hc.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have m4 : (1 : ℝ) + 2 ^ 958 ≤ 2 ^ 961 := by
      have a : (1 : ℝ) ≤ 2 ^ 958 := one_le_pow₀ (by norm_num)
      have b : (2 : ℝ) ^ 961 = 8 * 2 ^ 958 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
      linarith only [a, b]
    linarith only [top, a1, hv, m2, m3, m4]
  obtain ⟨fy, hy0, hn, hv', se⟩ := lgNear_spec fh fl fe hv (fun _ => e1) vtop hz
  exact enclX_ends (endsOK_of_near fy hy0 hn hv' se)

end Mathri.Lgamma
