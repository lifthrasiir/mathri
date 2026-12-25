/-
`y·π/5760` as a double-double without FMA, for the binary64 `sind`, `cosd` and `tand`
(`Mathri.Special.Deg.dhnDD`), as `Mathri.Pi.ppnDD` computes `t·π/128`, with `Q1 + Q2 ≈ π/5760`:

    p  = hi(Q1, 27)·hi(y, 26)                                   exact
    l  = (hi(Q1, 27)·(y - hi(y, 26)) + (Q1 - hi(Q1, 27))·y) + y·Q2
    rh = p + l,  rl = (p - rh) + l                              Fast2Sum, exact

`rh + rl = p + l` is `y·π/5760` within `2^-71` relative (`dhnDD_ok`): enough for the kernels without
FMA, which ask `2^-69`.
-/
module

public import Mathri.Special.Deg.F64.Spec
public import Mathri.F64.Split
public import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.Pi Mathri.Sin Mathri.F64 Mathri.NoFma FloatLib.Floats Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `y·π/5760` as a double-double without FMA. -/
def dhnDD (t : Binary64) : Binary64 × Binary64 :=
  let P1 : Binary64 := ExecFloat.Binary.ofNatBits wQ1
  let p := hi P1 27 * hi t 26
  let l := (hi P1 27 * (t - hi t 26) + (P1 - hi P1 27) * t) + t * ExecFloat.Binary.ofNatBits wQ2
  let rh := p + l
  (rh, (p - rh) + l)

/-- The error of `p + l`, on real numbers: each hypothesis is one step. -/
private theorem dhn_real {T p pe q l : ℝ}
    (ep : |5030569068109113 / 2 ^ 63 * T - p| ≤ 1 / 2 ^ 23 * (5030569068109113 / 2 ^ 63 * |T|))
    (epe : |pe - (5030569068109113 / 2 ^ 63 * T - p)| ≤
      1 / 2 ^ 73 * (5030569068109113 / 2 ^ 63 * |T|) + 1 / 2 ^ 190)
    (eq : |q - T * (6124111169180305 / 2 ^ 119)| ≤
      1 / 9007199254740992 * (|T| * (6124111169180305 / 2 ^ 119)) + 1 / 2 ^ 200)
    (el : |l - (pe + q)| ≤ 1 / 9007199254740992 * |pe + q| + 1 / 2 ^ 200) :
    |p + l - T * (5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119)| ≤
        1 / 2 ^ 72 * (5030569068109113 / 2 ^ 63 * |T|) + 1 / 2 ^ 188 ∧
      |l| ≤ 1 / 2 ^ 22 * (5030569068109113 / 2 ^ 63 * |T|) + 1 / 2 ^ 188 := by
  have hX := abs_nonneg T
  have hpe : |pe| ≤ |pe - (5030569068109113 / 2 ^ 63 * T - p)| +
      |5030569068109113 / 2 ^ 63 * T - p| := by
    have := abs_add_le (pe - (5030569068109113 / 2 ^ 63 * T - p)) (5030569068109113 / 2 ^ 63 * T - p)
    rwa [sub_add_cancel] at this
  have hq : |q| ≤ |q - T * (6124111169180305 / 2 ^ 119)| + |T| * (6124111169180305 / 2 ^ 119) := by
    have := abs_add_le (q - T * (6124111169180305 / 2 ^ 119)) (T * (6124111169180305 / 2 ^ 119))
    rwa [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6124111169180305 / 2 ^ 119)]
      at this
  have hs := abs_add_le pe q
  constructor
  · have e : p + l - T * (5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119) =
        (pe - (5030569068109113 / 2 ^ 63 * T - p)) + (q - T * (6124111169180305 / 2 ^ 119)) +
          (l - (pe + q)) := by ring
    rw [e]
    have h1 := abs_add_le ((pe - (5030569068109113 / 2 ^ 63 * T - p)) +
      (q - T * (6124111169180305 / 2 ^ 119))) (l - (pe + q))
    have h2 := abs_add_le (pe - (5030569068109113 / 2 ^ 63 * T - p))
      (q - T * (6124111169180305 / 2 ^ 119))
    linarith only [h1, h2, ep, epe, eq, el, hpe, hq, hs, hX]
  · have := abs_add_le (l - (pe + q)) (pe + q)
    rw [sub_add_cancel] at this
    linarith only [this, ep, epe, eq, el, hpe, hq, hs, hX]

/-- `y·π/5760 = 0` exactly at `y = 0`. -/
private theorem dhnDD_zero {t : Binary64} (ht : Fin64 t) (h0 : val t = 0) :
    Fin64 (dhnDD t).1 ∧ Fin64 (dhnDD t).2 ∧ val (dhnDD t).1 = 0 ∧ val (dhnDD t).2 = 0 := by
  obtain ⟨-, -, ⟨hP1f, hP1v⟩, ⟨hP2f, hP2v⟩, -⟩ := dhConsts
  push_cast at hP1v hP2v
  simp only [dhnDD]
  set P1 : Binary64 := ExecFloat.Binary.ofNatBits wQ1
  set P2 : Binary64 := ExecFloat.Binary.ofNatBits wQ2
  have z : ∀ v : ℝ, |v| ≤ 0 → |v| ≤ 2 ^ (1023 : ℤ) := fun v h => h.trans (by positivity)
  obtain ⟨fht, -, -, -, hht⟩ := hi_spec ht (Or.inl h0) 26 ⟨by norm_num, by norm_num⟩
  rw [h0, abs_zero] at hht
  have vht : val (hi t 26) = 0 := abs_nonpos_iff.1 hht
  obtain ⟨fh1, -, -, hh1, -⟩ := hi_spec hP1f (Or.inr (by rw [hP1v]; norm_num)) 27
    ⟨by norm_num, by norm_num⟩
  have fd : Fin64 (t - hi t 26) := sub_fin ht fht (z _ (by rw [h0, vht]; simp))
  have vd : val (t - hi t 26) = 0 := by rw [sub_val fd, h0, vht, sub_zero, Model.roundAt_zero]
  have fA : Fin64 (hi P1 27 * (t - hi t 26)) := mul_fin fh1 fd (z _ (by rw [vd]; simp))
  have vA : val (hi P1 27 * (t - hi t 26)) = 0 := by rw [mul_val fA, vd, mul_zero, Model.roundAt_zero]
  have fs : Fin64 (P1 - hi P1 27) := sub_fin hP1f fh1 (by
    rw [hP1v] at hh1 ⊢; rw [show ((27 : ℕ) : ℤ) - 52 = -25 by norm_num] at hh1
    exact fin_le (hh1.trans (by norm_num)))
  have fB : Fin64 ((P1 - hi P1 27) * t) := mul_fin fs ht (z _ (by rw [h0]; simp))
  have vB : val ((P1 - hi P1 27) * t) = 0 := by rw [mul_val fB, h0, mul_zero, Model.roundAt_zero]
  have fpe : Fin64 (hi P1 27 * (t - hi t 26) + (P1 - hi P1 27) * t) :=
    add_fin fA fB (z _ (by rw [vA, vB]; simp))
  have vpe : val (hi P1 27 * (t - hi t 26) + (P1 - hi P1 27) * t) = 0 := by
    rw [add_val fpe, vA, vB, add_zero, Model.roundAt_zero]
  have fq : Fin64 (t * P2) := mul_fin ht hP2f (z _ (by rw [h0]; simp))
  have vq : val (t * P2) = 0 := by rw [mul_val fq, h0, zero_mul, Model.roundAt_zero]
  set l := hi P1 27 * (t - hi t 26) + (P1 - hi P1 27) * t + t * P2
  have fl : Fin64 l := add_fin fpe fq (z _ (by rw [vpe, vq]; simp))
  have vl : val l = 0 := by rw [add_val fl, vpe, vq, add_zero, Model.roundAt_zero]
  have fp : Fin64 (hi P1 27 * hi t 26) := mul_fin fh1 fht (z _ (by rw [vht]; simp))
  have vp : val (hi P1 27 * hi t 26) = 0 := by rw [mul_val fp, vht, mul_zero, Model.roundAt_zero]
  set p := hi P1 27 * hi t 26
  have frh : Fin64 (p + l) := add_fin fp fl (z _ (by rw [vp, vl]; simp))
  have vrh : val (p + l) = 0 := by rw [add_val frh, vp, vl, add_zero, Model.roundAt_zero]
  have fpr : Fin64 (p - (p + l)) := sub_fin fp frh (z _ (by rw [vp, vrh]; simp))
  have vpr : val (p - (p + l)) = 0 := by rw [sub_val fpr, vp, vrh, sub_zero, Model.roundAt_zero]
  have frl : Fin64 (p - (p + l) + l) := add_fin fpr fl (z _ (by rw [vpr, vl]; simp))
  have vrl : val (p - (p + l) + l) = 0 := by
    rw [add_val frl, vpr, vl, add_zero, Model.roundAt_zero]
  exact ⟨frh, frl, vrh, vrl⟩

set_option maxHeartbeats 1000000 in
/-- **The double-double without FMA is `y·π/5760` to `2^-71` relative**, with the
bounds the kernels ask, for `|y| ≤ 45(1/2 + 2^-20)` a multiple of `2^-107`. -/
private theorem dhnDD_spec {t : Binary64} (ht : Fin64 t) (htb : |val t| ≤ 45 * (1 / 2 + 1 / 2 ^ 20))
    (hz : ∃ z : ℤ, val t = z / 2 ^ 107) :
    Fin64 (dhnDD t).1 ∧ Fin64 (dhnDD t).2 ∧ |val (dhnDD t).1| ≤ 1 / 80 ∧
      |val (dhnDD t).2| ≤ 1 / 2 ^ 51 * |val (dhnDD t).1| + 1 / 2 ^ 76 ∧
      (val (dhnDD t).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dhnDD t).1|) ∧
      |val (dhnDD t).1 + val (dhnDD t).2 - val t * (Real.pi / 5760)| ≤
        1 / 2 ^ 71 * |val t * (Real.pi / 5760)| + 1 / 2 ^ 180 := by
  have hT0 : val t = 0 ∨ 1 / 2 ^ 107 ≤ |val t| := by
    obtain ⟨z, hz⟩ := hz
    rcases eq_or_ne z 0 with rfl | hz0
    · left; rw [hz]; simp
    · right
      have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      rw [hz, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 107)]
      linarith only [this]
  rcases hT0 with h0 | hX
  · obtain ⟨f1, f2, v1, v2⟩ := dhnDD_zero ht h0
    refine ⟨f1, f2, ?_, ?_, Or.inl v1, ?_⟩ <;> rw [v1] <;> try rw [v2]
    · norm_num
    · norm_num
    · rw [h0]; norm_num
  obtain ⟨-, -, ⟨hP1f, hP1v⟩, ⟨hP2f, hP2v⟩, -⟩ := dhConsts
  push_cast at hP1v hP2v
  simp only [dhnDD]
  set P1 : Binary64 := ExecFloat.Binary.ofNatBits wQ1
  set P2 : Binary64 := ExecFloat.Binary.ofNatBits wQ2
  have hP1a : |val P1| = 5030569068109113 / 2 ^ 63 := by rw [hP1v]; norm_num
  obtain ⟨fp, fpe, ep, epe⟩ := nf_prod2 hP1f ht (by rw [hP1a]; norm_num) (by rw [hP1a]; norm_num)
    (Or.inr ((by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 107).trans hX)) (htb.trans (by norm_num))
  rw [hP1a, hP1v] at ep epe
  set p := hi P1 27 * hi t 26 with hpd
  set pe := hi P1 27 * (t - hi t 26) + (P1 - hi P1 27) * t with hped
  have hXa := abs_nonneg (val t)
  have hpe1 : |val pe| ≤ 1 := by
    have := abs_add_le (val pe - (5030569068109113 / 2 ^ 63 * val t - val p))
      (5030569068109113 / 2 ^ 63 * val t - val p)
    rw [sub_add_cancel] at this
    linarith only [this, ep, epe, htb]
  obtain ⟨fq, eq, aq⟩ := rn_mul ht hP2f (A := 23) (B := 1 / 2 ^ 59) (htb.trans (by norm_num))
    (by rw [hP2v]; norm_num) (by norm_num)
  obtain ⟨fl, el, -⟩ := rn_add fpe fq hpe1 aq (by norm_num)
  have eq' := weaken_η eq
  rw [hP2v, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6124111169180305 / 2 ^ 119)] at eq'
  obtain ⟨hR, hla⟩ := dhn_real ep epe eq' (weaken_η el)
  set T := val t with hT
  set q := t * P2 with hqd
  set l := pe + q with hld
  have hpa : |val p| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val p) (5030569068109113 / 2 ^ 63 * T)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5030569068109113 / 2 ^ 63)] at this
    linarith only [this, ep, htb, hXa]
  have hl1 : |val l| ≤ 1 := by linarith only [hla, htb]
  obtain ⟨frh, erh, -⟩ := rn_add fp fl hpa hl1 (by norm_num)
  have erh' := weaken_η erh
  set rh := p + l with hrhd
  -- `|p| ≥ (1 - 2^-23)·P1·|t|` and `|l| ≤ |p|/4`
  have hpge : 5030569068109113 / 2 ^ 63 * |T| * (1 - 1 / 2 ^ 23) ≤ |val p| := by
    have := abs_sub_abs_le_abs_sub (5030569068109113 / 2 ^ 63 * T) (val p)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5030569068109113 / 2 ^ 63)] at this
    linarith only [this, ep]
  have hlp : |val l| ≤ |val p| / 4 := by linarith only [hla, hpge, hX]
  have hp0 : 1 / 2 ^ 1000 ≤ |val p| := by linarith only [hpge, hX]
  -- `|p + l|` and `|rh|`
  have hTcd : |T * (5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119)| =
      |T| * (5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119)]
  have hpl : |val p + val l| ≤ 1 / 81 := by
    have := abs_sub_abs_le_abs_sub (val p + val l)
      (T * (5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119))
    rw [hTcd] at this
    linarith only [this, hR, htb]
  have hrh : |val rh| ≤ 1 / 80 := by
    have := abs_sub_abs_le_abs_sub (val rh) (val p + val l)
    linarith only [this, erh', hpl]
  -- `p - rh` and `rl = (p - rh) + l`, exact
  have fpr : Fin64 (p - rh) := sub_fin fp frh (fin_le (by
    have := abs_sub (val p) (val rh); linarith only [this, hpa, hrh]))
  have vpr : val (p - rh) = val p - val rh := fk_f2s frh fp fpr hlp (Or.inr hp0)
  have gtl : OnGrid (val p - val rh + val l) := by
    rw [show val p - val rh + val l = val p + val l - val rh by ring, add_val frh]
    exact add_err_onGrid (onGrid_val fp) (onGrid_val fl)
  have ftl : Fin64 (p - rh + l) := add_fin fpr fl (fin_le (by
    rw [vpr]; have := abs_add_le (val p - val rh) (val l)
    have := abs_sub (val p) (val rh)
    linarith only [this, ‹|val p - val rh + val l| ≤ _›, hpa, hrh, hl1]))
  have vtl : val (p - rh + l) = val p - val rh + val l := by
    rw [add_exact ftl (by rw [vpr]; exact gtl), vpr]
  have hsum : val rh + val (p - rh + l) = val p + val l := by rw [vtl]; ring
  refine ⟨frh, ftl, hrh, ?_, ?_, ?_⟩
  · -- `rl` is the rounding error of `rh`
    have h1 : |val (p - rh + l)| = |val rh - (val p + val l)| := by
      rw [vtl, show val p - val rh + val l = -(val rh - (val p + val l)) by ring, abs_neg]
    have h2 := abs_add_le (val rh) (val (p - rh + l))
    rw [hsum] at h2
    rw [h1]
    linarith only [h2, h1, erh', abs_nonneg (val rh)]
  · right
    have h1 := abs_sub_abs_le_abs_sub (T * (5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119))
      (val p + val l)
    rw [hTcd, abs_sub_comm] at h1
    have h2 := abs_sub_abs_le_abs_sub (val p + val l) (val rh)
    rw [abs_sub_comm] at h2
    linarith only [h1, h2, hR, erh', hX, hpl]
  · rw [hsum]
    have hpi := q_dd
    have e : val p + val l - T * (Real.pi / 5760) =
        (val p + val l - T * (5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119)) +
          T * ((5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119) - Real.pi / 5760) := by ring
    have h1 : |T * ((5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119) - Real.pi / 5760)| ≤
        |T| * (1 / 2 ^ 118) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hpi hXa
    have h2 : |T * (Real.pi / 5760)| = |T| * (Real.pi / 5760) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 5760)]
    have hc : (5030569068109113 / 2 ^ 63 : ℝ) ≤ Real.pi / 5760 + 1 / 2 ^ 118 := by
      have := (abs_le.1 hpi).2; linarith only [this]
    have h3 := mul_le_mul_of_nonneg_left hc hXa
    have h4 := mul_le_mul_of_nonneg_left Real.pi_gt_three.le hXa
    rw [e, h2]
    have := abs_add_le (val p + val l - T * (5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119))
      (T * ((5030569068109113 / 2 ^ 63 + 6124111169180305 / 2 ^ 119) - Real.pi / 5760))
    linarith only [this, hR, h1, h3, h4, hXa]

/-- **The double-double without FMA keeps its promise**, at `2^-71` and `2^-180`. -/
theorem dhnDD_ok : DhDDOK dhnDD (1 / 2 ^ 71) (1 / 2 ^ 180) :=
  fun ht htb hz => dhnDD_spec ht htb hz

end Mathri.Special.Deg
