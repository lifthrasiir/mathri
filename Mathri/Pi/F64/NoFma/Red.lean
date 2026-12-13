/-
`t·π/128` as a double-double without FMA, for the binary64 `sinpi`, `cospi` and `tanpi`
(`Mathri.Pi.ppnDD`), with `P1 + P2 ≈ π/128`:

    p  = hi(P1, 27)·hi(t, 26)                                   exact
    l  = (hi(P1, 27)·(t - hi(t, 26)) + (P1 - hi(P1, 27))·t) + t·P2
    rh = p + l,  rl = (p - rh) + l                              Fast2Sum, exact

`rh + rl = p + l` is `t·π/128` within `2^-71` relative (`ppnDD_spec`), where the FMA's `ppRH`,
`ppRL` give `2^-102`: enough for the kernels without FMA, which ask `2^-69`.
-/
module

public import Mathri.Pi.F64.Spec
public import Mathri.F64.Split
public import Mathri.Sin.F64.CR.FastKernel

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.NoFma FloatLib.Floats Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `t·π/128` as a double-double without FMA. -/
def ppnDD (t : Binary64) : Binary64 × Binary64 :=
  let P1 : Binary64 := ExecFloat.Binary.ofNatBits wP1
  let p := hi P1 27 * hi t 26
  let l := (hi P1 27 * (t - hi t 26) + (P1 - hi P1 27) * t) + t * ExecFloat.Binary.ofNatBits wP2
  let rh := p + l
  (rh, (p - rh) + l)

/-- The error of `p + l`, on real numbers: each hypothesis is one step. -/
private theorem ppn_real {T p pe q l : ℝ}
    (ep : |7074237752028440 / 2 ^ 58 * T - p| ≤ 1 / 2 ^ 23 * (7074237752028440 / 2 ^ 58 * |T|))
    (epe : |pe - (7074237752028440 / 2 ^ 58 * T - p)| ≤
      1 / 2 ^ 73 * (7074237752028440 / 2 ^ 58 * |T|) + 1 / 2 ^ 190)
    (eq : |q - T * (4967757600021511 / 2 ^ 112)| ≤
      1 / 9007199254740992 * (|T| * (4967757600021511 / 2 ^ 112)) + 1 / 2 ^ 200)
    (el : |l - (pe + q)| ≤ 1 / 9007199254740992 * |pe + q| + 1 / 2 ^ 200) :
    |p + l - T * (7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112)| ≤
        1 / 2 ^ 72 * (7074237752028440 / 2 ^ 58 * |T|) + 1 / 2 ^ 188 ∧
      |l| ≤ 1 / 2 ^ 22 * (7074237752028440 / 2 ^ 58 * |T|) + 1 / 2 ^ 188 := by
  have hX := abs_nonneg T
  have hpe : |pe| ≤ |pe - (7074237752028440 / 2 ^ 58 * T - p)| +
      |7074237752028440 / 2 ^ 58 * T - p| := by
    have := abs_add_le (pe - (7074237752028440 / 2 ^ 58 * T - p)) (7074237752028440 / 2 ^ 58 * T - p)
    rwa [sub_add_cancel] at this
  have hq : |q| ≤ |q - T * (4967757600021511 / 2 ^ 112)| + |T| * (4967757600021511 / 2 ^ 112) := by
    have := abs_add_le (q - T * (4967757600021511 / 2 ^ 112)) (T * (4967757600021511 / 2 ^ 112))
    rwa [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 112)]
      at this
  have hs := abs_add_le pe q
  constructor
  · have e : p + l - T * (7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112) =
        (pe - (7074237752028440 / 2 ^ 58 * T - p)) + (q - T * (4967757600021511 / 2 ^ 112)) +
          (l - (pe + q)) := by ring
    rw [e]
    have h1 := abs_add_le ((pe - (7074237752028440 / 2 ^ 58 * T - p)) +
      (q - T * (4967757600021511 / 2 ^ 112))) (l - (pe + q))
    have h2 := abs_add_le (pe - (7074237752028440 / 2 ^ 58 * T - p))
      (q - T * (4967757600021511 / 2 ^ 112))
    linarith only [h1, h2, ep, epe, eq, el, hpe, hq, hs, hX]
  · have := abs_add_le (l - (pe + q)) (pe + q)
    rw [sub_add_cancel] at this
    linarith only [this, ep, epe, eq, el, hpe, hq, hs, hX]

/-- `t·π/128 = 0` exactly at `t = 0`. -/
private theorem ppnDD_zero {t : Binary64} (ht : Fin64 t) (h0 : val t = 0) :
    Fin64 (ppnDD t).1 ∧ Fin64 (ppnDD t).2 ∧ val (ppnDD t).1 = 0 ∧ val (ppnDD t).2 = 0 := by
  obtain ⟨-, -, -, ⟨hP1f, hP1v⟩, ⟨hP2f, hP2v⟩, -⟩ := ppConsts
  push_cast at hP1v hP2v
  simp only [ppnDD]
  set P1 : Binary64 := ExecFloat.Binary.ofNatBits wP1
  set P2 : Binary64 := ExecFloat.Binary.ofNatBits wP2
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
/-- **The double-double without FMA is `t·π/128` to `2^-71` relative**, with the bounds the
kernels ask, for `|t| ≤ 1/2` a multiple of `2^-105`. -/
private theorem ppnDD_spec {t : Binary64} (ht : Fin64 t) (htb : |val t| ≤ 1 / 2)
    (hz : ∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ)) :
    Fin64 (ppnDD t).1 ∧ Fin64 (ppnDD t).2 ∧ |val (ppnDD t).1| ≤ 1 / 80 ∧
      |val (ppnDD t).2| ≤ 1 / 2 ^ 51 * |val (ppnDD t).1| + 1 / 2 ^ 76 ∧
      (val (ppnDD t).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppnDD t).1|) ∧
      |val (ppnDD t).1 + val (ppnDD t).2 - val t * Real.pi / 128| ≤
        1 / 2 ^ 71 * |val t * Real.pi / 128| + 1 / 2 ^ 180 := by
  have hT0 : val t = 0 ∨ 1 / 2 ^ 105 ≤ |val t| := by
    obtain ⟨z, hz⟩ := hz
    rcases eq_or_ne z 0 with rfl | hz0
    · left; rw [hz]; simp
    · right
      rw [hz, abs_mul, abs_of_pos (two_zpow_pos _), show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num]
      exact le_mul_of_one_le_left (by norm_num) (by exact_mod_cast Int.one_le_abs hz0)
  rcases hT0 with h0 | hX
  · obtain ⟨f1, f2, v1, v2⟩ := ppnDD_zero ht h0
    refine ⟨f1, f2, ?_, ?_, Or.inl v1, ?_⟩ <;> rw [v1] <;> try rw [v2]
    · norm_num
    · norm_num
    · rw [h0]; norm_num
  obtain ⟨-, -, -, ⟨hP1f, hP1v⟩, ⟨hP2f, hP2v⟩, -⟩ := ppConsts
  push_cast at hP1v hP2v
  simp only [ppnDD]
  set P1 : Binary64 := ExecFloat.Binary.ofNatBits wP1
  set P2 : Binary64 := ExecFloat.Binary.ofNatBits wP2
  have hP1a : |val P1| = 7074237752028440 / 2 ^ 58 := by rw [hP1v]; norm_num
  obtain ⟨fp, fpe, ep, epe⟩ := nf_prod2 hP1f ht (by rw [hP1a]; norm_num) (by rw [hP1a]; norm_num)
    (Or.inr ((by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 105).trans hX)) (htb.trans (by norm_num))
  rw [hP1a, hP1v] at ep epe
  set p := hi P1 27 * hi t 26 with hpd
  set pe := hi P1 27 * (t - hi t 26) + (P1 - hi P1 27) * t with hped
  have hXa := abs_nonneg (val t)
  have hpe1 : |val pe| ≤ 1 := by
    have := abs_add_le (val pe - (7074237752028440 / 2 ^ 58 * val t - val p))
      (7074237752028440 / 2 ^ 58 * val t - val p)
    rw [sub_add_cancel] at this
    linarith only [this, ep, epe, htb]
  obtain ⟨fq, eq, aq⟩ := rn_mul ht hP2f (A := 1 / 2) (B := 1 / 2 ^ 59) htb
    (by rw [hP2v]; norm_num) (by norm_num)
  obtain ⟨fl, el, -⟩ := rn_add fpe fq hpe1 aq (by norm_num)
  have eq' := weaken_η eq
  rw [hP2v, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4967757600021511 / 2 ^ 112)] at eq'
  obtain ⟨hR, hla⟩ := ppn_real ep epe eq' (weaken_η el)
  set T := val t with hT
  set q := t * P2 with hqd
  set l := pe + q with hld
  have hpa : |val p| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val p) (7074237752028440 / 2 ^ 58 * T)
    rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)] at this
    linarith only [this, ep, htb, hXa]
  have hl1 : |val l| ≤ 1 := by linarith only [hla, htb]
  obtain ⟨frh, erh, -⟩ := rn_add fp fl hpa hl1 (by norm_num)
  have erh' := weaken_η erh
  set rh := p + l with hrhd
  -- `|p| ≥ (1 - 2^-23)·P1·|t|` and `|l| ≤ |p|/4`
  have hpge : 7074237752028440 / 2 ^ 58 * |T| * (1 - 1 / 2 ^ 23) ≤ |val p| := by
    have := abs_sub_abs_le_abs_sub (7074237752028440 / 2 ^ 58 * T) (val p)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58)] at this
    linarith only [this, ep]
  have hlp : |val l| ≤ |val p| / 4 := by linarith only [hla, hpge, hX]
  have hp0 : 1 / 2 ^ 1000 ≤ |val p| := by linarith only [hpge, hX]
  -- `|p + l|` and `|rh|`
  have hTcd : |T * (7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112)| =
      |T| * (7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112)]
  have hpl : |val p + val l| ≤ 1 / 81 := by
    have := abs_sub_abs_le_abs_sub (val p + val l)
      (T * (7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112))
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
    have h1 := abs_sub_abs_le_abs_sub (T * (7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112))
      (val p + val l)
    rw [hTcd, abs_sub_comm] at h1
    have h2 := abs_sub_abs_le_abs_sub (val p + val l) (val rh)
    rw [abs_sub_comm] at h2
    linarith only [h1, h2, hR, erh', hX, hpl]
  · rw [hsum]
    have hpi := pp_pi_dd
    have e : val p + val l - T * Real.pi / 128 =
        (val p + val l - T * (7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112)) +
          T * ((7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112) - Real.pi / 128) := by ring
    have h1 : |T * ((7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112) - Real.pi / 128)| ≤
        |T| * (1 / 2 ^ 114) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hpi hXa
    have h2 : |T * Real.pi / 128| = |T| * (Real.pi / 128) := by
      rw [mul_div_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
    have hc : (7074237752028440 / 2 ^ 58 : ℝ) ≤ Real.pi / 128 + 1 / 2 ^ 114 := by
      have := (abs_le.1 hpi).2; linarith only [this]
    have h3 := mul_le_mul_of_nonneg_left hc hXa
    have h4 := mul_le_mul_of_nonneg_left Real.pi_gt_three.le hXa
    rw [e, h2]
    have := abs_add_le (val p + val l - T * (7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112))
      (T * ((7074237752028440 / 2 ^ 58 + 4967757600021511 / 2 ^ 112) - Real.pi / 128))
    linarith only [this, hR, h1, h3, h4, hXa]

/-- **The double-double without FMA keeps its promise**, at `2^-71` and `2^-180`. -/
theorem ppnDD_ok : PPDDOK ppnDD (1 / 2 ^ 71) (1 / 2 ^ 180) :=
  fun ht htb hz => ppnDD_spec ht htb hz

end Mathri.Pi
