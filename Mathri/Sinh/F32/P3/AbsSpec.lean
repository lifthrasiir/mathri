/-
`tanh |x|` by the binary32 `tanhf_p3` (`Mathri.Sinh.thAbsF`) within `7·2^-24·tanh |x| + 2^-149`
on `2^-12 ≤ |x| < 10`: the reduction of `Mathri.Sinh.shRed` on `z = 2|x|`, `1 ∓ 2^-n` (exact up
to `n = 24` and `23`, within `2^-n` after), the kernel `Mathri.Sinh.thN_spec`, the quotient
`Mathri.Sinh.tanh_div` and the certificates of `Mathri.Sinh.F32.P3.Bound`.
-/
module

public import Mathri.Sinh.F32.P3.Bound
import Mathri.Sinh.F32.P3.BoundB
import Mathri.Sinh.F32.P3.BoundC
public import Mathri.Sinh.F32.P3.Fn
import Mathri.Sinh.F32.P2.Taylor
import Mathri.Sinh.F32.P2.Fast
import Mathri.Real.Tanh
import Mathri.Pi.F32.PolyRed

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem il2e2_dec : Fin32 (k32 wIL2E2) ∧ val (k32 wIL2E2) = 12102203 / 4194304 := by
  have h := Mathri.F32.of_decodes (w := 0x4038aa3b) (q := 12102203 / 4194304) (by decide +kernel)
  push_cast at h; exact h

/-- `a + a` is exact. -/
theorem dbl_spec {a : Binary32} (ha : Fin32 a) (h : |val a| ≤ 10) :
    Fin32 (a + a) ∧ val (a + a) = 2 * val a := by
  have hf : Fin32 (a + a) := add_fin ha ha (by
    rw [show val a + val a = 2 * val a by ring, abs_mul]
    have : (2 : ℝ) * 10 ≤ 2 ^ (127 : ℤ) := by norm_num
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]; linarith only [h, this])
  refine ⟨hf, ?_⟩
  rw [add_val hf]
  obtain ⟨m, e, hv, hm, he⟩ := onGrid_val ha
  have hg : OnGrid (val a + val a) := ⟨m, e + 1, by
    rw [hv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring, hm, by omega⟩
  rw [roundAt_of_onGrid hg]; ring

/-- `1 - 2^-n` is on the grid up to `n = 24`. -/
theorem onGrid_one_sub {n : ℕ} (h : n ≤ 24) : OnGrid (1 - 2 ^ (-(n : ℤ))) := by
  refine ⟨2 ^ n - 1, -(n : ℤ), ?_, ?_, by omega⟩
  · push_cast
    rw [sub_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  · have h1 : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℤ) ^ n ≤ 2 ^ 24 := pow_le_pow_right₀ (by norm_num) h
    rw [abs_of_nonneg (by omega)]; omega

/-- `1 + 2^-n` is on the grid up to `n = 23`. -/
theorem onGrid_one_add {n : ℕ} (h : n ≤ 23) : OnGrid (1 + 2 ^ (-(n : ℤ))) := by
  refine ⟨2 ^ n + 1, -(n : ℤ), ?_, ?_, by omega⟩
  · push_cast
    rw [add_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
  · have h2 : (2 : ℤ) ^ n ≤ 2 ^ 23 := pow_le_pow_right₀ (by norm_num) h
    rw [abs_of_nonneg (by positivity)]; omega

/-- The error of `1 - m`. -/
noncomputable def thEcm (n : ℕ) : ℝ := if n ≤ 24 then 0 else 2 ^ (-(n : ℤ))
/-- The error of `1 + m`. -/
noncomputable def thEcp (n : ℕ) : ℝ := if n ≤ 23 then 0 else 2 ^ (-(n : ℤ))
/-- The error of the reduction. -/
noncomputable def thDl (n : ℕ) : ℝ := if n = 0 then 0 else shDel

theorem onGrid_one : OnGrid (1 : ℝ) := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

/-- `1 ∓ m`. -/
theorem cmp_spec {m : Binary32} {n : ℕ} (hm : Fin32 m) (hv : val m = 2 ^ (-(n : ℤ))) (hn : n ≤ 29) :
    (Fin32 (one32 - m) ∧ |val (one32 - m) - (1 - 2 ^ (-(n : ℤ)))| ≤ thEcm n) ∧
      (Fin32 (one32 + m) ∧ |val (one32 + m) - (1 + 2 ^ (-(n : ℤ)))| ≤ thEcp n) := by
  obtain ⟨f1, v1⟩ := one32_dec
  have hM0 : (0 : ℝ) < 2 ^ (-(n : ℤ)) := by positivity
  have hM1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have fs : Fin32 (one32 - m) := sub_fin f1 hm (by
    rw [v1, hv, abs_of_nonneg (by linarith only [hM1])]
    have : (1 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, hM0])
  have fa : Fin32 (one32 + m) := add_fin f1 hm (by
    rw [v1, hv, abs_of_pos (by linarith only [hM0])]
    have : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, hM1])
  refine ⟨⟨fs, ?_⟩, ⟨fa, ?_⟩⟩
  · rw [sub_val fs, v1, hv]
    unfold thEcm
    by_cases h : n ≤ 24
    · rw [ite_eq_left h, roundAt_of_onGrid (onGrid_one_sub h), sub_self, abs_zero]
    · rw [ite_eq_right h]
      refine (round_nearest onGrid_one _).trans (le_of_eq ?_)
      rw [show (1 : ℝ) - (1 - 2 ^ (-(n : ℤ))) = 2 ^ (-(n : ℤ)) by ring, abs_of_pos hM0]
  · rw [add_val fa, v1, hv]
    unfold thEcp
    by_cases h : n ≤ 23
    · rw [ite_eq_left h, roundAt_of_onGrid (onGrid_one_add h), sub_self, abs_zero]
    · rw [ite_eq_right h]
      refine (round_nearest onGrid_one _).trans (le_of_eq ?_)
      rw [show (1 : ℝ) - (1 + 2 ^ (-(n : ℤ))) = -2 ^ (-(n : ℤ)) by ring, abs_neg, abs_of_pos hM0]

/-- The certificate for each `n`. -/
theorem th_cert {n : ℕ} (hn : n ≤ 29) {R : ℝ} (hR : |R| ≤ 1733 / 5000) (h0 : n = 0 → 1 / 2048 ≤ R) :
    ThCert R (2 ^ (-(n : ℤ))) (thEcm n) (thEcp n) (thDl n) := by
  have hR' := abs_le.1 hR
  have hRI : R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000) := ⟨by linarith only [hR'.1], hR'.2⟩
  unfold thEcm thEcp thDl
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · have h := thCert0 R ⟨h0 rfl, hR'.2⟩; norm_num at h ⊢; exact h
    · have h := thCert1 R hRI; norm_num at h ⊢; exact h
    · have h := thCert2 R hRI; norm_num at h ⊢; exact h
  rcases Nat.lt_or_ge n 24 with h' | h'
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    refine thCert3 R hRI _ ⟨?_, ?_⟩
    · rw [show (1 : ℝ) / 2 ^ 23 = 2 ^ (-(23 : ℤ)) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · rw [show (1 : ℝ) / 8 = 2 ^ (-(3 : ℤ)) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rcases Nat.lt_or_ge n 25 with h'' | h''
  · have e : n = 24 := by omega
    subst e
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have h := thCert4 R hRI; norm_num at h ⊢; exact h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine thCert5 R hRI _ ⟨?_, ?_⟩
    · rw [show (1 : ℝ) / 2 ^ 29 = 2 ^ (-(29 : ℤ)) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · rw [show (1 : ℝ) / 2 ^ 25 = 2 ^ (-(25 : ℤ)) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `tanh (z/2)` from `ρ = z - n·log 2`. -/
theorem tanh_red (z : ℝ) (n : ℤ) :
    Real.tanh (z / 2) = (Real.exp (z - n * Real.log 2) - 2 ^ (-n)) /
      (Real.exp (z - n * Real.log 2) + 2 ^ (-n)) := by
  have h2n : Real.exp (n * Real.log 2) = (2 : ℝ) ^ n := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_intCast]
  have eM : Real.exp (z - n * Real.log 2) = Real.exp z * 2 ^ (-n) := by
    rw [Real.exp_sub, h2n, zpow_neg, div_eq_mul_inv]
  have eN : Real.exp (-2 * (z / 2)) = (Real.exp z)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hE := Real.exp_pos z
  have hM : (0 : ℝ) < 2 ^ (-n) := by positivity
  rw [tanh_exp, eN, eM]
  field_simp

/-- **The core**: from the certificate and the errors of the parts, the error of the quotient. -/
theorem th_core {R M ecm ecp δ P vV vW nN dD Y : ℝ} (hc : ThCert R M ecm ecp δ) (hR : |R| ≤ 1)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hP : |P - R * R * thQ R| ≤ thEP R)
    (hY : |Real.exp R - Y| ≤ Real.exp R * δ)
    (hV : |vV - (R + (1 - M))| ≤ thEA R (1 - M) ecm) (hW : |vW - (R + (1 + M))| ≤ thEA R (1 + M) ecp)
    (hn : |nN - (P + vV)| ≤ u * |P + vV| + η) (hd : |dD - (P + vW)| ≤ u * |P + vW| + η) :
    1 / 4 ≤ dD ∧ ∀ q : ℝ, |q - nN / dD| ≤ u * |nN / dD| + η →
      |q - (Y - M) / (Y + M)| ≤ 7 / 2 ^ 24 * ((Y - M) / (Y + M)) + 1 / 2 ^ 149 := by
  obtain ⟨c1, c2, c3⟩ := hc
  set X := P + R + 1 with hXd
  have hT := exp_t10 hR
  have hres := thRes_eq R
  have hX : |X - Real.exp R| ≤ thEP R + |thRes R| + thTau R := by
    have e : X - Real.exp R = (P - R * R * thQ R) + (R * R * thQ R + R + 1 - eP10 R) +
        (eP10 R - Real.exp R) := by rw [hXd]; ring
    rw [e, hres]
    have k1 := abs_add_le ((P - R * R * thQ R) + thRes R) (eP10 R - Real.exp R)
    have k2 := abs_add_le (P - R * R * thQ R) (thRes R)
    rw [abs_sub_comm] at hT
    unfold thTau
    linarith only [k1, k2, hP, hT]
  have hEδ : 0 ≤ Real.exp R * δ := mul_nonneg (Real.exp_pos R).le hδ
  have hE0 : |X - Y| ≤ thE0 R δ := by
    have k := abs_sub_le X (Real.exp R) Y
    unfold thE0; linarith only [k, hX, hY]
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  have hP0 : 0 ≤ thEP R := (abs_nonneg _).trans hP
  have hr0 : 0 ≤ |thRes R| := abs_nonneg _
  have ht0 : 0 ≤ thTau R := by unfold thTau; positivity
  have hKX : thK R δ ≤ X := by unfold thK thE0; linarith only [hX'.1, hEδ]
  have hKY : thK R δ ≤ Y := by unfold thK thE0; linarith only [hY'.2, hP0, hr0, ht0]
  have hXK : X ≤ thKh R δ := by unfold thKh thE0; linarith only [hX'.2, hEδ]
  have ha : |(P + vV) - (X - M)| ≤ thEA R (1 - M) ecm := by
    rw [show P + vV - (X - M) = vV - (R + (1 - M)) by rw [hXd]; ring]; exact hV
  have hb : |(P + vW) - (X + M)| ≤ thEA R (1 + M) ecp := by
    rw [show P + vW - (X + M) = vW - (R + (1 + M)) by rw [hXd]; ring]; exact hW
  have hEA : 0 ≤ thEA R (1 - M) ecm := (abs_nonneg _).trans hV
  have hEB : 0 ≤ thEA R (1 + M) ecp := (abs_nonneg _).trans hW
  have hA : 0 < thK R δ - M - thEA R (1 - M) ecm := lt_of_lt_of_le (by norm_num) c1
  refine ⟨tanh_den hKX hb c2 hd, fun q hq => ?_⟩
  have main := tanh_div hM hE0 hKX hKY hXK ha hb hEA hEB hA c2 hn hd hq
  have hKM : 0 < thK R δ + M := by linarith only [hA, hM, hEA]
  have hmono := tq_mono hM hKM hKY
  have h7 := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 7 / 2 ^ 24)
  linarith only [main, c3, h7]

private theorem div_fin32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_
    (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

private theorem div_val32 {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a)
      (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

/-- **`tanh |x|`** on `2^-12 ≤ |x| < 10`. -/
theorem thAbs_spec {x : Binary32} (hx : Fin32 x) (h1 : 1 / 2 ^ 12 ≤ |val x|) (h2 : |val x| < 10) :
    Fin32 (thAbsF x) ∧
      |val (thAbsF x) - Real.tanh (|val x|)| ≤ 7 / 2 ^ 24 * Real.tanh (|val x|) + 1 / 2 ^ 149 := by
  obtain ⟨fk, vk⟩ := il2e2_dec
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  have fa := abs_fin hx
  have va := val_abs hx
  set a := ExecFloat.Binary.abs x with had
  obtain ⟨fz, vz⟩ := dbl_spec fa (by rw [va, abs_abs]; exact h2.le)
  have ft : Fin32 (ExecFloat.Binary.fma a (k32 wIL2E2) Mathri.Pi.c15) := fma_fin fa fk c15f (by
    rw [va, vk, c15v, abs_of_nonneg (by positivity)]
    have : (10 : ℝ) * (12102203 / 4194304) + 12582912 ≤ 2 ^ (127 : ℤ) := by norm_num
    nlinarith only [this, h2, abs_nonneg (val x)])
  set t := ExecFloat.Binary.fma a (k32 wIL2E2) Mathri.Pi.c15 with htd
  have vt : val t = Model.roundAt fmt (val (a + a) * (12102203 / 8388608) + 12582912) := by
    rw [htd, fma_val ft, vk, c15v, vz]; congr 1; ring
  obtain ⟨n, -, hnz, hvt, fr, hr, hrb, hn0⟩ := shRed fz (by
    rw [vz, va, abs_of_nonneg (by positivity)]; linarith only [h2]) ft vt
  rw [vz, va] at hnz hr hn0
  -- `0 ≤ n ≤ 29`
  have hnlo : 0 ≤ n := by
    have k := (abs_le.1 hnz).2
    have : (0 : ℝ) < 2 * |val x| * (12102203 / 8388608) := by positivity
    have : (-1 : ℝ) < n := by linarith only [k, this]
    exact_mod_cast (show (-1 : ℤ) < n by exact_mod_cast this)
  have hnhi : n ≤ 29 := by
    have k := (abs_le.1 hnz).1
    have : 2 * |val x| * (12102203 / 8388608) < (59 : ℝ) / 2 := by nlinarith only [h2]
    have : (n : ℝ) < 30 := by linarith only [k, this]
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  lift n to ℕ using hnlo
  have hn29 : n ≤ 29 := by exact_mod_cast hnhi
  -- `m`, `1 ∓ m`
  obtain ⟨fm, vm⟩ := shM_spec ft hvt (by positivity) (by omega)
  set m := shM t with hmd
  obtain ⟨⟨fcm, ecm⟩, ⟨fcp, ecp⟩⟩ := cmp_spec fm vm hn29
  set r := shR (a + a) t with hrd
  set R := val r with hRd
  set M : ℝ := 2 ^ (-(n : ℤ)) with hMd
  have hR1 : |R| ≤ 1 / 2 := hrb.trans (by norm_num)
  have hecm1 : thEcm n ≤ 1 / 2 ^ 16 := by
    unfold thEcm; split_ifs with h
    · norm_num
    · exact (zpow_le_zpow_right₀ (by norm_num) (by omega : -(n : ℤ) ≤ -16)).trans_eq (by norm_num)
  have hecp1 : thEcp n ≤ 1 / 2 ^ 16 := by
    unfold thEcp; split_ifs with h
    · norm_num
    · exact (zpow_le_zpow_right₀ (by norm_num) (by omega : -(n : ℤ) ≤ -16)).trans_eq (by norm_num)
  have hM0 : 0 ≤ M := by positivity
  have hM1 : M ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  obtain ⟨fN, bN, eN, eP, eV⟩ := thN_spec fr hR1 fcm (C := 1 - M)
    (abs_le.2 ⟨by linarith only [hM1], by linarith only [hM0]⟩) ecm hecm1
  obtain ⟨fD, -, eD, -, eW⟩ := thN_spec fr hR1 fcp (C := 1 + M)
    (abs_le.2 ⟨by linarith only [hM0], by linarith only [hM1]⟩) ecp hecp1
  -- the certificate and the reduction
  have hc := th_cert hn29 hrb (fun h => by
    subst h; rw [hn0 (by simp)]
    have k : (1 : ℝ) / 2 ^ 12 = 1 / 4096 := by norm_num
    rw [k] at h1
    linarith only [h1])
  set ρ := 2 * |val x| - ((n : ℤ) : ℝ) * Real.log 2 with hρd
  have hY : |Real.exp R - Real.exp ρ| ≤ Real.exp R * thDl n := by
    unfold thDl
    split_ifs with h
    · subst h
      have : R = ρ := by rw [hn0 (by simp), hρd]; simp
      rw [this, sub_self, abs_zero, mul_zero]
    · exact exp_move hr
  have hδ : 0 ≤ thDl n := by unfold thDl; split_ifs <;> norm_num [shDel]
  obtain ⟨hd4, hq⟩ := th_core hc (hR1.trans (by norm_num)) hM0 hδ eP hY eV eW eN eD
  -- the quotient
  have hD0 : val (thN r (one32 + m)) ≠ 0 := by linarith only [hd4]
  have hDp : 0 < val (thN r (one32 + m)) := by linarith only [hd4]
  have fQ : Fin32 (thN r (one32 - m) / thN r (one32 + m)) := div_fin32 fN fD hD0 (by
    rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
    have : (5 : ℝ) ≤ 2 ^ (127 : ℤ) * (1 / 4) := by norm_num
    nlinarith only [bN, hd4, this])
  have hv : thAbsF x = thN r (one32 - m) / thN r (one32 + m) := rfl
  rw [hv]
  refine ⟨fQ, ?_⟩
  have hqe := hq (val (thN r (one32 - m) / thN r (one32 + m)))
    (by rw [div_val32 fD fQ]; exact round_err _)
  have e : Real.tanh (|val x|) = (Real.exp ρ - M) / (Real.exp ρ + M) := by
    rw [hρd, hMd, ← tanh_red]; congr 1; ring
  rw [e]
  exact hqe

end Mathri.Sinh
