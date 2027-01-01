/-
The fast path of `Mathri.Expm1.bxTryIR` for a base with `BaseOK` and `SqOK`: in every mode, where the lower end
is not NaN, the ends enclose `e^(x·λ) - 1` (`bxTry_spec`).
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.TryBase
public import Mathri.Expm1.F64.AnyMode.NoFma.BaseSpec
import Mathri.Expm1.F64.AnyMode.NoFma.BaseArm
import Mathri.Expm1.F64.AnyMode.NoFma.BaseDD
import Mathri.Expm1.F64.AnyMode.NoFma.BaseTinyCR
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Class
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Expm1.F64.AnyMode.NoFma.Try (armEndsIR)

set_option exponentiation.threshold 2000

private theorem bxTinyEnds_evalM (B : BaseW) (m : Mode) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    let X := ExecFloat.Binary.mul x (d64 wUp540) m
    let e := endsW m (bxTinyW B m x) (bxH B m X) (bxLNf B m X)
      (fun y => ExecFloat.Binary.mul y (d64 wDn540) m)
    (bxTinyEndsIR B).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      (e.1, e.2, ()) := by
  intro X e
  simp only [bxTinyEndsIR, Exp.evalM, Env.get, bxDDIR_evalM]
  exact endsWIR_evalM m _ _ _ _ _ (fun y => ExecFloat.Binary.mul y (d64 wDn540) m)
    (fun _ _ _ => rfl)

private theorem bxPolyEnds_evalM (B : BaseW) (m : Mode) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    let p := bxArmNf B m x
    bxPolyEndsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (bxNfEnv B m x ρ) =
      ((endsW m p.2.2 p.1 p.2.1 id).1, (endsW m p.2.2 p.1 p.2.1 id).2, ()) := by
  intro p
  unfold bxPolyEndsIR
  simp only [Exp.evalM, Env.get]
  exact endsWIR_evalM m _ _ _ _ _ id (fun _ _ _ => rfl)

private theorem armEnds_evalM' (m : Mode) {Γ : List Ty} (x th fl : Binary64) (sb : BitVec 64)
    (ρ : Env Γ) :
    armEndsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (armNfEnv m x th fl sb ρ) =
      let p := expArmNf m x th fl sb
      ((endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).1,
        (endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).2, ()) := by
  unfold Mathri.Expm1.F64.AnyMode.NoFma.Try.armEndsIR
  simp only [Exp.evalM, Env.get]
  exact endsWIR_evalM m _ _ _ _ _ (fun y => ExecFloat.Binary.mul y _ m) (fun _ _ _ => rfl)

/-- The ends of a `DDOK` path. -/
private theorem dd_encl (m : Mode) {p : Binary64 × Binary64 × Binary64} {V δ : ℝ}
    (H : DDOK p V δ)
    (hn : ¬ ExecFloat.Binary.isNaN (endsW m p.2.2 p.1 p.2.1 id).1 = true) :
    EnclX (endsW m p.2.2 p.1 p.2.1 id).1 (endsW m p.2.2 p.1 p.2.1 id).2 V := by
  have d0 : 0 ≤ δ := (abs_nonneg _).trans H.err
  have δs : δ ≤ |val p.1| / 8 := by
    have a := abs_add_le (val p.1) (val p.2.1)
    have b := abs_le_of_sub (show |V - (val p.1 + val p.2.1)| ≤ δ by
      rw [abs_sub_comm]; exact H.err)
    have c := H.fix_err.trans (mul_le_mul_of_nonneg_right
      (by norm_num : (1 : ℝ) / 2 ^ 54 - 1 / 2 ^ 60 ≤ 1 / 100) (abs_nonneg _))
    have := H.l_le
    have := abs_nonneg (val p.1)
    linarith only [a, b, c, d0, this, ‹|val p.2.1| ≤ _›]
  exact endsW_encl m (V := V) (v := V) (K := 1) (δ := δ) H.fs H.fl H.fw
    (le_trans (by norm_num) H.s_ge) (H.s_le.trans (by norm_num)) H.l_le
    (H.w_le.trans (by norm_num)) H.err δs H.zw_err one_pos (mul_one _).symm (scales_id _ _) hn

/-- The ends of an `ArmOK` path. -/
private theorem armOK_encl (m : Mode) {p : Binary64 × Binary64 × Binary64 × Binary64}
    {V δ v : ℝ} {ie : ℤ} (H : ArmOK p V δ ie) (hv : v = V * 2 ^ ie)
    (hv1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) (hv2 : |v| ≤ 2 ^ (1022 : ℤ))
    (hn : ¬ ExecFloat.Binary.isNaN
      (endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).1 = true) :
    EnclX (endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).1
      (endsW m p.2.2.1 p.1 p.2.1 (fun y => ExecFloat.Binary.mul y p.2.2.2 m)).2 v := by
  have d0 : 0 ≤ δ := (abs_nonneg _).trans H.err
  have δs : δ ≤ |val p.1| / 8 := by
    have a := abs_add_le (val p.1) (val p.2.1)
    have b := abs_le_of_sub (show |V - (val p.1 + val p.2.1)| ≤ δ by
      rw [abs_sub_comm]; exact H.err)
    have c := H.fix_err.trans (mul_le_mul_of_nonneg_right
      (by norm_num : (1 : ℝ) / 2 ^ 54 - 1 / 2 ^ 60 ≤ 1 / 100) (abs_nonneg _))
    have := H.l_le
    have := abs_nonneg (val p.1)
    linarith only [a, b, c, d0, this, ‹|val p.2.1| ≤ _›]
  rw [hv] at hv1 hv2 ⊢
  refine endsW_encl m (V := V) (v := V * 2 ^ ie) (K := 2 ^ ie) (δ := δ) H.fs H.fl H.fw
    (le_trans (by norm_num) H.s_ge) (H.s_le.trans (by norm_num)) H.l_le
    (H.w_le.trans (by norm_num)) H.err δs H.zw_err (two_zpow_pos _) rfl ?_ hn
  refine scales_pow m H.ft H.vt (le_trans ?_ H.V_ge) hv1 hv2
  rw [show (1 : ℝ) / 2 ^ 12 = 2 ^ (-12 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The path below `2^-56`. -/
private theorem tiny_encl {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x|) (h1 : |val x| ≤ 1 / 2 ^ 56) :
    let X := ExecFloat.Binary.mul x (d64 wUp540) m
    let e := endsW m (bxTinyW B m x) (bxH B m X) (bxLNf B m X)
      (fun y => ExecFloat.Binary.mul y (d64 wDn540) m)
    ¬ ExecFloat.Binary.isNaN e.1 = true → EnclX e.1 e.2 (Real.exp (val x * lam) - 1) := by
  intro X e hn
  obtain ⟨fh, fL, fw, s0, hs, hl, -, hw, Vlo, V1, δ, herr, δs, hδ⟩ := tinyDD_data hB m (fun hx h0 h1 => ddNf_spec hB m hx h0 h1) hx h0 h1
  obtain ⟨fD, vD⟩ : Fin64 (d64 wDn540) ∧ val (d64 wDn540) = 2 ^ (-540 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wDn540) (q := 2 ^ (-540 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  set V := Real.exp (val x * lam) - 1 with hV
  have back : V * 2 ^ (540 : ℤ) * 2 ^ (-540 : ℤ) = V := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), show (540 : ℤ) + -540 = 0 by norm_num, zpow_zero,
      mul_one]
  have VS : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * 2 ^ (540 : ℤ)| := by
    rw [abs_mul, abs_of_pos (two_zpow_pos 540)]
    exact Vlo.trans (le_mul_of_one_le_right (abs_nonneg _)
      (one_le_zpow₀ (by norm_num) (by norm_num)))
  refine endsW_encl m (V := V * 2 ^ (540 : ℤ)) (v := V) (K := 2 ^ (-540 : ℤ)) (δ := δ) fh fL fw s0
    hs hl hw herr δs hδ (two_zpow_pos _) back.symm ?_ hn
  refine scales_pow m fD vD VS (by rw [back]; exact Vlo) ?_
  rw [back]
  exact V1.trans (one_le_zpow₀ (by norm_num) (by norm_num))

/-- What `bxTryIR` needs beyond `BaseOK` and `SqOK`: the words of the branches are finite, the squared path
stays below `2^1022`, and from `wOv` (value `o`) on the value is above `2^1024`. -/
structure TryOK (B : BaseNfW) (lam s : ℝ) (wOv : BitVec 64) (o : ℝ) : Prop where
  poly_fin : B.aPoly.toNat < 0x7ff0000000000000
  sq_fin : B.wSq.toNat < 0x7ff0000000000000
  sq_hi : s * lam ≤ 1022 * Real.log 2
  ov_word : 2 ^ 52 ≤ wOv.toNat
  ov_fin : wOv.toNat < 0x7ff0000000000000
  ov_val : wordAbs wOv.toNat = o
  ov_lam : 1025 * Real.log 2 ≤ o * lam

/-- **The fast path**: in every mode, where the lower end is not NaN, `x` is finite and the ends enclose
`e^(x·λ) - 1`. -/
theorem bxTry_spec {B : BaseNfW} {ker : BaseKer} {lam T F bnd s q n o : ℝ} {wOv : BitVec 64}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hB : BaseOK B.toBaseW ker lam T F bnd) (hS : SqOK B lam F bnd s q n)
    (hO : TryOK B lam s wOv o) (hk : KerEval ker kerIR) (name : String) (m : Mode) (x : Binary64)
    (hn : ¬ ExecFloat.Binary.isNaN
      ((⟨name, bxTryIR B kerIR wOv⟩ : Fn1DI).runM m x).1 = true) :
    Fin64 x ∧ EnclX ((⟨name, bxTryIR B kerIR wOv⟩ : Fn1DI).runM m x).1
      ((⟨name, bxTryIR B kerIR wOv⟩ : Fn1DI).runM m x).2 (Real.exp (val x * lam) - 1) := by
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := word64_toNat x
  have hw := toNatBits_lt64 x
  have fin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 → Fin64 x :=
    fin_of_magword
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  have nanT : ExecFloat.Binary.isNaN nanB = true := by decide +kernel
  revert hn
  simp only [Fn1DI.runM, bxTryIR, Exp.evalM, Env.get, bxTinyEnds_evalM, bxArmNfIR_evalM,
    bxPolyEnds_evalM, bxKerNfIR_evalM hk, armEnds_evalM', nanPIR_evalM, decide_eq_true_eq]
  rw [hax, hux, show wTinyB.toNat = 0x3c70000000000000 from rfl,
    show wTryLo.toNat = 0x0020000000000000 from rfl,
    show wNfInf.toNat = 0x7ff0000000000000 from rfl]
  split_ifs with c1 c2 c3 c4 c5 c6 c7 <;> intro hn
  · exact absurd nanT hn
  · have hx := fin (by have := hO.poly_fin; omega)
    have h56 := abs_cmp hx (c := 0x3c70000000000000) (by norm_num)
      (show wordAbs 0x3c70000000000000 = 1 / 2 ^ 56 by unfold wordAbs; norm_num)
    have hlo := (abs_cmp hx (c := 0x0020000000000000) (by norm_num)
      (show wordAbs 0x0020000000000000 = 2 ^ (-1021 : ℤ) by unfold wordAbs; norm_num)).2 c3
    exact ⟨hx, tiny_encl hB m hx hlo (h56.1 c2).le hn⟩
  · have hx := fin (by have := hO.poly_fin; omega)
    have h56 := abs_cmp hx (c := 0x3c70000000000000) (by norm_num)
      (show wordAbs 0x3c70000000000000 = 1 / 2 ^ 56 by unfold wordAbs; norm_num)
    obtain ⟨p1, -, -, -⟩ := baseNf_words hB hx
    obtain ⟨δ, H⟩ := bxArmNf_spec hB m hx (h56.2 c2) (p1 c1)
    exact ⟨hx, dd_encl m H hn⟩
  · have hx := fin c5
    obtain ⟨-, -, q1, -⟩ := baseNf_words hB hx
    have h0 := q1 (by rw [ux_toNat]; exact c4)
    have F40 : val x * lam ≤ -40 := by
      have := mul_le_mul_of_nonneg_right h0 hlam0.le
      linarith only [this, hS.far40]
    have e : Real.exp (val x * lam) < 1 / 2 ^ 53 := by
      have h40 : (2 : ℝ) ^ 53 < Real.exp 40 := by
        rw [show (40 : ℝ) = (40 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact lt_of_lt_of_le (by norm_num)
          (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 40)
      refine lt_of_le_of_lt (Real.exp_le_exp.2 F40) ?_
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) h40
    refine ⟨hx, ?_⟩
    rw [constPIR_evalM m _ _ _ _ (by norm_num) (by norm_num)]
    exact encl_farNeg (by linarith only [Real.exp_pos (val x * lam)]) (by linarith only [e])
  · exact absurd nanT hn
  · have hx := fin (by have := hO.sq_fin; omega)
    obtain ⟨-, p2, -, q2⟩ := baseNf_words hB hx
    have hSq := abs_cmp hx (c := B.wSq.toNat) hS.sq_word hS.sq_val
    have hxa := hSq.1 c6
    have hF : -F < val x := by
      rcases q2 (by rw [ux_toNat]; exact c4) with h | h
      · exact h
      · exact (abs_lt.1 h).1
    obtain ⟨ie, V, δ, H, hv⟩ := baseNf_big hB m hx (lt_of_lt_of_le hxa hS.sq_bnd) (p2 c1) hF
    set t := val x * lam with ht
    have at' : |t| = |val x| * lam := by rw [ht, abs_mul, abs_of_pos hlam0]
    have h32 : 1 / 32 ≤ |t| := by
      rw [at']
      exact hB.poly_lo.trans (mul_le_mul_of_nonneg_right (p2 c1) hlam0.le)
    have v1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.exp t - 1| := by
      have q' : (1 : ℝ) / 64 ≤ |Real.exp t - 1| := by
        rcases le_total 0 t with p | p
        · rw [abs_of_nonneg p] at h32
          have := Real.add_one_le_exp t
          rw [abs_of_nonneg (by linarith only [this, p])]
          linarith only [this, h32]
        · rw [abs_of_nonpos p] at h32
          have a : Real.exp t ≤ Real.exp (-(1 / 32)) := Real.exp_le_exp.2 (by linarith only [h32])
          have b : Real.exp (-(1 / 32)) ≤ 32 / 33 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            have := Real.add_one_le_exp (1 / 32 : ℝ)
            linarith only [this]
          rw [abs_of_nonpos (by linarith only [a, b])]
          linarith only [a, b]
      refine le_trans ?_ q'
      rw [show (1 : ℝ) / 64 = 2 ^ (-6 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have v2 : |Real.exp t - 1| ≤ 2 ^ (1022 : ℤ) := by
      have a : Real.exp t ≤ 2 ^ (1022 : ℤ) := by
        rw [show (2 : ℝ) ^ (1022 : ℤ) = Real.exp (1022 * Real.log 2) by
          rw [show (1022 : ℝ) = (1022 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
          rfl]
        refine Real.exp_le_exp.2 ((le_abs_self t).trans ?_)
        rw [at']
        exact (mul_le_mul_of_nonneg_right hxa.le hlam0.le).trans hO.sq_hi
      have one : (1 : ℝ) ≤ 2 ^ (1022 : ℤ) := by
        rw [← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [abs_le]
      generalize (2 : ℝ) ^ (1022 : ℤ) = P at a one ⊢
      constructor <;> linarith only [a, one, Real.exp_pos t]
    exact ⟨hx, armOK_encl m H hv v1 v2 hn⟩
  · have e1 : (wNfInf - wOv).toNat = 0x7ff0000000000000 - wOv.toNat := by
      have h1 := hO.ov_fin
      rw [BitVec.toNat_sub, show wNfInf.toNat = 0x7ff0000000000000 from rfl]
      omega
    have h1 := hO.ov_fin
    rw [e1, BitVec.toNat_sub, hux] at c7
    have hx : Fin64 x := fin (by omega)
    have a := (abs_cmp hx (c := wOv.toNat) hO.ov_word hO.ov_val).2 (by omega)
    obtain ⟨s0, -, -, -⟩ := val_word_sign x hx
    rw [abs_of_nonneg (s0 (by omega))] at a
    have big : 2 ^ 1024 ≤ Real.exp (val x * lam) - 1 := by
      have e : Real.exp (1025 * Real.log 2) = 2 ^ 1025 := by
        rw [show (1025 : ℝ) = (1025 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]
      have b := Real.exp_le_exp.2 (hO.ov_lam.trans (mul_le_mul_of_nonneg_right a hlam0.le))
      rw [e] at b
      have two : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by rw [pow_succ']
      have one : (1 : ℝ) ≤ 2 ^ 1024 := one_le_pow₀ (by norm_num)
      rw [two] at b
      generalize (2 : ℝ) ^ 1024 = P at b one ⊢
      linarith only [b, one]
    refine ⟨hx, ?_⟩
    rw [constPIR_evalM m _ _ _ _ (by norm_num) (by norm_num)]
    exact encl_maxInf big
  · exact absurd nanT hn

end Mathri.Expm1
