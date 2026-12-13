/-
The binary64 kernel within 4 ulps (`p = 2`): the faithful kernel (`Mathri.Sin.F64.Kernel`) without its
error-free transformations. With the same table, reduction and polynomials,

    a1 = fma(sh, pc, sl);  a2 = fma(cl, rh, a1);  a3 = rl + ps
    a4 = fma(ch, a3, a2);  a5 = fma(ch, rh, a4)

and the result is `sh + a5`. The leading product `ch·rh` is now rounded once, in `a5`, which costs
`2^-53·|rh|`; the table's low parts and `rl` still enter, as plain addends. Against the exact tail
(`d1_approx`) the sum `sh + a5` is within `2^-58·|sin a| + (2^-53 + 2^-58)·|rh| + 2^-118`
(`d2K_real`), so `d1_rel` and the final rounding give `3.3·2^-53·|sin x|`: within 4 ulps.
-/
module

public import Mathri.Sin.F64.Approx
public import Mathri.Sin.F64.Fn

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 2000000 in
/-- The rounding error of the `p = 2` kernel, on real numbers: each hypothesis `ea*` is one
operation. -/
private theorem d2K_real {S C SH SL CH CL h l pc ps a1 a2 a3 a4 a5 εt εc εs : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hCH : |CH| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60) (hεc0 : 0 ≤ εc) (hεc1 : εc ≤ 1 / 2 ^ 52) (hεs0 : 0 ≤ εs)
    (hεs1 : εs ≤ 1 / 2 ^ 52)
    (htS : |SH + SL - S| ≤ εt * |S|) (htC : |CH + CL - C| ≤ εt)
    (hh : |h| ≤ 1 / 80) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70)
    (hpc : |pc - (Real.cos h - 1)| ≤ εc * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190)
    (hpcb : |pc| ≤ εc * (h * h) + 51 / 100 * (h * h) + 1 / 2 ^ 190)
    (hps : |ps - (Real.sin h - h)| ≤
      εs * (|h| * (h * h)) + 1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (hpsb : |ps| ≤ εs * (|h| * (h * h)) + 21 / 100 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (ea1 : |a1 - (SH * pc + SL)| ≤ u * |SH * pc + SL| + η)
    (ea2 : |a2 - (CL * h + a1)| ≤ u * |CL * h + a1| + η)
    (ea3 : |a3 - (l + ps)| ≤ u * |l + ps| + η)
    (ea4 : |a4 - (CH * a3 + a2)| ≤ u * |CH * a3 + a2| + η)
    (ea5 : |a5 - (CH * h + a4)| ≤ u * |CH * h + a4| + η) :
    |SH + a5 - (S * Real.cos (h + l) + C * Real.sin (h + l))| ≤
      1 / 2 ^ 58 * |S| + (1 / 2 ^ 53 + 1 / 2 ^ 58) * |h| + 1 / 2 ^ 118 := by
  obtain ⟨happ, hBA, hpc1, hps1⟩ := d1_approx hS hC hSL hCL hεt1 hεc0 (hεc1.trans (by norm_num))
    hεs0 (hεs1.trans (by norm_num)) htS htC hh hl hpc hpcb hps hpsb
  replace ea1 := weaken_η ea1; replace ea2 := weaken_η ea2; replace ea3 := weaken_η ea3
  replace ea4 := weaken_η ea4; replace ea5 := weaken_η ea5
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hB0 : 0 ≤ |SH| := abs_nonneg SH
  have hA0 : 0 ≤ |S| := abs_nonneg S
  -- the magnitudes before each rounding
  have hSHpc : |SH * pc| ≤ 1 / 12000 * |SH| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hpc1 hB0
  have hm1 : |SH * pc + SL| ≤ 1 / 11000 * |SH| := (abs_add_le _ _).trans (by linarith)
  have ha1 : |a1| ≤ 1 / 10000 * |SH| + 1 / 2 ^ 200 := by have := abs_le_of_sub ea1; linarith
  have hCLh : |CL * h| ≤ 1 / 2 ^ 52 * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hCL hH0
  have hm2 : |CL * h + a1| ≤ 1 / 2 ^ 52 * |h| + 1 / 10000 * |SH| + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith)
  have ha2 : |a2| ≤ 1 / 2 ^ 51 * |h| + 1 / 9000 * |SH| + 3 / 2 ^ 200 := by
    have := abs_le_of_sub ea2; linarith
  have hm3 : |l + ps| ≤ 1 / 20000 * |h| + 1 / 2 ^ 70 + 1 / 2 ^ 190 :=
    (abs_add_le _ _).trans (by linarith)
  have ha3 : |a3| ≤ 1 / 19000 * |h| + 2 / 2 ^ 70 := by have := abs_le_of_sub ea3; linarith
  have hCa3 : |CH * a3| ≤ 1 / 19000 * |h| + 2 / 2 ^ 70 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans ha3
  have hm4 : |CH * a3 + a2| ≤ 1 / 18000 * |h| + 1 / 9000 * |SH| + 3 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith)
  have ha4 : |a4| ≤ 1 / 17000 * |h| + 1 / 8000 * |SH| + 4 / 2 ^ 70 := by
    have := abs_le_of_sub ea4; linarith
  have hCHh : |CH * h| ≤ |h| := by rw [abs_mul]; exact mul_le_of_le_one_left hH0 hCH
  have hm5 : |CH * h + a4| ≤ |h| + 1 / 17000 * |h| + 1 / 8000 * |SH| + 4 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith)
  -- the roundings, summed
  have hround : |a5 - (CH * h + CH * (l + ps) + CL * h + SH * pc + SL)| ≤
      1 / 2 ^ 53 * |h| + 1 / 2 ^ 65 * |h| + 1 / 2 ^ 64 * |SH| + 1 / 2 ^ 119 := by
    have e : a5 - (CH * h + CH * (l + ps) + CL * h + SH * pc + SL) =
        (a5 - (CH * h + a4)) + (a4 - (CH * a3 + a2)) + CH * (a3 - (l + ps)) +
          (a2 - (CL * h + a1)) + (a1 - (SH * pc + SL)) := by ring
    rw [e]
    have hCa : |CH * (a3 - (l + ps))| ≤ |a3 - (l + ps)| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ea5 ea4)) hCa))
      ea2)) ea1) |>.trans ?_
    linarith
  have hSH2 : 1 / 2 ^ 64 * |SH| ≤ 1 / 2 ^ 63 * |S| := by linarith
  have e : SH + a5 - (S * Real.cos (h + l) + C * Real.sin (h + l)) =
      (a5 - (CH * h + CH * (l + ps) + CL * h + SH * pc + SL)) +
        (SH + SL + CH * h + CL * h + SH * pc + CH * ps + CH * l -
          (S * Real.cos (h + l) + C * Real.sin (h + l))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hc : εc / 6400 * |S| ≤ 1 / 2 ^ 52 / 6400 * |S| :=
    mul_le_mul_of_nonneg_right (by linarith) hA0
  have hs : εs / 6400 * |h| ≤ 1 / 2 ^ 52 / 6400 * |h| :=
    mul_le_mul_of_nonneg_right (by linarith) hH0
  have e1 : (1 / 2 ^ 59 + εc / 6400) * |S| + (1 / 2 ^ 59 + εs / 6400) * |h| =
      1 / 2 ^ 59 * |S| + 1 / 2 ^ 59 * |h| + εc / 6400 * |S| + εs / 6400 * |h| := by ring
  rw [e1] at happ
  have e2 : (1 / 2 ^ 53 + 1 / 2 ^ 58) * |h| = 1 / 2 ^ 53 * |h| + 1 / 2 ^ 58 * |h| := by ring
  rw [e2]
  linarith

/-- The `p = 2` kernel without its last addition: `a5`; the result is `sh + a5`. -/
def d2KS (S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64) : Binary64 :=
  let z := rh * rh
  let ps := (rh * z) * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z S3 S2) S1
  let pc := z * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z C3 C2) MH
  ExecFloat.Binary.fma ch rh
    (ExecFloat.Binary.fma ch (rl + ps) (ExecFloat.Binary.fma cl rh (ExecFloat.Binary.fma sh pc sl)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The `p = 2` kernel program against `sin(a + rh + rl) = S·cos(rh + rl) + C·sin(rh + rl)`. -/
private theorem d2K_round {S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64} {S C εt εc εs : ℝ}
    (fS1 : Fin64 S1) (fS2 : Fin64 S2) (fS3 : Fin64 S3) (fC2 : Fin64 C2) (fC3 : Fin64 C3)
    (fMH : Fin64 MH) (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl)
    (frh : Fin64 rh) (frl : Fin64 rl)
    (hS1 : |val S1| ≤ 1 / 5) (hS2 : |val S2| ≤ 1 / 64) (hS3 : |val S3| ≤ 1 / 1024)
    (hC2 : |val C2| ≤ 1 / 16) (hC3 : |val C3| ≤ 1 / 256) (hMH : val MH = -1 / 2)
    (hεc : 0 ≤ εc) (hεc1 : εc ≤ 1 / 2 ^ 52) (hεs : 0 ≤ εs) (hεs1 : εs ≤ 1 / 2 ^ 52)
    (hpolyc : |Real.cos (val rh) - 1 - val rh * val rh *
      (-1 / 2 + val rh * val rh * (val C2 + val rh * val rh * val C3))| ≤ εc * (val rh * val rh))
    (hpolys : |Real.sin (val rh) - val rh - val rh * (val rh * val rh) *
      (val S1 + val rh * val rh * (val S2 + val rh * val rh * val S3))| ≤
        εs * (|val rh| * (val rh * val rh)))
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60)
    (htS : |val sh + val sl - S| ≤ εt * |S|) (htC : |val ch + val cl - C| ≤ εt)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70) :
    Fin64 (d2KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl) ∧
      |val sh + val (d2KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl) -
        (S * Real.cos (val rh + val rl) + C * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 58 * |S| + (1 / 2 ^ 53 + 1 / 2 ^ 58) * |val rh| + 1 / 2 ^ 118 := by
  dsimp only [d2KS]
  have h1 : |val rh| ≤ 1 := hh.trans (by norm_num)
  have hl1 : |val rl| ≤ 1 := by
    have : 1 / 2 ^ 50 * |val rh| ≤ 1 / 2 ^ 50 := by
      rw [mul_comm]; exact mul_le_of_le_one_left (by norm_num) h1
    linarith
  have b1 : |val S1| ≤ 1 := hS1.trans (by norm_num)
  have b2 : |val S2| ≤ 1 := hS2.trans (by norm_num)
  have b3 : |val S3| ≤ 1 := hS3.trans (by norm_num)
  have c2 : |val C2| ≤ 1 := hC2.trans (by norm_num)
  have c3 : |val C3| ≤ 1 := hC3.trans (by norm_num)
  have mh : |val MH| ≤ 1 := by rw [hMH]; norm_num
  have hSL1 : |val sl| ≤ 1 := hSL.trans (by
    have := mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52) hSH; linarith)
  have hCL1 : |val cl| ≤ 1 := hCL.trans (by norm_num)
  -- the polynomials
  obtain ⟨fz, ez, bz⟩ := rn_mul frh frh h1 h1 (by norm_num)
  obtain ⟨fq2, eq2, bq2⟩ := rn_fma fz fS3 fS2 bz b3 b2 (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := rn_fma fz fq2 fS1 bz bq2 b1 (by norm_num)
  obtain ⟨frz, erz, brz⟩ := rn_mul frh fz h1 bz (by norm_num)
  obtain ⟨fps, eps, bps⟩ := rn_mul frz fq1 brz bq1 (by norm_num)
  obtain ⟨fc2, ec2, bc2⟩ := rn_fma fz fC3 fC2 bz c3 c2 (by norm_num)
  obtain ⟨fc1, ec1, bc1⟩ := rn_fma fz fc2 fMH bz bc2 mh (by norm_num)
  obtain ⟨fpc, epc, bpc⟩ := rn_mul fz fc1 bz bc1 (by norm_num)
  rw [hMH] at ec1
  obtain ⟨hpc, hpcb⟩ := d1_cos_poly hh hC2 hC3 hεc ez ec2 ec1 epc hpolyc
  obtain ⟨hps, hpsb⟩ := d1_sin_poly hh hS1 hS2 hS3 hεs ez erz eq2 eq1 eps hpolys
  -- the tail
  obtain ⟨fa1, ea1, ba1⟩ := rn_fma fsh fpc fsl hSH bpc hSL1 (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := rn_fma fcl frh fa1 hCL1 h1 ba1 (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := rn_add frl fps hl1 bps (by norm_num)
  obtain ⟨fa4, ea4, ba4⟩ := rn_fma fch fa3 fa2 hCH ba3 ba2 (by norm_num)
  obtain ⟨fa5, ea5, -⟩ := rn_fma fch frh fa4 hCH h1 ba4 (by norm_num)
  exact ⟨fa5, d2K_real hS hC hCH hSL hCL hεt1 hεc hεc1 hεs hεs1 htS htC hh hl hpc hpcb hps hpsb
    ea1 ea2 ea3 ea4 ea5⟩

/-- The `p = 2` kernel at the table entry `i mod 256`. -/
def d2Ker (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  let sh : Binary64 := ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat
  sh + d2KS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wS2)
    (ExecFloat.Binary.ofNatBits wS3) (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wC3)
    (ExecFloat.Binary.ofNatBits wNH) sh
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh rl

/-- A value within `E·|s|` of `s`, with `E ≤ 1.2·2^-52`, rounds to within 4 ulps of `s`. -/
private theorem d2_final {z s : ℝ} (hz : |z - s| ≤ 6 / 5 * (1 / 2 ^ 52) * |s|) (hs : 1 / 2 ^ 61 ≤ |s|) :
    |Model.roundAt fmt z - s| ≤ 2 ^ (2 : ℤ) * ulp s := by
  have hr := roundAt_err z
  rw [u_eq] at hr
  have hη := η_le
  have hu := ulp_ge s
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  have hzs : |z| ≤ |s| + 6 / 5 * (1 / 2 ^ 52) * |s| := abs_le_of_sub hz
  have e : Model.roundAt fmt z - s = (Model.roundAt fmt z - z) + (z - s) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  generalize η = E at hr hη
  have : E ≤ 1 / 2 ^ 139 * |s| := by
    have : (1 : ℝ) / 2 ^ 139 * (1 / 2 ^ 61) ≤ 1 / 2 ^ 139 * |s| :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    linarith
  linarith

/-- **The `p = 2` kernel is within 4 ulps.** -/
theorem d2Ker_ok {T : D1Tab} (hok : T.ok = true) : D1KerOK (d2Ker T.ws) 2 (1 / 2 ^ 62) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨⟨f0, f1, f2, f3⟩, hS, hC⟩ := d1Tab_spec hok hj
  have hK : (K % 256).toNat = i.toNat % 256 := by omega
  obtain ⟨hsK, hcK⟩ := sincos_mod256 K
  rw [hK] at hsK hcK
  rw [← hsK] at hS; rw [← hcK] at hC
  obtain ⟨hSH, hSL, -, htS⟩ := hS
  obtain ⟨hCH, hCL, -, htC⟩ := hC
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, ⟨fS3, vS3⟩, ⟨fC2, vC2⟩, ⟨fC3, vC3⟩⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fMH, vMH⟩⟩ := d1PHF_consts
  have e0 := d1_idx4 i 0 (by norm_num)
  have e1 := d1_idx4 i 1 (by norm_num)
  have e2 := d1_idx4 i 2 (by norm_num)
  have e3 := d1_idx4 i 3 (by norm_num)
  simp only [add_zero] at e0 e1 e2 e3
  rw [BitVec.add_zero] at e0
  unfold d2Ker
  simp only [hlen, e0, e1, e2, e3]
  simp only [add_zero] at f0 hSH hSL htS
  obtain ⟨fa5, hk⟩ := d2K_round (εt := 1 / 2 ^ 60) (εc := 1 / 2 ^ 52) (εs := 1 / 2 ^ 52) fS1 fS2 fS3
    fC2 fC3 fMH f0 f1 f2 f3 frh frl (by rw [vS1]; unfold d1S1; push_cast; norm_num [abs_le])
    (by rw [vS2]; unfold d1S2; push_cast; norm_num [abs_le])
    (by rw [vS3]; unfold d1S3; push_cast; norm_num [abs_le])
    (by rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le])
    (by rw [vC3]; unfold d1C3; push_cast; norm_num [abs_le]) (by rw [vMH]; push_cast; ring)
    (by norm_num) le_rfl (by norm_num) le_rfl (by rw [vC2, vC3]; exact d1_polyc hh)
    (by rw [vS1, vS2, vS3]; exact d1_polys hh) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    hSH hCH hSL hCL le_rfl htS htC hh hl
  generalize d2KS _ _ _ _ _ _ _ _ _ _ rh rl = a5 at fa5 hk ⊢
  rw [← Real.sin_add] at hk
  have hrel := d1_rel (ε := 1 / 2 ^ 62) (by norm_num) (by norm_num) hk le_rfl hl hX hr hred
    (by norm_num) (by norm_num) (by linarith) hlow
  have hsX : |Real.sin X| ≤ 1 := Real.abs_sin_le_one X
  have hsum : |val (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256)) 0).toNat : Binary64) +
      val a5| ≤ 2 := by
    have := abs_le_of_sub hrel
    have : (3 * (1 / 2 ^ 58) + 2 * (1 / 2 ^ 53 + 1 / 2 ^ 58) + 2 * (1 / 2 ^ 62) + 1 / 2 ^ 56 : ℝ) *
        |Real.sin X| ≤ 1 := by nlinarith [abs_nonneg (Real.sin X)]
    linarith
  have fsum := add_fin f0 fa5 (hsum.trans (le_trans (by norm_num) two64_le))
  refine ⟨fsum, ?_⟩
  rw [add_val fsum]
  refine d2_final (hrel.trans ?_) hlow
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

end Mathri.Sin
