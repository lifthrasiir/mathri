/-
The binary64 kernel within `2^9` ulps (`Mathri.Sin.d3Ker`) without FMA: the same table, degree 5
for `sin` and degree 4 for `cos`,

    z = rh·rh;  ps = (rh·z)·(z·S2 + S1);  pc = z·(z·C2 - 1/2)
    y = sh + (ch·rh + (sh·pc + ch·(rl + ps)))

each multiply-add in two roundings (`Mathri.NoFma.nf_sin_poly`, `nf_cos_poly` with a zero last
coefficient). The products `sh·pc` and `ch·rh` now round on their own, which costs `2^-53·|rh|`
more; the truncation still dominates, and the error stays within `2^-46·|sin a| + 2^-48·|rh|`
(`d3nK_real`), as with FMA. From a reduction within `2^-52·|r|` the kernel is within
`227·2^-52·|sin x|` (`d3nKer_rel`): within `2^9` ulps.
-/
module

public import Mathri.Sin.F64.P9.Kernel
public import Mathri.Sin.F64.FnIR
import Mathri.Sin.F64.Approx
import Mathri.Sin.F64.NoFma.Kernel

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option maxHeartbeats 2000000 in
/-- The rounding and approximation error of the `p = 9` kernel without FMA, on real numbers. -/
private theorem d3nK_real {S C SH SL CH CL h l pc ps a1 a2 m3 a3 m4 a4 y εt εc εs : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hCH : |CH| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60) (hεc0 : 0 ≤ εc) (hεc1 : εc ≤ 1 / 2 ^ 34) (hεs0 : 0 ≤ εs)
    (hεs1 : εs ≤ 1 / 2 ^ 37)
    (htS : |SH + SL - S| ≤ εt * |S|) (htC : |CH + CL - C| ≤ εt)
    (hh : |h| ≤ 1 / 80) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70)
    (hpc : |pc - (Real.cos h - 1)| ≤ εc * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190)
    (hpcb : |pc| ≤ εc * (h * h) + 51 / 100 * (h * h) + 1 / 2 ^ 190)
    (hps : |ps - (Real.sin h - h)| ≤
      εs * (|h| * (h * h)) + 1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (hpsb : |ps| ≤ εs * (|h| * (h * h)) + 21 / 100 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (ea1 : |a1 - (l + ps)| ≤ u * |l + ps| + η)
    (ea2 : |a2 - CH * a1| ≤ u * |CH * a1| + η)
    (em3 : |m3 - SH * pc| ≤ u * |SH * pc| + η)
    (ea3 : |a3 - (m3 + a2)| ≤ u * |m3 + a2| + η)
    (em4 : |m4 - CH * h| ≤ u * |CH * h| + η)
    (ea4 : |a4 - (m4 + a3)| ≤ u * |m4 + a3| + η)
    (ey : |y - (SH + a4)| ≤ u * |SH + a4| + η) :
    |y - (S * Real.cos (h + l) + C * Real.sin (h + l))| ≤
      1 / 2 ^ 46 * |S| + 1 / 2 ^ 48 * |h| + 1 / 2 ^ 118 := by
  obtain ⟨happ, hBA, hpc1, hps1⟩ := d1_approx hS hC hSL hCL hεt1 hεc0 (hεc1.trans (by norm_num))
    hεs0 (hεs1.trans (by norm_num)) htS htC hh hl hpc hpcb hps hpsb
  replace ea1 := weaken_η ea1; replace ea2 := weaken_η ea2; replace em3 := weaken_η em3
  replace ea3 := weaken_η ea3; replace em4 := weaken_η em4; replace ea4 := weaken_η ea4
  replace ey := weaken_η ey
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hB0 : 0 ≤ |SH| := abs_nonneg SH
  have hA0 : 0 ≤ |S| := abs_nonneg S
  -- the magnitudes before each rounding
  have hm1 : |l + ps| ≤ 1 / 20000 * |h| + 1 / 2 ^ 70 + 1 / 2 ^ 190 :=
    (abs_add_le _ _).trans (by linarith only [hl, hps1, hH0])
  have ha1 : |a1| ≤ 1 / 19000 * |h| + 2 / 2 ^ 70 := by
    have := abs_le_of_sub ea1; linarith only [this, ea1, hm1, hH0]
  have hm2 : |CH * a1| ≤ 1 / 19000 * |h| + 2 / 2 ^ 70 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans ha1
  have ha2 : |a2| ≤ 1 / 18000 * |h| + 3 / 2 ^ 70 := by
    have := abs_le_of_sub ea2; linarith only [this, ea2, hm2, hH0]
  have hSHpc : |SH * pc| ≤ 1 / 12000 * |SH| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hpc1 hB0
  have hm3 : |m3| ≤ 1 / 11500 * |SH| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em3; linarith only [this, em3, hSHpc, hB0]
  have hm3a : |m3 + a2| ≤ 1 / 11500 * |SH| + 1 / 18000 * |h| + 4 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith only [hm3, ha2, hH0, hB0])
  have ha3 : |a3| ≤ 1 / 11000 * |SH| + 1 / 17000 * |h| + 5 / 2 ^ 70 := by
    have := abs_le_of_sub ea3; linarith only [this, ea3, hm3a, hB0, hH0]
  have hCHh : |CH * h| ≤ |h| := by rw [abs_mul]; exact mul_le_of_le_one_left hH0 hCH
  have hm4 : |m4| ≤ 10001 / 10000 * |h| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em4; linarith only [this, em4, hCHh, hH0]
  have hm4a : |m4 + a3| ≤ 1 / 11000 * |SH| + 1002 / 1000 * |h| + 6 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith only [hm4, ha3, hH0, hB0])
  have ha4 : |a4| ≤ 1 / 10000 * |SH| + 1003 / 1000 * |h| + 7 / 2 ^ 70 := by
    have := abs_le_of_sub ea4; linarith only [this, ea4, hm4a, hB0, hH0]
  have hm5 : |SH + a4| ≤ 10001 / 10000 * |SH| + 1003 / 1000 * |h| + 7 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith only [ha4, hH0, hB0])
  -- the roundings, summed
  have hround : |y - (SH + CH * h + SH * pc + CH * ps + CH * l)| ≤
      1 / 2 ^ 51 * |SH| + 1 / 2 ^ 50 * |h| + 3 / 2 ^ 120 := by
    have e : y - (SH + CH * h + SH * pc + CH * ps + CH * l) =
        (y - (SH + a4)) + (a4 - (m4 + a3)) + (m4 - CH * h) + (a3 - (m3 + a2)) + (m3 - SH * pc) +
          (a2 - CH * a1) + CH * (a1 - (l + ps)) := by ring
    rw [e]
    have hCa : |CH * (a1 - (l + ps))| ≤ |a1 - (l + ps)| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ey ea4)) em4))
      ea3)) em3)) ea2)) hCa) |>.trans ?_
    linarith only [ea1, hm5, hm4a, hCHh, hm3a, hSHpc, hm2, hm1, hB0, hH0]
  have hCLh : |CL * h| ≤ 1 / 2 ^ 52 * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hCL hH0
  have e : y - (S * Real.cos (h + l) + C * Real.sin (h + l)) =
      (y - (SH + CH * h + SH * pc + CH * ps + CH * l)) - SL - CL * h +
        (SH + SL + CH * h + CL * h + SH * pc + CH * ps + CH * l -
          (S * Real.cos (h + l) + C * Real.sin (h + l))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hround hSL)) hCLh)) happ) |>.trans ?_
  have hc : εc / 6400 * |S| ≤ 1 / 2 ^ 34 / 6400 * |S| :=
    mul_le_mul_of_nonneg_right (by linarith only [hεc1]) hA0
  have hs : εs / 6400 * |h| ≤ 1 / 2 ^ 37 / 6400 * |h| :=
    mul_le_mul_of_nonneg_right (by linarith only [hεs1]) hH0
  have e1 : (1 / 2 ^ 59 + εc / 6400) * |S| + (1 / 2 ^ 59 + εs / 6400) * |h| =
      1 / 2 ^ 59 * |S| + 1 / 2 ^ 59 * |h| + εc / 6400 * |S| + εs / 6400 * |h| := by ring
  rw [e1]
  linarith only [hc, hs, hBA, hA0, hH0, hB0]

/-- The `p = 9` kernel without FMA. -/
def d3nKS (S1 S2 C2 MH sh ch rh rl : Binary64) : Binary64 :=
  let z := rh * rh
  let ps := (rh * z) * (z * S2 + S1)
  let pc := z * (z * C2 + MH)
  sh + (ch * rh + (sh * pc + ch * (rl + ps)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The `p = 9` kernel program without FMA against `sin(a + rh + rl)`. -/
private theorem d3nK_round {S1 S2 C2 MH sh ch rh rl : Binary64} {SL CL S C εt : ℝ}
    (fS1 : Fin64 S1) (fS2 : Fin64 S2) (fC2 : Fin64 C2) (fMH : Fin64 MH) (fsh : Fin64 sh)
    (fch : Fin64 ch) (frh : Fin64 rh) (frl : Fin64 rl)
    (hS1 : |val S1| ≤ 1 / 5) (hS2 : |val S2| ≤ 1 / 64) (hC2 : |val C2| ≤ 1 / 16)
    (hMH : val MH = -1 / 2)
    (hpolyc : |Real.cos (val rh) - 1 - val rh * val rh *
      (-1 / 2 + val rh * val rh * (val C2 + val rh * val rh * 0))| ≤ 1 / 2 ^ 34 * (val rh * val rh))
    (hpolys : |Real.sin (val rh) - val rh - val rh * (val rh * val rh) *
      (val S1 + val rh * val rh * (val S2 + val rh * val rh * 0))| ≤
        1 / 2 ^ 37 * (|val rh| * (val rh * val rh)))
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60)
    (htS : |val sh + SL - S| ≤ εt * |S|) (htC : |val ch + CL - C| ≤ εt)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70) :
    Fin64 (d3nKS S1 S2 C2 MH sh ch rh rl) ∧
      |val (d3nKS S1 S2 C2 MH sh ch rh rl) -
        (S * Real.cos (val rh + val rl) + C * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 46 * |S| + 1 / 2 ^ 48 * |val rh| + 1 / 2 ^ 118 := by
  dsimp only [d3nKS]
  have h1 : |val rh| ≤ 1 := hh.trans (by norm_num)
  have hl1 : |val rl| ≤ 1 := by
    have : 1 / 2 ^ 50 * |val rh| ≤ 1 / 2 ^ 50 := by
      rw [mul_comm]; exact mul_le_of_le_one_left (by norm_num) h1
    linarith
  have b1 : |val S1| ≤ 1 := hS1.trans (by norm_num)
  have b2 : |val S2| ≤ 1 := hS2.trans (by norm_num)
  have c2 : |val C2| ≤ 1 := hC2.trans (by norm_num)
  have mh : |val MH| ≤ 1 := by rw [hMH]; norm_num
  -- the polynomials, as the faithful schemes with a zero last coefficient
  obtain ⟨fz, ez, bz⟩ := rn_mul frh frh h1 h1 (by norm_num)
  obtain ⟨fzs, ezs, bzs⟩ := rn_mul fz fS2 bz b2 (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := rn_add fzs fS1 bzs b1 (by norm_num)
  obtain ⟨frz, erz, brz⟩ := rn_mul frh fz h1 bz (by norm_num)
  obtain ⟨fps, eps, bps⟩ := rn_mul frz fq1 brz bq1 (by norm_num)
  obtain ⟨fzc, ezc, bzc⟩ := rn_mul fz fC2 bz c2 (by norm_num)
  obtain ⟨fc1, ec1, bc1⟩ := rn_add fzc fMH bzc mh (by norm_num)
  obtain ⟨fpc, epc, bpc⟩ := rn_mul fz fc1 bz bc1 (by norm_num)
  rw [hMH] at ec1
  have z0 : ∀ a b : ℝ, |b - (a * 0 + b)| ≤
      1 / 9007199254740992 * |a * 0 + b| + 1 / 2 ^ 52 * |a * 0| + 3 * (1 / 2 ^ 200) := by
    intro a b; rw [mul_zero, zero_add, sub_self, abs_zero]; positivity
  obtain ⟨hpc, hpcb⟩ := Mathri.NoFma.nf_cos_poly (C3 := 0) hh hC2 (by norm_num) (by norm_num) ez
    (z0 _ _) (Mathri.NoFma.two_step ezc ec1) epc hpolyc
  obtain ⟨hps, hpsb⟩ := Mathri.NoFma.nf_sin_poly (S3 := 0) hh hS1 hS2 (by norm_num) (by norm_num)
    ez erz (z0 _ _) (Mathri.NoFma.two_step ezs eq1) eps hpolys
  -- the tail
  obtain ⟨fa1, ea1, ba1⟩ := rn_add frl fps hl1 bps (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := rn_mul fch fa1 hCH ba1 (by norm_num)
  obtain ⟨fm3, em3, bm3⟩ := rn_mul fsh fpc hSH bpc (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := rn_add fm3 fa2 bm3 ba2 (by norm_num)
  obtain ⟨fm4, em4, bm4⟩ := rn_mul fch frh hCH h1 (by norm_num)
  obtain ⟨fa4, ea4, ba4⟩ := rn_add fm4 fa3 bm4 ba3 (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_add fsh fa4 hSH ba4 (by norm_num)
  exact ⟨fy, d3nK_real hS hC hCH hSL hCL hεt1 (by norm_num) le_rfl (by norm_num) le_rfl htS htC hh
    hl hpc hpcb hps hpsb ea1 ea2 em3 ea3 em4 ea4 ey⟩

/-- The `p = 9` kernel without FMA at the table entry `i mod 256`: words `4i` and `4i + 2`. -/
def d3nKer (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  d3nKS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wS2)
    (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wNH)
    (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat) rh rl

/-- **The `p = 9` kernel without FMA is within `227·2^-52·|sin X|`**, from a reduction within
`2^-52·|r|`. -/
theorem d3nKer_rel {T : D1Tab} (hok : T.ok = true) :
    D1KerRel (d3nKer T.ws) (1 / 2 ^ 52) (227 / 2 ^ 52) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨⟨f0, -, f2, -⟩, hS, hC⟩ := d1Tab_spec hok hj
  have hK : (K % 256).toNat = i.toNat % 256 := by omega
  obtain ⟨hsK, hcK⟩ := sincos_mod256 K
  rw [hK] at hsK hcK
  rw [← hsK] at hS; rw [← hcK] at hC
  obtain ⟨hSH, hSL, -, htS⟩ := hS
  obtain ⟨hCH, hCL, -, htC⟩ := hC
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, -, ⟨fC2, vC2⟩, -⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fMH, vMH⟩⟩ := d1PHF_consts
  have e0 := d1_idx4 i 0 (by norm_num)
  have e2 := d1_idx4 i 2 (by norm_num)
  simp only [add_zero] at e0 e2
  rw [BitVec.add_zero] at e0
  unfold d3nKer
  simp only [hlen, e0, e2]
  simp only [add_zero] at f0 hSH hSL htS
  obtain ⟨fy, hk⟩ := d3nK_round fS1 fS2 fC2 fMH f0 f2 frh frl
    (by rw [vS1]; unfold d1S1; push_cast; norm_num [abs_le])
    (by rw [vS2]; unfold d1S2; push_cast; norm_num [abs_le])
    (by rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le]) (by rw [vMH]; push_cast; ring)
    (by rw [vC2]; exact d3_polyc hh) (by rw [vS1, vS2]; exact d3_polys hh)
    (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSH hCH hSL hCL le_rfl htS htC hh hl
  rw [← Real.sin_add] at hk
  have hrel := d1_rel (ε := 1 / 2 ^ 52) (by norm_num) (by norm_num) hk le_rfl hl hX hr hred
    (by norm_num) (by norm_num) (by linarith) hlow
  exact ⟨fy, hrel.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-- **The `p = 9` kernel without FMA is within `2^9` ulps**, from a reduction within
`2^-52·|r|`. -/
theorem d3nKer_ok {T : D1Tab} (hok : T.ok = true) : D1KerOK (d3nKer T.ws) 9 (1 / 2 ^ 52) :=
  d1KerRel_ok (d3nKer_rel hok) (by norm_num)

/-- The kernel as a program, in the context `[rl, rh, i, …]`. -/
def d3nKerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Kernel without FMA, leading table words only: sh, ch are sin and cos of i*pi/128 \
      for the row i mod 256.") <|
    .let_ "j" (.shl (v# 2) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (2#32)))))
  (.note (.rem "\nps ~ sin rh - rh and pc ~ cos rh - 1; the result is sh + ch*rh plus the small \
      terms.") <|
    .let_ "z" (.mul64 (v# 4) (v# 4))
  (.let_ "ps" (.mul64 (.mul64 (v# 5) (v# 0)) (.add64 (.mul64 (v# 0) (.f64 wS2)) (.f64 wS1)))
  (.let_ "pc" (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.f64 wC2)) (.f64 wNH)))
    (.add64 (v# 4) (.add64 (.mul64 (v# 3) (v# 7))
      (.add64 (.mul64 (v# 4) (v# 0)) (.mul64 (v# 3) (.add64 (v# 6) (v# 1)))))))))))

theorem d3nKerIR_eval (ws : List (BitVec 64)) : D1KerIR (d3nKerIR ws) (d3nKer ws) := by
  intro Γ i rh rl ρ
  simp only [d3nKerIR, Exp.evalP, Env.get, d3nKer, d3nKS]

end Mathri.Sin
