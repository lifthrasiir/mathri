/-
The binary64 kernel within `2^9` ulps (`p = 9`): degree 5 for `sin`, degree 4 for `cos`, and no
low parts of the table. With the same table and reduction,

    z = rh·rh;  ps = (rh·z)·fma(z, S2, S1);  pc = z·fma(z, C2, -1/2)
    y = sh + fma(ch, rh, fma(sh, pc, ch·(rl + ps)))

The low part `rl` of the reduction stays: without it the reduced argument is only within about
`2^-81` of `r`, and near a multiple of π, where `|sin x|` can be as small as `2^-61`, that is a
relative error of `2^-20`. The polynomials are the faithful kernel's without their last
coefficients (`d3_polys`, `d3_polyc`); the error is `2^-46·|sin a| + 2^-48·|rh| + 2^-118`
(`d3K_real`), so `d1_rel` gives `2^-44.2·|sin x|`: within `2^9` ulps.
-/
module

public import Mathri.Sin.F64.Approx
public import Mathri.Sin.F64.Fn

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats

/-- The degree-5 `sin` polynomial: the faithful one without its `h^7` term. -/
private theorem d3_polys {h : ℝ} (hh : |h| ≤ 1 / 80) :
    |Real.sin h - h - h * (h * h) * ((d1S1 : ℝ) + h * h * ((d1S2 : ℝ) + h * h * 0))| ≤
      1 / 2 ^ 37 * (|h| * (h * h)) := by
  have h1 := d1_polys hh
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hX1 : h * h ≤ 1 / 6400 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg h]
  have hP0 : 0 ≤ |h| * (h * h) := mul_nonneg (abs_nonneg h) hX0
  have c3 : |(d1S3 : ℝ)| ≤ 1 / 5000 := by unfold d1S3; push_cast; norm_num [abs_le]
  have e : Real.sin h - h - h * (h * h) * ((d1S1 : ℝ) + h * h * ((d1S2 : ℝ) + h * h * 0)) =
      (Real.sin h - h - h * (h * h) * ((d1S1 : ℝ) + h * h * ((d1S2 : ℝ) + h * h * (d1S3 : ℝ)))) +
        h * (h * h) * ((h * h) * (h * h) * (d1S3 : ℝ)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hX2 : (h * h) * (h * h) ≤ 1 / 6400 ^ 2 := by
    have := mul_le_mul hX1 hX1 hX0 (by norm_num); linarith
  have t : |h * (h * h) * ((h * h) * (h * h) * (d1S3 : ℝ))| ≤
      |h| * (h * h) * (1 / 6400 ^ 2 * (1 / 5000)) := by
    rw [abs_mul, abs_mul h, abs_of_nonneg hX0, abs_mul, abs_of_nonneg (mul_nonneg hX0 hX0)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hX2 c3 (abs_nonneg _) (by norm_num)) hP0
  have : |h| * (h * h) * (1 / 6400 ^ 2 * (1 / 5000)) + 1 / 2 ^ 52 * (|h| * (h * h)) ≤
      1 / 2 ^ 37 * (|h| * (h * h)) := by
    rw [mul_comm (|h| * (h * h)), ← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) hP0
  linarith

/-- The degree-4 `cos` polynomial: the faithful one without its `h^6` term. -/
private theorem d3_polyc {h : ℝ} (hh : |h| ≤ 1 / 80) :
    |Real.cos h - 1 - h * h * (-1 / 2 + h * h * ((d1C2 : ℝ) + h * h * 0))| ≤
      1 / 2 ^ 34 * (h * h) := by
  have h1 := d1_polyc hh
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hX1 : h * h ≤ 1 / 6400 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg h]
  have c3 : |(d1C3 : ℝ)| ≤ 1 / 700 := by unfold d1C3; push_cast; norm_num [abs_le]
  have e : Real.cos h - 1 - h * h * (-1 / 2 + h * h * ((d1C2 : ℝ) + h * h * 0)) =
      (Real.cos h - 1 - h * h * (-1 / 2 + h * h * ((d1C2 : ℝ) + h * h * (d1C3 : ℝ)))) +
        h * h * ((h * h) * (h * h) * (d1C3 : ℝ)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hX2 : (h * h) * (h * h) ≤ 1 / 6400 ^ 2 := by
    have := mul_le_mul hX1 hX1 hX0 (by norm_num); linarith
  have t : |h * h * ((h * h) * (h * h) * (d1C3 : ℝ))| ≤ h * h * (1 / 6400 ^ 2 * (1 / 700)) := by
    rw [abs_mul, abs_of_nonneg hX0, abs_mul, abs_of_nonneg (mul_nonneg hX0 hX0)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hX2 c3 (abs_nonneg _) (by norm_num)) hX0
  have : h * h * (1 / 6400 ^ 2 * (1 / 700)) + 1 / 2 ^ 52 * (h * h) ≤ 1 / 2 ^ 34 * (h * h) := by
    rw [mul_comm (h * h), ← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) hX0
  linarith

set_option maxHeartbeats 2000000 in
/-- The rounding and approximation error of the `p = 9` kernel, on real numbers. -/
private theorem d3K_real {S C SH SL CH CL h l pc ps a1 a2 a3 a4 y εt εc εs : ℝ}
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
    (ea3 : |a3 - (SH * pc + a2)| ≤ u * |SH * pc + a2| + η)
    (ea4 : |a4 - (CH * h + a3)| ≤ u * |CH * h + a3| + η)
    (ey : |y - (SH + a4)| ≤ u * |SH + a4| + η) :
    |y - (S * Real.cos (h + l) + C * Real.sin (h + l))| ≤
      1 / 2 ^ 46 * |S| + 1 / 2 ^ 48 * |h| + 1 / 2 ^ 118 := by
  obtain ⟨happ, hBA, hpc1, hps1⟩ := d1_approx hS hC hSL hCL hεt1 hεc0 (hεc1.trans (by norm_num))
    hεs0 (hεs1.trans (by norm_num)) htS htC hh hl hpc hpcb hps hpsb
  replace ea1 := weaken_η ea1; replace ea2 := weaken_η ea2; replace ea3 := weaken_η ea3
  replace ea4 := weaken_η ea4; replace ey := weaken_η ey
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hB0 : 0 ≤ |SH| := abs_nonneg SH
  have hA0 : 0 ≤ |S| := abs_nonneg S
  have hSH1 : |SH| ≤ 2 := by linarith
  -- the magnitudes before each rounding
  have hm1 : |l + ps| ≤ 1 / 20000 * |h| + 1 / 2 ^ 70 + 1 / 2 ^ 190 :=
    (abs_add_le _ _).trans (by linarith)
  have ha1 : |a1| ≤ 1 / 19000 * |h| + 2 / 2 ^ 70 := by have := abs_le_of_sub ea1; linarith
  have hm2 : |CH * a1| ≤ 1 / 19000 * |h| + 2 / 2 ^ 70 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans ha1
  have ha2 : |a2| ≤ 1 / 18000 * |h| + 3 / 2 ^ 70 := by have := abs_le_of_sub ea2; linarith
  have hSHpc : |SH * pc| ≤ 1 / 12000 * |SH| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hpc1 hB0
  have hm3 : |SH * pc + a2| ≤ 1 / 12000 * |SH| + 1 / 18000 * |h| + 3 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith)
  have ha3 : |a3| ≤ 1 / 11000 * |SH| + 1 / 17000 * |h| + 4 / 2 ^ 70 := by
    have := abs_le_of_sub ea3; linarith
  have hCHh : |CH * h| ≤ |h| := by rw [abs_mul]; exact mul_le_of_le_one_left hH0 hCH
  have hm4 : |CH * h + a3| ≤ 1 / 11000 * |SH| + 1001 / 1000 * |h| + 4 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith)
  have ha4 : |a4| ≤ 1 / 10000 * |SH| + 1002 / 1000 * |h| + 5 / 2 ^ 70 := by
    have := abs_le_of_sub ea4; linarith
  have hm5 : |SH + a4| ≤ 10001 / 10000 * |SH| + 1002 / 1000 * |h| + 5 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith)
  -- the roundings, summed
  have hround : |y - (SH + CH * h + SH * pc + CH * ps + CH * l)| ≤
      1 / 2 ^ 52 * |SH| + 1 / 2 ^ 51 * |h| + 1 / 2 ^ 119 := by
    have e : y - (SH + CH * h + SH * pc + CH * ps + CH * l) =
        (y - (SH + a4)) + (a4 - (CH * h + a3)) + (a3 - (SH * pc + a2)) + (a2 - CH * a1) +
          CH * (a1 - (l + ps)) := by ring
    rw [e]
    have hCa : |CH * (a1 - (l + ps))| ≤ |a1 - (l + ps)| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ey ea4)) ea3))
      ea2)) hCa) |>.trans ?_
    linarith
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
    mul_le_mul_of_nonneg_right (by linarith) hA0
  have hs : εs / 6400 * |h| ≤ 1 / 2 ^ 37 / 6400 * |h| :=
    mul_le_mul_of_nonneg_right (by linarith) hH0
  have e1 : (1 / 2 ^ 59 + εc / 6400) * |S| + (1 / 2 ^ 59 + εs / 6400) * |h| =
      1 / 2 ^ 59 * |S| + 1 / 2 ^ 59 * |h| + εc / 6400 * |S| + εs / 6400 * |h| := by ring
  rw [e1]
  linarith

/-- The `p = 9` kernel. -/
def d3KS (S1 S2 C2 MH sh ch rh rl : Binary64) : Binary64 :=
  let z := rh * rh
  let ps := (rh * z) * ExecFloat.Binary.fma z S2 S1
  let pc := z * ExecFloat.Binary.fma z C2 MH
  sh + ExecFloat.Binary.fma ch rh (ExecFloat.Binary.fma sh pc (ch * (rl + ps)))

/-- A step that keeps its input, `c = z·0 + c`, has no error: the degree-5 scheme is the faithful
one with a zero last coefficient. -/
private theorem triv_err (z c : ℝ) : |c - (z * 0 + c)| ≤ u * |z * 0 + c| + η := by
  rw [mul_zero, zero_add, sub_self, abs_zero]; unfold u η; positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The `p = 9` kernel program against `sin(a + rh + rl)`. -/
private theorem d3K_round {S1 S2 C2 MH sh ch rh rl : Binary64} {SL CL S C εt : ℝ}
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
    Fin64 (d3KS S1 S2 C2 MH sh ch rh rl) ∧
      |val (d3KS S1 S2 C2 MH sh ch rh rl) -
        (S * Real.cos (val rh + val rl) + C * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 46 * |S| + 1 / 2 ^ 48 * |val rh| + 1 / 2 ^ 118 := by
  dsimp only [d3KS]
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
  obtain ⟨fq1, eq1, bq1⟩ := rn_fma fz fS2 fS1 bz b2 b1 (by norm_num)
  obtain ⟨frz, erz, brz⟩ := rn_mul frh fz h1 bz (by norm_num)
  obtain ⟨fps, eps, bps⟩ := rn_mul frz fq1 brz bq1 (by norm_num)
  obtain ⟨fc1, ec1, bc1⟩ := rn_fma fz fC2 fMH bz c2 mh (by norm_num)
  obtain ⟨fpc, epc, bpc⟩ := rn_mul fz fc1 bz bc1 (by norm_num)
  rw [hMH] at ec1
  obtain ⟨hpc, hpcb⟩ := d1_cos_poly (C3 := 0) hh hC2 (by norm_num) (by norm_num) ez
    (triv_err _ _) ec1 epc hpolyc
  obtain ⟨hps, hpsb⟩ := d1_sin_poly (S3 := 0) hh hS1 hS2 (by norm_num) (by norm_num) ez erz
    (triv_err _ _) eq1 eps hpolys
  -- the tail
  obtain ⟨fa1, ea1, ba1⟩ := rn_add frl fps hl1 bps (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := rn_mul fch fa1 hCH ba1 (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := rn_fma fsh fpc fa2 hSH bpc ba2 (by norm_num)
  obtain ⟨fa4, ea4, ba4⟩ := rn_fma fch frh fa3 hCH h1 ba3 (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_add fsh fa4 hSH ba4 (by norm_num)
  exact ⟨fy, d3K_real hS hC hCH hSL hCL hεt1 (by norm_num) le_rfl (by norm_num) le_rfl htS htC hh hl
    hpc hpcb hps hpsb ea1 ea2 ea3 ea4 ey⟩

/-- The `p = 9` kernel at the table entry `i mod 256`: words `4i` and `4i + 2` only. -/
def d3Ker (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  d3KS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wS2)
    (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wNH)
    (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat) rh rl

/-- A relative error `E` with `E·2^53 ≤ 2^p` is within `2^p` ulps. -/
theorem ulp_of_rel64 {v s E : ℝ} {p : ℤ} (h : |v - s| ≤ E * |s|) (hE : E * 2 ^ 53 ≤ 2 ^ p) :
    |v - s| ≤ 2 ^ p * ulp s := by
  have hu := ulp_ge s
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hs := abs_nonneg s
  have hE' : E ≤ 2 ^ p * (1 / 2 ^ 53) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; exact hE
  have h2p : (0 : ℝ) ≤ 2 ^ p := by positivity
  calc |v - s| ≤ E * |s| := h
    _ ≤ 2 ^ p * (1 / 2 ^ 53) * |s| := mul_le_mul_of_nonneg_right hE' hs
    _ = 2 ^ p * (1 / 2 ^ 53 * |s|) := by ring
    _ ≤ 2 ^ p * ulp s := mul_le_mul_of_nonneg_left hu h2p

/-- A kernel within `E·|sin X|` with `E·2^53 ≤ 2^p` is within `2^p` ulps. -/
theorem d1KerRel_ok {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {ε E : ℝ} {p : ℤ}
    (h : D1KerRel ker ε E) (hE : E * 2 ^ 53 ≤ 2 ^ p) : D1KerOK ker p ε :=
  fun hi frh frl hh hl hrh0 hX hr hred hlow =>
    let ⟨f, e⟩ := h hi frh frl hh hl hrh0 hX hr hred hlow
    ⟨f, ulp_of_rel64 e hE⟩

/-- **The `p = 9` kernel is within `225·2^-52·|sin X|`** (`2^-44.19`). -/
theorem d3Ker_rel {T : D1Tab} (hok : T.ok = true) :
    D1KerRel (d3Ker T.ws) (1 / 2 ^ 62) (225 / 2 ^ 52) := by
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
  unfold d3Ker
  simp only [hlen, e0, e2]
  simp only [add_zero] at f0 hSH hSL htS
  obtain ⟨fy, hk⟩ := d3K_round fS1 fS2 fC2 fMH f0 f2 frh frl
    (by rw [vS1]; unfold d1S1; push_cast; norm_num [abs_le])
    (by rw [vS2]; unfold d1S2; push_cast; norm_num [abs_le])
    (by rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le]) (by rw [vMH]; push_cast; ring)
    (by rw [vC2]; exact d3_polyc hh) (by rw [vS1, vS2]; exact d3_polys hh)
    (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSH hCH hSL hCL le_rfl htS htC hh hl
  rw [← Real.sin_add] at hk
  have hrel := d1_rel (ε := 1 / 2 ^ 62) (by norm_num) (by norm_num) hk le_rfl hl hX hr hred
    (by norm_num) (by norm_num) (by linarith) hlow
  exact ⟨fy, hrel.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-- **The `p = 9` kernel is within `2^9` ulps.** -/
theorem d3Ker_ok {T : D1Tab} (hok : T.ok = true) : D1KerOK (d3Ker T.ws) 9 (1 / 2 ^ 62) :=
  d1KerRel_ok (d3Ker_rel hok) (by norm_num)

end Mathri.Sin
