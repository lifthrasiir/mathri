/-
The kernel of `Mathri.Sin.F64.AnyMode.Kernel` with FMA and with its polynomials at the head `rh` of the reduced
argument, which are then ready some 12 cycles before those at `rh + rl`. In every rounding mode `h + l` is
within `(253 + 51κ)·2^-69` of `sin(a + rh + rl)`, relatively, for `|rl| ≤ κ·2^-52·|r| + 2^-74` (`ah_rel`).
-/
module

public import Mathri.Sin.F64.AnyMode.Kernel
public import Mathri.Sin.F64.AnyMode.Fn
import all Mathri.Sin.F64.AnyMode.Kernel
import Mathri.Sin.F64.AnyMode.HeadReal
public import Mathri.Sin.F64.Table
public import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.CR.Quick
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.Sin.F64.Kernel
import Mathri.Sin.F64.Core

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The kernel on a row of the table: `(h, l)`. -/
def ahRow (m : Mode) (sh sl ch cl rh rl : Binary64) : Binary64 × Binary64 :=
  anSide m true sh sl ch cl rh (anPoly m true rh rl).1 (anPoly m true rh rl).2

/-- The entry `n` of the row `i mod 256`. -/
def ahWord (ws : List (BitVec 64)) (i n : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + n).toNat % ws.length) 0).toNat

/-- The kernel at the table's row `i mod 256`: `(h, l)`. -/
def ahKer (ws : List (BitVec 64)) (m : Mode) (i : BitVec 32) (rh rl : Binary64) : Binary64 × Binary64 :=
  ahRow m (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ahWord ws i 1#32) (ahWord ws i 2#32) (ahWord ws i 3#32) rh rl

/-- What the kernel asks of a row `(sh, sl, ch, cl)`, close to `S` and `C`. -/
structure AhRow (sh sl ch cl : Binary64) (S C : ℝ) : Prop where
  f0 : Fin64 sh
  f1 : Fin64 sl
  f2 : Fin64 ch
  f3 : Fin64 cl
  hSH : |val sh| ≤ 1
  hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|
  hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|
  hCH : |val ch| ≤ 1
  hCL : |val cl| ≤ 1 / 2 ^ 52
  hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|
  tS : |val sh + val sl - S| ≤ 1 / 2 ^ 100 * |S|
  tC : |val ch + val cl - C| ≤ 1 / 2 ^ 100

/-- It asks nothing but of the values. -/
theorem AhRow.congr {a b c d a' b' c' d' : Binary64} {S C : ℝ} (h : AhRow a b c d S C) (fa : Fin64 a')
    (fb : Fin64 b') (fc : Fin64 c') (fd : Fin64 d') (ea : val a' = val a) (eb : val b' = val b)
    (ec : val c' = val c) (ed : val d' = val d) : AhRow a' b' c' d' S C := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  constructor <;> first | assumption | (simp only [ea, eb, ec, ed]; assumption)

theorem ah_row {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) :
    AhRow (ExecFloat.Binary.ofNatBits (T.ws.getD ((i <<< 2).toNat % T.ws.length) 0).toNat)
      (ahWord T.ws i 1#32) (ahWord T.ws i 2#32) (ahWord T.ws i 3#32)
      (Real.sin (K * Real.pi / 128)) (Real.cos (K * Real.pi / 128)) := by
  obtain ⟨sh, sl, ch, cl, ⟨w0, w1, w2, w3⟩, ⟨f0, f1, f2, f3⟩, ⟨hSH, hSL, hsh0, -⟩,
    ⟨hCH, hCL, hch0, -⟩, tS, tC⟩ := qk_row hok hcr hi
  unfold ahWord
  rw [w0, w1, w2, w3]
  exact ⟨f0, f1, f2, f3, hSH, hSL, hsh0, hCH, hCL, hch0, tS, tC⟩

/-- **The polynomials**, against `cos r - 1` and `sin r - r + rl`. -/
theorem ahPoly_spec (m : Mode) (f : Bool) {r rl : Binary64} (fr : Fin64 r) (frl : Fin64 rl)
    (hρ1 : |val r| ≤ 1 / 81) (hl : |val rl| ≤ 1) :
    Fin64 (anPoly m f r rl).1 ∧ Fin64 (anPoly m f r rl).2 ∧
      |val (anPoly m f r rl).2 - (Real.cos (val r) - 1)| ≤
        21 / 10 * (1 / 4503599627370496) * (val r * val r) + 1 / 2 ^ 180 ∧
      |val (anPoly m f r rl).2| ≤ 5001 / 10000 * (val r * val r) + 1 / 2 ^ 180 ∧
      |val (anPoly m f r rl).1 - (Real.sin (val r) - val r + val rl)| ≤
        1 / 4503599627370496 * (12 / 10 * (|val r| * (val r * val r)) + |val rl|) + 1 / 2 ^ 180 ∧
      |val (anPoly m f r rl).1| ≤
        1669 / 10000 * (|val r| * (val r * val r)) + (1 + 1 / 2 ^ 49) * |val rl| + 1 / 2 ^ 180 := by
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, ⟨fS3, vS3⟩, -, -⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fNH, vNH⟩⟩ := d1PHF_consts
  obtain ⟨⟨fC4, vC4⟩, ⟨fC6, vC6⟩⟩ := qk_coeffs
  replace vNH : val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 := by rw [vNH]; norm_num
  have h1 : val r * val r ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have br : |val r| ≤ 1 := hρ1.trans (by norm_num)
  have e1 : (d1S1 : ℝ) = qkS3 := by unfold d1S1 qkS3; push_cast; norm_num
  have e2 : (d1S2 : ℝ) = qkS5 := by unfold d1S2 qkS5; push_cast; norm_num
  have e3 : (d1S3 : ℝ) = qkS7 := by unfold d1S3 qkS7; push_cast; norm_num
  rw [e1] at vS1; rw [e2] at vS2; rw [e3] at vS3
  have b1 : |val (ExecFloat.Binary.ofNatBits wS1 : Binary64)| ≤ 1 := by
    rw [vS1]; unfold qkS3; push_cast; norm_num [abs_le]
  have b2 : |val (ExecFloat.Binary.ofNatBits wS2 : Binary64)| ≤ 1 := by
    rw [vS2]; unfold qkS5; push_cast; norm_num [abs_le]
  have b3 : |val (ExecFloat.Binary.ofNatBits wS3 : Binary64)| ≤ 1 := by
    rw [vS3]; unfold qkS7; push_cast; norm_num [abs_le]
  have b4 : |val (ExecFloat.Binary.ofNatBits wqC4 : Binary64)| ≤ 1 := by
    rw [vC4]; unfold qkC4; push_cast; norm_num [abs_le]
  have b6 : |val (ExecFloat.Binary.ofNatBits wqC6 : Binary64)| ≤ 1 := by
    rw [vC6]; unfold qkC6; push_cast; norm_num [abs_le]
  have bN : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  obtain ⟨fz, ez, bz⟩ := rm_mul m fr fr br br (by norm_num)
  obtain ⟨f3, e3, g3⟩ := rm_mul m fr fz br bz (by norm_num)
  obtain ⟨f4, e4, g4⟩ := rm_mul m fz fz bz bz (by norm_num)
  obtain ⟨fp1, ep1, bp1⟩ := maM_weak m f fz fS3 fS2 bz b3 b2 (by norm_num)
  obtain ⟨fp2, ep2, bp2⟩ := maM_weak m f fz fp1 fS1 bz bp1 b1 (by norm_num)
  obtain ⟨fv, ev, -⟩ := maM_weak m f f3 fp2 frl g3 bp2 hl (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := maM_weak m f fz fC4 fNH bz b4 bN (by norm_num)
  obtain ⟨fq, eq, bq⟩ := maM_weak m f f4 fC6 fq1 g4 b6 bq1 (by norm_num)
  obtain ⟨fc, ec, -⟩ := rm_mul m fz fq bz bq (by norm_num)
  rw [vS3, vS2] at ep1; rw [vS1] at ep2; rw [vC4, vNH] at eq1; rw [vC6] at eq
  obtain ⟨c1, c2⟩ := ahM_c rfl h1 (weakenM ez) (weakenM e4) eq1 eq
    (weakenM ec)
  obtain ⟨v1, v2⟩ := ahM_v rfl h1 (weakenM ez) (weakenM e3) ep1 ep2
    ev
  exact ⟨fv, fc, c1, c2, v1, v2⟩

/-- **One row of the kernel** (`ahM_real`). -/
theorem ahSide_spec (m : Mode) (f : Bool) {sh sl ch cl rh v c : Binary64} {S C ρ L : ℝ}
    (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl) (frh : Fin64 rh)
    (fv : Fin64 v) (fc : Fin64 c)
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (htS : |val sh + val sl - S| ≤ 1 / 2 ^ 100 * |S|) (htC : |val ch + val cl - C| ≤ 1 / 2 ^ 100)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hρ : ρ = val rh) (hρ1 : |ρ| ≤ 1 / 81) (hL : |L| ≤ 1 / 2)
    (hc : |val c - (Real.cos ρ - 1)| ≤ 21 / 10 * (1 / 4503599627370496) * (ρ * ρ) + 1 / 2 ^ 180)
    (hcb : |val c| ≤ 5001 / 10000 * (ρ * ρ) + 1 / 2 ^ 180)
    (hv : |val v - (Real.sin ρ - ρ + L)| ≤
      1 / 4503599627370496 * (12 / 10 * (|ρ| * (ρ * ρ)) + |L|) + 1 / 2 ^ 180)
    (hvb : |val v| ≤ 1669 / 10000 * (|ρ| * (ρ * ρ)) + (1 + 1 / 2 ^ 49) * |L| + 1 / 2 ^ 180) :
    Fin64 (anSide m f sh sl ch cl rh v c).1 ∧ Fin64 (anSide m f sh sl ch cl rh v c).2 ∧
      |val (anSide m f sh sl ch cl rh v c).1 + val (anSide m f sh sl ch cl rh v c).2 -
          (S * Real.cos ρ + C * (Real.sin ρ + L))| ≤
        1 / 4503599627370496 * (465 / 100 * (|S| * (ρ * ρ)) + 189 / 100 * (|ρ| * (ρ * ρ)) +
          511 / 100 * |L|) + 1 / 2 ^ 94 * (|S| + |ρ|) + 1 / 2 ^ 170 ∧
      |val (anSide m f sh sl ch cl rh v c).2| ≤ 502 / 1000 * (|S| * (ρ * ρ)) +
        168 / 1000 * (|ρ| * (ρ * ρ)) + 101 / 100 * |L| + 1 / 2 ^ 45 * (|S| + |ρ|) + 1 / 2 ^ 170 := by
  obtain ⟨⟨fpe, hpe⟩, hd⟩ := an_eft m f fsh fch frh hSH hCH hh hch0 hrh0 hsh0
  dsimp only [anSide]
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg ρ
  have hP1 : |ρ| * (ρ * ρ) ≤ 1 := by
    have := mul_le_mul hρ1 h1 hX0 (by norm_num); linarith only [this]
  have brh : |val rh| ≤ 1 := hh.trans (by norm_num)
  have bsl : |val sl| ≤ 1 := by linarith only [hSL, hSH]
  have bcl : |val cl| ≤ 1 := hCL.trans (by norm_num)
  have bv : |val v| ≤ 1 := by linarith only [hvb, hP1, hL]
  have bc : |val c| ≤ 1 := by linarith only [hcb, h1]
  obtain ⟨fp, ep, bp⟩ := rm_mul m fch frh hCH brh (by norm_num)
  set p := ExecFloat.Binary.mul ch rh m
  have bpe : |val (peM m f ch rh p)| ≤ 4 := by
    rw [hpe]
    refine (abs_sub _ _).trans ((add_le_add (pm hCH brh) bp).trans (by norm_num))
  obtain ⟨fs0, es0, bs0⟩ := rm_add m fsh fp hSH bp (by norm_num)
  obtain ⟨fd, -⟩ := subM_spec m fsh fs0
    (((abs_sub _ _).trans (add_le_add hSH bs0)).trans (le_trans (by norm_num) two64_le))
  have bd : |val (ExecFloat.Binary.sub sh (ExecFloat.Binary.add sh p m) m)| ≤ 10 := by
    rw [hd]; exact ((abs_sub _ _).trans (add_le_add hSH bs0)).trans (by norm_num)
  obtain ⟨fse, ese, bse⟩ := rm_add m fd fp bd bp (by norm_num)
  rw [hd, show val sh - val (ExecFloat.Binary.add sh p m) + val p =
    val sh + val p - val (ExecFloat.Binary.add sh p m) by ring] at ese
  obtain ⟨fa1, ea1, ba1⟩ := rm_add m fse fsl bse bsl (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := maM_weak m f fcl frh fpe bcl brh bpe (by norm_num)
  obtain ⟨flo, elo, blo⟩ := rm_add m fa1 fa2 ba1 ba2 (by norm_num)
  obtain ⟨fm, em, bm⟩ := maM_weak m f fsh fc flo hSH bc blo (by norm_num)
  obtain ⟨fl, el, -⟩ := maM_weak m f fch fv fm hCH bv bm (by norm_num)
  exact ⟨fs0, fl, ahM_real hS hC hCH hSL hCL htS htC hρ rfl h1 hc hcb hv hvb (weakenM ep) hpe
    (weakenM es0) (weakenM ese) (weakenM ea1) ea2 (weakenM elo) em el⟩

/-- **The kernel's error, relative**, for a reduction `ρ = H + L` within `8·2^-69·|sin X|` of the exact one. -/
theorem ah_rel {k : ℤ} {X r H L v l κ : ℝ}
    (hv : |v - (Real.sin (k * Real.pi / 128) * Real.cos H + Real.cos (k * Real.pi / 128) * (Real.sin H + L))| ≤
      1 / 4503599627370496 * (465 / 100 * (|Real.sin (k * Real.pi / 128)| * (H * H)) +
        189 / 100 * (|H| * (H * H)) + 511 / 100 * |L|) +
        1 / 2 ^ 94 * (|Real.sin (k * Real.pi / 128)| + |H|) + 1 / 2 ^ 170)
    (hl : |l| ≤ 502 / 1000 * (|Real.sin (k * Real.pi / 128)| * (H * H)) +
      168 / 1000 * (|H| * (H * H)) + 101 / 100 * |L| +
        1 / 2 ^ 45 * (|Real.sin (k * Real.pi / 128)| + |H|) + 1 / 2 ^ 170)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 4)
    (hred : |H + L - r| ≤ 8 / 2 ^ 69 * |Real.sin X|) (hL : |L| ≤ 1 / 2 ^ 15 * |Real.sin X|)
    (hLr : |L| ≤ κ * (1 / 4503599627370496) * |r| + 1 / 2 ^ 74)
    (hlow : 1 / 2 ^ 70 ≤ |Real.sin X|) :
    |v - Real.sin X| ≤ (253 + 51 * κ) / 2 ^ 69 * |Real.sin X| ∧ |l| ≤ 1 / 4000 * |Real.sin X| := by
  have hge := qk_sin_ge k hr
  rw [← hX] at hge
  have hr81 : |r| ≤ 12285 / 1000000 := hr.trans (by linarith only [Real.pi_lt_d4])
  set a := k * Real.pi / 128 with ha
  set s := Real.sin X with hs
  have hs0 := abs_nonneg s
  have hs1 : |s| ≤ 1 := by rw [hs]; exact Real.abs_sin_le_one _
  have hL0 := abs_nonneg L
  have hr0 := abs_nonneg r
  have hS0 := abs_nonneg (Real.sin a)
  have hS : |Real.sin a| ≤ 2011 / 1000 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg, ← hX] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith only [h1, h2, hge, hs0]
  have hLt : |L| ≤ 1 / 2 ^ 55 := by
    have := mul_le_mul_of_nonneg_right hκ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496) hr0)
    linarith only [this, hLr, hr81]
  have hρr := abs_le_of_sub hred
  have hHr : |H| ≤ |r| + 8 / 2 ^ 69 * |s| + |L| := by
    have := abs_sub (H + L) L; rw [add_sub_cancel_right] at this; linarith only [this, hρr]
  have hH : |H| ≤ 123 / 10000 := by linarith only [hHr, hr81, hLt, hs1]
  have hHs : |H| ≤ 1011 / 1000 * |s| := by linarith only [hHr, hge, hL, hs0]
  have hM : |H + L / 2| ≤ |H| + |L| / 2 := by
    have := abs_add_le H (L / 2); rwa [abs_div, abs_two] at this
  have hM0 := abs_nonneg (H + L / 2)
  have hM1 : |H + L / 2| ≤ 1231 / 100000 := by linarith only [hM, hH, hLt]
  have h1 : H * H ≤ 1 / 6600 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hH hH (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hX0 := mul_self_nonneg H
  have q1 : |Real.sin a| * (H * H) ≤ 2011 / 1000 * |s| * (1 / 6600) :=
    mul_le_mul hS h1 hX0 (by positivity)
  have q2 : |H| * (H * H) ≤ 1011 / 1000 * |s| * (1 / 6600) :=
    mul_le_mul hHs h1 hX0 (by positivity)
  have hsr : |Real.sin (a + (H + L)) - s| ≤ 8 / 2 ^ 69 * |s| := by
    have h := Real.abs_sin_sub_sin_le (a + (H + L)) (a + r)
    rw [← hX, show a + (H + L) - (a + r) = H + L - r by ring] at h
    exact h.trans hred
  constructor
  swap
  · linarith only [hl, q1, q2, hS, hHs, hL, hlow, hs0]
  -- the turn from `H` to `H + L`
  have tr := ah_turn (S := Real.sin a) (H := H) (L := L) (Real.abs_cos_le_one a)
  rw [← Real.sin_add] at tr
  have hrM : |r| * |H + L / 2| ≤ 1 / 6590 := by
    refine (mul_le_mul hr81 hM1 hM0 (by norm_num)).trans (by norm_num)
  have t1 : |L| * |H + L / 2| ≤ κ * (1 / 4503599627370496) * (1 / 6590) + 1 / 2 ^ 80 := by
    have a1 := mul_le_mul_of_nonneg_right hLr hM0
    have a2 := mul_le_mul_of_nonneg_left hrM
      (mul_nonneg hκ0 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496))
    linarith only [a1, a2, hM1]
  have t2 : |Real.sin a| * (|L| * |H + L / 2|) ≤
      2011 / 1000 * |s| * (κ * (1 / 4503599627370496) * (1 / 6590) + 1 / 2 ^ 80) :=
    mul_le_mul hS t1 (mul_nonneg hL0 hM0) (by positivity)
  have t3 : |L| * ((H + L / 2) * (H + L / 2) / 2 + |L / 2| ^ 2) ≤
      (κ * (1 / 4503599627370496) * (1 / 6590) + 1 / 2 ^ 80) * (506 / 1000 * |s|) + 1 / 2 ^ 90 * |s| := by
    have b1 : |H + L / 2| / 2 ≤ 506 / 1000 * |s| := by linarith only [hM, hHs, hL, hs0]
    have b2 := mul_le_mul t1 b1 (by positivity) (by positivity)
    have b3 : |L / 2| ^ 2 ≤ 1 / 2 ^ 110 := by
      rw [abs_div, abs_two]
      exact (pow_le_pow_left₀ (by positivity) (by linarith only [hLt] : |L| / 2 ≤ 1 / 2 ^ 56) 2).trans (by norm_num)
    have b4 := mul_le_mul hL b3 (by positivity) (by positivity)
    have e : |L| * ((H + L / 2) * (H + L / 2) / 2 + |L / 2| ^ 2) =
        |L| * |H + L / 2| * (|H + L / 2| / 2) + |L| * |L / 2| ^ 2 := by
      rw [← abs_mul_abs_self (H + L / 2)]; ring
    rw [e]
    linarith only [b2, b4, hs0]
  have hκs : 0 ≤ κ * |s| := mul_nonneg hκ0 hs0
  have hκs4 : κ * |s| ≤ 4 * |s| := mul_le_mul_of_nonneg_right hκ hs0
  have e : v - s = (v - (Real.sin a * Real.cos H + Real.cos a * (Real.sin H + L))) +
      (Real.sin a * Real.cos H + Real.cos a * (Real.sin H + L) - Real.sin (a + (H + L))) +
      (Real.sin (a + (H + L)) - s) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith only [hv, tr, t2, t3, hsr, q1, q2, hS, hHs, hL, hlow, hs0, hκs]

/-- **The kernel on a row in any mode**, for `s = sin(K·π/128 + r)` and the reduced argument
`rh + rl ≈ r`: `h + l` within `(253 + 51κ)·2^-69·|s|` of `s`. -/
theorem ahRow_near (m : Mode) {sh sl ch cl : Binary64} {K : ℤ} {rh rl : Binary64} {r s κ : ℝ}
    (hR : AhRow sh sl ch cl (Real.sin (K * Real.pi / 128)) (Real.cos (K * Real.pi / 128))) (frh : Fin64 rh) (frl : Fin64 rl)
    (hs : s = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hred : |val rh + val rl - r| ≤ 8 / 2 ^ 69 * |s|) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 4)
    (hL : |val rl| ≤ 1 / 2 ^ 15 * |s|) (hLr : |val rl| ≤ κ * (1 / 4503599627370496) * |r| + 1 / 2 ^ 74)
    (hs1 : 1 / 2 ^ 70 ≤ |s|) :
    Fin64 (ahRow m sh sl ch cl rh rl).1 ∧ Fin64 (ahRow m sh sl ch cl rh rl).2 ∧
      |val (ahRow m sh sl ch cl rh rl).1 + val (ahRow m sh sl ch cl rh rl).2 - s| ≤ (253 + 51 * κ) / 2 ^ 69 * |s| ∧
      |val (ahRow m sh sl ch cl rh rl).2| ≤ 1 / 4000 * |s| := by
  have hsb : |s| ≤ 1 := by rw [hs]; exact Real.abs_sin_le_one _
  obtain ⟨f0, f1, f2, f3, hSH, hSL, hsh0, hCH, hCL, hch0, tS, tC⟩ := hR
  unfold ahRow
  have hl2 : |val rl| ≤ 1 / 2 := by linarith only [hL, hsb]
  have hh1 : |val rh| ≤ 1 / 81 := by
    have a := abs_le_of_sub hred
    have b := abs_sub (val rh + val rl) (val rl); rw [add_sub_cancel_right] at b
    linarith only [a, b, hL, hsb, hr, Real.pi_lt_d4]
  obtain ⟨fv, fc, c1, c2, v1, v2⟩ := ahPoly_spec m true frh frl hh1 (hl2.trans (by norm_num))
  obtain ⟨g1, g2, e1, e2⟩ := ahSide_spec m true f0 f1 f2 f3 frh fv fc (Real.abs_sin_le_one _)
    (Real.abs_cos_le_one _) hSH hCH hSL hCL tS tC hch0 hsh0 hh hrh0 rfl hh1 hl2 c1 c2 v1 v2
  subst hs
  exact ⟨g1, g2, ah_rel e1 e2 rfl hr hκ0 hκ hred hL hLr hs1⟩

/-- **The row and the kernel in any mode**, for `s = sin(K·π/128 + r)` and the reduced argument
`rh + rl ≈ r`: `h + l` within `(253 + 51κ)·2^-69·|s|` of `s`. -/
theorem ahKer_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {i : BitVec 32} {K : ℤ}
    {rh rl : Binary64} {r s κ : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl)
    (hs : s = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hred : |val rh + val rl - r| ≤ 8 / 2 ^ 69 * |s|) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 4)
    (hL : |val rl| ≤ 1 / 2 ^ 15 * |s|) (hLr : |val rl| ≤ κ * (1 / 4503599627370496) * |r| + 1 / 2 ^ 74)
    (hs1 : 1 / 2 ^ 70 ≤ |s|) :
    Fin64 (ahKer T.ws m i rh rl).1 ∧ Fin64 (ahKer T.ws m i rh rl).2 ∧
      |val (ahKer T.ws m i rh rl).1 + val (ahKer T.ws m i rh rl).2 - s| ≤ (253 + 51 * κ) / 2 ^ 69 * |s| ∧
      |val (ahKer T.ws m i rh rl).2| ≤ 1 / 4000 * |s| :=
  ahRow_near m (ah_row hok hcr hi) frh frl hs hr hh hrh0 hred hκ0 hκ hL hLr hs1

end Mathri.Sin
