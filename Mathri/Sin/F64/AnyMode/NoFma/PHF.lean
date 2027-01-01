/-
The floating-point steps of the FMA-free Payne–Hanek reduction (`Mathri.NoFma.nfPHF`) in any
rounding mode `m`. The steps that are exact in round-to-nearest stay exact, except `(v2 - sv) + v1`
and the Fast2Sum of `a + b`: there the error is only bounded, by twice an ulp of round-to-nearest.
The result is within `2^-74·|V| + 2^-129` of `V·π/128`.
-/
module

public import Mathri.Sin.F64.NoFma.PHF
public import Mathri.F64.Mode
import Mathri.F64.ModeNear
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Sin.F64.AnyMode.Kernel

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.NoFma (wQ1 wQ2 qQ1 qQ2 hi hi_spec onGrid_mul_split)

set_option exponentiation.threshold 2000

/-- The floating-point steps of `nfPHF`, every operation in the mode `m`. -/
noncomputable def nfPHFM (m : Mode) (f2 f1 f0 : Binary64) : Binary64 × Binary64 :=
  let Q1 : Binary64 := ExecFloat.Binary.ofNatBits wQ1
  let Q2 : Binary64 := ExecFloat.Binary.ofNatBits wQ2
  let v2 := ExecFloat.Binary.add
    (ExecFloat.Binary.mul f2 (ExecFloat.Binary.ofNatBits wT53 : Binary64) m)
    (ExecFloat.Binary.ofNatBits wNH : Binary64) m
  let v1 := ExecFloat.Binary.mul f1 (ExecFloat.Binary.ofNatBits wT105 : Binary64) m
  let v0 := ExecFloat.Binary.mul f0 (ExecFloat.Binary.ofNatBits wT157 : Binary64) m
  let sv := ExecFloat.Binary.add v2 v1 m
  let lo := ExecFloat.Binary.add
    (ExecFloat.Binary.add (ExecFloat.Binary.sub v2 sv m) v1 m) v0 m
  let svh := hi sv 26
  let a := ExecFloat.Binary.mul svh Q1 m
  let b := ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.sub sv svh m) Q1 m)
    (ExecFloat.Binary.mul sv Q2 m) m
  let rh := ExecFloat.Binary.add a b m
  (rh, ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub a rh m) b m)
    (ExecFloat.Binary.mul lo Q1 m) m)

set_option maxRecDepth 10000 in
private theorem anQ_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wQ1 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wQ1 : Binary64) = qQ1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wQ2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wQ2 : Binary64) = qQ2) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-- `Q1 + Q2` against `π/128`. -/
private theorem an_Q12 : |(qQ1 : ℝ) + qQ2 - Real.pi / 128| ≤ 1 / 2 ^ 84 := by
  have h := d1_P12
  have hq : |((qQ1 + qQ2 - (884279719003555 / 2 ^ 55 + qP2) : ℚ) : ℝ)| 
      ≤ 1 / 2 ^ 84 - 1 / 2 ^ 113 := by
    unfold qQ1 qQ2 qP2; push_cast; norm_num [abs_le]
  push_cast at hq
  rw [abs_le] at h hq ⊢; constructor <;> linarith only [h.1, h.2, hq.1, hq.2]

/-- Fast2Sum's three steps, each rounded in some mode: `s + t ≈ a + b`, the error of second order in
`a + b` and first in `b` alone. -/
private theorem an_f2s_real {a b s d t : ℝ}
    (hs : |s - (a + b)| ≤ 1 / 4503599627370496 * |a + b| + 1 / 2 ^ 200)
    (hd : |d - (a - s)| ≤ 1 / 4503599627370496 * |a - s| + 1 / 2 ^ 200)
    (ht : |t - (d + b)| ≤ 1 / 4503599627370496 * |d + b| + 1 / 2 ^ 200) :
    |s + t - (a + b)| ≤ 1 / 2 ^ 51 * |b| + 1 / 2 ^ 102 * |a + b| + 1 / 2 ^ 196 ∧
      |t| ≤ 1001 / 1000 / 2 ^ 52 * (|a + b| + |b|) + 1 / 2 ^ 196 := by
  obtain ⟨e1, he1⟩ : ∃ e, e = s - (a + b) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e, e = d - (a - s) := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ e, e = t - (d + b) := ⟨_, rfl⟩
  rw [← he1] at hs; rw [← he2] at hd; rw [← he3] at ht
  have h1 : |a - s| ≤ |b| + |e1| := by
    rw [show a - s = -(b + e1) by rw [he1]; ring, abs_neg]; exact abs_add_le _ _
  have h2 : |d + b| ≤ |e1| + |e2| := by
    rw [show d + b = e2 - e1 by rw [he1, he2]; ring, add_comm |e1|]; exact abs_sub _ _
  have e : s + t - (a + b) = e2 + e3 := by rw [he1] at he1; rw [he2, he3]; ring
  have et : t = d + b + e3 := by rw [he3]; ring
  have h3 : |t| ≤ |d + b| + |e3| := by rw [et]; exact abs_add_le _ _
  have h4 := abs_add_le e2 e3
  rw [e]
  constructor
  · linarith only [h1, h2, h4, hs, hd, ht, abs_nonneg b, abs_nonneg (a + b), abs_nonneg e1,
      abs_nonneg e2]
  · linarith only [h1, h2, h3, hs, hd, ht, abs_nonneg b, abs_nonneg (a + b), abs_nonneg e1,
      abs_nonneg e2]

/-- The sizes of the terms before `b`: from `|S| ≤ 1/2`, with `c = Q1`. -/
private theorem an_PHF_b {S sv svl b1 b2 b Q2 c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 40)
    (hsv : |sv - S| ≤ 1 / 4503599627370496 * |S| + 1 / 2 ^ 200)
    (hsvl : |svl| ≤ 1 / 2 ^ 26 * |sv|) (hQ2 : |Q2| ≤ 1 / 2 ^ 29)
    (hb1 : |b1 - svl * c| ≤ 1 / 4503599627370496 * |svl * c| + 1 / 2 ^ 200)
    (hb2 : |b2 - sv * Q2| ≤ 1 / 4503599627370496 * |sv * Q2| + 1 / 2 ^ 200)
    (hb : |b - (b1 + b2)| ≤ 1 / 4503599627370496 * |b1 + b2| + 1 / 2 ^ 200) :
    |sv| ≤ (1 + 1 / 2 ^ 52) * |S| + 1 / 2 ^ 200 ∧ |S| ≤ (1 + 1 / 2 ^ 51) * |sv| + 1 / 2 ^ 199 ∧
      |b| ≤ 1 / 2 ^ 28 * |sv| + 1 / 2 ^ 197 ∧ |b1 + b2| ≤ 1 / 2 ^ 27 * |sv| + 1 / 2 ^ 197 ∧
      |svl * c| ≤ 1 / 2 ^ 31 * |sv| ∧ |sv * Q2| ≤ 1 / 2 ^ 29 * |sv| := by
  have hS0 := abs_nonneg S
  have hsv0 := abs_nonneg sv
  have bsv : |sv| ≤ (1 + 1 / 2 ^ 52) * |S| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hsv; linarith only [this]
  have bS : |S| ≤ (1 + 1 / 2 ^ 51) * |sv| + 1 / 2 ^ 199 := by
    rw [abs_sub_comm] at hsv
    have := abs_le_of_sub hsv; linarith only [this, hS0]
  have t1 : |svl * c| ≤ 1 / 2 ^ 31 * |sv| := by
    have := pm hsvl (show |c| ≤ 1 / 40 by rw [abs_of_nonneg hc0]; exact hc1)
    linarith only [this, hsv0]
  have t2 : |sv * Q2| ≤ 1 / 2 ^ 29 * |sv| := by
    have := pm (le_refl |sv|) hQ2; linarith only [this]
  have bb1 := abs_le_of_sub hb1
  have bb2 := abs_le_of_sub hb2
  have b12 : |b1 + b2| ≤ |b1| + |b2| := abs_add_le _ _
  have b12' : |b1 + b2| ≤ (1 / 2 ^ 31 + 1 / 2 ^ 29) * (1 + 1 / 2 ^ 52) * |sv| + 1 / 2 ^ 198 := by
    linarith only [b12, bb1, bb2, t1, t2]
  refine ⟨bsv, bS, ?_, ?_, t1, t2⟩
  · have := abs_le_of_sub hb; linarith only [this, b12', hsv0]
  · linarith only [b12', hsv0]

/-- `lo` against `E + v0`, `E = S - sv`, and `E` against `S`. -/
theorem an_PHF_lo {S v0 sv ev lo : ℝ} (hv0 : |v0| ≤ 1 / 2 ^ 105)
    (hsv : |sv - S| ≤ 1 / 4503599627370496 * |S| + 1 / 2 ^ 200)
    (hev : |ev - (S - sv)| ≤ 1 / 4503599627370496 * |S - sv| + 1 / 2 ^ 200)
    (hlo : |lo - (ev + v0)| ≤ 1 / 4503599627370496 * |ev + v0| + 1 / 2 ^ 200) :
    |S - sv| ≤ 1 / 2 ^ 52 * |S| + 1 / 2 ^ 200 ∧
      |lo - (S - sv + v0)| ≤ 1 / 2 ^ 102 * |S| + 1 / 2 ^ 156 ∧
      |lo| ≤ (1 + 1 / 2 ^ 49) / 2 ^ 52 * |S| + 101 / 100 / 2 ^ 105 := by
  have hS0 := abs_nonneg S
  have hv00 := abs_nonneg v0
  have hE : |S - sv| ≤ 1 / 2 ^ 52 * |S| + 1 / 2 ^ 200 := by
    rw [abs_sub_comm]; linarith only [hsv]
  have bev : |ev| ≤ (1 + 1 / 2 ^ 52) * |S - sv| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hev; linarith only [this]
  have t : |ev + v0| ≤ |ev| + |v0| := abs_add_le _ _
  have hd : |lo - (S - sv + v0)| ≤ 1 / 2 ^ 102 * |S| + 1 / 2 ^ 156 := by
    have e : lo - (S - sv + v0) = (lo - (ev + v0)) + (ev - (S - sv)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [hlo, hev, t, bev, hv0, hE, hS0]
  refine ⟨hE, hd, ?_⟩
  have h1 := abs_le_of_sub hd
  have h2 := abs_add_le (S - sv) v0
  linarith only [h1, h2, hE, hv0, hS0]

/-- **The real half.** `S + v0` is the fraction `V`, `c = Q1` the first 23 bits of `π/128`; each
hypothesis is one rounding in some mode. -/
private theorem an_PHF_real {S v0 sv ev lo svh b1 b2 b rh d t p2 rl Q2 P c : ℝ}
    (hc2 : 1 / 41 ≤ c) (hc3 : c ≤ 2455 / 100000)
    (hS : |S| ≤ 1 / 2) (hv0 : |v0| ≤ 1 / 2 ^ 105)
    (hsv : |sv - S| ≤ 1 / 4503599627370496 * |S| + 1 / 2 ^ 200)
    (hev : |ev - (S - sv)| ≤ 1 / 4503599627370496 * |S - sv| + 1 / 2 ^ 200)
    (hlo : |lo - (ev + v0)| ≤ 1 / 4503599627370496 * |ev + v0| + 1 / 2 ^ 200)
    (hsvl : |sv - svh| ≤ 1 / 2 ^ 26 * |sv|) (hsvh : |svh| ≤ |sv|)
    (hb1 : |b1 - (sv - svh) * c| ≤ 1 / 4503599627370496 * |(sv - svh) * c| + 1 / 2 ^ 200)
    (hb2 : |b2 - sv * Q2| ≤ 1 / 4503599627370496 * |sv * Q2| + 1 / 2 ^ 200)
    (hb : |b - (b1 + b2)| ≤ 1 / 4503599627370496 * |b1 + b2| + 1 / 2 ^ 200)
    (hrh : |rh - (svh * c + b)| ≤ 1 / 4503599627370496 * |svh * c + b| + 1 / 2 ^ 200)
    (hd : |d - (svh * c - rh)| ≤ 1 / 4503599627370496 * |svh * c - rh| + 1 / 2 ^ 200)
    (ht : |t - (d + b)| ≤ 1 / 4503599627370496 * |d + b| + 1 / 2 ^ 200)
    (hp2 : |p2 - lo * c| ≤ 1 / 4503599627370496 * |lo * c| + 1 / 2 ^ 200)
    (hrl : |rl - (t + p2)| ≤ 1 / 4503599627370496 * |t + p2| + 1 / 2 ^ 200)
    (hQ2 : |Q2| ≤ 1 / 2 ^ 29) (hP : |c + Q2 - P| ≤ 1 / 2 ^ 84) :
    |rh + rl - (S + v0) * P| ≤ 1 / 2 ^ 74 * |S| + 1 / 2 ^ 130 ∧ |rh| ≤ 1 / 80 ∧
      |rl| ≤ 3 / 2 ^ 52 * |rh| + 1 / 2 ^ 100 ∧ |sv| ≤ 42 * |rh| + 1 / 2 ^ 190 := by
  have hc0 : (0 : ℝ) ≤ c := le_trans (by norm_num) hc2
  have hc1 : c ≤ 1 / 40 := hc3.trans (by norm_num)
  have ac : |c| = c := abs_of_nonneg hc0
  have hS0 := abs_nonneg S
  have hsv0 := abs_nonneg sv
  obtain ⟨bsv, bS, bb, b12, tsvl, tb2⟩ := an_PHF_b (svl := sv - svh) hc0 hc1 hsv hsvl hQ2 hb1 hb2 hb
  obtain ⟨bE, dlo, blo⟩ := an_PHF_lo hv0 hsv hev hlo
  -- `a + b`
  have tsvc : |sv| * c ≤ |sv| * (2455 / 100000) := mul_le_mul_of_nonneg_left hc3 hsv0
  have tsvc1 : |sv| * (1 / 41) ≤ |sv| * c := mul_le_mul_of_nonneg_left hc2 hsv0
  have ta : |svh * c| ≤ |sv| * c := by
    rw [abs_mul, ac]; exact mul_le_mul_of_nonneg_right hsvh hc0
  have tab : |svh * c + b| ≤ |sv| * c + 1 / 2 ^ 28 * |sv| + 1 / 2 ^ 197 :=
    (abs_add_le _ _).trans (by linarith only [ta, bb])
  obtain ⟨hF, hFt⟩ := an_f2s_real hrh hd ht
  -- `rh` against `sv`
  have brh : |rh| ≤ (1 + 1 / 2 ^ 52) * |svh * c + b| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hrh; linarith only [this]
  have brh' : |svh * c + b| ≤ (1 + 1 / 2 ^ 51) * |rh| + 1 / 2 ^ 199 := by
    rw [abs_sub_comm] at hrh
    have := abs_le_of_sub hrh; linarith only [this, abs_nonneg (svh * c + b)]
  have low : |sv| * c ≤ |svh * c + b| + 1 / 2 ^ 27 * |sv| + 1 / 2 ^ 197 := by
    have h1 := abs_sub (svh * c + b) b
    rw [add_sub_cancel_right, abs_mul, ac] at h1
    have h2 : |sv| ≤ |svh| + |sv - svh| := by
      have := abs_add_le svh (sv - svh); rwa [add_sub_cancel] at this
    have h3 := mul_le_mul_of_nonneg_right h2 hc0
    have h4 := mul_le_mul_of_nonneg_left hc1 (abs_nonneg (sv - svh))
    linarith only [h1, h3, h4, hsvl, bb, hsv0]
  have svc : |sv| * c ≤ (1 + 1 / 2 ^ 20) * |rh| + 1 / 2 ^ 190 := by
    linarith only [low, brh', tsvc1, abs_nonneg rh]
  have hsvrh : |sv| ≤ 42 * |rh| + 1 / 2 ^ 190 := by
    linarith only [low, brh', tsvc1, abs_nonneg rh, hsv0]
  -- `p2`
  have tp2 : |lo * c| = |lo| * c := by rw [abs_mul, ac]
  have tloc : |lo| * c ≤ |lo| * (1 / 40) := mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
  have bp2 : |p2| ≤ (1 + 1 / 2 ^ 52) * (|lo| * c) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hp2; linarith only [this, tp2]
  have btp : |t + p2| ≤ |t| + |p2| := abs_add_le _ _
  refine ⟨?_, ?_, ?_, hsvrh⟩
  · have e : rh + rl - (S + v0) * P = (rh + t - (svh * c + b)) + (rl - (t + p2)) + (p2 - lo * c) +
        (lo - (S - sv + v0)) * c + sv * (c + Q2 - P) + (S - sv + v0) * (c - P) + (b - (b1 + b2)) +
        (b1 - (sv - svh) * c) + (b2 - sv * Q2) := by ring
    have hcP : |c - P| ≤ 1 / 2 ^ 28 := by
      have := abs_sub (c + Q2 - P) Q2
      rw [show c + Q2 - P - Q2 = c - P by ring] at this
      linarith only [this, hP, hQ2]
    have t1 : |sv * (c + Q2 - P)| ≤ |sv| * (1 / 2 ^ 84) := pm le_rfl hP
    have bEv : |S - sv + v0| ≤ 1 / 2 ^ 52 * |S| + 1 / 2 ^ 104 := by
      have := abs_add_le (S - sv) v0
      linarith only [this, bE, hv0]
    have t2 := pm bEv hcP
    have t3 : |(lo - (S - sv + v0)) * c| ≤ (1 / 2 ^ 102 * |S| + 1 / 2 ^ 156) * (1 / 40) :=
      pm dlo (by rw [ac]; exact hc1)
    have bsv' : |sv| ≤ (1 + 1 / 2 ^ 52) * |S| + 1 / 2 ^ 200 := bsv
    have a9 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ,
        |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9| ≤
          |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| := by
      intro x1 x2 x3 x4 x5 x6 x7 x8 x9
      have := abs_add6 x1 x2 x3 x4 x5 x6
      have h7 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7
      have h8 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8
      have h9 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) x9
      linarith only [this, h7, h8, h9]
    rw [e]
    refine (a9 _ _ _ _ _ _ _ _ _).trans ?_
    have hbs : |b| ≤ 1 / 2 ^ 27 * |S| + 1 / 2 ^ 196 := by linarith only [bb, bsv, hS0]
    have habs : |svh * c + b| ≤ 1 / 2 ^ 5 * |S| + 1 / 2 ^ 196 := by
      linarith only [tab, tsvc, bsv, hS0, hsv0]
    have hts : |t| ≤ 1 / 2 ^ 56 * |S| + 1 / 2 ^ 195 := by
      linarith only [hFt, habs, hbs, hS0]
    have hps : |p2| ≤ 1 / 2 ^ 57 * |S| + 1 / 2 ^ 110 := by
      linarith only [bp2, tloc, blo, hS0, abs_nonneg lo]
    have hlc : |lo * c| ≤ 1 / 2 ^ 57 * |S| + 1 / 2 ^ 110 := by
      linarith only [tp2, tloc, blo, hS0]
    have hsvS : |sv| ≤ 2 * |S| + 1 / 2 ^ 200 := by linarith only [bsv, hS0]
    linarith only [hF, hrl, hp2, t1, t2, t3, hb, hb1, hb2, b12, tsvl, tb2, hbs, habs, btp, hts, hps,
      hlc, hsvS, hS0]
  · have hsvb : |sv| ≤ 1 / 2 + 1 / 2 ^ 50 := by linarith only [bsv, hS]
    linarith only [brh, tab, tsvc, hsvb, hsv0]
  · have brl : |rl| ≤ (1 + 1 / 2 ^ 52) * |t + p2| + 1 / 2 ^ 200 := by
      have := abs_le_of_sub hrl; linarith only [this]
    have hrh0 := abs_nonneg rh
    have hsvb : |sv| ≤ 42 * |rh| + 1 / 2 ^ 190 := hsvrh
    have hbs : |b| ≤ 1 / 2 ^ 22 * |rh| + 1 / 2 ^ 188 := by linarith only [bb, hsvb, hrh0]
    have hab : |svh * c + b| ≤ (1 + 1 / 2 ^ 51) * |rh| + 1 / 2 ^ 199 := brh'
    have hts : |t| ≤ 1002 / 1000 / 2 ^ 52 * |rh| + 1 / 2 ^ 180 := by
      linarith only [hFt, hab, hbs, hrh0]
    have hloc : |lo| * c ≤ (1 + 1 / 2 ^ 48) / 2 ^ 52 * (|sv| * c) + 1 / 2 ^ 108 := by
      have h1 : |lo| ≤ (1 + 1 / 2 ^ 48) / 2 ^ 52 * |sv| + 102 / 100 / 2 ^ 105 := by
        linarith only [blo, bS, hsv0]
      have h2 := mul_le_mul_of_nonneg_right h1 hc0
      have h3 : (0 : ℝ) ≤ |sv| * c := mul_nonneg hsv0 hc0
      linarith only [h2, h3, hc1, blo, bS, tloc, hsv0]
    have hps : |p2| ≤ 1002 / 1000 / 2 ^ 52 * |rh| + 1 / 2 ^ 107 := by
      linarith only [bp2, hloc, svc, hrh0]
    linarith only [brl, btp, hts, hps, hrh0]

private theorem an_rnd (m : Mode) {x z : ℝ} (h : x = Model.roundAt fmt z m) :
    |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200 := by
  rw [h]; exact weakenM (roundAtM_err m z)

private theorem an_le {x z B : ℝ} (h : |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 200)
    (hz : |z| ≤ B) : |x| ≤ 2 * B + 1 / 2 ^ 199 := by
  have h1 := abs_le_of_sub h; have h2 := abs_nonneg z; linarith only [h1, h2, hz]

theorem an_add (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (h : |val a + val b| ≤ B) (hB : B ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤
        1 / 4503599627370496 * |val a + val b| + 1 / 2 ^ 200 ∧
      |val (ExecFloat.Binary.add a b m)| ≤ 2 * B + 1 / 2 ^ 199 := by
  obtain ⟨f, v⟩ := addM_spec m fa fb (h.trans (hB.trans two64_le))
  exact ⟨f, an_rnd m v, an_le (an_rnd m v) h⟩

private theorem an_sub (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (h : |val a - val b| ≤ B) (hB : B ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.sub a b m) ∧
      |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤
        1 / 4503599627370496 * |val a - val b| + 1 / 2 ^ 200 ∧
      |val (ExecFloat.Binary.sub a b m)| ≤ 2 * B + 1 / 2 ^ 199 := by
  obtain ⟨f, v⟩ := subM_spec m fa fb (h.trans (hB.trans two64_le))
  exact ⟨f, an_rnd m v, an_le (an_rnd m v) h⟩

theorem an_mul (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (h : |val a * val b| ≤ B) (hB : B ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤
        1 / 4503599627370496 * |val a * val b| + 1 / 2 ^ 200 ∧
      |val (ExecFloat.Binary.mul a b m)| ≤ 2 * B + 1 / 2 ^ 199 := by
  obtain ⟨f, v⟩ := mulM_spec m fa fb (h.trans (hB.trans two64_le))
  exact ⟨f, an_rnd m v, an_le (an_rnd m v) h⟩

/-- `v2 - RM(v2 + v1)` is exact: `v2` a multiple of `2^-53`, `0 ≤ v1 < 2^-53` a
    multiple of `2^-105`. -/
private theorem an_d1_f2s (m : Mode) {v2 v1 : Binary64} (hv2f : Fin64 v2) (hv1f : Fin64 v1) {a : ℤ}
    {b : ℕ} (hv2 : val v2 = a * 2 ^ (-53 : ℤ)) (hv1 : val v1 = b * 2 ^ (-105 : ℤ)) (hb : b < 2 ^ 52)
    (hs : |val v2 + val v1| ≤ 1 / 2) :
    OnGrid (val v2 - Model.roundAt fmt (val v2 + val v1) m) := by
  by_cases h1 : b = 0
  · have : val v2 + val v1 = val v2 := by rw [hv1, h1]; simp
    rw [this, roundAtM_of_onGrid m (onGrid_val hv2f), sub_self]; exact onGrid_zero
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
  have hb2 : (b : ℝ) < 2 ^ 52 := by exact_mod_cast hb
  have hp := two_zpow_pos (-105)
  have hv1p : 0 < val v1 := by rw [hv1]; exact mul_pos (lt_of_lt_of_le one_pos hb1) hp
  have hv1ne : -val v1 ≠ 0 := neg_ne_zero.2 hv1p.ne'
  obtain ⟨E, hE1, hE2⟩ := exists_binade hv1ne
  rw [abs_neg, abs_of_pos hv1p] at hE1 hE2
  have hEu : E ≤ -54 := by
    have : (2 : ℝ) ^ E < 2 ^ (-53 : ℤ) := by
      refine hE1.trans_lt ?_
      rw [hv1, show (-53 : ℤ) = 52 + -105 by norm_num, zpow_add₀ (by norm_num)]
      have : (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 := by norm_num
      rw [this]; exact mul_lt_mul_of_pos_right hb2 hp
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hEl : -106 ≤ E := by
    have : (2 : ℝ) ^ (-106 : ℤ) < 2 ^ (E + 1) := by
      refine lt_of_le_of_lt ?_ hE2
      rw [hv1, show (-106 : ℤ) = -1 + -105 by norm_num, zpow_add₀ (by norm_num)]
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      have : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [this]; linarith only [hb1]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have := sub_round_onGridM m (a := val v2) (b := -val v1) (-53) E ⟨a, hv2⟩
    (onGrid_neg (onGrid_val hv1f)) (by rw [abs_neg, abs_of_pos hv1p]; exact hE1)
    (by rw [abs_neg, abs_of_pos hv1p]; exact hE2) (by omega)
    (by
      rw [sub_neg_eq_add, show (-53 : ℤ) + 53 = 0 by norm_num, zpow_zero]
      exact lt_of_le_of_lt hs (by norm_num))
    (by omega)
  rwa [sub_neg_eq_add] at this

theorem an_scale {n c B : ℝ} (h0 : 0 ≤ n) (hn : n < B) (hc0 : 0 ≤ c) (hc : B * c ≤ 1) :
    |n * c| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg h0 hc0)]
  exact (mul_le_mul_of_nonneg_right hn.le hc0).trans hc

set_option maxRecDepth 10000 in
/-- **The sum of the chunks in any mode**: `sv + lo` close to `S + n0/2^157`, `S = v2 + v1`, by a Fast2Sum
whose last steps are rounded (`ev ≈ S - sv`). -/
theorem an_svlo (m : Mode) {v2 v1 v0 : Binary64} {n2 n1 n0 : ℕ} (hv2f : Fin64 v2) (hv1f : Fin64 v1)
    (hv0f : Fin64 v0) (hv2v : val v2 = n2 / 2 ^ 53 - 1 / 2) (hv1v : val v1 = n1 / 2 ^ 105)
    (hv0v : val v0 = n0 / 2 ^ 157) (hn2 : n2 < 2 ^ 53) (hn1 : n1 < 2 ^ 52) (hn0 : n0 < 2 ^ 52) :
    ∃ S w0 : ℝ, S = (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 ∧ w0 = (n0 : ℝ) / 2 ^ 157 ∧ |S| ≤ 1 / 2 ∧
      |w0| ≤ 1 / 2 ^ 105 ∧ ∃ sv lo : Binary64, sv = ExecFloat.Binary.add v2 v1 m ∧
      lo = ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub v2 sv m) v1 m) v0 m ∧
      Fin64 sv ∧ |val sv - S| ≤ 1 / 4503599627370496 * |S| + 1 / 2 ^ 200 ∧
      |val sv| ≤ 2 * (1 / 2) + 1 / 2 ^ 199 ∧ (val sv = 0 ∨ (2 : ℝ) ^ (-106 : ℤ) ≤ |val sv|) ∧
      Fin64 lo ∧ |val lo| ≤ 2 * 10 + 1 / 2 ^ 199 ∧ ∃ ev : ℝ,
        |ev - (S - val sv)| ≤ 1 / 4503599627370496 * |S - val sv| + 1 / 2 ^ 200 ∧
        |val lo - (ev + w0)| ≤ 1 / 4503599627370496 * |ev + w0| + 1 / 2 ^ 200 := by
  have hn2' : (n2 : ℝ) < 2 ^ 53 := by exact_mod_cast hn2
  have hn1' : (n1 : ℝ) < 2 ^ 52 := by exact_mod_cast hn1
  have hn0' : (n0 : ℝ) < 2 ^ 52 := by exact_mod_cast hn0
  have hn20 : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  have big : (1000 : ℝ) ≤ 2 ^ 64 := by norm_num
  have one23 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hv2b : |(n2 : ℝ) / 2 ^ 53 - 1 / 2| ≤ 1 := by
    have h0 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
    have h1 : (n2 : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hn2'.le
    rw [abs_le]; constructor <;> linarith only [h0, h1]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 := ⟨_, rfl⟩
  have hSb : |S| ≤ 1 / 2 := by
    rw [abs_le]; constructor
    · have a2 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
      have a1 : (0 : ℝ) ≤ n1 / 2 ^ 105 := by positivity
      linarith only [a1, a2, hS]
    · have b0 : (n2 : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast (show n2 + 1 ≤ 2 ^ 53 by omega)
      have b1 : (n1 : ℝ) / 2 ^ 105 ≤ 1 / 2 ^ 53 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hn1']
      have b2 : (n2 : ℝ) / 2 ^ 53 ≤ (2 ^ 53 - 1) / 2 ^ 53 := by gcongr; linarith only [b0]
      have e : ((2 : ℝ) ^ 53 - 1) / 2 ^ 53 = 1 - 1 / 2 ^ 53 := by norm_num
      linarith only [b1, b2, e, hS]
  have hSv : val v2 + val v1 = S := by rw [hv2v, hv1v, hS]
  have hSi : S = (((n2 : ℤ) - 2 ^ 52) * 2 ^ 52 + n1 : ℤ) * (1 / 2 ^ 105) := by
    rw [hS]; push_cast; ring
  -- sv = RM(S)
  obtain ⟨hsvf, hsvv⟩ := addM_spec m hv2f hv1f (by
    rw [hSv]; exact (hSb.trans (by norm_num)).trans one23)
  rw [hSv] at hsvv
  have hsve := an_rnd m hsvv
  have hsvb := an_le hsve hSb
  generalize hsvd : ExecFloat.Binary.add v2 v1 m = sv at hsvf hsvv hsve hsvb
  -- `v2 - sv`, exactly
  have hdg : OnGrid (val v2 - val sv) := by
    have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    have e105 : (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 := by norm_num
    have := an_d1_f2s m hv2f hv1f (a := (n2 : ℤ) - 2 ^ 52) (b := n1)
      (by rw [hv2v, e53]; push_cast; ring) (by rw [hv1v, e105]; ring) hn1 (by rw [hSv]; exact hSb)
    rwa [hSv, ← hsvv] at this
  have hv2b' : |val v2| ≤ 1 := by rw [hv2v]; exact hv2b
  obtain ⟨hdf, hdv⟩ := subM_exact m hv2f hsvf (by
    refine le_trans ?_ (big.trans two64_le)
    have := abs_sub (val v2) (val sv)
    linarith only [this, hv2b', hsvb]) hdg
  generalize hd0d : ExecFloat.Binary.sub v2 sv m = d0 at hdf hdv
  -- ev = RM(S - sv)
  have hES : val d0 + val v1 = S - val sv := by rw [hdv, ← hSv]; ring
  have hEb : |val d0 + val v1| ≤ 2 := by
    rw [hES]; have := abs_sub S (val sv); linarith only [this, hSb, hsvb]
  obtain ⟨hevf, heve, hevb⟩ := an_add m hdf hv1f hEb (by norm_num)
  rw [hES] at heve
  generalize hevd : ExecFloat.Binary.add d0 v1 m = ev at hevf heve hevb
  -- lo = RM(ev + v0)
  obtain ⟨w0, hw0⟩ : ∃ w : ℝ, w = (n0 : ℝ) / 2 ^ 157 := ⟨_, rfl⟩
  rw [← hw0] at hv0v
  have hw0b : |w0| ≤ 1 / 2 ^ 105 := by
    rw [hw0, abs_of_nonneg (by positivity), div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [hn0']
  have hlob0 : |val ev + val v0| ≤ 10 := by
    have := abs_add_le (val ev) (val v0)
    rw [hv0v] at this ⊢; linarith only [this, hevb, hw0b]
  obtain ⟨hlof, hlove, hlob⟩ := an_add m hevf hv0f hlob0 (by norm_num)
  rw [hv0v] at hlove
  generalize hlod : ExecFloat.Binary.add ev v0 m = lo at hlof hlove hlob
  -- `sv` is zero or at least `2^-106`
  have hsv0 : val sv = 0 ∨ (2 : ℝ) ^ (-106 : ℤ) ≤ |val sv| := by
    by_cases hm : ((n2 : ℤ) - 2 ^ 52) * 2 ^ 52 + n1 = 0
    · left
      have : S = 0 := by rw [hSi, hm]; simp
      rw [hsvv, this]; exact roundAtM_of_onGrid m onGrid_zero
    · right
      have hm1 : (1 : ℝ) ≤ |((((n2 : ℤ) - 2 ^ 52) * 2 ^ 52 + n1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
      have hS105 : 1 / 2 ^ 105 ≤ |S| := by
        rw [hSi, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 105)]
        exact le_mul_of_one_le_left (by norm_num) hm1
      rw [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num]
      rw [abs_sub_comm] at hsve
      have := abs_le_of_sub hsve
      linarith only [this, hS105, hSb]
  exact ⟨S, w0, hS, hw0, hSb, hw0b, sv, lo, rfl, by rw [hd0d, hevd, hlod], hsvf, hsve, hsvb, hsv0, hlof,
    hlob, val ev, heve, hlove⟩

set_option maxRecDepth 10000 in
/-- **The floating-point steps in any mode.** `f2`, `f1`, `f0` hold the chunks `n2 < 2^53`,
`n1, n0 < 2^52`; `V = n2/2^53 - 1/2 + n1/2^105 + n0/2^157`. -/
theorem nfPHFM_spec (m : Mode) {f2 f1 f0 : Binary64} {n2 n1 n0 : ℕ} (hf2 : Fin64 f2)
    (hf1 : Fin64 f1)
    (hf0 : Fin64 f0) (hv2 : val f2 = n2) (hv1 : val f1 = n1) (hv0 : val f0 = n0)
    (hn2 : n2 < 2 ^ 53) (hn1 : n1 < 2 ^ 52) (hn0 : n0 < 2 ^ 52) :
    Fin64 (nfPHFM m f2 f1 f0).1 ∧ Fin64 (nfPHFM m f2 f1 f0).2 ∧
      |val (nfPHFM m f2 f1 f0).1| ≤ 1 / 80 ∧
      |val (nfPHFM m f2 f1 f0).2| ≤ 3 / 2 ^ 52 * |val (nfPHFM m f2 f1 f0).1| + 1 / 2 ^ 100 ∧
      (val (nfPHFM m f2 f1 f0).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (nfPHFM m f2 f1 f0).1|) ∧
      |val (nfPHFM m f2 f1 f0).1 + val (nfPHFM m f2 f1 f0).2 -
        ((n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157) * (Real.pi / 128)| ≤
        1 / 2 ^ 74 * |(n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157| + 1 / 2 ^ 129 := by
  obtain ⟨-, ⟨hT53f, hT53v⟩, ⟨hT105f, hT105v⟩, ⟨hT157f, hT157v⟩, ⟨hNHf, hNHv⟩⟩ := d1PHF_consts
  obtain ⟨⟨hQ1f, hQ1v⟩, ⟨hQ2f, hQ2v⟩⟩ := anQ_consts
  have eQ1 : (qQ1 : ℝ) = 6588397 / 2 ^ 28 := by unfold qQ1; push_cast; ring
  rw [eQ1] at hQ1v
  push_cast at hT53v hT105v hT157v hNHv
  have hQ2 : |(qQ2 : ℝ)| ≤ 1 / 2 ^ 29 := by unfold qQ2; push_cast; norm_num [abs_le]
  have hn2' : (n2 : ℝ) < 2 ^ 53 := by exact_mod_cast hn2
  have hn1' : (n1 : ℝ) < 2 ^ 52 := by exact_mod_cast hn1
  have hn0' : (n0 : ℝ) < 2 ^ 52 := by exact_mod_cast hn0
  have hn20 : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  have hn10 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
  have hn00 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  have big : (1000 : ℝ) ≤ 2 ^ 64 := by norm_num
  have one64 : (1 : ℝ) ≤ 2 ^ 64 := by norm_num
  have one23 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  unfold nfPHFM
  simp only []
  generalize (ExecFloat.Binary.ofNatBits wQ1 : Binary64) = Q1 at hQ1f hQ1v ⊢
  generalize (ExecFloat.Binary.ofNatBits wQ2 : Binary64) = Q2 at hQ2f hQ2v ⊢
  generalize (ExecFloat.Binary.ofNatBits wT53 : Binary64) = T53 at hT53f hT53v ⊢
  generalize (ExecFloat.Binary.ofNatBits wT105 : Binary64) = T105 at hT105f hT105v ⊢
  generalize (ExecFloat.Binary.ofNatBits wT157 : Binary64) = T157 at hT157f hT157v ⊢
  generalize (ExecFloat.Binary.ofNatBits wNH : Binary64) = NH at hNHf hNHv ⊢
  -- the exact conversions
  have gv2 : OnGrid ((n2 : ℝ) / 2 ^ 53 - 1 / 2) := by
    have := onGrid_of_int ((n2 : ℤ) - 2 ^ 52) (-53) (by rw [abs_lt]; constructor <;> omega)
      (by norm_num)
    convert this using 1; push_cast
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; ring
  have p2b : |val f2 * val T53| ≤ 1 := by
    rw [hv2, hT53v]; exact an_scale hn20 hn2' (by norm_num) (by norm_num)
  obtain ⟨hv2af, hv2av⟩ := mulM_exact m hf2 hT53f (p2b.trans one23) (by
    rw [hv2, hT53v]
    have := onGrid_of_int (n2 : ℤ) (-53) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num])
  rw [hv2, hT53v, mul_one_div] at hv2av
  generalize ExecFloat.Binary.mul f2 T53 m = v2a at hv2af hv2av ⊢
  have hv2sum : val v2a + val NH = n2 / 2 ^ 53 - 1 / 2 := by rw [hv2av, hNHv]; ring
  have hv2b : |(n2 : ℝ) / 2 ^ 53 - 1 / 2| ≤ 1 := by
    have h0 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
    have h1 : (n2 : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hn2'.le
    rw [abs_le]; constructor <;> linarith only [h0, h1]
  obtain ⟨hv2f, hv2v⟩ := addM_exact m hv2af hNHf (by rw [hv2sum]; exact hv2b.trans one23)
    (by rw [hv2sum]; exact gv2)
  rw [hv2sum] at hv2v
  generalize ExecFloat.Binary.add v2a NH m = v2 at hv2f hv2v ⊢
  have p1b : |val f1 * val T105| ≤ 1 := by
    rw [hv1, hT105v]; exact an_scale hn10 hn1' (by norm_num) (by norm_num)
  obtain ⟨hv1f, hv1v⟩ := mulM_exact m hf1 hT105f (p1b.trans one23) (by
    rw [hv1, hT105v]
    have := onGrid_of_int (n1 : ℤ) (-105) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num])
  rw [hv1, hT105v, mul_one_div] at hv1v
  generalize ExecFloat.Binary.mul f1 T105 m = v1 at hv1f hv1v ⊢
  have p0b : |val f0 * val T157| ≤ 1 := by
    rw [hv0, hT157v]; exact an_scale hn00 hn0' (by norm_num) (by norm_num)
  obtain ⟨hv0f, hv0v⟩ := mulM_exact m hf0 hT157f (p0b.trans one23) (by
    rw [hv0, hT157v]
    have := onGrid_of_int (n0 : ℤ) (-157) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-157 : ℤ) = 1 / 2 ^ 157 by norm_num])
  rw [hv0, hT157v, mul_one_div] at hv0v
  generalize ExecFloat.Binary.mul f0 T157 m = v0 at hv0f hv0v ⊢
  obtain ⟨S, w0, hS, hw0, hSb, hw0b, sv, lo, hsvd, hlod, hsvf, hsve, hsvb, hsv0, hlof, hlob, ev, heve, hlove⟩ :=
    an_svlo m hv2f hv1f hv0f hv2v hv1v hv0v hn2 hn1 hn0
  rw [← hsvd, ← hlod]
  clear hsvd hlod
  have hsv0' : val sv = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val sv| := by
    rcases hsv0 with h | h
    · exact Or.inl h
    · exact Or.inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h)
  -- the split of `sv`
  obtain ⟨hhf, ⟨M, e, hMe, hM, -⟩, hlg, hlb, hhb⟩ :=
    hi_spec hsvf hsv0' 26 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num] at hlb
  generalize hi sv 26 = svh at hhf hMe hlg hlb hhb ⊢
  have hc0 : (0 : ℝ) < 6588397 / 2 ^ 28 := by norm_num
  have hQ1b : |val Q1| ≤ 1 / 40 := by rw [hQ1v, abs_of_pos hc0]; norm_num
  have hsvhb : |val svh| ≤ 2 := by linarith only [hhb, hsvb]
  -- a = svh·Q1, exact
  have pab : |val svh * val Q1| ≤ 1 := (pm hsvhb hQ1b).trans (by norm_num)
  have hag : OnGrid (val svh * val Q1) := by
    rcases hsv0 with h0 | h1
    · have : val svh = 0 := abs_nonpos_iff.1 (by rw [h0, abs_zero] at hhb; exact hhb)
      rw [this, zero_mul]; exact onGrid_zero
    · refine onGrid_mul_split (M2 := 6588397) (e2 := -28) hMe
        (by rw [hQ1v, show (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 by norm_num]; push_cast; ring)
        (by simpa using hM) (by norm_num) ?_ ?_
      · rw [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num] at h1
        refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -107)) ?_
        rw [show (2 : ℝ) ^ (-107 : ℤ) = 1 / 2 ^ 107 by norm_num]
        have : |val sv| ≤ |val svh| + |val sv - val svh| := by
          have := abs_add_le (val svh) (val sv - val svh); rwa [add_sub_cancel] at this
        linarith only [this, hlb, h1]
      · rw [hQ1v, abs_of_pos hc0]
        refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -6)) ?_
        norm_num
  obtain ⟨haf, hav⟩ := mulM_exact m hhf hQ1f (pab.trans one23) hag
  rw [hQ1v] at hav pab
  generalize ExecFloat.Binary.mul svh Q1 m = a at haf hav ⊢
  -- sl = sv - svh, exact
  obtain ⟨hslf, hslv⟩ := subM_exact m hsvf hhf (by
    refine le_trans ?_ (big.trans two64_le)
    have := abs_sub (val sv) (val svh); linarith only [this, hsvb, hsvhb]) hlg
  generalize ExecFloat.Binary.sub sv svh m = sl at hslf hslv ⊢
  -- b1, b2, b
  have hslb : |val sl| ≤ 2 := by rw [hslv]; linarith only [hlb, hsvb, abs_nonneg (val sv)]
  obtain ⟨hb1f, hb1e, hb1b⟩ := an_mul m hslf hQ1f (pm hslb hQ1b) (by norm_num)
  have hb1g := (mulM_spec m hslf hQ1f ((pm hslb hQ1b).trans
    ((by norm_num : (2 : ℝ) * (1 / 40) ≤ 1).trans one23))).2
  rw [hslv, hQ1v] at hb1e hb1g
  generalize ExecFloat.Binary.mul sl Q1 m = b1 at hb1f hb1e hb1b hb1g ⊢
  have hQ2b : |val Q2| ≤ 1 / 2 ^ 29 := by rw [hQ2v]; exact hQ2
  obtain ⟨hb2f, hb2e, hb2b⟩ := an_mul m hsvf hQ2f (pm hsvb hQ2b) (by norm_num)
  have hb2g := (mulM_spec m hsvf hQ2f ((pm hsvb hQ2b).trans
    ((by norm_num : (2 * (1 / 2) + 1 / 2 ^ 199 : ℝ) * (1 / 2 ^ 29) ≤ 1).trans one23))).2
  rw [hQ2v] at hb2e hb2g
  generalize ExecFloat.Binary.mul sv Q2 m = b2 at hb2f hb2e hb2b hb2g ⊢
  have tb : |val b1 + val b2| ≤ 10 := (abs_add_le _ _).trans (by linarith only [hb1b, hb2b])
  obtain ⟨hbf, hbe, hbb⟩ := an_add m hb1f hb2f tb (by norm_num)
  have hbg := (addM_spec m hb1f hb2f ((tb.trans (by norm_num)).trans (big.trans two64_le))).2
  generalize ExecFloat.Binary.add b1 b2 m = b at hbf hbe hbb hbg ⊢
  -- rh = RM(a + b)
  have hab : |val a + val b| ≤ 30 := (abs_add_le _ _).trans (by
    rw [hav]; linarith only [pab, hbb])
  obtain ⟨hrhf, hrhe, hrhb⟩ := an_add m haf hbf hab (by norm_num)
  have hrhg : val (ExecFloat.Binary.add a b m) = Model.roundAt fmt (val a + val b) m :=
    (addM_spec m haf hbf ((hab.trans (by norm_num)).trans (big.trans two64_le))).2
  generalize ExecFloat.Binary.add a b m = rh at hrhf hrhe hrhb hrhg ⊢
  -- d = RM(a - rh), t = RM(d + b)
  have tad : |val a - val rh| ≤ 100 := (abs_sub _ _).trans (by
    rw [hav]; linarith only [pab, hrhb])
  obtain ⟨hdf2, hde, hdb⟩ := an_sub m haf hrhf tad (by norm_num)
  generalize ExecFloat.Binary.sub a rh m = d at hdf2 hde hdb ⊢
  have tdb : |val d + val b| ≤ 300 := (abs_add_le _ _).trans (by linarith only [hdb, hbb])
  obtain ⟨htf, hte, htb⟩ := an_add m hdf2 hbf tdb (by norm_num)
  generalize ExecFloat.Binary.add d b m = t at htf hte htb ⊢
  -- p2 = RM(lo·Q1), rl = RM(t + p2)
  obtain ⟨hp2f, hp2e, hp2b⟩ := an_mul m hlof hQ1f (pm hlob hQ1b) (by norm_num)
  rw [hQ1v] at hp2e
  generalize ExecFloat.Binary.mul lo Q1 m = p2 at hp2f hp2e hp2b ⊢
  have ttp : |val t + val p2| ≤ 1000 := (abs_add_le _ _).trans (by linarith only [htb, hp2b])
  obtain ⟨hrlf, hrle, -⟩ := an_add m htf hp2f ttp big
  generalize ExecFloat.Binary.add t p2 m = rl at hrlf hrle ⊢
  -- the real lemma
  rw [hav] at hrhe hde
  have hP := an_Q12
  rw [eQ1] at hP
  obtain ⟨hA, hB, hC, hD⟩ := an_PHF_real (S := S) (v0 := w0) (c := 6588397 / 2 ^ 28) (by norm_num)
    (by norm_num) hSb hw0b hsve heve hlove hlb hhb hb1e hb2e hbe hrhe hde hte hp2e hrle hQ2 hP
  refine ⟨hrhf, hrlf, hB, hC, ?_, ?_⟩
  · rcases hsv0 with h0 | h1
    · left
      have hh0 : val svh = 0 := abs_nonpos_iff.1 (by rw [h0, abs_zero] at hhb; exact hhb)
      have z0 : Model.roundAt fmt (0 : ℝ) m = 0 := roundAtM_of_onGrid m onGrid_zero
      have ha0 : val a = 0 := by rw [hav, hh0, zero_mul]
      have hb10 : val b1 = 0 := by rw [hb1g, h0, hh0, sub_zero, zero_mul, z0]
      have hb20 : val b2 = 0 := by rw [hb2g, h0, zero_mul, z0]
      have hb0 : val b = 0 := by rw [hbg, hb10, hb20, add_zero, z0]
      rw [hrhg, ha0, hb0, add_zero, z0]
    · right
      rw [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num] at h1
      linarith only [hD, h1]
  · have eV : (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157 = S + w0 := by rw [hS, hw0]
    rw [eV]
    have := abs_sub (S + w0) w0
    rw [add_sub_cancel_right] at this
    linarith only [hA, this, hw0b]

end Mathri.Sin
