/-
The floating-point steps of the Payne–Hanek reduction with FMA (`Mathri.Sin.d1PHF`) in any rounding mode `m`,
as `Mathri.Sin.F64.AnyMode.NoFma.PHF` has those without: `rh + rl` is within `2^-74·|V| + 2^-129` of `V·π/128`.
Of the steps that are exact in round-to-nearest, `sv·P1 - rh` and `(v2 - sv) + v1` are rounded once.
-/
module

public import Mathri.Sin.F64.PHF
public import Mathri.Sin.F64.CW
public import Mathri.F64.Mode
import all Mathri.Sin.F64.AnyMode.NoFma.PHF
import Mathri.Sin.F64.NoFma.PHF
import Mathri.F64.ModeNear
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The floating-point steps of `d1PHF`, every operation in the mode `m`. -/
noncomputable def d1PHFM (m : Mode) (f2 f1 f0 : Binary64) : Binary64 × Binary64 :=
  let PCH : Binary64 := ExecFloat.Binary.ofNatBits wPCH
  let PCL : Binary64 := ExecFloat.Binary.ofNatBits wP2
  let v2 := ExecFloat.Binary.fma f2 (ExecFloat.Binary.ofNatBits wT53) (ExecFloat.Binary.ofNatBits wNH) m
  let v1 := ExecFloat.Binary.mul f1 (ExecFloat.Binary.ofNatBits wT105 : Binary64) m
  let v0 := ExecFloat.Binary.mul f0 (ExecFloat.Binary.ofNatBits wT157 : Binary64) m
  let sv := ExecFloat.Binary.add v2 v1 m
  let lo := ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub v2 sv m) v1 m) v0 m
  let rh := ExecFloat.Binary.mul sv PCH m
  (rh, ExecFloat.Binary.add (ExecFloat.Binary.fma sv PCH (-rh) m)
    (ExecFloat.Binary.fma sv PCL (ExecFloat.Binary.mul lo PCH m) m) m)

/-- **The real half.** `S + v0` is the fraction `V`, `c` and `Q2` the two parts of `π/128`; each
hypothesis is one rounding in some mode. -/
private theorem fPHF_real {S v0 sv ev lo rh pe p2 f rl Q2 P c : ℝ}
    (hc2 : 1 / 41 ≤ c) (hc3 : c ≤ 2455 / 100000) (hS : |S| ≤ 1 / 2) (hv0 : |v0| ≤ 1 / 2 ^ 105)
    (hsv : |sv - S| ≤ 1 / 4503599627370496 * |S| + 1 / 2 ^ 200)
    (hev : |ev - (S - sv)| ≤ 1 / 4503599627370496 * |S - sv| + 1 / 2 ^ 200)
    (hlo : |lo - (ev + v0)| ≤ 1 / 4503599627370496 * |ev + v0| + 1 / 2 ^ 200)
    (hrh : |rh - sv * c| ≤ 1 / 4503599627370496 * |sv * c| + 1 / 2 ^ 200)
    (hpe : |pe - (sv * c - rh)| ≤ 1 / 4503599627370496 * |sv * c - rh| + 1 / 2 ^ 200)
    (hp2 : |p2 - lo * c| ≤ 1 / 4503599627370496 * |lo * c| + 1 / 2 ^ 200)
    (hf : |f - (sv * Q2 + p2)| ≤ 1 / 4503599627370496 * |sv * Q2 + p2| + 1 / 2 ^ 200)
    (hrl : |rl - (pe + f)| ≤ 1 / 4503599627370496 * |pe + f| + 1 / 2 ^ 200)
    (hQ2 : |Q2| ≤ 9 / 8 / 2 ^ 60) (hP : |c + Q2 - P| ≤ 1 / 2 ^ 113) :
    |rh + rl - (S + v0) * P| ≤ 1 / 2 ^ 74 * |S| + 1 / 2 ^ 130 ∧ |rh| ≤ 1 / 80 ∧
      |rl| ≤ 9 / 4 / 2 ^ 52 * |rh| + 1 / 2 ^ 100 ∧ |sv| ≤ 42 * |rh| + 1 / 2 ^ 190 := by
  have hc0 : (0 : ℝ) ≤ c := le_trans (by norm_num) hc2
  have hc1 : c ≤ 1 / 40 := hc3.trans (by norm_num)
  have ac : |c| = c := abs_of_nonneg hc0
  have hS0 := abs_nonneg S
  have hsv0 := abs_nonneg sv
  have hrh0 := abs_nonneg rh
  have bsv : |sv| ≤ (1 + 1 / 2 ^ 52) * |S| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hsv; linarith only [this]
  have bS : |S| ≤ (1 + 1 / 2 ^ 51) * |sv| + 1 / 2 ^ 199 := by
    rw [abs_sub_comm] at hsv
    have := abs_le_of_sub hsv; linarith only [this, hS0]
  obtain ⟨bE, dlo, blo⟩ := an_PHF_lo hv0 hsv hev hlo
  have esc : |sv * c| = |sv| * c := by rw [abs_mul, ac]
  have tsvc : |sv| * c ≤ |sv| * (2455 / 100000) := mul_le_mul_of_nonneg_left hc3 hsv0
  have tsvc1 : |sv| * (1 / 41) ≤ |sv| * c := mul_le_mul_of_nonneg_left hc2 hsv0
  have brh := abs_le_of_sub hrh
  have brh' : |sv * c| ≤ (1 + 1 / 2 ^ 51) * |rh| + 1 / 2 ^ 199 := by
    rw [abs_sub_comm] at hrh
    have := abs_le_of_sub hrh; linarith only [this, abs_nonneg (sv * c)]
  have hsvrh : |sv| ≤ 42 * |rh| + 1 / 2 ^ 190 := by
    linarith only [brh', esc, tsvc1, hrh0]
  have b1 : |sv * c - rh| ≤ 1 / 2 ^ 52 * |sv * c| + 1 / 2 ^ 200 := by
    rw [abs_sub_comm]; linarith only [hrh]
  have bpe := abs_le_of_sub hpe
  have t2 : |sv * Q2| ≤ |sv| * (9 / 8 / 2 ^ 60) := pm le_rfl hQ2
  have elc : |lo * c| = |lo| * c := by rw [abs_mul, ac]
  have tlo : |lo| * c ≤ |lo| * (1 / 40) := mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
  have bp2 := abs_le_of_sub hp2
  have t3 : |sv * Q2 + p2| ≤ |sv * Q2| + |p2| := abs_add_le _ _
  have bf := abs_le_of_sub hf
  have t4 : |pe + f| ≤ |pe| + |f| := abs_add_le _ _
  refine ⟨?_, ?_, ?_, hsvrh⟩
  · have e : rh + rl - (S + v0) * P = (rl - (pe + f)) + (pe - (sv * c - rh)) + (f - (sv * Q2 + p2)) +
        (p2 - lo * c) + sv * (c + Q2 - P) + (lo - (S - sv + v0)) * c + (S - sv + v0) * (c - P) := by ring
    have hcP : |c - P| ≤ 1 / 2 ^ 59 := by
      have := abs_sub (c + Q2 - P) Q2
      rw [show c + Q2 - P - Q2 = c - P by ring] at this
      linarith only [this, hP, hQ2]
    have s1 : |sv * (c + Q2 - P)| ≤ |sv| * (1 / 2 ^ 113) := pm le_rfl hP
    have bEv : |S - sv + v0| ≤ 1 / 2 ^ 52 * |S| + 1 / 2 ^ 104 := by
      have := abs_add_le (S - sv) v0
      linarith only [this, bE, hv0]
    have s2 := pm bEv hcP
    have s3 : |(lo - (S - sv + v0)) * c| ≤ (1 / 2 ^ 102 * |S| + 1 / 2 ^ 156) * (1 / 40) :=
      pm dlo (by rw [ac]; exact hc1)
    have a7 : ∀ x1 x2 x3 x4 x5 x6 x7 : ℝ, |x1 + x2 + x3 + x4 + x5 + x6 + x7| ≤
        |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := by
      intro x1 x2 x3 x4 x5 x6 x7
      have := abs_add6 x1 x2 x3 x4 x5 x6
      have h7 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7
      linarith only [this, h7]
    rw [e]
    refine (a7 _ _ _ _ _ _ _).trans ?_
    linarith only [hrl, hpe, hf, hp2, s1, s2, s3, t4, bpe, bf, t3, bp2, t2, b1, esc, tsvc, elc, tlo, blo, bsv, hS0,
      hsv0]
  · linarith only [brh, esc, tsvc, bsv, hS]
  · have brl := abs_le_of_sub hrl
    have hlc : |lo| * c ≤ (1 + 1 / 2 ^ 48) / 2 ^ 52 * (|sv| * c) + 1 / 2 ^ 108 := by
      have h1 : |lo| ≤ (1 + 1 / 2 ^ 48) / 2 ^ 52 * |sv| + 102 / 100 / 2 ^ 105 := by
        linarith only [blo, bS, hsv0]
      have h2 := mul_le_mul_of_nonneg_right h1 hc0
      linarith only [h2, hc1]
    linarith only [brl, t4, bpe, bf, t3, bp2, t2, b1, esc, elc, hlc, brh', hsvrh, hrh0]

set_option maxRecDepth 10000 in
/-- **The floating-point steps in any mode.** `f2`, `f1`, `f0` hold the chunks `n2 < 2^53`,
`n1, n0 < 2^52`; `V = n2/2^53 - 1/2 + n1/2^105 + n0/2^157`. -/
theorem d1PHFM_spec (m : Mode) {f2 f1 f0 : Binary64} {n2 n1 n0 : ℕ} (hf2 : Fin64 f2)
    (hf1 : Fin64 f1)
    (hf0 : Fin64 f0) (hv2 : val f2 = n2) (hv1 : val f1 = n1) (hv0 : val f0 = n0)
    (hn2 : n2 < 2 ^ 53) (hn1 : n1 < 2 ^ 52) (hn0 : n0 < 2 ^ 52) :
    Fin64 (d1PHFM m f2 f1 f0).1 ∧ Fin64 (d1PHFM m f2 f1 f0).2 ∧
      |val (d1PHFM m f2 f1 f0).1| ≤ 1 / 80 ∧
      |val (d1PHFM m f2 f1 f0).2| ≤ 9 / 4 / 2 ^ 52 * |val (d1PHFM m f2 f1 f0).1| + 1 / 2 ^ 100 ∧
      (val (d1PHFM m f2 f1 f0).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (d1PHFM m f2 f1 f0).1|) ∧
      |val (d1PHFM m f2 f1 f0).1 + val (d1PHFM m f2 f1 f0).2 -
        ((n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157) * (Real.pi / 128)| ≤
        1 / 2 ^ 74 * |(n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157| + 1 / 2 ^ 129 := by
  obtain ⟨⟨hQ1f, hQ1v⟩, ⟨hT53f, hT53v⟩, ⟨hT105f, hT105v⟩, ⟨hT157f, hT157v⟩, ⟨hNHf, hNHv⟩⟩ := d1PHF_consts
  obtain ⟨-, ⟨hQ2f, hQ2v⟩, -⟩ := d1CW_consts
  have hc2 : (1 : ℝ) / 41 ≤ qP1 := by unfold qP1; push_cast; norm_num
  have hc3 : (qP1 : ℝ) ≤ 2455 / 100000 := by unfold qP1; push_cast; norm_num
  push_cast at hT53v hT105v hT157v hNHv
  have hQ2 : |(qP2 : ℝ)| ≤ 9 / 8 / 2 ^ 60 := by unfold qP2; push_cast; norm_num [abs_le]
  have hn2' : (n2 : ℝ) < 2 ^ 53 := by exact_mod_cast hn2
  have hn1' : (n1 : ℝ) < 2 ^ 52 := by exact_mod_cast hn1
  have hn0' : (n0 : ℝ) < 2 ^ 52 := by exact_mod_cast hn0
  have hn20 : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  have hn10 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
  have hn00 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  have big : (1000 : ℝ) ≤ 2 ^ 64 := by norm_num
  have one64 : (1 : ℝ) ≤ 2 ^ 64 := by norm_num
  have one23 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  unfold d1PHFM
  simp only []
  generalize (ExecFloat.Binary.ofNatBits wPCH : Binary64) = Q1 at hQ1f hQ1v ⊢
  generalize (ExecFloat.Binary.ofNatBits wP2 : Binary64) = Q2 at hQ2f hQ2v ⊢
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
  have hv2b : |(n2 : ℝ) / 2 ^ 53 - 1 / 2| ≤ 1 := by
    have h0 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
    have h1 : (n2 : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hn2'.le
    rw [abs_le]; constructor <;> linarith only [h0, h1]
  have hv2sum : val f2 * val T53 + val NH = n2 / 2 ^ 53 - 1 / 2 := by rw [hv2, hT53v, hNHv]; ring
  obtain ⟨hv2f, hv2v⟩ := fmaM_val m hf2 hT53f hNHf (by rw [hv2sum]; exact hv2b.trans one23)
  rw [hv2sum, roundAtM_of_onGrid m gv2] at hv2v
  generalize ExecFloat.Binary.fma f2 T53 NH m = v2 at hv2f hv2v ⊢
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
  generalize ExecFloat.Binary.add v2 v1 m = sv at hsvf hsvv hsve hsvb ⊢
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
  generalize ExecFloat.Binary.sub v2 sv m = d0 at hdf hdv ⊢
  -- ev = RM(S - sv)
  have hES : val d0 + val v1 = S - val sv := by rw [hdv, ← hSv]; ring
  have hEb : |val d0 + val v1| ≤ 2 := by
    rw [hES]; have := abs_sub S (val sv); linarith only [this, hSb, hsvb]
  obtain ⟨hevf, heve, hevb⟩ := an_add m hdf hv1f hEb (by norm_num)
  rw [hES] at heve
  generalize ExecFloat.Binary.add d0 v1 m = ev at hevf heve hevb ⊢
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
  generalize ExecFloat.Binary.add ev v0 m = lo at hlof hlove hlob ⊢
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
  have hc0 : (0 : ℝ) ≤ qP1 := le_trans (by norm_num) hc2
  have hQ1b : |val Q1| ≤ 1 / 40 := by rw [hQ1v, abs_of_nonneg hc0]; exact hc3.trans (by norm_num)
  have hQ2b : |val Q2| ≤ 1 := by rw [hQ2v]; exact hQ2.trans (by norm_num)
  -- rh = RM(sv·P1)
  have prh : |val sv * val Q1| ≤ 2 := (pm hsvb hQ1b).trans (by norm_num)
  obtain ⟨hrhf, hrhe, hrhb⟩ := an_mul m hsvf hQ1f prh (by norm_num)
  have hrhg := (mulM_spec m hsvf hQ1f (prh.trans (le_trans (by norm_num) (big.trans two64_le)))).2
  generalize ExecFloat.Binary.mul sv Q1 m = rh at hrhf hrhe hrhb hrhg ⊢
  -- pe ≈ sv·P1 - rh
  have epe : val sv * val Q1 + val (-rh) = val sv * val Q1 - val rh := by rw [val_neg hrhf]; ring
  have bpe : |val sv * val Q1 - val rh| ≤ 10 := (abs_sub _ _).trans (by linarith only [prh, hrhb])
  obtain ⟨hpef, hpev⟩ := fmaM_val m hsvf hQ1f (neg_fin hrhf) (by
    rw [epe]; exact (bpe.trans (by norm_num)).trans (big.trans two64_le))
  rw [epe] at hpev
  have hpee := an_rnd m hpev
  have hpeb := an_le hpee bpe
  generalize ExecFloat.Binary.fma sv Q1 (-rh) m = pe at hpef hpee hpeb ⊢
  -- p2 = RM(lo·P1)
  obtain ⟨hp2f, hp2e, hp2b⟩ := an_mul m hlof hQ1f (pm hlob hQ1b) (by norm_num)
  generalize ExecFloat.Binary.mul lo Q1 m = p2 at hp2f hp2e hp2b ⊢
  -- f = RM(sv·P2 + p2)
  have bf : |val sv * val Q2 + val p2| ≤ 10 := (abs_add_le _ _).trans (by
    have := pm hsvb hQ2b; linarith only [this, hp2b])
  obtain ⟨hff, hfv⟩ := fmaM_val m hsvf hQ2f hp2f ((bf.trans (by norm_num)).trans (big.trans two64_le))
  have hfe := an_rnd m hfv
  have hfb := an_le hfe bf
  generalize ExecFloat.Binary.fma sv Q2 p2 m = f at hff hfe hfb ⊢
  have bpf : |val pe + val f| ≤ 100 := (abs_add_le _ _).trans (by linarith only [hpeb, hfb])
  obtain ⟨hrlf, hrle, -⟩ := an_add m hpef hff bpf (by norm_num)
  generalize ExecFloat.Binary.add pe f m = rl at hrlf hrle ⊢
  rw [hQ1v] at hrhe hpee hp2e hrhg
  rw [hQ2v] at hfe
  have hP : |(qP1 : ℝ) + qP2 - Real.pi / 128| ≤ 1 / 2 ^ 113 := by
    have e : (qP1 : ℝ) = 884279719003555 / 2 ^ 55 := by unfold qP1; push_cast; ring
    rw [e]; exact d1_P12
  obtain ⟨hA, hB, hC, hD⟩ := fPHF_real (S := S) (v0 := w0) hc2 hc3 hSb hw0b hsve heve hlove hrhe hpee hp2e hfe
    hrle hQ2 hP
  refine ⟨hrhf, hrlf, hB, hC, ?_, ?_⟩
  · rcases hsv0 with h0 | h1
    · left; rw [hrhg, h0, zero_mul]; exact roundAtM_of_onGrid m onGrid_zero
    · right
      rw [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num] at h1
      linarith only [hD, h1]
  · have eV : (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157 = S + w0 := by rw [hS, hw0]
    rw [eV]
    have := abs_sub (S + w0) w0
    rw [add_sub_cancel_right] at this
    linarith only [hA, this, hw0b]

end Mathri.Sin
