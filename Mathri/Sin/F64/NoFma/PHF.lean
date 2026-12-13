/-
The floating-point half of the binary64 Payne–Hanek reduction without FMA (`Mathri.Sin.F64.PHF` with
FMA). From the chunks `c2`, `c1`, `c0` to `rh + rl ≈ V·π/128`,
`V = c2/2^53 - 1/2 + c1/2^105 + c0/2^157`:

    v2 = c2·2^-53 + (-1/2); v1 = c1·2^-105; v0 = c0·2^-157            -- exact
    sv = v2 + v1; lo = ((v2 - sv) + v1) + v0                         -- as with FMA
    svh = sv with its low 26 bits cleared (27 bits); a = svh·Q1      -- exact: Q1 has 23 bits
    b = (sv - svh)·Q1 + sv·Q2                                        -- Q1 + Q2 ≈ π/128
    rh = a + b; rl = ((a - rh) + b) + lo·Q1

`b` is small against `a`, so `rh + ((a - rh) + b)` is `a + b` to second order (no ordering
argument needed: `nfF2S_real`). The result is within `2^-75·|V| + 2^-128` of `V·π/128`: less
precise than with FMA (`2^-108`), and plenty for the faithful kernel.
-/
module

public import Mathri.Sin.F64.PHF
public import Mathri.F64.Split
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `Q1 = π/128` to 23 bits, `Q2` the next 53. -/
def wQ1 : Nat := 0x3f9921fb40000000
def wQ2 : Nat := 0x3e14442d18469899

def qQ1 : ℚ := 6588397 / 2 ^ 28
def qQ2 : ℚ := 5704460005709977 / 2 ^ 82

set_option maxRecDepth 10000 in
private theorem nfQ_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wQ1 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wQ1 : Binary64) = qQ1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wQ2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wQ2 : Binary64) = qQ2) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-- `Q1 + Q2` against `π/128`. -/
private theorem nf_Q12 : |(qQ1 : ℝ) + qQ2 - Real.pi / 128| ≤ 1 / 2 ^ 84 := by
  have h := d1_P12
  have hq : |((qQ1 + qQ2 - (884279719003555 / 2 ^ 55 + qP2) : ℚ) : ℝ)| ≤ 1 / 2 ^ 84 - 1 / 2 ^ 113 := by
    unfold qQ1 qQ2 qP2; push_cast; norm_num [abs_le]
  push_cast at hq
  rw [abs_le] at h hq ⊢; constructor <;> linarith only [h, hq]

/-- **Fast2Sum without its ordering condition**, on real numbers: `s = RN(a + b)`,
`d = RN(a - s)`, `t = RN(d + b)` give `s + t = a + b` up to `u·(|b| + |e1|) + u·(|e1| + |e2|)`
and two `η`s, `e1`, `e2` the errors of `s` and `d`. -/
private theorem nfF2S_real {a b s d t : ℝ}
    (hs : |s - (a + b)| ≤ 1 / 9007199254740992 * |a + b| + 1 / 2 ^ 200)
    (hd : |d - (a - s)| ≤ 1 / 9007199254740992 * |a - s| + 1 / 2 ^ 200)
    (ht : |t - (d + b)| ≤ 1 / 9007199254740992 * |d + b| + 1 / 2 ^ 200) :
    |s + t - (a + b)| ≤ 1 / 2 ^ 52 * |b| + 1 / 2 ^ 104 * |a + b| + 1 / 2 ^ 198 ∧
      |t| ≤ 1 / 2 ^ 52 * |a + b| + 1 / 2 ^ 52 * |b| + 1 / 2 ^ 197 := by
  set e1 := s - (a + b) with he1
  set e2 := d - (a - s) with he2
  set e3 := t - (d + b) with he3
  have hab := abs_nonneg (a + b)
  have hb0 := abs_nonneg b
  have h1 : |a - s| ≤ |b| + |e1| := by
    rw [show a - s = -(b + e1) by rw [he1]; ring, abs_neg]; exact abs_add_le _ _
  have h2 : |d + b| ≤ |e1| + |e2| := by
    rw [show d + b = e2 - e1 by rw [he1, he2]; ring]
    exact (abs_sub _ _).trans (by linarith only)
  have e : s + t - (a + b) = e2 + e3 := by rw [he2, he3]; ring
  have ht' : |t| ≤ |d + b| + |e3| := by
    have := abs_add_le (d + b) e3; rwa [show d + b + e3 = t by rw [he3]; ring] at this
  refine ⟨?_, ?_⟩
  · rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [hs, hd, ht, h1, h2, hab, hb0]
  · linarith only [hs, hd, ht, h1, h2, ht', hab, hb0]

set_option maxHeartbeats 1000000 in
/-- The error of the steps after `lo`, on real numbers: `S = v2 + v1`, `Q1`, `Q2` the constants,
`P = π/128`; each hypothesis is one rounding or one exact step. -/
private theorem nfPHF_real {S v0 sv lo svh b1 b2 b rh d t p2 rl Q2 P : ℝ}
    (hS : |S| ≤ 1 / 2) (hv0 : |v0| ≤ 1 / 2 ^ 105)
    (hsv : |sv - S| ≤ 1 / 9007199254740992 * |S| + 1 / 2 ^ 200)
    (hlo : |lo - (S - sv + v0)| ≤ 1 / 9007199254740992 * |S - sv + v0| + 1 / 2 ^ 200)
    (hsvl : |sv - svh| ≤ 1 / 2 ^ 26 * |sv|) (hsvh : |svh| ≤ |sv|)
    (hb1 : |b1 - (sv - svh) * (6588397 / 2 ^ 28)| ≤
      1 / 9007199254740992 * |(sv - svh) * (6588397 / 2 ^ 28)| + 1 / 2 ^ 200)
    (hb2 : |b2 - sv * Q2| ≤ 1 / 9007199254740992 * |sv * Q2| + 1 / 2 ^ 200)
    (hb : |b - (b1 + b2)| ≤ 1 / 9007199254740992 * |b1 + b2| + 1 / 2 ^ 200)
    (hrh : |rh - (svh * (6588397 / 2 ^ 28) + b)| ≤
      1 / 9007199254740992 * |svh * (6588397 / 2 ^ 28) + b| + 1 / 2 ^ 200)
    (hd : |d - (svh * (6588397 / 2 ^ 28) - rh)| ≤
      1 / 9007199254740992 * |svh * (6588397 / 2 ^ 28) - rh| + 1 / 2 ^ 200)
    (ht : |t - (d + b)| ≤ 1 / 9007199254740992 * |d + b| + 1 / 2 ^ 200)
    (hp2 : |p2 - lo * (6588397 / 2 ^ 28)| ≤ 1 / 9007199254740992 * |lo * (6588397 / 2 ^ 28)| + 1 / 2 ^ 200)
    (hrl : |rl - (t + p2)| ≤ 1 / 9007199254740992 * |t + p2| + 1 / 2 ^ 200)
    (hQ2 : |Q2| ≤ 1 / 2 ^ 29) (hP : |6588397 / 2 ^ 28 + Q2 - P| ≤ 1 / 2 ^ 84) :
    |rh + rl - (S + v0) * P| ≤ 1 / 2 ^ 75 * |S| + 1 / 2 ^ 128 ∧ |rh| ≤ 1 / 80 ∧
      |rl| ≤ 1 / 2 ^ 51 * |rh| + 1 / 2 ^ 76 ∧ |sv| ≤ 42 * |rh| + 1 / 2 ^ 190 := by
  have hc0 : (0 : ℝ) < 6588397 / 2 ^ 28 := by norm_num
  have hc1 : (6588397 / 2 ^ 28 : ℝ) ≤ 1 / 40 := by norm_num
  have hc2 : 1 / 41 ≤ (6588397 / 2 ^ 28 : ℝ) := by norm_num
  have hc3 : (6588397 / 2 ^ 28 : ℝ) ≤ 2455 / 100000 := by norm_num
  generalize (6588397 / 2 ^ 28 : ℝ) = c at *
  have hS0 := abs_nonneg S
  have hsv0 := abs_nonneg sv
  -- `sv`, `E = S - sv + v0`, `lo`
  have bsv : |sv| ≤ |S| + 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hsv; linarith only [this]
  have bS : |S| ≤ |sv| + 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 := by
    rw [abs_sub_comm] at hsv; have := abs_le_of_sub hsv; linarith only [this]
  obtain ⟨E, hE⟩ : ∃ E, E = S - sv + v0 := ⟨_, rfl⟩
  rw [← hE] at hlo
  have hE0 := abs_nonneg E
  have bE : |E| ≤ 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 + 1 / 2 ^ 105 := by
    rw [hE]
    have := abs_add_le (S - sv) v0
    rw [abs_sub_comm] at hsv
    linarith only [this, hsv, hv0]
  have blo : |lo| ≤ |E| + 1 / 9007199254740992 * |E| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hlo; linarith only [this]
  have hlo0 := abs_nonneg lo
  -- `b1`, `b2`, `b`
  obtain ⟨svl, hsvl'⟩ : ∃ svl, svl = sv - svh := ⟨_, rfl⟩
  rw [← hsvl'] at hb1 hsvl
  have tb1 : |svl * c| = |svl| * c := by rw [abs_mul, abs_of_pos hc0]
  have hsvl0 := abs_nonneg svl
  have tsvl : |svl| * c ≤ 1 / 2 ^ 26 * |sv| * (1 / 40) :=
    mul_le_mul hsvl hc1 hc0.le (by positivity)
  rw [tb1] at hb1
  have bb1 : |b1| ≤ |svl| * c + 1 / 9007199254740992 * (|svl| * c) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hb1; linarith only [this, tb1]
  have tb2 : |sv * Q2| ≤ |sv| * (1 / 2 ^ 29) := pm le_rfl hQ2
  have bb2 : |b2| ≤ |sv * Q2| + 1 / 9007199254740992 * |sv * Q2| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hb2; linarith only [this]
  have hb12 : |b1 + b2| ≤ |b1| + |b2| := abs_add_le _ _
  have bb : |b| ≤ |b1 + b2| + 1 / 9007199254740992 * |b1 + b2| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hb; linarith only [this]
  have hb0 := abs_nonneg b
  have bbsv : |b| ≤ 1 / 2 ^ 28 * |sv| + 1 / 2 ^ 197 := by
    linarith only [bb, hb12, bb1, bb2, tsvl, tb2, hsv0, abs_nonneg (b1 + b2), abs_nonneg (sv * Q2)]
  -- `a = svh·c`
  have ta : |svh * c| ≤ |sv| * c := by
    rw [abs_mul, abs_of_pos hc0]; exact mul_le_mul_of_nonneg_right hsvh hc0.le
  have tsvc : |sv| * c ≤ |sv| * (1 / 40) := mul_le_mul_of_nonneg_left hc1 hsv0
  have tsvc' : |sv| * c ≤ |sv| * (2455 / 100000) := mul_le_mul_of_nonneg_left hc3 hsv0
  have tab : |svh * c + b| ≤ |sv| * c + 1 / 2 ^ 28 * |sv| + 1 / 2 ^ 197 :=
    (abs_add_le _ _).trans (by linarith only [ta, bbsv])
  -- the Fast2Sum
  obtain ⟨hF, hFt⟩ := nfF2S_real hrh hd ht
  -- `p2`
  have tp2 : |lo * c| = |lo| * c := by rw [abs_mul, abs_of_pos hc0]
  rw [tp2] at hp2
  have tloc : |lo| * c ≤ |lo| * (1 / 40) := mul_le_mul_of_nonneg_left hc1 hlo0
  have bp2 : |p2| ≤ |lo| * c + 1 / 9007199254740992 * (|lo| * c) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hp2; linarith only [this, tp2]
  have btp : |t + p2| ≤ |t| + |p2| := abs_add_le _ _
  -- `rh` against `sv`
  have brh : |rh| ≤ |svh * c + b| + 1 / 9007199254740992 * |svh * c + b| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub hrh; linarith only [this]
  have tsvh : |sv| * c ≤ |svh| * c + 1 / 2 ^ 26 * |sv| * (1 / 40) := by
    have : |sv| ≤ |svh| + |svl| := by
      have := abs_add_le svh (sv - svh); rwa [add_sub_cancel, ← hsvl'] at this
    have h2 := mul_le_mul_of_nonneg_right this hc0.le
    linarith only [h2, tsvl]
  have ta' : |svh * c| = |svh| * c := by rw [abs_mul, abs_of_pos hc0]
  have brh' : |sv| * c ≤ |rh| + 1 / 2 ^ 27 * |sv| + 1 / 2 ^ 196 := by
    rw [abs_sub_comm] at hrh
    have h1 := abs_le_of_sub hrh
    have h2 : |svh * c| ≤ |svh * c + b| + |b| := by
      have := abs_sub (svh * c + b) b; rwa [add_sub_cancel_right] at this
    rw [ta'] at h2
    linarith only [h1, h2, tsvh, bbsv, tab, tsvc, hsv0, abs_nonneg (svh * c + b)]
  have hsvrh : |sv| ≤ 42 * |rh| + 1 / 2 ^ 190 := by
    have h1 : |sv| * (1 / 41) ≤ |sv| * c := mul_le_mul_of_nonneg_left hc2 hsv0
    linarith only [h1, brh', hsv0, abs_nonneg rh]
  refine ⟨?_, ?_, ?_, hsvrh⟩
  · -- the error
    have hcP : |c - P| ≤ 1 / 2 ^ 28 := by
      have := abs_sub (c + Q2 - P) Q2
      rw [show c + Q2 - P - Q2 = c - P by ring] at this
      linarith only [this, hP, hQ2]
    have e : rh + rl - (S + v0) * P = (rh + t - (svh * c + b)) + (rl - (t + p2)) + (p2 - lo * c) +
        (lo - E) * c + sv * (c + Q2 - P) + E * (c - P) + (b - (b1 + b2)) + (b1 - svl * c) +
        (b2 - sv * Q2) := by
      rw [hE, hsvl']; ring
    rw [e]
    have t1 : |sv * (c + Q2 - P)| ≤ |sv| * (1 / 2 ^ 84) := pm le_rfl hP
    have t2 : |E * (c - P)| ≤ |E| * (1 / 2 ^ 28) := pm le_rfl hcP
    have t3 : |(lo - E) * c| ≤ (1 / 9007199254740992 * |E| + 1 / 2 ^ 200) * (1 / 40) := by
      rw [abs_mul, abs_of_pos hc0]
      exact mul_le_mul hlo hc1 hc0.le (by positivity)
    have a9 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ,
        |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9| ≤
          |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| := by
      intro x1 x2 x3 x4 x5 x6 x7 x8 x9
      have := abs_add6 x1 x2 x3 x4 x5 x6
      have h7 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7
      have h8 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8
      have h9 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) x9
      linarith only [this, h7, h8, h9]
    refine (a9 _ _ _ _ _ _ _ _ _).trans ?_
    linarith only [hF, hFt, hrl, hp2, t1, t2, t3, hb, hb1, hb2, bE, blo, bsv, bb1, bb2, hb12,
      bbsv, tab, tsvl, tb2, tloc, bp2, btp, tsvc, ta, hsv0, hS0, hE0, hlo0, hb0, hsvl0, abs_nonneg (b1 + b2),
      abs_nonneg (sv * Q2), abs_nonneg (svh * c + b), abs_nonneg t, abs_nonneg p2, abs_nonneg (t + p2)]
  · linarith only [brh, tab, tsvc', bsv, hS, hsv0, hS0, abs_nonneg (svh * c + b)]
  · have hrh0 := abs_nonneg rh
    have brl : |rl| ≤ |t + p2| + 1 / 9007199254740992 * |t + p2| + 1 / 2 ^ 200 := by
      have := abs_le_of_sub hrl; linarith only [this]
    -- `|S| ≤ 41·|rh|` up to small terms
    have hSrh : |S| ≤ 42 * |rh| + 1 / 2 ^ 190 := by
      have h1 : |sv| * (1 / 41) ≤ |sv| * c := mul_le_mul_of_nonneg_left hc2 hsv0
      linarith only [h1, brh', bS, hsv0, hS0]
    linarith only [brl, btp, hFt, bp2, blo, bE, tab, tloc, tsvc, hSrh, bsv, bbsv, brh', hsv0, hS0, hE0, hlo0,
      hrh0, abs_nonneg (svh * c + b), abs_nonneg t, abs_nonneg p2, abs_nonneg (t + p2)]

/-- The floating-point steps without FMA: `(rh, rl)` from the converted chunks. -/
def nfPHF (f2 f1 f0 : Binary64) : Binary64 × Binary64 :=
  let Q1 : Binary64 := ExecFloat.Binary.ofNatBits wQ1
  let Q2 : Binary64 := ExecFloat.Binary.ofNatBits wQ2
  let v2 := f2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH
  let v1 := f1 * (ExecFloat.Binary.ofNatBits wT105 : Binary64)
  let v0 := f0 * (ExecFloat.Binary.ofNatBits wT157 : Binary64)
  let sv := v2 + v1
  let lo := ((v2 - sv) + v1) + v0
  let svh := hi sv 26
  let a := svh * Q1
  let b := (sv - svh) * Q1 + sv * Q2
  let rh := a + b
  (rh, ((a - rh) + b) + lo * Q1)

private theorem rn_le' {x z B : ℝ} (h : |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200)
    (hz : |z| ≤ B) : |x| ≤ 2 * B + 1 / 2 ^ 199 := by
  have h1 := abs_le_of_sub h; have h2 := abs_nonneg z; linarith only [h1, h2, hz]

private theorem nat_scale {n c B : ℝ} (h0 : 0 ≤ n) (hn : n < B) (hc0 : 0 ≤ c) (hc : B * c ≤ 18446744073709551616) :
    |n * c| ≤ 18446744073709551616 := by
  rw [abs_of_nonneg (mul_nonneg h0 hc0)]
  exact (mul_le_mul_of_nonneg_right hn.le hc0).trans hc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **The floating-point steps without FMA.** As `d1PHF_spec`, within `2^-75·|V| + 2^-127`. -/
theorem nfPHF_spec {f2 f1 f0 : Binary64} {n2 n1 n0 : ℕ} (hf2 : Fin64 f2) (hf1 : Fin64 f1)
    (hf0 : Fin64 f0) (hv2 : val f2 = n2) (hv1 : val f1 = n1) (hv0 : val f0 = n0)
    (hn2 : n2 < 2 ^ 53) (hn1 : n1 < 2 ^ 52) (hn0 : n0 < 2 ^ 52) :
    Fin64 (nfPHF f2 f1 f0).1 ∧ Fin64 (nfPHF f2 f1 f0).2 ∧ |val (nfPHF f2 f1 f0).1| ≤ 1 / 80 ∧
      |val (nfPHF f2 f1 f0).2| ≤ 1 / 2 ^ 51 * |val (nfPHF f2 f1 f0).1| + 1 / 2 ^ 76 ∧
      (val (nfPHF f2 f1 f0).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (nfPHF f2 f1 f0).1|) ∧
      |val (nfPHF f2 f1 f0).1 + val (nfPHF f2 f1 f0).2 -
        ((n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157) * (Real.pi / 128)| ≤
        1 / 2 ^ 75 * |(n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157| + 1 / 2 ^ 127 := by
  obtain ⟨⟨hPHf, hPHv⟩, ⟨hT53f, hT53v⟩, ⟨hT105f, hT105v⟩, ⟨hT157f, hT157v⟩, ⟨hNHf, hNHv⟩⟩ :=
    d1PHF_consts
  obtain ⟨⟨hQ1f, hQ1v⟩, ⟨hQ2f, hQ2v⟩⟩ := nfQ_consts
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
  unfold nfPHF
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
  have hv2af : Fin64 (f2 * T53) := mul_fin hf2 hT53f (by
    rw [hv2, hT53v]; refine fin_le (nat_scale hn20 hn2' ?_ ?_) <;> norm_num)
  have hv2av : val (f2 * T53) = n2 / 2 ^ 53 := by
    rw [mul_exact hv2af, hv2, hT53v]
    · ring
    rw [hv2, hT53v]
    have := onGrid_of_int (n2 : ℤ) (-53) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  have hv2f : Fin64 (f2 * T53 + NH) := add_fin hv2af hNHf (by
    rw [hv2av, hNHv]; refine fin_le ?_
    have h0 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
    have h1 : (n2 : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hn2'.le
    rw [abs_le]; constructor <;> norm_num <;> linarith only [h0, h1])
  have hv2v : val (f2 * T53 + NH) = n2 / 2 ^ 53 - 1 / 2 := by
    rw [add_exact hv2f (by rw [hv2av, hNHv]; convert gv2 using 1; ring), hv2av, hNHv]; ring
  generalize f2 * T53 + NH = v2 at hv2f hv2v ⊢
  have hv1f : Fin64 (f1 * T105) := mul_fin hf1 hT105f (by
    rw [hv1, hT105v]; refine fin_le (nat_scale hn10 hn1' ?_ ?_) <;> norm_num)
  have hv1v : val (f1 * T105) = n1 / 2 ^ 105 := by
    rw [mul_exact hv1f, hv1, hT105v]
    · ring
    rw [hv1, hT105v]
    have := onGrid_of_int (n1 : ℤ) (-105) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num]
  generalize f1 * T105 = v1 at hv1f hv1v ⊢
  have hv0f : Fin64 (f0 * T157) := mul_fin hf0 hT157f (by
    rw [hv0, hT157v]; refine fin_le (nat_scale hn00 hn0' ?_ ?_) <;> norm_num)
  have hv0v : val (f0 * T157) = n0 / 2 ^ 157 := by
    rw [mul_exact hv0f, hv0, hT157v]
    · ring
    rw [hv0, hT157v]
    have := onGrid_of_int (n0 : ℤ) (-157) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-157 : ℤ) = 1 / 2 ^ 157 by norm_num]
  generalize f0 * T157 = v0 at hv0f hv0v ⊢
  set S := (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 with hS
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
  have hSv : val v2 + val v1 = S := by rw [hv2v, hv1v]
  -- `S` is a multiple of `2^-105`
  have hSi : S = (((n2 : ℤ) - 2 ^ 52) * 2 ^ 52 + n1 : ℤ) * (1 / 2 ^ 105) := by
    rw [hS]; push_cast; ring
  -- sv = RN(S)
  have hsvf : Fin64 (v2 + v1) := add_fin hv2f hv1f (by rw [hSv]; exact fin_le (by linarith only [hSb]))
  have hsvv : val (v2 + v1) = Model.roundAt fmt S := by rw [add_val hsvf, hSv]
  have hsve : |val (v2 + v1) - S| ≤ 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 := by
    rw [hsvv]; exact weaken_η (roundAt_err _)
  have hsvb := rn_le' hsve hSb
  generalize v2 + v1 = sv at hsvf hsvv hsve hsvb ⊢
  -- Fast2Sum
  have hdg : OnGrid (val v2 - val sv) := by
    have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    have e105 : (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 := by norm_num
    have := d1_f2s hv2f hv1f (a := (n2 : ℤ) - 2 ^ 52) (b := n1)
      (by rw [hv2v, e53]; push_cast; ring) (by rw [hv1v, e105]; ring) hn1 (by rw [hSv]; exact hSb)
    rwa [hSv, ← hsvv] at this
  have hv2b : |val v2| ≤ 1 := by
    have h0 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
    have h1 : (n2 : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith only [hn2']
    rw [hv2v, abs_le]; constructor <;> linarith only [h0, h1]
  have hdf : Fin64 (v2 - sv) := sub_fin hv2f hsvf (fin_le (by
    have := abs_sub (val v2) (val sv)
    linarith only [this, hv2b, hsvb]))
  have hdv : val (v2 - sv) = val v2 - val sv := sub_exact hdf hdg
  generalize v2 - sv = d at hdf hdv ⊢
  have heg : OnGrid (val d + val v1) := by
    have := add_err_onGrid (onGrid_val hv2f) (onGrid_val hv1f)
    rw [hSv, ← hsvv] at this
    rw [hdv]; convert this using 1; rw [← hSv]; ring
  have hevf : Fin64 (d + v1) := add_fin hdf hv1f (fin_le (by
    rw [hdv, show val v2 - val sv + val v1 = S - val sv by rw [← hSv]; ring, abs_sub_comm]
    have := abs_nonneg S
    linarith only [hsve, hSb, this]))
  have hevv : val (d + v1) = S - val sv := by
    rw [add_exact hevf heg, hdv, ← hSv]; ring
  generalize d + v1 = ev at hevf hevv ⊢
  -- lo = RN(ev + v0)
  obtain ⟨w0, hw0⟩ : ∃ w : ℝ, w = (n0 : ℝ) / 2 ^ 157 := ⟨_, rfl⟩
  rw [← hw0] at hv0v
  have hw0b : |w0| ≤ 1 / 2 ^ 105 := by
    rw [hw0, abs_of_nonneg (by positivity), div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hn0']
  have hS0 := abs_nonneg S
  have hEb : |S - val sv + w0| ≤ 1 := by
    have := abs_add_le (S - val sv) w0
    rw [← abs_sub_comm (val sv) S] at this
    linarith only [this, hsve, hSb, hw0b, hS0]
  have hlof : Fin64 (ev + v0) := add_fin hevf hv0f (by rw [hevv, hv0v]; exact fin_le (by linarith only [hEb]))
  have hlove : |val (ev + v0) - (S - val sv + w0)| ≤
      1 / 9007199254740992 * |S - val sv + w0| + 1 / 2 ^ 200 := by
    rw [add_val hlof, hevv, hv0v]; exact weaken_η (roundAt_err _)
  have hlob := rn_le' hlove hEb
  generalize ev + v0 = lo at hlof hlove hlob ⊢
  -- `sv` is zero or at least `2^-106`
  have hsv0 : val sv = 0 ∨ (2 : ℝ) ^ (-106 : ℤ) ≤ |val sv| := by
    by_cases hm : ((n2 : ℤ) - 2 ^ 52) * 2 ^ 52 + n1 = 0
    · left
      have : S = 0 := by rw [hSi, hm]; simp
      rw [hsvv, this]; exact roundAt_of_onGrid onGrid_zero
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
  have hsv0' : val sv = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val sv| := by
    rcases hsv0 with h | h
    · exact Or.inl h
    · exact Or.inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h)
  -- the split of `sv`
  obtain ⟨hhf, ⟨M, e, hMe, hM, -⟩, hlg, hlb, hhb⟩ := hi_spec hsvf hsv0' 26 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num] at hlb
  generalize hi sv 26 = svh at hhf hMe hlg hlb hhb ⊢
  have hc0 : (0 : ℝ) < 6588397 / 2 ^ 28 := by norm_num
  have hQ1b : |val Q1| ≤ 1 / 40 := by rw [hQ1v, abs_of_pos hc0]; norm_num
  have hsvhb : |val svh| ≤ 2 := by linarith only [hhb, hsvb]
  -- a = svh·Q1, exact
  have haf : Fin64 (svh * Q1) := mul_fin hhf hQ1f (fin_le (by
    have := pm hsvhb hQ1b; linarith only [this]))
  have hav : val (svh * Q1) = val svh * (6588397 / 2 ^ 28) := by
    rw [← hQ1v]
    rcases hsv0 with h0 | h1
    · have : val svh = 0 := abs_nonpos_iff.1 (by rw [h0, abs_zero] at hhb; exact hhb)
      rw [mul_val haf, this, zero_mul]; exact roundAt_of_onGrid onGrid_zero
    · refine mul_exact haf (onGrid_mul_split (M2 := 6588397) (e2 := -28) hMe
        (by rw [hQ1v, show (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 by norm_num]; push_cast; ring)
        (by simpa using hM) (by norm_num) ?_ ?_)
      · rw [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num] at h1
        refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -107)) ?_
        rw [show (2 : ℝ) ^ (-107 : ℤ) = 1 / 2 ^ 107 by norm_num]
        have : |val sv| ≤ |val svh| + |val sv - val svh| := by
          have := abs_add_le (val svh) (val sv - val svh); rwa [add_sub_cancel] at this
        linarith only [this, hlb, h1, hsvb]
      · rw [hQ1v, abs_of_pos hc0]
        refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -6)) ?_
        norm_num
  generalize svh * Q1 = a at haf hav ⊢
  -- sl = sv - svh, exact
  have hslf : Fin64 (sv - svh) := sub_fin hsvf hhf (fin_le (by
    have := abs_sub (val sv) (val svh); linarith only [this, hsvb, hsvhb]))
  have hslv : val (sv - svh) = val sv - val svh := sub_exact hslf hlg
  generalize sv - svh = sl at hslf hslv ⊢
  -- b1 = RN(sl·Q1), b2 = RN(sv·Q2), b = RN(b1 + b2)
  have hslb : |val sl| ≤ 2 := by rw [hslv]; linarith only [hlb, hsvb, abs_nonneg (val sv)]
  have tb1 := pm hslb hQ1b
  have hb1f : Fin64 (sl * Q1) := mul_fin hslf hQ1f (fin_le (by linarith only [tb1]))
  have hb1v : val (sl * Q1) = Model.roundAt fmt ((val sv - val svh) * (6588397 / 2 ^ 28)) := by
    rw [mul_val hb1f, hslv, hQ1v]
  have hb1e : |val (sl * Q1) - (val sv - val svh) * (6588397 / 2 ^ 28)| ≤
      1 / 9007199254740992 * |(val sv - val svh) * (6588397 / 2 ^ 28)| + 1 / 2 ^ 200 := by
    rw [hb1v]; exact weaken_η (roundAt_err _)
  have hb1b := rn_le' (B := 2 * (1 / 40)) hb1e (by rw [← hslv, ← hQ1v]; exact tb1)
  generalize sl * Q1 = b1 at hb1f hb1v hb1e hb1b ⊢
  have tb2 : |val sv * qQ2| ≤ (2 * (1 / 2) + 1 / 2 ^ 199) * (1 / 2 ^ 29) := pm hsvb hQ2
  have hb2f : Fin64 (sv * Q2) := mul_fin hsvf hQ2f (by rw [hQ2v]; exact fin_le (by linarith only [tb2]))
  have hb2v : val (sv * Q2) = Model.roundAt fmt (val sv * qQ2) := by rw [mul_val hb2f, hQ2v]
  have hb2e : |val (sv * Q2) - val sv * qQ2| ≤ 1 / 9007199254740992 * |val sv * qQ2| + 1 / 2 ^ 200 := by
    rw [hb2v]; exact weaken_η (roundAt_err _)
  have hb2b := rn_le' hb2e tb2
  generalize sv * Q2 = b2 at hb2f hb2v hb2e hb2b ⊢
  have tb : |val b1 + val b2| ≤ 10 := (abs_add_le _ _).trans (by linarith only [hb1b, hb2b])
  have hbf : Fin64 (b1 + b2) := add_fin hb1f hb2f (fin_le (by linarith only [tb]))
  have hbv : val (b1 + b2) = Model.roundAt fmt (val b1 + val b2) := add_val hbf
  have hbe : |val (b1 + b2) - (val b1 + val b2)| ≤
      1 / 9007199254740992 * |val b1 + val b2| + 1 / 2 ^ 200 := by
    rw [hbv]; exact weaken_η (roundAt_err _)
  have hbb := rn_le' hbe tb
  generalize b1 + b2 = b at hbf hbv hbe hbb ⊢
  -- rh = RN(a + b)
  have hab : |val a + val b| ≤ 30 := (abs_add_le _ _).trans (by
    rw [hav]; have := pm hsvhb (le_of_eq (abs_of_pos hc0)); norm_num at this ⊢; linarith only [this, hbb])
  have hrhf : Fin64 (a + b) := add_fin haf hbf (fin_le (by linarith only [hab]))
  have hrhv : val (a + b) = Model.roundAt fmt (val a + val b) := add_val hrhf
  have hrhe : |val (a + b) - (val a + val b)| ≤ 1 / 9007199254740992 * |val a + val b| + 1 / 2 ^ 200 := by
    rw [hrhv]; exact weaken_η (roundAt_err _)
  have hrhb := rn_le' hrhe hab
  generalize a + b = rh at hrhf hrhv hrhe hrhb ⊢
  -- d = RN(a - rh), t = RN(d + b)
  have tad : |val a - val rh| ≤ 100 := (abs_sub _ _).trans (by
    rw [hav]; have := pm hsvhb (le_of_eq (abs_of_pos hc0)); norm_num at this ⊢; linarith only [this, hrhb])
  have hdf : Fin64 (a - rh) := sub_fin haf hrhf (fin_le (by linarith only [tad]))
  have hde : |val (a - rh) - (val a - val rh)| ≤ 1 / 9007199254740992 * |val a - val rh| + 1 / 2 ^ 200 := by
    rw [sub_val hdf]; exact weaken_η (roundAt_err _)
  have hdb := rn_le' hde tad
  generalize a - rh = d at hdf hde hdb ⊢
  have tdb : |val d + val b| ≤ 300 := (abs_add_le _ _).trans (by linarith only [hdb, hbb])
  have htf : Fin64 (d + b) := add_fin hdf hbf (fin_le (by linarith only [tdb]))
  have hte : |val (d + b) - (val d + val b)| ≤ 1 / 9007199254740992 * |val d + val b| + 1 / 2 ^ 200 := by
    rw [add_val htf]; exact weaken_η (roundAt_err _)
  have htb := rn_le' hte tdb
  generalize d + b = t at htf hte htb ⊢
  -- p2 = RN(lo·Q1), rl = RN(t + p2)
  have tp2 := pm hlob hQ1b
  have hp2f : Fin64 (lo * Q1) := mul_fin hlof hQ1f (fin_le (by linarith only [tp2]))
  have hp2e : |val (lo * Q1) - val lo * (6588397 / 2 ^ 28)| ≤
      1 / 9007199254740992 * |val lo * (6588397 / 2 ^ 28)| + 1 / 2 ^ 200 := by
    rw [mul_val hp2f, hQ1v]; exact weaken_η (roundAt_err _)
  have hp2b := rn_le' (B := (2 * 1 + 1 / 2 ^ 199) * (1 / 40)) hp2e (by rw [← hQ1v]; exact tp2)
  generalize lo * Q1 = p2 at hp2f hp2e hp2b ⊢
  have ttp : |val t + val p2| ≤ 1000 := (abs_add_le _ _).trans (by linarith only [htb, hp2b])
  have hrlf : Fin64 (t + p2) := add_fin htf hp2f (fin_le (by linarith only [ttp]))
  have hrle : |val (t + p2) - (val t + val p2)| ≤ 1 / 9007199254740992 * |val t + val p2| + 1 / 2 ^ 200 := by
    rw [add_val hrlf]; exact weaken_η (roundAt_err _)
  generalize t + p2 = rl at hrlf hrle ⊢
  -- the real lemma
  rw [hav] at hrhe hde
  have hP := nf_Q12
  rw [eQ1] at hP
  obtain ⟨hA, hB, hC, hD⟩ := nfPHF_real (S := S) (v0 := w0) hSb hw0b hsve hlove hlb hhb hb1e hb2e
    hbe hrhe hde hte hp2e hrle hQ2 hP
  refine ⟨hrhf, hrlf, hB, hC, ?_, ?_⟩
  · rcases hsv0 with h0 | h1
    · left
      have hh0 : val svh = 0 := abs_nonpos_iff.1 (by rw [h0, abs_zero] at hhb; exact hhb)
      have z0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
      have ha0 : val a = 0 := by rw [hav, hh0, zero_mul]
      have hb10 : val b1 = 0 := by rw [hb1v, h0, hh0, sub_zero, zero_mul, z0]
      have hb20 : val b2 = 0 := by rw [hb2v, h0, zero_mul, z0]
      have hb0 : val b = 0 := by rw [hbv, hb10, hb20, add_zero, z0]
      rw [hrhv, ha0, hb0, add_zero, z0]
    · right
      rw [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num] at h1
      linarith only [hD, h1]
  · have eV : (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157 = S + w0 := by rw [hS, hw0]
    rw [eV]
    have := abs_sub (S + w0) w0
    rw [add_sub_cancel_right] at this
    linarith only [hA, this, hw0b]

end Mathri.NoFma
