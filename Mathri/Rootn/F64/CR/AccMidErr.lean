/-
**The errors of the double-double mid path's last steps** (`Mathri.Rootn.AccMid`,
`Mathri.Compoundn.AccMid`): the Fast2Sum of the head `q` and the tail `l` of `X`, and the width
`w` of Ziv's test.

    Xh = q + l,  Xl = l - (Xh - q)                          exact: Xh + Xl = q + l
    w  = (|Xh|·2^-98 + T)·ln2⁺ + 2^-93(1 + 2^-20),  T = RN(c)

`q` is the rounding of `Z`, `l` is small against `Z`, `q + l` approximates `X` within
`|X|·2^-100 + c + |Z|·2^-103` (plus subnormal terms), `c` the absolute error of `ddLog2` scaled.
`mid_core` gives the `dX` and `w` that `Mathri.Exp2.ddRound_spec` asks.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.Exp2.F64.IN.Fast
public import Mathri.Exp2.F64.IN.Fn
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (absF)

set_option exponentiation.threshold 2000

/-- `2^-98`. -/
def w2m98 : Nat := 0x39d0000000000000
/-- `2^-94`. -/
def w2m94 : Nat := 0x3a10000000000000
/-- `2^-93·(1 + 2^-20)`: the margin covers the roundings of the width. -/
def w2m93 : Nat := 0x3a20000100000000
/-- `ln 2·(1 + 2^-20)` rounded up. -/
def wLn2u : Nat := 0x3fe62e4461de69e0
/-- `2^53`. -/
def w2p53 : BitVec 64 := 0x4340000000000000#64

/-! ## The Fast2Sum of the head and the tail -/

/-- A grid point is a multiple of `2^-1074`, and a nonzero one is at least that. -/
private theorem onGrid_units {v : ℝ} (h : OnGrid v) :
    ∃ n : ℤ, v = n * 2 ^ (-1074 : ℤ) := by
  obtain ⟨m, e, rfl, -, he⟩ := h
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  omega

private theorem onGrid_small_add {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b)
    (h : |a + b| < 2 ^ (-1021 : ℤ)) : OnGrid (a + b) := by
  obtain ⟨m, hm⟩ := onGrid_units ha
  obtain ⟨n, hn⟩ := onGrid_units hb
  have e : a + b = ((m + n : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by rw [hm, hn]; push_cast; ring
  have hmn : |m + n| ≤ 2 ^ 53 := by
    have h2 : |((m + n : ℤ) : ℝ)| * 2 ^ (-1074 : ℤ) < 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
      rw [← abs_of_pos (two_zpow_pos (-1074)), ← abs_mul, ← e, abs_of_pos (two_zpow_pos (-1074)),
        ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact h
    have h3 := lt_of_mul_lt_mul_right h2 (two_zpow_pos (-1074)).le
    rw [← Int.cast_abs] at h3
    have h4 : |m + n| < 2 ^ 53 := by exact_mod_cast h3
    exact h4.le
  rw [e]
  exact onGrid_of_int_le _ _ hmn le_rfl

/-- The first step of Fast2Sum at any magnitude, for a tail at most a quarter of the head. -/
private theorem first_onGrid {s t : ℝ} (hs : OnGrid s) (ht : OnGrid t) (hts : |t| ≤ |s| / 4) :
    OnGrid (s - Model.roundAt fmt (s + t)) := by
  have key : ∀ s t : ℝ, OnGrid s → OnGrid t → 0 ≤ s → |t| ≤ s / 4 →
      OnGrid (s - Model.roundAt fmt (s + t)) := by
    intro s t hs ht hs0 hts
    by_cases h0 : t = 0
    · rw [h0, add_zero, roundAt_of_onGrid hs, sub_self]; exact onGrid_zero
    have ht1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ |t| := by
      obtain ⟨n, hn⟩ := onGrid_units ht
      have hn0 : n ≠ 0 := by rintro rfl; exact h0 (by rw [hn]; simp)
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      rw [hn, abs_mul, abs_of_pos (two_zpow_pos (-1074))]
      exact le_mul_of_one_le_left (two_zpow_pos _).le h1
    have e2 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * η := by
      rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    have hη : (0 : ℝ) < η := two_zpow_pos _
    have hst := abs_le.1 hts
    have u1 : Model.roundAt fmt (s + t) ≤ 2 * s := by
      have := Model.roundAt_mono fmt (show s + t ≤ 2 * s by linarith only [hst.2, hs0])
      rwa [roundAt_of_onGrid (onGrid_two_mul hs)] at this
    have l1 : s / 2 ≤ Model.roundAt fmt (s + t) := by
      have herr := abs_le.1 (roundAt_err (s + t))
      have hpos : 0 ≤ s + t := by linarith only [hst.1, hs0]
      rw [abs_of_nonneg hpos] at herr
      have h2 := ht1.trans hts
      rw [e2] at h2
      have hu : u * (s + t) ≤ s / 16 := by
        have h1 : u ≤ 1 / 32 := by unfold u; norm_num
        have h2 := mul_le_mul_of_nonneg_right h1 hpos
        linarith only [h2, hst.2, hs0]
      obtain ⟨E, hE⟩ : ∃ E : ℝ, E = η := ⟨_, rfl⟩
      rw [← hE] at herr h2 hη
      obtain ⟨U, hU⟩ : ∃ U : ℝ, U = u * (s + t) := ⟨_, rfl⟩
      rw [← hU] at herr hu
      have l := herr.1
      have h3 := hst.1
      linarith only [l, hu, h3, h2, hs0]
    have st := sterbenz hs (onGrid_roundAt (s + t)) (by linarith only [l1])
      (by linarith only [u1])
    rw [← st]; exact onGrid_roundAt _
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hts
    exact key s t hs ht h hts
  · rw [abs_of_nonpos h] at hts
    have := key (-s) (-t) (onGrid_neg hs) (onGrid_neg ht) (by linarith only [h])
      (by rwa [abs_neg])
    rw [show -s + -t = -(s + t) by ring, Model.roundAt_neg_nearest] at this
    have := onGrid_neg this
    rwa [show -(-s - -Model.roundAt fmt (s + t)) = s - Model.roundAt fmt (s + t) by ring] at this

/-- Rounding is within `2^-53` of the rounded value, from `2^-1021` up. -/
theorem rn_rel {s : ℝ} (hs : 2 ^ (-1021 : ℤ) ≤ |s|) :
    |Model.roundAt fmt s - s| ≤ |Model.roundAt fmt s| / 2 ^ 53 := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hs
    exact absurd (two_zpow_pos (-1021)) (not_lt.2 hs)
  obtain ⟨E, e1, e2⟩ := exists_binade hs0
  have hE : -1021 ≤ E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hs.trans_lt e2)
    omega
  obtain ⟨d, -⟩ := round_near _ E hE e1 e2
  have gE : OnGrid (2 ^ E) := by
    have := onGrid_of_int 1 E (by norm_num) (by omega)
    rwa [Int.cast_one, one_mul] at this
  have hge : (2 : ℝ) ^ E ≤ |Model.roundAt fmt s| := by
    rcases le_total 0 s with c | c
    · rw [abs_of_nonneg c] at e1
      have := Model.roundAt_mono fmt e1
      rw [roundAt_of_onGrid gE] at this
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos c] at e1
      have := Model.roundAt_mono fmt (show s ≤ -2 ^ E by linarith only [e1])
      rw [roundAt_of_onGrid (onGrid_neg gE)] at this
      have h5 := neg_le_abs (Model.roundAt fmt s)
      linarith only [this, h5]
  have e : (2 : ℝ) ^ (E - 53) = 2 ^ E / 2 ^ 53 := by
    rw [zpow_sub₀ (by norm_num)]; norm_num
  rw [e] at d
  exact d.trans (by gcongr)

/-- **Fast2Sum** of a head and a small tail: exact, and the new tail is within `2^-53` of the new
head. -/
theorem mid_f2s {q l : Binary64} (fq : Fin64 q) (fl : Fin64 l) (hq : |val q| ≤ 2 ^ 60)
    (hl : |val l| ≤ 2 ^ 60)
    (h : |val l| ≤ |val q| / 4 ∨
      (|val q| ≤ 2 ^ (-1025 : ℤ) ∧ |val l| ≤ 2 ^ (-1025 : ℤ))) :
    Fin64 (q + l) ∧ Fin64 (l - (q + l - q)) ∧
      val (q + l) + val (l - (q + l - q)) = val q + val l ∧
      |val (l - (q + l - q))| ≤ |val (q + l)| / 2 ^ 53 := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 64 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have gq := onGrid_val fq
  have gl := onGrid_val fl
  have hab : |val q + val l| ≤ 2 ^ 61 := (abs_add_le _ _).trans (by linarith only [hq, hl])
  have fs : Fin64 (q + l) := add_fin fq fl (big (hab.trans (by norm_num)))
  have vs := add_val fs
  have h3 : |val (q + l)| ≤ 2 ^ 62 := by
    have h1 := roundAt_err (val q + val l)
    rw [← vs] at h1
    have h2 : u * |val q + val l| ≤ 2 ^ 8 := by
      have := mul_le_mul_of_nonneg_left hab (show 0 ≤ u by unfold u; positivity)
      exact this.trans (by unfold u; norm_num)
    have h4 : η ≤ 1 := by unfold η; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have := abs_sub_abs_le_abs_sub (val (q + l)) (val q + val l)
    linarith only [this, h1, h2, h4, hab]
  have hgd : OnGrid (val (q + l) - val q) := by
    rcases h with h | ⟨h1, h2⟩
    · have := onGrid_neg (first_onGrid gq gl h)
      rwa [show -(val q - Model.roundAt fmt (val q + val l)) = val (q + l) - val q by
        rw [vs]; ring] at this
    · have hs : |val q + val l| < 2 ^ (-1021 : ℤ) := by
        refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add h1 h2)) ?_
        norm_num
      rw [vs, roundAt_of_onGrid (onGrid_small_add gq gl hs), add_sub_cancel_left]
      exact gl
  have fd : Fin64 (q + l - q) := sub_fin fs fq (big (by
    have := abs_sub (val (q + l)) (val q); linarith only [this, h3, hq]))
  have vd := sub_exact fd hgd
  have hg2 : OnGrid (val l - val (q + l - q)) := by
    rw [vd, show val l - (val (q + l) - val q) =
      val q + val l - Model.roundAt fmt (val q + val l) by rw [vs]; ring]
    exact add_err_onGrid gq gl
  have fe : Fin64 (l - (q + l - q)) := sub_fin fl fd (big (by
    have := abs_sub (val l) (val (q + l - q))
    have h4 := abs_sub (val (q + l)) (val q)
    rw [← vd] at h4
    linarith only [this, h4, h3, hq, hl]))
  have ve : val (l - (q + l - q)) = val q + val l - val (q + l) := by
    rw [sub_exact fe hg2, vd]; ring
  refine ⟨fs, fe, by rw [ve]; ring, ?_⟩
  rw [ve]
  by_cases hsmall : |val q + val l| < 2 ^ (-1021 : ℤ)
  · rw [vs, roundAt_of_onGrid (onGrid_small_add gq gl hsmall), sub_self, abs_zero]
    positivity
  · have hsmall' := not_lt.1 hsmall
    have hs0 : val q + val l ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hsmall'
      exact absurd (two_zpow_pos (-1021)) (not_lt.2 hsmall')
    rw [abs_sub_comm, vs]
    exact rn_rel hsmall'

/-! ## The width -/

private theorem ln2u_val :
    Fin64 (d64 wLn2u) ∧ Real.log 2 * (1 + 1 / 2 ^ 20) ≤ val (d64 wLn2u) ∧ val (d64 wLn2u) ≤ 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLn2u) (q := 6243320722254304 / 2 ^ 53) (by decide +kernel)
  have v' : val (d64 wLn2u) = 6243320722254304 / 2 ^ 53 := by
    refine v.trans ?_; push_cast; ring
  refine ⟨f, ?_, by rw [v']; norm_num⟩
  have h := Mathri.Real.ln2_mem.2
  have h2 : (Mathri.Real.ln2Hi : ℝ) * (1 + 1 / 2 ^ 20) ≤ 6243320722254304 / 2 ^ 53 := by
    unfold Mathri.Real.ln2Hi; norm_num
  rw [v']
  exact (mul_le_mul_of_nonneg_right h (by norm_num)).trans h2

private theorem w98_val : Fin64 (d64 w2m98) ∧ val (d64 w2m98) = 1 / 2 ^ 98 := by
  obtain ⟨f, v⟩ := of_decodes (w := w2m98) (q := 1 / 2 ^ 98) (by decide +kernel)
  exact ⟨f, v.trans (by push_cast; ring)⟩

private theorem w93_val : Fin64 (d64 w2m93) ∧ val (d64 w2m93) = 1 / 2 ^ 93 + 1 / 2 ^ 113 := by
  obtain ⟨f, v⟩ := of_decodes (w := w2m93) (q := 1 / 2 ^ 93 + 1 / 2 ^ 113) (by decide +kernel)
  exact ⟨f, v.trans (by push_cast; ring)⟩

/-- The width's three roundings, on reals: `f = RN(a·2^-98 + T)`, `m = RN(f·L)`,
`w = RN(m + W)`. -/
private theorem width_real {a c T L K f m w dX : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 ^ 62)
    (hc0 : 1 / 2 ^ 160 ≤ c) (hc1 : c ≤ 1 / 2 ^ 81) (hT : |T - c| ≤ u * c + η)
    (hKL : K ≤ L) (hL1 : L ≤ 1) (hL0 : 1 / 2 ≤ L)
    (hf : f = Model.roundAt fmt (a * (1 / 2 ^ 98) + T))
    (hm : m = Model.roundAt fmt (f * L))
    (hw : w = Model.roundAt fmt (m + (1 / 2 ^ 93 + 1 / 2 ^ 113)))
    (hdX : dX = a / 2 ^ 99 + c + c / 2 ^ 60) :
    K * dX + 1 / 2 ^ 93 ≤ w := by
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη0 : (0 : ℝ) < η := two_zpow_pos _
  have hη : η ≤ 1 / 2 ^ 200 := by
    unfold η
    refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1075 : ℤ) ≤ -200 by norm_num)) ?_
    norm_num
  have hc : 0 ≤ c := le_trans (by positivity) hc0
  obtain ⟨E, hEq⟩ : ∃ E : ℝ, E = η := ⟨_, rfl⟩
  rw [← hEq] at hη0 hη hT
  have hηE := hη
  have rerr : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ u * |z| + E := fun z => by
    rw [hEq]; exact roundAt_err z
  set M := a * (1 / 2 ^ 98) + c with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hM1 : M ≤ 1 / 2 ^ 35 := by
    have := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ 1 / 2 ^ 98 by norm_num)
    rw [hM]; linarith only [this, hc1]
  have hT' := abs_le.1 hT
  rw [hu] at hT'
  have hf1 : M * (1 - 4 / 2 ^ 53) - 3 * E ≤ f ∧ f ≤ 2 * M + 3 * E := by
    have hz0 : 0 ≤ a * (1 / 2 ^ 98) + T + 2 * E := by
      have h1 : 0 ≤ a * (1 / 2 ^ 98) := by positivity
      linarith only [h1, hT'.1, hc, hη0]
    have h := abs_le.1 (rerr (a * (1 / 2 ^ 98) + T))
    rw [← hf, hu] at h
    have hz : |a * (1 / 2 ^ 98) + T| ≤ M * (1 + 1 / 2 ^ 53) + 2 * E := by
      have h1 : 0 ≤ a * (1 / 2 ^ 98) := by positivity
      rw [abs_le]
      constructor
      · linarith only [hM, hz0, hM0]
      · linarith only [hM, hT'.2, h1, hη0]
    have hz' := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h1 : 0 ≤ a * (1 / 2 ^ 98) := by positivity
    constructor
    · linarith only [h.1, hz', hM, hT'.1, h1, hη0, hηE, hM0]
    · linarith only [h.2, hz', hM, hT'.2, h1, hη0, hηE, hM0]
  have hfL : |f * L| ≤ 2 * M + 3 * E := by
    have h1 : |f| ≤ 2 * M + 3 * E := by
      rw [abs_le]
      exact ⟨by linarith only [hf1.1, hM0, hη0], hf1.2⟩
    rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hL0 : (0 : ℝ) ≤ L)]
    exact (mul_le_mul h1 hL1 (le_trans (by norm_num) hL0) (by positivity)).trans_eq (mul_one _)
  have hm1 : M * L * (1 - 4 / 2 ^ 53) - M * (4 / 2 ^ 53) - 8 * E ≤ m := by
    have h := (abs_le.1 (rerr (f * L))).1
    rw [← hm, hu] at h
    have h2 := mul_le_mul_of_nonneg_right hf1.1 (le_trans (by norm_num) hL0 : (0 : ℝ) ≤ L)
    have h3 : 3 * E * L ≤ 3 * E * 1 := mul_le_mul_of_nonneg_left hL1 (by positivity)
    linarith only [h, h2, h3, hfL, hη0, hηE, hM0]
  have hm2 : |m| ≤ 3 * M + 8 * E := by
    have h := abs_le.1 (rerr (f * L))
    rw [← hm, hu] at h
    have h2 := abs_le.1 hfL
    rw [abs_le]
    constructor <;> linarith only [h.1, h.2, h2.1, h2.2, hfL, hM0, hη0, hηE]
  have h := (abs_le.1 (rerr (m + (1 / 2 ^ 93 + 1 / 2 ^ 113)))).1
  rw [← hw, hu] at h
  have hmW : |m + (1 / 2 ^ 93 + 1 / 2 ^ 113)| ≤ |m| + 1 / 2 ^ 92 :=
    (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 93 + 1 / 2 ^ 113 by positivity)]
      linarith only [show (1 : ℝ) / 2 ^ 93 + 1 / 2 ^ 113 ≤ 1 / 2 ^ 92 by norm_num])
  have hKd : K * dX ≤ L * (a / 2 ^ 99 + c + c / 2 ^ 60) := by
    rw [hdX]; exact mul_le_mul_of_nonneg_right hKL (by positivity)
  have hML : M * L = a * L / 2 ^ 98 + c * L := by rw [hM]; ring
  have haL : a / 2 ^ 100 ≤ a * L / 2 ^ 99 := by
    have := mul_le_mul_of_nonneg_left hL0 ha0
    linarith only [this]
  have haL2 : a * L / 2 ^ 99 ≤ a / 2 ^ 99 := by
    have := mul_le_mul_of_nonneg_left hL1 ha0
    linarith only [this]
  have hcL : c * L ≤ c := (mul_le_mul_of_nonneg_left hL1 hc).trans_eq (mul_one _)
  have hcL0 : 0 ≤ c * L := mul_nonneg hc (le_trans (by norm_num) hL0)
  have e1 : L * (a / 2 ^ 99 + c + c / 2 ^ 60) = a * L / 2 ^ 99 + c * L + c * L / 2 ^ 60 := by
    ring
  have haM : M ≤ a / 2 ^ 98 + 1 / 2 ^ 81 := by rw [hM]; linarith only [hc1]
  have hLa : a * L / 2 ^ 98 = 2 * (a * L / 2 ^ 99) := by ring
  -- the loss is below the margin `2^-113` and half of the head's part
  have hloss : M * (4 / 2 ^ 53) ≤ a / 2 ^ 149 + 1 / 2 ^ 130 := by
    have := mul_le_mul_of_nonneg_right haM (show (0 : ℝ) ≤ 4 / 2 ^ 53 by norm_num)
    refine this.trans ?_
    have h1 : 0 ≤ a := ha0
    ring_nf
    linarith only [h1]
  have hMLu : M * L * (4 / 2 ^ 53) ≤ a / 2 ^ 149 + 1 / 2 ^ 130 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by norm_num)) hloss
    exact (mul_le_mul_of_nonneg_left hL1 hM0).trans_eq (mul_one _)
  have hMu : (3 * M + 8 * E + 1 / 2 ^ 92) * (1 / 2 ^ 53) ≤ a / 2 ^ 149 + 1 / 2 ^ 130 := by
    have := mul_le_mul_of_nonneg_right
      (show 3 * M + 8 * E + 1 / 2 ^ 92 ≤ 3 * (a / 2 ^ 98) + 1 / 2 ^ 79 by
        have h1 : (3 : ℝ) / 2 ^ 81 + 8 / 2 ^ 200 + 1 / 2 ^ 92 ≤ 1 / 2 ^ 79 := by norm_num
        linarith only [haM, hηE, h1])
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    refine this.trans ?_
    ring_nf
    linarith only [ha0]
  have hmW2 := mul_le_mul_of_nonneg_right (hmW.trans (add_le_add_left hm2 _))
    (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have hfin : (1 : ℝ) / 2 ^ 130 * 4 + 10 / 2 ^ 200 + 1 / 2 ^ 140 ≤ 1 / 2 ^ 113 := by norm_num
  have hc60 : c * L / 2 ^ 60 ≤ 1 / 2 ^ 141 := by
    have := hcL.trans hc1
    linarith only [this]
  have ha9 : a / 2 ^ 149 * 3 ≤ a / 2 ^ 100 := by
    have h1 : 0 ≤ a := ha0
    ring_nf
    linarith only [h1]
  have h141 : (1 : ℝ) / 2 ^ 141 ≤ 1 / 2 ^ 130 := by norm_num
  linarith only [hKd, e1, h, hm1, hML, hLa, haL, hloss, hMLu, hMu, hmW2, hηE, hfin, hc60, ha9,
    h141, hcL0]

/-- **The last steps of the mid path**: the Fast2Sum of `q` and `l`, and a `dX` with the width
that `ddRound_spec` asks. -/
theorem mid_core {q l T : Binary64} (fq : Fin64 q) (fl : Fin64 l) (fT : Fin64 T) {Z X c : ℝ}
    (hZ : |Z| ≤ 2 ^ 50) (hq : |val q - Z| ≤ u * |Z| + η) (hl : |val l| ≤ |Z| / 2 ^ 50 + 8 * η)
    (hX : |val q + val l - X| ≤ |X| / 2 ^ 100 + c + |Z| / 2 ^ 103 + 8 * η)
    (hXZ : |X| ≤ |Z| * (1 + 1 / 2 ^ 40) + 2 * c) (hc0 : 1 / 2 ^ 160 ≤ c) (hc1 : c ≤ 1 / 2 ^ 81)
    (hT : |val T - c| ≤ u * c + η) :
    let Xh := q + l
    let Xl := l - (Xh - q)
    let w := ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T * d64 wLn2u + d64 w2m93
    Fin64 Xh ∧ Fin64 Xl ∧ Fin64 w ∧ |val Xl| ≤ |val Xh| / 2 ^ 52 ∧
      (|val Xh| ≤ 1100 → ∃ dX : ℝ, dX ≤ 1 / 2 ^ 80 ∧ |val Xh + val Xl - X| ≤ dX ∧
        Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w) := by
  intro Xh Xl w
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη0 : (0 : ℝ) < η := two_zpow_pos _
  have hη : η ≤ 1 / 2 ^ 300 := by
    unfold η
    refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1075 : ℤ) ≤ -300 by norm_num)) ?_
    norm_num
  obtain ⟨E, hEq⟩ : ∃ E : ℝ, E = η := ⟨_, rfl⟩
  have rerr : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ u * |z| + E := fun z => by
    rw [hEq]; exact roundAt_err z
  have hE45 : (2 : ℝ) ^ (-1030 : ℤ) = 2 ^ 45 * E ∧ (2 : ℝ) ^ (-1025 : ℤ) = 2 ^ 50 * E := by
    rw [hEq]; unfold η
    constructor <;> rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] <;> norm_num
  rw [← hEq] at hη0 hη hq hl hX hT
  have hηE := hη
  have hZ0 := abs_nonneg Z
  have hc : 0 ≤ c := le_trans (by positivity) hc0
  have hq' := abs_le.1 hq
  rw [hu] at hq'
  have hqZ : |val q| ≤ |Z| * (1 + 1 / 2 ^ 53) + E := by
    have := abs_sub_abs_le_abs_sub (val q) Z
    rw [hu] at hq
    linarith only [this, hq]
  have hqZ' : |Z| * (1 - 1 / 2 ^ 53) - E ≤ |val q| := by
    have := abs_sub_abs_le_abs_sub Z (val q)
    rw [abs_sub_comm] at this
    rw [hu] at hq
    linarith only [this, hq]
  have hq60 : |val q| ≤ 2 ^ 60 := by linarith only [hqZ, hZ, hηE]
  have hl60 : |val l| ≤ 2 ^ 60 := by linarith only [hl, hZ, hηE]
  have htail : |val l| ≤ |val q| / 4 ∨
      (|val q| ≤ 2 ^ (-1025 : ℤ) ∧ |val l| ≤ 2 ^ (-1025 : ℤ)) := by
    obtain ⟨e, e5⟩ := hE45
    rcases le_or_gt (2 ^ (-1030 : ℤ)) |Z| with h | h
    · rw [e] at h
      exact Or.inl (by linarith only [hl, hqZ', h, hη0])
    · rw [e] at h
      rw [e5]
      exact Or.inr ⟨by linarith only [hqZ, h, hη0, hZ0], by linarith only [hl, h, hη0, hZ0]⟩
  obtain ⟨fXh, fXl, hsum, hXl'⟩ := mid_f2s fq fl hq60 hl60 htail
  have hXl : |val (l - (q + l - q))| ≤ |val (q + l)| / 2 ^ 52 :=
    hXl'.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num))
  have vXh : val Xh = Model.roundAt fmt (val q + val l) := add_val fXh
  have hXhq : |val Xh| ≤ 2 ^ 62 := by
    have h1 := rerr (val q + val l)
    rw [← vXh, hu] at h1
    have h2 := abs_add_le (val q) (val l)
    have := abs_sub_abs_le_abs_sub (val Xh) (val q + val l)
    linarith only [this, h1, h2, hq60, hl60, hηE]
  obtain ⟨fa, va⟩ := Mathri.Exp2.absF_spec fXh
  obtain ⟨f98, v98⟩ := w98_val
  obtain ⟨fL, hLge, hLle⟩ := ln2u_val
  obtain ⟨f93, v93⟩ := w93_val
  have hT2 : |val T| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val T) c
    rw [abs_of_nonneg hc] at this
    have h1 := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ u by unfold u; positivity)
    rw [hu] at hT h1
    linarith only [this, hT, h1, hηE, hc1]
  have hprod : |val (absF Xh) * val (d64 w2m98)| ≤ 1 := by
    rw [va, v98, abs_mul, abs_abs, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 98 by positivity)]
    have := mul_le_mul_of_nonneg_right hXhq (show (0 : ℝ) ≤ 1 / 2 ^ 98 by norm_num)
    linarith only [this]
  have big : ∀ {v : ℝ}, |v| ≤ 8 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have ff : Fin64 (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T) :=
    fma_fin fa f98 fT (((abs_add_le _ _).trans (by linarith only [hprod, hT2] :
      _ ≤ (2 : ℝ))).trans (by norm_num))
  have vf := fma_val ff
  have hfb : |val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T)| ≤ 4 := by
    have h1 := rerr (val (absF Xh) * val (d64 w2m98) + val T)
    rw [← vf, hu] at h1
    have h2 := abs_add_le (val (absF Xh) * val (d64 w2m98)) (val T)
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T))
      (val (absF Xh) * val (d64 w2m98) + val T)
    linarith only [this, h1, h2, hprod, hT2, hηE]
  have hfL : |val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T) * val (d64 wLn2u)| ≤ 4 := by
    have hL0 : 0 ≤ val (d64 wLn2u) := le_trans (by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity) hLge
    rw [abs_mul, abs_of_nonneg hL0]
    exact (mul_le_mul hfb hLle hL0 (by norm_num)).trans_eq (mul_one _)
  have fm : Fin64 (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T * d64 wLn2u) :=
    mul_fin ff fL (big (hfL.trans (by norm_num)))
  have vm := mul_val fm
  have hmb : |val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T * d64 wLn2u)| ≤ 6 := by
    have h1 := rerr (val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T) *
      val (d64 wLn2u))
    rw [← vm, hu] at h1
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T *
      d64 wLn2u)) (val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T) * val (d64 wLn2u))
    linarith only [this, h1, hfL, hηE]
  have fw : Fin64 w := add_fin fm f93 (big (by
    refine (abs_add_le _ _).trans ?_
    rw [v93, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 93 + 1 / 2 ^ 113 by positivity)]
    have : (1 : ℝ) / 2 ^ 93 + 1 / 2 ^ 113 ≤ 1 := by norm_num
    linarith only [hmb, this]))
  have vw : val w = Model.roundAt fmt (val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T *
      d64 wLn2u) + val (d64 w2m93)) := add_val fw
  refine ⟨fXh, fXl, fw, hXl, fun h1100 => ?_⟩
  refine ⟨|val Xh| / 2 ^ 99 + c + c / 2 ^ 60, ?_, ?_, ?_⟩
  · have : (1100 : ℝ) / 2 ^ 99 + 1 / 2 ^ 81 + 1 / 2 ^ 81 / 2 ^ 60 ≤ 1 / 2 ^ 80 := by norm_num
    linarith only [this, h1100, hc1]
  · have hXh : |Z| * (1 - 1 / 2 ^ 49) - 12 * E ≤ |val Xh| := by
      have h1 := rerr (val q + val l)
      rw [← vXh, hu] at h1
      have h2 := abs_sub_abs_le_abs_sub (val q + val l) (val Xh)
      rw [abs_sub_comm] at h2
      have h3 := abs_sub_abs_le_abs_sub (val q) (-val l)
      rw [sub_neg_eq_add, abs_neg] at h3
      linarith only [h1, h2, h3, hqZ', hl, hZ0, hη0]
    rw [show val Xh + val Xl = val q + val l from hsum]
    refine hX.trans ?_
    have hsmall : 8 * E + 12 * E / 2 ^ 99 + 2 * c / 2 ^ 100 ≤ c / 2 ^ 60 := by
      have h1 : E ≤ c / 2 ^ 100 := by
        refine le_trans ?_ (show (1 : ℝ) / 2 ^ 160 / 2 ^ 100 ≤ c / 2 ^ 100 by gcongr)
        exact le_trans hηE (by norm_num)
      linarith only [h1, hc]
    linarith only [hXZ, hXh, hsmall, hZ0]
  · have hK : Real.log 2 * (|val Xh| / 2 ^ 99 + c + c / 2 ^ 60) * (1 + 1 / 2 ^ 20) =
        (Real.log 2 * (1 + 1 / 2 ^ 20)) * (|val Xh| / 2 ^ 99 + c + c / 2 ^ 60) := by ring
    rw [hK]
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith only [this]
    refine width_real (T := val T) (abs_nonneg (val Xh)) hXhq hc0 hc1 (hEq ▸ hT) hLge hLle ?_
      (f := val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T))
      (m := val (ExecFloat.Binary.fma (absF Xh) (d64 w2m98) T * d64 wLn2u)) ?_ vm
      (by rw [vw, v93]) rfl
    · have h1 : Real.log 2 * 1 ≤ Real.log 2 * (1 + 1 / 2 ^ 20) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
          (by linarith only [hlog])
      linarith only [h1, hlog, hLge]
    · rw [vf, va, v98]

end Mathri.Rootn
