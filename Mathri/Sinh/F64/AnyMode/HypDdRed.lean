/-
The reduction of `Mathri.Sinh.hdG` in any rounding mode: `a = n·log 2/512 + g + d` up to `2^-100`, `g` exact
(`hdRed_spec`); and the series `hdC`, `hdS` of `cosh R - 1` and `sinh R - R` at the rounded `r` (`hdCS_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.HypDdFn
public import Mathri.Sinh.F64.AnyMode.HypRed
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.Split
import Mathri.Real.Exp2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem big {a : ℝ} (h : |a| ≤ 1000) : |a| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

/-- **The reduction.** -/
theorem hdRed_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 8 ≤ val x) (hxa : val x ≤ 40) :
    ∃ n : ℤ, 2 ≤ n ∧ n ≤ 29548 ∧
      (ExecFloat.Binary.toNatBits (hyS m x) : ℤ) % 4503599627370496 = 2251799813685248 + (n - 512) ∧
      Fin64 (hdG m x) ∧ Fin64 (hdD m x) ∧ |val (hdG m x)| ≤ 13542 / 10 ^ 7 ∧ |val (hdD m x)| ≤ 1 / 2 ^ 49 ∧
      |val (hdG m x) + val (hdD m x) - (val x - n * (Real.log 2 / 512))| ≤ 1 / 2 ^ 100 ∧
      |val x - n * (Real.log 2 / 512)| ≤ 13541 / 10 ^ 7 := by
  obtain ⟨-, v1, f2, v2, f3, v3⟩ := wQ_red
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨n', -, -, -, hmod', -, -, hz'⟩ := hyRed_spec m hx (le_trans (by positivity) h0) (hxa.trans (by norm_num))
  set L := Real.log 2
  have l1' : (235865763225513294137944142764154484399 / 2 ^ 128 : ℝ) ≤ L := by
    have := l1; unfold Mathri.Real.ln2Lo at this; push_cast at this; exact this
  have l2' : L ≤ (235865763225513294137944142764154484401 / 2 ^ 128 : ℝ) := by
    have := l2; unfold Mathri.Real.ln2Hi at this; push_cast at this; exact this
  set X := val x
  have hc0 : (0 : ℝ) ≤ X * (3248660424278399 / 4398046511104) :=
    mul_nonneg (le_trans (by positivity) h0) (by norm_num)
  obtain ⟨n, n0, n1, hk, kf, kv, hmod⟩ := hyS_spec m hx v1 hc0 (by linarith only [hxa])
  obtain rfl : n' = n := by omega
  clear hmod' l1 l2
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  have b1 : 2 ≤ n' := by
    have : (1 : ℝ) < n' := by norm_num at h0; linarith only [k1, h0]
    have : (1 : ℤ) < n' := by exact_mod_cast this
    omega
  have b2 : n' ≤ 29548 := by
    have : (n' : ℝ) ≤ 29548 := by linarith only [k2, hxa]
    exact_mod_cast this
  have na : |(n' : ℝ)| ≤ 29548 := by
    have a : (0 : ℝ) ≤ n' := by exact_mod_cast n0
    rw [abs_of_nonneg a]; exact_mod_cast b2
  have vn : val (-(hyN m x)) = -n' := by rw [val_neg kf, kv]
  set H : ℝ := ((6243314768165359 : ℕ) : ℝ) / 2 ^ (10 + 52) with hH
  set Lo : ℝ := 7525737178955839 / 166153499473114484112975882535043072
  have hHL : |H + Lo - L / 512| ≤ 1 / 2 ^ 118 := by
    rw [abs_le]; norm_num [H, Lo] at l1' l2' ⊢; constructor <;> linarith only [l1', l2']
  have hLo : |Lo| ≤ 454 / 10 ^ 22 := by norm_num [Lo, abs_of_pos]
  have mLo := pm na hLo
  have mHL := pm na hHL
  have ea : |-(n' : ℝ) * H + X| ≤ 13542 / 10 ^ 7 := by
    have e : -(n' : ℝ) * H + X = (X - n' * (L / 512)) + n' * Lo - n' * (H + Lo - L / 512) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := abs_add_le (X - n' * (L / 512)) (n' * Lo)
    norm_num [-abs_mul] at this mLo mHL hz' ⊢; linarith only [this, mLo, mHL, hz']
  have g : OnGrid (-(n' : ℝ) * H + X) := by
    obtain ⟨i, hi⟩ := exists_int_of_le (onGrid_val hx) (-8) (by
      rw [abs_of_nonneg (le_trans (by positivity) h0), show (2 : ℝ) ^ (-8 : ℤ) = 1 / 2 ^ 8 by norm_num]; exact h0)
    refine NoFma.onGrid_isMul (K := -62) (by norm_num) ⟨-n' * 6243314768165359 + 4 * i, ?_⟩ ea (by norm_num)
    change -(n' : ℝ) * H + val x = _
    rw [hi, hH]; push_cast; norm_num; ring
  obtain ⟨fa, va⟩ := fmaM_val m (neg_fin kf) f2 hx (by rw [vn, v2]; exact big (ea.trans (by norm_num)))
  rw [vn, v2, roundAtM_of_onGrid m g] at va
  change Fin64 (hdG m x) at fa
  change val (hdG m x) = _ at va
  have mLo' : |-(n' : ℝ) * Lo| ≤ 1 / 2 ^ 49 * (99 / 100) := by
    rw [neg_mul, abs_neg]; norm_num [-abs_mul] at mLo ⊢; linarith only [mLo]
  obtain ⟨fd, ed⟩ := mulM_err m (neg_fin kf) f3 (by rw [vn, v3]; exact big (mLo'.trans (by norm_num)))
  have ed := weakM ed
  rw [vn, v3] at ed
  change Fin64 (hdD m x) at fd
  change |val (hdD m x) - _| ≤ _ at ed
  refine ⟨n', b1, b2, hmod, fa, fd, by rw [va]; exact ea, ?_, ?_, hz'⟩
  · have := abs_le_of_sub ed; norm_num [-abs_mul] at this mLo' ⊢; linarith only [this, mLo']
  · have e : val (hdG m x) + val (hdD m x) - (X - n' * (L / 512)) = (val (hdD m x) - -(n' : ℝ) * Lo) -
        n' * (H + Lo - L / 512) := by rw [va]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    norm_num [-abs_mul] at ed mLo' mHL ⊢; linarith only [ed, mLo', mHL]

/-! ## The series -/

private theorem exp_taylor7 {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 + t ^ 7 / 5040)| ≤
      |t| ^ 8 / 30000 := by
  have h := Real.exp_bound ht (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have h8 : 0 ≤ |t| ^ 8 := by positivity
  refine le_trans ?_ (h.trans (by linarith only [h8]))
  exact le_of_eq (by congr 1)

/-- `cosh R - 1` and `sinh R - R` by their series. -/
private theorem series {R : ℝ} (hR : |R| ≤ 13542 / 10 ^ 7) :
    |Real.cosh R - 1 - R ^ 2 * (1 / 2 + R ^ 2 * (1 / 24 + R ^ 2 * (1 / 720)))| ≤ 1 / 2 ^ 75 ∧
      |Real.sinh R - R - R * R ^ 2 * (1 / 6 + R ^ 2 * (1 / 120))| ≤ 6 / 10 / 2 ^ 78 := by
  have h1 : |R| ≤ 1 := hR.trans (by norm_num)
  have a := exp_taylor7 h1
  have b := exp_taylor7 (t := -R) (by rw [abs_neg]; exact h1)
  rw [abs_neg] at b
  have h8 : |R| ^ 8 ≤ (13542 / 10 ^ 7) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hR 8
  have h7 : |R ^ 7| ≤ (13542 / 10 ^ 7) ^ 7 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hR 7
  obtain ⟨a1, a2⟩ := abs_le.1 a
  obtain ⟨b1, b2⟩ := abs_le.1 b
  obtain ⟨s1, s2⟩ := abs_le.1 h7
  rw [Real.cosh_eq, Real.sinh_eq]
  ring_nf at a1 a2 b1 b2
  constructor <;> rw [abs_le] <;> constructor <;> ring_nf <;> norm_num at h8 s1 s2 a1 a2 b1 b2 ⊢ <;>
    linarith only [a1, a2, b1, b2, h8, s1, s2]

private theorem hc_spec : (Fin64 (d64 wHd6) ∧ |val (d64 wHd6) - 1 / 720| ≤ 1 / 2 ^ 60) ∧
    (Fin64 (d64 wHd4) ∧ |val (d64 wHd4) - 1 / 24| ≤ 1 / 2 ^ 57) ∧ (Fin64 (d64 wQC2) ∧ val (d64 wQC2) = 1 / 2) ∧
    (Fin64 (d64 wHC5) ∧ |val (d64 wHC5) - 1 / 120| ≤ 1 / 2 ^ 59) ∧
    Fin64 (d64 wHC3) ∧ |val (d64 wHC3) - 1 / 6| ≤ 1 / 2 ^ 55 := by
  have h6 := of_decodes (w := wHd6) (q := 6405119470038039 / 2 ^ 62) (by decide +kernel)
  have h4 := of_decodes (w := wHd4) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)
  have h2 := of_decodes (w := wQC2) (q := 1 / 2) (by decide +kernel)
  have h5 := of_decodes (w := wHC5) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)
  have h3 := of_decodes (w := wHC3) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  push_cast at h2
  refine ⟨⟨h6.1, ?_⟩, ⟨h4.1, ?_⟩, h2, ⟨h5.1, ?_⟩, ⟨h3.1, ?_⟩⟩
  · rw [h6.2, abs_le]; constructor <;> norm_num
  · rw [h4.2, abs_le]; constructor <;> norm_num
  · rw [h5.2, abs_le]; constructor <;> norm_num
  · rw [h3.2, abs_le]; constructor <;> norm_num

private theorem rfma (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 1000) : Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        1 / 4503599627370496 * |val a * val b + val c| + 1 / 2 ^ 199 := by
  obtain ⟨f, v⟩ := fmaM_val m ha hb hc (big h)
  exact ⟨f, weakM (by rw [v]; exact roundAtM_err m _)⟩

private theorem rmul (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a * val b| ≤ 1000) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ 1 / 4503599627370496 * |val a * val b| + 1 / 2 ^ 199 := by
  obtain ⟨f, e⟩ := mulM_err m ha hb (big h)
  exact ⟨f, weakM e⟩

/-- **The series** at `r` near `R`. -/
theorem hdCS_spec (m : Mode) {r : Binary64} {R : ℝ} (fr : Fin64 r) (hR : |R| ≤ 13541 / 10 ^ 7)
    (hr : |val r - R| ≤ 14 / 10 / 2 ^ 62) :
    (Fin64 (hdC m r) ∧ |val (hdC m r) - (Real.cosh R - 1)| ≤ 5 / 2 ^ 72 ∧ |val (hdC m r)| ≤ 93 / 10 ^ 8) ∧
      Fin64 (hdS m r) ∧ |val (hdS m r) - (Real.sinh R - R)| ≤ 1 / 2 ^ 78 ∧ |val (hdS m r)| ≤ 1 / 2 ^ 31 := by
  obtain ⟨⟨f6, k6⟩, ⟨f4, k4⟩, ⟨f2, v2⟩, ⟨f5, k5⟩, f3, k3⟩ := hc_spec
  obtain ⟨sC, sS⟩ := series (hR.trans (by norm_num))
  have ra : |val r| ≤ 13542 / 10 ^ 7 := by
    have := abs_le_of_sub hr; norm_num at this hR ⊢; linarith only [this, hR]
  have q1 := pm ra ra
  obtain ⟨g2, e2⟩ := rmul m fr fr (q1.trans (by norm_num))
  unfold hdC hdS
  dsimp only
  set q := ExecFloat.Binary.mul r r m
  -- `r²` against `R²`
  have dQ : |val r * val r - R ^ 2| ≤ 1942 / 1000 * 2 / 2 ^ 72 := by
    rw [show val r * val r - R ^ 2 = (val r - R) * (val r + R) by ring]
    have := pm hr ((abs_add_le (val r) R).trans (add_le_add ra hR))
    norm_num [-abs_mul] at this ⊢; linarith only [this]
  have dq : |val q - R ^ 2| ≤ 582 / 100 / 2 ^ 72 := by
    rw [show val q - R ^ 2 = (val q - val r * val r) + (val r * val r - R ^ 2) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at e2 q1 dQ ⊢; linarith only [e2, q1, dQ]
  have bQ : |R ^ 2| ≤ 18337 / 10 ^ 10 := by
    have := pm hR hR; rw [← sq] at this; norm_num [-abs_pow] at this ⊢; linarith only [this]
  have bq : |val q| ≤ 18340 / 10 ^ 10 := by
    have := abs_le_of_sub dq; norm_num [-abs_pow] at this bQ ⊢; linarith only [this, bQ]
  -- the inner sums
  have h6 : |val (d64 wHd6)| ≤ 1 / 700 := by
    have := abs_le_of_sub k6; norm_num at this ⊢; linarith only [this]
  have h4 : |val (d64 wHd4)| ≤ 1 / 23 := by
    have := abs_le_of_sub k4; norm_num at this ⊢; linarith only [this]
  have h5 : |val (d64 wHC5)| ≤ 1 / 100 := by
    have := abs_le_of_sub k5; norm_num at this ⊢; linarith only [this]
  have h3 : |val (d64 wHC3)| ≤ 167 / 1000 := by
    have := abs_le_of_sub k3; norm_num at this ⊢; linarith only [this]
  have s6 : |val q * val (d64 wHd6) + val (d64 wHd4)| ≤ 1 / 22 :=
    (abs_add_le _ _).trans ((add_le_add (pm bq h6) h4).trans (by norm_num))
  obtain ⟨g6, e6⟩ := rfma m g2 f6 f4 (s6.trans (by norm_num))
  set i6 := ExecFloat.Binary.fma q (d64 wHd6) (d64 wHd4) m
  have d6 : |val i6 - (1 / 24 + R ^ 2 * (1 / 720))| ≤ 1 / 2 ^ 55 := by
    have e : val i6 - (1 / 24 + R ^ 2 * (1 / 720)) = (val i6 - (val q * val (d64 wHd6) + val (d64 wHd4))) +
      (val q - R ^ 2) * val (d64 wHd6) + (R ^ 2 * (val (d64 wHd6) - 1 / 720) + (val (d64 wHd4) - 1 / 24)) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have a1 := pm dq h6
    have a2 := pm bQ k6
    have a3 := abs_add_le (R ^ 2 * (val (d64 wHd6) - 1 / 720)) (val (d64 wHd4) - 1 / 24)
    norm_num [-abs_mul, -abs_pow] at e6 s6 a1 a2 a3 k4 ⊢; linarith only [e6, s6, a1, a2, a3, k4]
  have b6 : |val i6| ≤ 1 / 21 := by
    have := abs_le_of_sub e6; norm_num [-abs_mul] at this s6 ⊢; linarith only [this, s6]
  have s2 : |val q * val i6 + val (d64 wQC2)| ≤ 50001 / 10 ^ 5 := by
    rw [v2]; exact (abs_add_le _ _).trans ((add_le_add (pm bq b6) le_rfl).trans (by norm_num))
  obtain ⟨gi, ei⟩ := rfma m g2 g6 f2 (s2.trans (by norm_num))
  rw [v2] at ei s2
  set i2 := ExecFloat.Binary.fma q i6 (d64 wQC2) m
  have di : |val i2 - (1 / 2 + R ^ 2 * (1 / 24 + R ^ 2 * (1 / 720)))| ≤ 5001 / 10 ^ 4 / 2 ^ 52 := by
    have e : val i2 - (1 / 2 + R ^ 2 * (1 / 24 + R ^ 2 * (1 / 720))) = (val i2 - (val q * val i6 + 1 / 2)) +
      (val q - R ^ 2) * val i6 + R ^ 2 * (val i6 - (1 / 24 + R ^ 2 * (1 / 720))) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have a1 := pm dq b6
    have a2 := pm bQ d6
    norm_num [-abs_mul, -abs_pow] at ei s2 a1 a2 ⊢; linarith only [ei, s2, a1, a2]
  have bi : |val i2| ≤ 5001 / 10 ^ 4 := by
    have := abs_le_of_sub ei; norm_num [-abs_mul] at this s2 ⊢; linarith only [this, s2]
  have sC' := pm bq bi
  obtain ⟨gC, eC⟩ := rmul m g2 gi (sC'.trans (by norm_num))
  -- the odd series
  have s5 : |val q * val (d64 wHC5) + val (d64 wHC3)| ≤ 168 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm bq h5) h3).trans (by norm_num))
  obtain ⟨g5, e5⟩ := rfma m g2 f5 f3 (s5.trans (by norm_num))
  set i3 := ExecFloat.Binary.fma q (d64 wHC5) (d64 wHC3) m
  have d5 : |val i3 - (1 / 6 + R ^ 2 * (1 / 120))| ≤ 1 / 2 ^ 53 := by
    have e : val i3 - (1 / 6 + R ^ 2 * (1 / 120)) = (val i3 - (val q * val (d64 wHC5) + val (d64 wHC3))) +
      (val q - R ^ 2) * val (d64 wHC5) + (R ^ 2 * (val (d64 wHC5) - 1 / 120) + (val (d64 wHC3) - 1 / 6)) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have a1 := pm dq h5
    have a2 := pm bQ k5
    have a3 := abs_add_le (R ^ 2 * (val (d64 wHC5) - 1 / 120)) (val (d64 wHC3) - 1 / 6)
    norm_num [-abs_mul, -abs_pow] at e5 s5 a1 a2 a3 k3 ⊢; linarith only [e5, s5, a1, a2, a3, k3]
  have b5 : |val i3| ≤ 169 / 1000 := by
    have := abs_le_of_sub e5; norm_num [-abs_mul] at this s5 ⊢; linarith only [this, s5]
  have s7 := pm ra bq
  obtain ⟨g7, e7⟩ := rmul m fr g2 (s7.trans (by norm_num))
  set r3 := ExecFloat.Binary.mul r q m
  have d7 : |val r3 - R * R ^ 2| ≤ 1 / 2 ^ 78 := by
    have e : val r3 - R * R ^ 2 = (val r3 - val r * val q) + (val r - R) * val q + R * (val q - R ^ 2) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have a1 := pm hr bq
    have a2 := pm hR dq
    norm_num [-abs_mul, -abs_pow] at e7 s7 a1 a2 ⊢; linarith only [e7, s7, a1, a2]
  have b7 : |val r3| ≤ 25 / 10 ^ 10 := by
    have := abs_le_of_sub e7; norm_num [-abs_mul] at this s7 ⊢; linarith only [this, s7]
  have bR3 : |R * R ^ 2| ≤ 25 / 10 ^ 10 := (pm hR bQ).trans (by norm_num)
  have sS' := pm b7 b5
  obtain ⟨gS, eS⟩ := rmul m g7 g5 (sS'.trans (by norm_num))
  refine ⟨⟨gC, ?_, ?_⟩, gS, ?_, ?_⟩
  · have e : ∀ c : ℝ, c - (Real.cosh R - 1) = (c - val q * val i2) + (val q - R ^ 2) * val i2 +
        (R ^ 2 * (val i2 - (1 / 2 + R ^ 2 * (1 / 24 + R ^ 2 * (1 / 720)))) -
          (Real.cosh R - 1 - R ^ 2 * (1 / 2 + R ^ 2 * (1 / 24 + R ^ 2 * (1 / 720))))) := fun c => by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have a1 := pm dq bi
    have a2 := pm bQ di
    have a3 := abs_sub (R ^ 2 * (val i2 - (1 / 2 + R ^ 2 * (1 / 24 + R ^ 2 * (1 / 720)))))
      (Real.cosh R - 1 - R ^ 2 * (1 / 2 + R ^ 2 * (1 / 24 + R ^ 2 * (1 / 720))))
    norm_num [-abs_mul, -abs_pow] at eC sC' a1 a2 a3 sC ⊢; linarith only [eC, sC', a1, a2, a3, sC]
  · have := abs_le_of_sub eC; norm_num [-abs_mul] at this sC' ⊢; linarith only [this, sC']
  · have e : ∀ c : ℝ, c - (Real.sinh R - R) = (c - val r3 * val i3) + (val r3 - R * R ^ 2) * val i3 +
        (R * R ^ 2 * (val i3 - (1 / 6 + R ^ 2 * (1 / 120))) -
          (Real.sinh R - R - R * R ^ 2 * (1 / 6 + R ^ 2 * (1 / 120)))) := fun c => by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have a1 := pm d7 b5
    have a2 := pm bR3 d5
    have a3 := abs_sub (R * R ^ 2 * (val i3 - (1 / 6 + R ^ 2 * (1 / 120))))
      (Real.sinh R - R - R * R ^ 2 * (1 / 6 + R ^ 2 * (1 / 120)))
    norm_num [-abs_mul, -abs_pow] at eS sS' a1 a2 a3 sS ⊢; linarith only [eS, sS', a1, a2, a3, sS]
  · have := abs_le_of_sub eS; norm_num [-abs_mul] at this sS' ⊢; linarith only [this, sS']

end Mathri.Sinh
