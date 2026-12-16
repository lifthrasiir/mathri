/-
The sum `b + e` of the FMA-free binary64 `log2_p3` and `log_p3` (`Mathri.Log2.lr3nTail`) on binary64
values (`lr3nTail_spec`): finite, and `y = RN(b + e)` with `b + e - m` within the bound of
`Mathri.Log2.lr3n_tail2` (base 2) or `lr3n_tailE` (base `e`) of `w·C0 + k·C + T`, with `η = 2^-190`.
-/
module

public import Mathri.Log2.F64.P3.NoFma.Fn
public import Mathri.Log2.F64.PnTable
import Mathri.Log2.F64.P3.NoFma.Err
import Mathri.Log2.F64.NoFma.Step

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What `lr3nTail_spec` gives for `y = RN(b + e)`: `a = b + e - m` near `w·C0 + k·C + T`, through
`s ≈ k·C + T` within `Es` (exact when `k = 0`). -/
def LR3Tail (y w m t k c c0 : ℝ) : Prop :=
  ∃ a Es : ℝ, |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + 1 / 2 ^ 1075 ∧ (k = 0 → Es = 0) ∧
    Es ≤ 1 / 2 ^ 53 * |k * c + t| + |k| / 2 ^ 70 + 1 / 2 ^ 190 ∧
    |a - (w * c0 + (k * c + t))| ≤ (1 + 1 / 2 ^ 53) * Es + 1 / 2 ^ 53 * |w * c0 + (k * c + t)| +
      |w| / 2 ^ 70 + |k| / 2 ^ 75 + 2 / 2 ^ 53 * |m| + 4 * (1 / 2 ^ 190)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **Base 2** (`C = 1`). -/
private theorem lr3nTail2_spec {P : LR64Words} {c0 : ℚ} (hA : P.addA = false)
    (fC : Fin64 (d64 P.wC)) (vC : val (d64 P.wC) = 1) (fC0 : Fin64 (d64 P.c0))
    (vC0 : val (d64 P.c0) = c0) (hc0 : |(c0 : ℝ)| ≤ 3 / 2) (hc0l : 1 / 2 ≤ |(c0 : ℝ)|)
    {w kf t m : Binary64} (fw : Fin64 w) (fkf : Fin64 kf) (ft : Fin64 t) (fm : Fin64 m) {k : ℤ}
    (hk : val kf = k) (hkb : |k| ≤ 1024) (hw : |val w| ≤ 1 / 255)
    (hw0 : val w = 0 ∨ 1 / 2 ^ 200 ≤ |val w|) (ht : |val t| ≤ 52 / 100) (hm : |val m| ≤ 1 / 1000) :
    Fin64 (lr3nTail P w kf t m) ∧ LR3Tail (val (lr3nTail P w kf t m)) (val w) (val m) (val t) k 1 c0 ∧
      (val w = 0 → k = 0 → val t = 0 → val m = 0 → val (lr3nTail P w kf t m) = 0) := by
  unfold lr3nTail
  simp only [hA, Bool.false_eq_true, ↓reduceIte]
  have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
  have hkr : |(k : ℝ)| ≤ 1024 := by rw [← Int.cast_abs]; exact_mod_cast hkb
  have hk53 : |k| < 2 ^ 53 := lt_of_le_of_lt hkb (by norm_num)
  -- `k·C = k`
  have fkc := mul_fin fkf fC (big4096 (by rw [hk, vC, mul_one]; linarith only [hkr]))
  have vkc : val (kf * d64 P.wC) = k := by
    rw [mul_exact fkc (by rw [hk, vC, mul_one]; exact onGrid_int k hk53), hk, vC, mul_one]
  -- `s = RN(k + T)`
  have hkt : |(k : ℝ) + val t| ≤ 1025 := by
    have := abs_add_le (k : ℝ) (val t); linarith only [this, hkr, ht]
  obtain ⟨fs, es⟩ := add_step64 fkc ft (B := 1100) (by rw [vkc]; linarith only [hkt]) (by norm_num)
  rw [vkc] at es
  have hs0 : k = 0 → val (kf * d64 P.wC + t) = val t := fun hk0 => by
    rw [add_val fs, vkc, hk0, Int.cast_zero, zero_add, roundAt_of_onGrid (onGrid_val ft)]
  have hsb : |val (kf * d64 P.wC + t)| ≤ 1026 := by
    have := abs_sub_abs_le_abs_sub (val (kf * d64 P.wC + t)) ((k : ℝ) + val t)
    have h1 := mul_le_mul_of_nonneg_left hkt (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, es, hkt, h1]
  -- `p + pe ≈ C0·w`
  obtain ⟨fp, fpe, hp, hpe⟩ := nf_prod2 fC0 fw (by rw [vC0]; linarith only [hc0l])
    (by rw [vC0]; linarith only [hc0]) hw0 (by linarith only [hw, (by norm_num : (1 : ℝ) / 255 ≤ 2 ^ 64)])
  rw [vC0] at hp hpe
  have hcw : |(c0 : ℝ)| * |val w| ≤ 1 / 100 := by
    have := mul_le_mul hc0 hw (abs_nonneg _) (by norm_num); linarith only [this]
  have hcw0 : 0 ≤ |(c0 : ℝ)| * |val w| := by positivity
  have hpb : |val (hi (d64 P.c0) 27 * hi w 26)| ≤ 1 / 50 := by
    have h1 := abs_sub_abs_le_abs_sub (val (hi (d64 P.c0) 27 * hi w 26)) ((c0 : ℝ) * val w)
    rw [abs_sub_comm] at h1
    have h2 : |(c0 : ℝ) * val w| ≤ 1 / 100 := by rw [abs_mul]; exact hcw
    linarith only [h1, hp, hcw, hcw0, h2]
  have hpeb : |val (hi (d64 P.c0) 27 * (w - hi w 26) + (d64 P.c0 - hi (d64 P.c0) 27) * w)| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub
      (val (hi (d64 P.c0) 27 * (w - hi w 26) + (d64 P.c0 - hi (d64 P.c0) 27) * w))
      ((c0 : ℝ) * val w - val (hi (d64 P.c0) 27 * hi w 26))
    linarith only [h1, hpe, hp, hcw, hcw0]
  set p := hi (d64 P.c0) 27 * hi w 26 with hpd
  set pe := hi (d64 P.c0) 27 * (w - hi w 26) + (d64 P.c0 - hi (d64 P.c0) 27) * w with hped
  set s := kf * d64 P.wC + t with hsd
  -- `b`, `e`, `y`
  have hsp : |val s + val p| ≤ 1100 := by
    have := abs_add_le (val s) (val p); linarith only [this, hsb, hpb]
  obtain ⟨fb, eb⟩ := add_step64 fs fp hsp (by norm_num)
  have hpm : |val pe + val m| ≤ 2 := by
    have := abs_add_le (val pe) (val m); linarith only [this, hpeb, hm]
  obtain ⟨fe, ee⟩ := add_step64 fpe fm hpm (by norm_num)
  have hbb : |val (s + p)| ≤ 1200 := by
    have := abs_sub_abs_le_abs_sub (val (s + p)) (val s + val p)
    have h1 := mul_le_mul_of_nonneg_left hsp (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, eb, hsp, h1]
  have heb : |val (pe + m)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (pe + m)) (val pe + val m)
    have h1 := mul_le_mul_of_nonneg_left hpm (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, ee, hpm, h1]
  obtain ⟨fy, ey⟩ := add_step64 fb fe (B := 1300) (by
    have := abs_add_le (val (s + p)) (val (pe + m)); linarith only [this, hbb, heb]) (by norm_num)
  refine ⟨fy, ⟨val (s + p) + val (pe + m) - val m, |val s - ((k : ℝ) * 1 + val t)|, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [show val m + (val (s + p) + val (pe + m) - val m) = val (s + p) + val (pe + m) by ring]
    exact ey
  · intro hk0
    have hk0' : k = 0 := by exact_mod_cast hk0
    rw [hs0 hk0', hk0]; simp
  · rw [mul_one]
    have := abs_nonneg (k : ℝ)
    linarith only [es, this]
  · have η1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 190 := by norm_num
    have h := lr3n_tail2 (η := 1 / 2 ^ 190) (S := (k : ℝ) * 1 + val t) (M := |val m|)
      (s := val s) (p := val p) (pe := val pe) (m := val m) (b := val (s + p)) (e := val (pe + m))
      (Es := |val s - ((k : ℝ) * 1 + val t)|) le_rfl hc0
      le_rfl hp hpe (by linarith only [eb, η1]) (by linarith only [ee, η1]) le_rfl
    have := abs_nonneg (k : ℝ)
    linarith only [h, this]
  · -- every step is zero
    intro hz hk0 ht0 hm0
    have vs : val s = 0 := by rw [hs0 hk0, ht0]
    have vp : val p = 0 := by
      rw [hz, abs_zero, mul_zero, mul_zero, mul_zero, zero_sub, abs_neg] at hp
      exact abs_eq_zero.1 (le_antisymm hp (abs_nonneg _))
    obtain ⟨fch, -, -, hchl, -⟩ := hi_spec fC0 (Or.inr (le_trans (by norm_num)
      (by rw [vC0]; exact hc0l : (1 / 2 : ℝ) ≤ |val (d64 P.c0)|))) 27 ⟨by norm_num, by norm_num⟩
    obtain ⟨fwh, -, -, -, hwh⟩ := hi_spec fw (Or.inl hz) 26 ⟨by norm_num, by norm_num⟩
    rw [hz, abs_zero] at hwh
    have vwh : val (hi w 26) = 0 := abs_eq_zero.1 (le_antisymm hwh (abs_nonneg _))
    have fd : Fin64 (w - hi w 26) := sub_fin fw fwh (by rw [hz, vwh]; norm_num)
    have vd : val (w - hi w 26) = 0 := by rw [sub_val fd, hz, vwh, sub_zero, r0]
    have fa : Fin64 (hi (d64 P.c0) 27 * (w - hi w 26)) := mul_fin fch fd (by rw [vd]; norm_num)
    have va : val (hi (d64 P.c0) 27 * (w - hi w 26)) = 0 := by rw [mul_val fa, vd, mul_zero, r0]
    have fc : Fin64 (d64 P.c0 - hi (d64 P.c0) 27) := sub_fin fC0 fch (big4096 (by
      rw [vC0, show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hchl
      rw [vC0]; linarith only [hchl, hc0]))
    have fb' : Fin64 ((d64 P.c0 - hi (d64 P.c0) 27) * w) := mul_fin fc fw (by rw [hz]; norm_num)
    have vb : val ((d64 P.c0 - hi (d64 P.c0) 27) * w) = 0 := by rw [mul_val fb', hz, mul_zero, r0]
    have vpe : val pe = 0 := by rw [add_val fpe, va, vb, add_zero, r0]
    have v1 : val (s + p) = 0 := by rw [add_val fb, vs, vp, add_zero, r0]
    have v2 : val (pe + m) = 0 := by rw [add_val fe, vpe, hm0, add_zero, r0]
    rw [add_val fy, v1, v2, add_zero, r0]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **Base `e`** (`C0 = 1`, `0.69 ≤ C ≤ 1`). -/
private theorem lr3nTailE_spec {P : LR64Words} {c : ℝ} (hA : P.addA = true)
    (fC : Fin64 (d64 P.wC)) (vC : val (d64 P.wC) = c) (hc1 : 69 / 100 ≤ c) (hc2 : c ≤ 1)
    {w kf t m : Binary64} (fw : Fin64 w) (fkf : Fin64 kf) (ft : Fin64 t) (fm : Fin64 m) {k : ℤ}
    (hk : val kf = k) (hkb : |k| ≤ 1024) (hw : |val w| ≤ 1 / 255) (ht : |val t| ≤ 52 / 100)
    (hm : |val m| ≤ 1 / 1000) :
    Fin64 (lr3nTail P w kf t m) ∧ LR3Tail (val (lr3nTail P w kf t m)) (val w) (val m) (val t) k c 1 ∧
      (val w = 0 → k = 0 → val t = 0 → val m = 0 → val (lr3nTail P w kf t m) = 0) := by
  unfold lr3nTail
  simp only [hA, ↓reduceIte]
  have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
  have hkr : |(k : ℝ)| ≤ 1024 := by rw [← Int.cast_abs]; exact_mod_cast hkb
  have hca : |c| = c := abs_of_pos (by linarith only [hc1])
  -- `CH = hi(C, 27)`, `CL = C - CH`
  obtain ⟨fch, ⟨M, e, hMe, hM, -⟩, gch, hchd, -⟩ := hi_spec fC (Or.inr (by
    rw [vC, hca]; exact le_trans (by norm_num) hc1)) 27 ⟨by norm_num, by norm_num⟩
  rw [vC, hca, show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hchd
  rw [vC] at gch
  have hCL : |c - val (hi (d64 P.wC) 27)| ≤ 1 / 2 ^ 25 := by
    have := mul_le_mul_of_nonneg_left hc2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 25)
    linarith only [hchd, this]
  have hchl : 6 / 10 ≤ val (hi (d64 P.wC) 27) := by
    have := (abs_le.1 hCL).2; linarith only [this, hc1]
  have hchu : val (hi (d64 P.wC) 27) ≤ 11 / 10 := by
    have := (abs_le.1 hCL).1; linarith only [this, hc2]
  set ch := hi (d64 P.wC) 27 with hchd'
  -- `k·CH`, exact
  have hkch : OnGrid (val kf * val ch) := by
    rw [hk]
    by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero, zero_mul]; exact onGrid_zero
    · rw [mul_comm]
      refine onGrid_mul_split hMe (show (k : ℝ) = (k : ℤ) * (2 : ℝ) ^ (0 : ℤ) by simp)
        (lt_of_lt_of_le hM (by norm_num)) (lt_of_le_of_lt hkb (by norm_num)) ?_ ?_
      · rw [abs_of_pos (by linarith only [hchl])]; exact le_trans (by norm_num) hchl
      · have : (1 : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
        exact le_trans (by norm_num) this
  have hkchb : |val kf * val ch| ≤ 1130 := by
    rw [hk, abs_mul, abs_of_pos (by linarith only [hchl] : (0 : ℝ) < val ch)]
    have := mul_le_mul hkr hchu (by linarith only [hchl]) (by norm_num); linarith only [this]
  have fkc := mul_fin fkf fch (big4096 (hkchb.trans (by norm_num)))
  have vkc : val (kf * ch) = k * val ch := by rw [mul_exact fkc hkch, hk]
  -- `s = RN(k·CH + T)`
  have hkt : |(k : ℝ) * val ch + val t| ≤ 1200 := by
    have := abs_add_le ((k : ℝ) * val ch) (val t); rw [hk] at hkchb; linarith only [this, hkchb, ht]
  obtain ⟨fs, es⟩ := add_step64 fkc ft (B := 1200) (by rw [vkc]; exact hkt) (by norm_num)
  rw [vkc] at es
  have hs0 : k = 0 → val (kf * ch + t) = val t := fun hk0 => by
    rw [add_val fs, vkc, hk0, Int.cast_zero, zero_mul, zero_add, roundAt_of_onGrid (onGrid_val ft)]
  have hsb : |val (kf * ch + t)| ≤ 1201 := by
    have := abs_sub_abs_le_abs_sub (val (kf * ch + t)) ((k : ℝ) * val ch + val t)
    have h1 := mul_le_mul_of_nonneg_left hkt (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, es, hkt, h1]
  set s := kf * ch + t with hsd
  -- `b = RN(s + w)`
  have hsw : |val s + val w| ≤ 1202 := by
    have := abs_add_le (val s) (val w); linarith only [this, hsb, hw]
  obtain ⟨fb, eb⟩ := add_step64 fs fw hsw (by norm_num)
  -- `l = RN(k·CL)`, `e = RN(l + m)`
  have fcl : Fin64 (d64 P.wC - ch) := sub_fin fC fch (big4096 (by rw [vC]; linarith only [hCL]))
  have vcl : val (d64 P.wC - ch) = c - val ch := by rw [sub_exact fcl (by rw [vC]; exact gch), vC]
  have hkl : |val kf * val (d64 P.wC - ch)| ≤ 1 / 2 ^ 15 := by
    rw [hk, vcl, abs_mul]
    have := mul_le_mul hkr hCL (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fl, el, -⟩ := mul_step fkf fcl hkl (by norm_num)
  rw [hk, vcl] at el
  rw [hk, vcl] at hkl
  have hlb : |val (kf * (d64 P.wC - ch))| ≤ 1 / 2 ^ 14 := by
    have := abs_sub_abs_le_abs_sub (val (kf * (d64 P.wC - ch))) ((k : ℝ) * (c - val ch))
    have h1 := mul_le_mul_of_nonneg_left hkl (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, el, hkl, h1]
  have hlm : |val (kf * (d64 P.wC - ch)) + val m| ≤ 1 := by
    have := abs_add_le (val (kf * (d64 P.wC - ch))) (val m); linarith only [this, hlb, hm]
  obtain ⟨fe, ee⟩ := add_step64 fl fm hlm (by norm_num)
  -- `y`
  have hbb : |val (s + w)| ≤ 1300 := by
    have := abs_sub_abs_le_abs_sub (val (s + w)) (val s + val w)
    have h1 := mul_le_mul_of_nonneg_left hsw (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, eb, hsw, h1]
  have heb : |val (kf * (d64 P.wC - ch) + m)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (kf * (d64 P.wC - ch) + m)) (val (kf * (d64 P.wC - ch)) + val m)
    have h1 := mul_le_mul_of_nonneg_left hlm (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, ee, hlm, h1]
  obtain ⟨fy, ey⟩ := add_step64 fb fe (B := 1400) (by
    have := abs_add_le (val (s + w)) (val (kf * (d64 P.wC - ch) + m)); linarith only [this, hbb, heb])
    (by norm_num)
  refine ⟨fy, ⟨val (s + w) + val (kf * (d64 P.wC - ch) + m) - val m,
    |val s - ((k : ℝ) * val ch + val t)|, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [show val m + (val (s + w) + val (kf * (d64 P.wC - ch) + m) - val m) =
      val (s + w) + val (kf * (d64 P.wC - ch) + m) by ring]
    exact ey
  · intro hk0
    have hk0' : k = 0 := by exact_mod_cast hk0
    rw [hs0 hk0', hk0]; simp
  · have h1 : |(k : ℝ) * val ch + val t| ≤ |(k : ℝ) * c + val t| + |(k : ℝ)| / 2 ^ 25 := by
      have e1 : (k : ℝ) * val ch + val t = ((k : ℝ) * c + val t) - (k : ℝ) * (c - val ch) := by ring
      rw [e1]
      have := abs_sub ((k : ℝ) * c + val t) ((k : ℝ) * (c - val ch))
      have h2 : |(k : ℝ) * (c - val ch)| ≤ |(k : ℝ)| / 2 ^ 25 := by
        rw [abs_mul]; have := mul_le_mul_of_nonneg_left hCL (abs_nonneg (k : ℝ))
        linarith only [this]
      linarith only [this, h2]
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have := abs_nonneg (k : ℝ)
    linarith only [es, h2, this]
  · have η1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 190 := by norm_num
    have h := lr3n_tailE (η := 1 / 2 ^ 190) (k := (k : ℝ)) (T := val t) (CH := val ch)
      (CL := c - val ch) (M := |val m|) (s := val s) (w := val w) (l := val (kf * (d64 P.wC - ch)))
      (m := val m) (b := val (s + w)) (e := val (kf * (d64 P.wC - ch) + m))
      (Es := |val s - ((k : ℝ) * val ch + val t)|) (by norm_num) hCL le_rfl (by linarith only [eb, η1])
      (by linarith only [el, η1]) (by linarith only [ee, η1]) le_rfl
    rw [show val ch + (c - val ch) = c by ring] at h
    have := abs_nonneg (val w)
    linarith only [h, this]
  · -- every step is zero
    intro hz hk0 ht0 hm0
    have vs : val s = 0 := by rw [hs0 hk0, ht0]
    have v1 : val (s + w) = 0 := by rw [add_val fb, vs, hz, add_zero, r0]
    have vl : val (kf * (d64 P.wC - ch)) = 0 := by
      rw [mul_val fl, hk, hk0, Int.cast_zero, zero_mul, r0]
    have v2 : val (kf * (d64 P.wC - ch) + m) = 0 := by rw [add_val fe, vl, hm0, add_zero, r0]
    rw [add_val fy, v1, v2, add_zero, r0]

/-- **The sum `b + e`**, in the base of the instance (`P.addA` in base `e`). -/
theorem lr3nTail_spec {b2 : Bool} {P : LR64Words} {c c0 : ℚ} (hAB : P.addA = !b2)
    (fC : Fin64 (d64 P.wC)) (vC : val (d64 P.wC) = c) (fC0 : Fin64 (d64 P.c0))
    (vC0 : val (d64 P.c0) = c0) (hbase : lrBaseOK b2 P.addA c c0 = true)
    (hc0l : 1 / 2 ≤ |(c0 : ℝ)|)
    {w kf t m : Binary64} (fw : Fin64 w) (fkf : Fin64 kf) (ft : Fin64 t) (fm : Fin64 m) {k : ℤ}
    (hk : val kf = k) (hkb : |k| ≤ 1024) (hw : |val w| ≤ 1 / 255)
    (hw0 : val w = 0 ∨ 1 / 2 ^ 200 ≤ |val w|) (ht : |val t| ≤ 52 / 100) (hm : |val m| ≤ 1 / 1000) :
    Fin64 (lr3nTail P w kf t m) ∧ LR3Tail (val (lr3nTail P w kf t m)) (val w) (val m) (val t) k c c0 ∧
      (val w = 0 → k = 0 → val t = 0 → val m = 0 → val (lr3nTail P w kf t m) = 0) := by
  obtain ⟨hCb, hC2, hC0, hC1, hadd, hc0b⟩ := lrBase_spec hbase
  cases hA : P.addA
  · have hb2 : b2 = true := by rw [hA] at hAB; revert hAB; cases b2 <;> simp
    have hc : (c : ℝ) = 1 := by
      rw [hC2 hb2, hb2, baseL_true, div_self (Real.log_pos (by norm_num)).ne']
    rw [hc] at vC ⊢
    exact lr3nTail2_spec hA fC vC fC0 vC0 hc0b hc0l fw fkf ft fm hk hkb hw hw0 ht hm
  · have hb2 : b2 = false := by rw [hA] at hAB; revert hAB; cases b2 <;> simp
    have h1 : (c0 : ℝ) = 1 := by rw [hadd hA]; norm_num
    rw [h1]
    rw [hb2, baseL_false, div_one] at hCb
    have hl2 := Real.log_two_gt_d9
    have hc1 : 69 / 100 ≤ (c : ℝ) := by have := (abs_le.1 hCb).1; linarith only [this, hl2]
    exact lr3nTailE_spec hA fC vC hc1 hC1 fw fkf ft fm hk hkb hw ht hm

end Mathri.Log2
