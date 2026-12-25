/-
The reduction shared by `acsc_p0` and `asec_p0`, for `1 < a < 2^54`: with `S = √(a² - 1)`, the arguments
`(qh, ql)` of the binary64 `atan` core (`Mathri.Atan.a64Ker`), near `S` below `1` and `1/S` from `1` up:

    e  = a - 1 (exact below 2),  B = a < 2 ? e : a,  p = B·B,  pl = B² - p (Dekker)
    (U, V) = a < 2 ? (2e, p) : (p, -1)                a² - 1 = U + V + pl, exactly
    s  = √(U + V),  g = s·s,  gl = s² - g (Dekker)
    sl = (((U - g) + V) + (pl - gl))/(s + s)          s + sl ≈ S
    qh = 1/s,  ql = ((1 - qh·s) - qh·sl)/s            qh + ql ≈ 1/S

`redK_spec`: the core on them is within `2^-55`, relative, of `arctan S` or `arctan(1/S)`. No FMA.
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.F64.FmaN
public import Mathri.Atan.F64.Fn
public import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.FnEval
import Mathri.Special.Acsc.F64.P0.Real
public import Mathri.Special.Acsc.F64.Rad
import Mathri.Special.Acoth.F64.Spec
import Mathri.Special.Acsc.F64.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Acsc.P0

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `(U, V, pl)` with `a² - 1 = U + V + pl`. -/
def parts (a : Binary64) : Binary64 × Binary64 × Binary64 :=
  let e := a - d64 0x3ff0000000000000
  if a < d64 0x4000000000000000 then (e + e, e * e, fmsN true e e (e * e))
  else (a * a, d64 0xbff0000000000000, fmsN true a a (a * a))

/-- The root `(s, sl)`. -/
def root (U V pl : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.sqrt (U + V)
  (s, (((U - s * s) + V) + (pl - fmsN true s s (s * s))) / (s + s))

/-- `1/(s + sl)`. -/
def recipDD (s sl : Binary64) : Binary64 × Binary64 :=
  let q := d64 0x3ff0000000000000 / s
  (q, (resN true q s (d64 0x3ff0000000000000) - q * sl) / s)

/-- The core on the reduced argument, from the root `r`. -/
def redK (W : A64Words) (r : Binary64 × Binary64) : Binary64 × Binary64 :=
  let q := if r.1 < d64 0x3ff0000000000000 then r else recipDD r.1 r.2
  a64Ker W q.1 q.2

/-- The root of `a² - 1`. -/
def rt (a : Binary64) : Binary64 × Binary64 := root (parts a).1 (parts a).2.1 (parts a).2.2

/-- `rt`, on `[a, …]`: `(s, sl)`. -/
def rtIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [e, a], [B, e, a], [p, B, e, a], [U, p, B, e, a], [V, U, p, B, e, a], [s, V, U, p, B, e, a], [g, …]
  .let_ "e" (.sub64 (v# 0) (.f64 0x3ff0000000000000))
  (.let_ "" (.ite (.lt64 (v# 1) (.f64 0x4000000000000000)) (v# 0) (v# 1))
  (.let_ "" (.mul64 (v# 0) (v# 0))
  (.let_ "" (.ite (.lt64 (v# 3) (.f64 0x4000000000000000)) (.add64 (v# 2) (v# 2)) (v# 0))
  (.let_ "" (.ite (.lt64 (v# 4) (.f64 0x4000000000000000)) (v# 1) (.f64 0xbff0000000000000))
  (.let_ "" (.sqrt64 (.add64 (v# 1) (v# 0)))
  (.let_ "" (.mul64 (v# 0) (v# 0))
  (.tcons (v# 1) (.tcons
    (.div64 (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2))
      (.sub64 (fmsNIR true (v# 5) (v# 5) (v# 4)) (fmsNIR true (v# 1) (v# 1) (v# 0))))
      (.add64 (v# 1) (v# 1))) .tnil))))))))

theorem rtIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    rtIR.evalP pool (.cons a ρ) = ((rt a).1, (rt a).2, ()) := by
  unfold rtIR rt root parts
  by_cases h : a < d64 0x4000000000000000 <;>
  simp only [h, Exp.evalP, Env.get, decide_eq_true_eq, fmsNIR_eval, ite_true, ite_false]

/-- `redK`, on `[sl, s, …]`: `(H, L)`. -/
def redKIR (W : A64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [q, sl, s], [ql, q, sl, s]
  .let_ "q" (.div64 (.f64 0x3ff0000000000000) (v# 1))
  (.let_ "" (.div64 (.sub64 (resNIR true (v# 0) (v# 2) (.f64 0x3ff0000000000000))
    (.mul64 (v# 0) (v# 1))) (v# 2))
  (a64KerIR W (.ite (.lt64 (v# 3) (.f64 0x3ff0000000000000)) (v# 3) (v# 1))
    (.ite (.lt64 (v# 3) (.f64 0x3ff0000000000000)) (v# 2) (v# 0))))

theorem redKIR_eval (W : A64Words) (pool : Nat → Binary32) {Γ : List Ty} (s sl : Binary64) (ρ : Env Γ) :
    (redKIR W).evalP pool (.cons sl (.cons s ρ)) = ((redK W (s, sl)).1, (redK W (s, sl)).2, ()) := by
  unfold redKIR redK recipDD
  by_cases h : s < d64 0x3ff0000000000000 <;>
  simp only [h, Exp.evalP, Env.get, decide_eq_true_eq, resNIR_eval, a64KerIR_eval, ite_true, ite_false]

private theorem w2 : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 := by
  have := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wm1 : Fin64 (d64 0xbff0000000000000) ∧ val (d64 0xbff0000000000000) = -1 := by
  have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem fin1023 {v : ℝ} (h : |v| ≤ 2 ^ 250) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    rw [show (2 : ℝ) ^ 250 = 2 ^ (250 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem zp {k : ℤ} {n : ℕ} (h : k ≤ -n) : (2 : ℝ) ^ k ≤ 1 / 2 ^ n := by
  rw [show (1 : ℝ) / 2 ^ n = 2 ^ (-(n : ℤ)) by rw [zpow_neg, zpow_natCast, one_div]]
  exact zpow_le_zpow_right₀ (by norm_num) h

/-- A square and its error, exactly, for `2^-60 ≤ b ≤ 2^56`. -/
private theorem sq_spec {b : Binary64} (fb : Fin64 b) (h0 : 1 / 2 ^ 60 ≤ val b) (h1 : val b ≤ 2 ^ 56) :
    Fin64 (b * b) ∧ |val (b * b) - val b ^ 2| ≤ |val b ^ 2| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      Fin64 (fmsN true b b (b * b)) ∧ val (fmsN true b b (b * b)) = val b ^ 2 - val (b * b) := by
  have hb : 0 < val b := lt_of_lt_of_le (by positivity) h0
  have l : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b| := by
    rw [abs_of_pos hb]; exact (zp (n := 60) (by norm_num)).trans h0
  have u : |val b| ≤ 2 ^ (500 : ℤ) := by
    rw [abs_of_pos hb]
    refine h1.trans ?_
    rw [show (2 : ℝ) ^ 56 = 2 ^ (56 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, fl, v⟩ := fmsN_spec true fb fb l u l u (by
    rw [abs_mul]
    refine (mul_le_mul u u (abs_nonneg _) (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]; norm_num)
  have e := rn_err (val b * val b)
  rw [← mul_val f, ← sq] at e
  exact ⟨f, e, fl, by rw [v, sq]⟩

/-- `a² - 1 = U + V + pl`, and the sizes. -/
private theorem parts_spec {a : Binary64} (fa : Fin64 a) (h1 : 1 < val a) (h2 : val a < 2 ^ 54) :
    Fin64 (parts a).1 ∧ Fin64 (parts a).2.1 ∧ Fin64 (parts a).2.2 ∧
      val a ^ 2 - 1 = val (parts a).1 + val (parts a).2.1 + val (parts a).2.2 ∧
      |val (parts a).2.2| ≤ 14 / 10 / 2 ^ 53 * (val a ^ 2 - 1) ∧ 0 < val (parts a).1 ∧
      -(val (parts a).1 * (26 / 100)) ≤ val (parts a).2.1 ∧
      val (parts a).2.1 ≤ val (parts a).1 * (51 / 100) := by
  unfold parts
  dsimp only
  split_ifs with h
  · rw [lt_iff fa w2.1, w2.2] at h
    dsimp only
    obtain ⟨g1, g2⟩ := Mathri.Special.Acoth.sub_one_grid (onGrid_val fa) h1 (h.trans (by norm_num))
    obtain ⟨fe, ve⟩ := sub_ex fa w1.1 (by rw [w1.2]; exact g1) (by
      rw [w1.2, abs_of_pos (by linarith only [h1])]
      exact (show val a - 1 ≤ 1 by linarith only [h]).trans (by norm_num))
    rw [w1.2] at ve
    set e := a - d64 0x3ff0000000000000
    rw [← ve] at g2
    have e1 : val e < 1 := by rw [ve]; linarith only [h]
    have e0 : 0 < val e := lt_of_lt_of_le (by positivity) g2
    obtain ⟨f2, v2⟩ := add_ex fe fe (by
        obtain ⟨m, k, hv, hm, hk⟩ := onGrid_val fe
        exact ⟨m, k + 1, by rw [hv, zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩) (by
      rw [abs_of_pos (by linarith only [e0])]
      exact (show val e + val e ≤ 2 by linarith only [e1]).trans (by norm_num))
    obtain ⟨fp, ep, fl, vl⟩ := sq_spec fe (le_trans (by norm_num) g2) (e1.le.trans (by norm_num))
    rw [abs_of_nonneg (sq_nonneg (val e))] at ep
    obtain ⟨p1, p2⟩ := abs_le.1 ep
    have ha : val a ^ 2 - 1 = 2 * val e + val e ^ 2 := by rw [ve]; ring
    have q1 : val e ^ 2 ≤ val e := by
      rw [sq]; exact mul_le_of_le_one_left e0.le e1.le
    have q0 := sq_nonneg (val e)
    have hE : (1 : ℝ) / 2 ^ 200 ≤ val e / 2 ^ 140 :=
      (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 52 / 2 ^ 140).trans
        (div_le_div_of_nonneg_right g2 (by positivity))
    rw [v2, vl, ha]
    refine ⟨f2, fp, fl, by ring, ?_, by linarith only [e0], by linarith only [p1, q0, q1, hE, e0],
      by linarith only [p2, q1, q0, hE, e0]⟩
    rw [abs_sub_comm]
    linarith only [ep, q1, q0, hE, e0]
  · rw [lt_iff fa w2.1, w2.2, not_lt] at h
    dsimp only
    obtain ⟨fp, ep, fl, vl⟩ := sq_spec fa (le_trans (by norm_num) h) (h2.le.trans (by norm_num))
    rw [abs_of_nonneg (sq_nonneg (val a))] at ep
    obtain ⟨p1, p2⟩ := abs_le.1 ep
    have q0 : 4 ≤ val a ^ 2 := by
      refine le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two h 2)
    have hE : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 140 := by norm_num
    rw [wm1.2, vl]
    refine ⟨fp, wm1.1, fl, by ring, ?_, by linarith only [p1, q0, hE], by linarith only [p1, q0, hE],
      by linarith only [p1, q0, hE]⟩
    rw [abs_sub_comm]
    linarith only [ep, q0, hE]

private theorem bd {x z b : ℝ} (h : |x - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 200) (hz : |z| ≤ b) :
    |x| ≤ 2 * b + 1 := by
  have := abs_sub_abs_le_abs_sub x z
  have h2 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
  linarith only [h, hz, this, h2, abs_nonneg z]

/-- **The root** of `P = U + V + pl`. -/
private theorem root_spec {U V pl : Binary64} (fU : Fin64 U) (fV : Fin64 V) (fl : Fin64 pl) {P : ℝ}
    (hP : P = val U + val V + val pl) (hP0 : 1 / 2 ^ 52 ≤ P) (hP1 : P ≤ 2 ^ 108)
    (hpl : |val pl| ≤ 14 / 10 / 2 ^ 53 * P) (hU : 0 < val U) (hV0 : -(val U * (26 / 100)) ≤ val V)
    (hV1 : val V ≤ val U * (51 / 100)) :
    Fin64 (root U V pl).1 ∧ Fin64 (root U V pl).2 ∧ 0 < val (root U V pl).1 ∧
      |val (root U V pl).1 - Real.sqrt P| ≤ 4 / 2 ^ 53 * Real.sqrt P ∧
      |val (root U V pl).1 + val (root U V pl).2 - Real.sqrt P| ≤ 1 / 2 ^ 97 * Real.sqrt P ∧
      |val (root U V pl).2| ≤ 5 / 2 ^ 53 * Real.sqrt P := by
  have hPp : 0 < P := lt_of_lt_of_le (by positivity) hP0
  obtain ⟨l1, l2⟩ := abs_le.1 hpl
  have hUP : val U ≤ 14 / 10 * P := by linarith only [hP, l1, l2, hV0, hPp]
  have hPU : P ≤ 152 / 100 * val U := by linarith only [hP, l1, l2, hV1, hPp]
  unfold root
  dsimp only
  have b0 : |val U + val V| ≤ 2 * P := by
    rw [abs_le]; constructor <;> linarith only [hP, l1, l2, hPp]
  have big : ∀ {v c : ℝ}, |v| ≤ c * P + 100 → c ≤ 1000 → |v| ≤ 2 ^ (1023 : ℤ) := fun {v c} h hc => by
    refine fin1023 (h.trans ?_)
    have := mul_le_mul hc hP1 hPp.le (by norm_num)
    refine le_trans (add_le_add this le_rfl) (by norm_num)
  have fb := add_fin fU fV (big (c := 2) (by linarith only [b0]) (by norm_num))
  have n0 : NearU (14 / 10) (val U + val V) P := by
    unfold NearU
    rw [abs_of_pos hPp, show val U + val V - P = -val pl by rw [hP]; ring, abs_neg]; exact hpl
  have hUV : P / 2 ≤ val U + val V := by linarith only [hP, l1, l2, hPp]
  have n1 := n0.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) (near_rn (z := val U + val V) (by
    rw [abs_of_pos (by linarith only [hUV, hPp])]
    exact (zp (n := 53) (by norm_num)).trans (le_trans (le_trans (by norm_num) (div_le_div_of_nonneg_right hP0 zero_le_two)) hUV)))
  rw [← add_val fb] at n1
  have b1 : P / 2 ≤ val (U + V) := by
    have := (abs_le.1 n1).1
    rw [abs_of_pos hPp] at this; linarith only [this, hPp]
  have b2 : 0 ≤ val (U + V) := by linarith only [b1, hPp]
  have ns := n1.sqrt (by norm_num) (by norm_num) hPp.le
  set R := Real.sqrt P
  have hR2 : R ^ 2 = P := Real.sq_sqrt hPp.le
  have hR0 : 1 / 2 ^ 26 ≤ R := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hP0)
  have hR1 : R ≤ 2 ^ 54 := Real.sqrt_le_iff.2 ⟨by positivity, hP1.trans (by norm_num)⟩
  have hRp : 0 < R := lt_of_lt_of_le (by positivity) hR0
  have fs := sqrt_fin fb b2
  have ns4 : NearU 4 (val (ExecFloat.Binary.sqrt (U + V))) R := by
    rw [sqrt_val fb b2]
    refine (ns.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) (near_rn ?_)).mono (by norm_num)
    have := (abs_le.1 ns).1
    rw [abs_of_pos hRp] at this
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h28 : (1 : ℝ) / 2 ^ 27 = 1 / 2 ^ 26 / 2 := by norm_num
    exact (zp (n := 27) (by norm_num)).trans (by linarith only [this, h28, hR0])
  set s := ExecFloat.Binary.sqrt (U + V)
  have es : |val s - R| ≤ 4 / 2 ^ 53 * R := by unfold NearU at ns4; rwa [abs_of_pos hRp] at ns4
  obtain ⟨s1, s2⟩ := abs_le.1 es
  have hsR : R * (99 / 100) ≤ val s := by linarith only [s1, hRp]
  have hsp : 0 < val s := by linarith only [hsR, hRp]
  have h27 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 26 * (99 / 100) := by norm_num
  have h56 : (2 : ℝ) ^ 54 * (101 / 100) ≤ 2 ^ 56 := by norm_num
  obtain ⟨fg, eg, fgl, vgl⟩ := sq_spec fs (by linarith only [hsR, hR0, h27])
    (by linarith only [s2, hRp, hR1, h56])
  have hs2 : |val s ^ 2 - P| ≤ 9 / 2 ^ 53 * P := by
    have := (ns4.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) ns4).mono
      (show (4 : ℝ) + 4 + 1 / 2 ^ 40 ≤ 9 by norm_num)
    unfold NearU at this
    rwa [← sq, ← sq, hR2, abs_of_pos hPp] at this
  obtain ⟨g1, g2⟩ := abs_le.1 hs2
  have hE : (1 : ℝ) / 2 ^ 200 ≤ P / 2 ^ 140 :=
    (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 52 / 2 ^ 140).trans
      (div_le_div_of_nonneg_right hP0 (by positivity))
  have eg' := eg
  rw [abs_of_nonneg (sq_nonneg (val s))] at eg'
  obtain ⟨g3, g4⟩ := abs_le.1 eg'
  set g := s * s
  have hg0 : P * (98 / 100) ≤ val g := by linarith only [g1, g3, hE, hPp]
  have hg1 : val g ≤ P * (102 / 100) := by linarith only [g2, g4, hE, hPp]
  -- `U - g` is exact
  have fD1 : Fin64 (U - g) := sub_fin fU fg (big (c := 2) (by
    rw [abs_le]; constructor <;> linarith only [hUP, hg0, hg1, hU, hPp]) (by norm_num))
  have vD1 : val (U - g) = val U - val g := by
    rw [sub_val fD1]
    exact Model.roundAt_sub_eq_of_sterbenz fmt ((onGrid_iff _).2 (onGrid_val fU))
      ((onGrid_iff _).2 (onGrid_val fg)) (by linarith only [hUP, hg0, hPp])
      (by linarith only [hPU, hg1, hU])
  have bD : |val U - val g + val V| ≤ 4 * P := by
    rw [abs_le]; constructor <;> linarith only [hP, l1, l2, hg0, hg1, hPp]
  have fD2 := add_fin fD1 fV (big (c := 4) (by rw [vD1]; linarith only [bD]) (by norm_num))
  have eD2 := rn_err (val U - val g + val V)
  rw [← vD1, ← add_val fD2, vD1] at eD2
  have bM : |val pl - (val s ^ 2 - val g)| ≤ P := by
    rw [abs_le]; constructor <;> linarith only [l1, l2, g1, g2, hg0, hg1, hPp]
  have fM := sub_fin fl fgl (big (c := 1) (by rw [vgl]; linarith only [bM]) (by norm_num))
  have eM := rn_err (val pl - (val s ^ 2 - val g))
  rw [← vgl, ← sub_val fM, vgl] at eM
  have bN : |val (U - g + V) + val (pl - fmsN true s s g)| ≤ 10 * P + 2 :=
    (abs_add_le _ _).trans (by linarith only [bd eD2 bD, bd eM bM])
  have fN := add_fin fD2 fM (big (c := 10) (by linarith only [bN]) (by norm_num))
  have eN := rn_err (val (U - g + V) + val (pl - fmsN true s s g))
  rw [← add_val fN] at eN
  have fW := add_fin fs fs (big (c := 3) (by
    have hRP : R ≤ P + 1 := by
      have := sq_nonneg (R - 1); linarith only [this, hR2, hRp]
    rw [abs_of_pos (by linarith only [hsp])]; linarith only [s2, hRP, hPp, hRp]) (by norm_num))
  have eW := rn_err (val s + val s)
  rw [← add_val fW] at eW
  have hW1 : 1 / 2 ^ 27 ≤ val (s + s) := by
    rw [add_val fW]
    refine rn_ge (onGrid_pow 27 (by norm_num)) ?_
    have h28 : (1 : ℝ) / 2 ^ 27 = 1 / 2 ^ 26 / 2 := by norm_num
    linarith only [hsR, hR0, h28, hRp]
  have hWp : 0 < val (s + s) := lt_of_lt_of_le (by positivity) hW1
  have bN' := bd eN bN
  have fq := div_fin fN fW hWp.ne' (fin1023 (by
    rw [abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
    have := mul_le_mul_of_nonneg_left hW1 (by positivity : (0 : ℝ) ≤ 2 ^ 250)
    refine bN'.trans (le_trans ?_ this)
    have h3 : 2 * (10 * (2 : ℝ) ^ 108 + 2) + 1 ≤ 2 ^ 250 * (1 / 2 ^ 27) := by norm_num
    linarith only [hP1, h3]))
  have eq := rn_err (val (U - g + V + (pl - fmsN true s s g)) / val (s + s))
  rw [← div_val fW fq] at eq
  obtain ⟨r1, r2⟩ := root_real hP hR2 (le_trans (by norm_num) hR0)
    (hpl.trans (by linarith only [hPp])) es eg eD2 eM eN eW eq
  exact ⟨fs, fq, hsp, es, r1, r2⟩

/-- **The core on the reduced argument**, for `1 < a < 2^54`. -/
theorem redK_spec {W : A64Words} (hK : A64KerOK W) {a : Binary64} (fa : Fin64 a) (h1 : 1 < val a)
    (h2 : val a < 2 ^ 54) :
    KNear (redK W (rt a)) (Real.arctan (if (rt a).1 < d64 0x3ff0000000000000 then radR (val a)
      else (radR (val a))⁻¹)) := by
  obtain ⟨fU, fV, fl, hP, hpl, hU, hV0, hV1⟩ := parts_spec fa h1 h2
  have hg : 1 / 2 ^ 52 ≤ val a - 1 := by
    by_cases h : val a < 2 ^ 53
    · exact (Mathri.Special.Acoth.sub_one_grid (onGrid_val fa) h1 h).2
    · refine le_trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1) ?_
      linarith only [h, (by norm_num : (2 : ℝ) ≤ 2 ^ 53), not_lt.1 h]
  have hP0 : 1 / 2 ^ 52 ≤ val a ^ 2 - 1 := by nlinarith only [hg, h1]
  have hP1 : val a ^ 2 - 1 ≤ 2 ^ 108 := by
    have := pow_le_pow_left₀ (by linarith only [h1]) h2.le 2
    rw [← pow_mul] at this; norm_num at this ⊢; linarith only [this]
  have hS : radR (val a) = Real.sqrt (val a ^ 2 - 1) := by unfold radR; congr 1; ring
  obtain ⟨fs, fsl, hsp, es, e, el⟩ := root_spec fU fV fl hP hP0 hP1 hpl hU hV0 hV1
  rw [← hS] at es e el
  have hR0 : 1 / 2 ^ 26 ≤ radR (val a) := by
    rw [hS]; exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) hP0)
  have hR1 : radR (val a) ≤ 2 ^ 54 := by
    rw [hS]; exact Real.sqrt_le_iff.2 ⟨by positivity, hP1.trans (by norm_num)⟩
  change Fin64 (rt a).1 at fs
  change Fin64 (rt a).2 at fsl
  change 0 < val (rt a).1 at hsp
  change |val (rt a).1 - _| ≤ _ at es
  change |val (rt a).1 + val (rt a).2 - _| ≤ _ at e
  change |val (rt a).2| ≤ _ at el
  set s := (rt a).1
  set sl := (rt a).2
  set R := radR (val a)
  have hRp : 0 < R := lt_of_lt_of_le (by positivity) hR0
  obtain ⟨s1, s2⟩ := abs_le.1 es
  unfold redK
  dsimp only
  split_ifs with h
  · have h' := (lt_iff fs w1.1).1 h
    rw [w1.2] at h'
    refine sp64_ker hK fs fsl ?_ h'.le ?_ hRp (e.trans ?_)
    · have : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 26 / 2 := by norm_num
      linarith only [this, s1, hR0, hRp]
    · linarith only [el, s1, hRp]
    · linarith only [hRp]
  · have h' := h
    rw [lt_iff fs w1.1, w1.2, not_lt] at h'
    have hs55 : val s ≤ 2 ^ 55 := by
      have : (2 : ℝ) ^ 55 = 2 * 2 ^ 54 := by norm_num
      linarith only [this, s2, hR1, hRp]
    have hi : 0 < (val s)⁻¹ := inv_pos.2 hsp
    have i1 : (val s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h'
    have i0 : 1 / 2 ^ 55 ≤ (val s)⁻¹ := by rw [one_div]; exact inv_anti₀ hsp hs55
    have fq : Fin64 (d64 0x3ff0000000000000 / s) := div_fin w1.1 fs hsp.ne' (by
      rw [w1.2, one_div]; exact fin1023 (by rw [abs_of_pos hi]; exact i1.trans (by norm_num)))
    have vq := div_val fs fq
    rw [w1.2, one_div] at vq
    have nq := near_rn (z := (val s)⁻¹) (by
      rw [abs_of_pos hi]; exact (zp (n := 55) (by norm_num)).trans i0)
    rw [← vq] at nq
    unfold NearU at nq
    rw [abs_of_pos hi] at nq
    have q1 : val (d64 0x3ff0000000000000 / s) ≤ 1 := by rw [vq]; exact rn_le onGrid_one i1
    have q0 : 1 / 2 ^ 55 ≤ val (d64 0x3ff0000000000000 / s) := by
      rw [vq]; exact rn_ge (onGrid_pow 55 (by norm_num)) i0
    unfold recipDD
    dsimp only
    set q := d64 0x3ff0000000000000 / s
    have hqp : 0 < val q := lt_of_lt_of_le (by positivity) q0
    have hq : |1 - val q * val s| ≤ 102 / 100 / 2 ^ 53 := by
      have e : 1 - val q * val s = -((val q - (val s)⁻¹) * val s) := by
        rw [sub_mul, inv_mul_cancel₀ hsp.ne']; ring
      rw [e, abs_neg, abs_mul, abs_of_pos hsp]
      refine (mul_le_mul_of_nonneg_right nq hsp.le).trans ?_
      rw [mul_assoc, inv_mul_cancel₀ hsp.ne']; norm_num
    obtain ⟨c1, c2⟩ := abs_le.1 hq
    have hqs : 0 < val q * val s := mul_pos hqp hsp
    have h500 : ∀ {v : ℝ}, v ≤ 2 ^ 55 → v ≤ 2 ^ (500 : ℤ) := fun h => h.trans (by
      rw [show (2 : ℝ) ^ 55 = 2 ^ (55 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    obtain ⟨fr, vr⟩ := resN_spec true fq fs w1.1
      (by rw [abs_of_pos hqp]; exact (zp (n := 55) (by norm_num)).trans q0)
      (by rw [abs_of_pos hqp]; exact h500 (q1.trans (by norm_num)))
      (by rw [abs_of_pos hsp]; exact (zp (n := 0) (by norm_num)).trans (by simpa using h'))
      (by rw [abs_of_pos hsp]; exact h500 hs55)
      (by rw [abs_of_pos hqs]
          refine (show _ ≤ (2 : ℝ) ^ (1 : ℤ) from ?_).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
          norm_num at c1 ⊢; linarith only [c1])
      (by rw [w1.2, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
      (by rw [w1.2, abs_sub_comm]; exact hq.trans (by norm_num))
    rw [w1.2] at vr
    have er := rn_err (1 - val q * val s)
    rw [← vr] at er
    have bsl : |val sl| ≤ 100 := el.trans (by
      have : 5 / 2 ^ 53 * (2 : ℝ) ^ 54 ≤ 100 := by norm_num
      linarith only [this, mul_le_mul_of_nonneg_left hR1 (by positivity : (0 : ℝ) ≤ 5 / 2 ^ 53)])
    have bm : |val q * val sl| ≤ 100 := by
      rw [abs_mul, abs_of_pos hqp]
      have := mul_le_mul q1 bsl (abs_nonneg _) zero_le_one
      linarith only [this]
    obtain ⟨fm, vm⟩ := mul_ok fq fsl (bm.trans (by norm_num))
    have em := rn_err (val q * val sl)
    rw [← vm] at em
    have br := bd er (b := 1) (hq.trans (by norm_num))
    have bm' := bd em bm
    have bd1 : |val (resN true q s (d64 0x3ff0000000000000)) - val (q * sl)| ≤ 300 :=
      (abs_sub _ _).trans (by linarith only [br, bm'])
    obtain ⟨fd, vd⟩ := sub_ok fr fm (bd1.trans (by norm_num))
    have ed := rn_err (val (resN true q s (d64 0x3ff0000000000000)) - val (q * sl))
    rw [← vd] at ed
    obtain ⟨fl', vl⟩ := div_ok fd fs hsp.ne' (by
      rw [abs_div, abs_of_pos hsp]
      exact (div_le_self (abs_nonneg _) h').trans ((bd ed bd1).trans (by norm_num)))
    have el' := rn_err (val (resN true q s (d64 0x3ff0000000000000) - q * sl) / val s)
    rw [← vl] at el'
    obtain ⟨r1, r2⟩ := inv_real h' hs55 hRp e el es hqp hq er em ed el'
    refine sp64_ker hK fq fl' (le_trans (by norm_num) q0) q1 r2 (inv_pos.2 hRp) (r1.trans ?_)
    exact div_le_div_of_nonneg_left (inv_pos.2 hRp).le (by positivity) (by norm_num)

end Mathri.Special.Acsc.P0
