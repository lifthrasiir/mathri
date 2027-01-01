/-
A root of every directed mode, with no division: from `p` and `E`, with `p + E` close to the radicand `S`,

    h = √p,  D = (h² − p) − E  (≈ h² − S),  h − D·r,  r the seed of 1/(2√p) of `Mathri.F64.RootSeed`,

is within an ulp of `√S` (`rootFix_spec`). In a directed mode, `p ≥ S` (rounding up) or `p ≤ S` (down, toward
zero) when `p` is a chain of roundings of nonnegative values, so `h` is on the same side of `√S`, every error term
has the same sign, and `D` has no cancellation: its relative error is a few units. The seed is never too small, so
`h − D·r` lies on the other side of `√S`, by a small part of an ulp, and the last rounding goes back towards it.
-/
module

public import Mathri.F64.RootSeed
public import Mathri.F64.Mode
public import Mathri.IR.Mode64
import Mathri.F64.ModeDD
import Mathri.F64.ModeSqrt
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- A directed mode of C. -/
def Directed (m : Mode) : Prop := m = .down ∨ m = .up ∨ m = .towardZero

/-- The side to which `m` rounds a nonnegative value: `1` up, `-1` down. -/
noncomputable def side (m : Mode) : ℝ := if m = .up then 1 else -1

theorem side_cases (m : Mode) : side m = 1 ∨ side m = -1 := by
  unfold side; split_ifs <;> simp

theorem side_sq (m : Mode) : side m * side m = 1 := by
  rcases side_cases m with h | h <;> rw [h] <;> norm_num

/-- A directed rounding of a nonnegative value is on the side of the mode. -/
theorem side_round {m : Mode} (hm : Directed m) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ side m * (Model.roundAt fmt z m - z) := by
  have dn : Model.roundAt fmt z .down ≤ z := (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1
  rcases hm with rfl | rfl | rfl
  · rw [side, ite_eq_right (by decide)]; linarith only [dn]
  · have up : z ≤ Model.roundAt fmt z .up := (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1
    rw [side, ite_eq_left rfl]; linarith only [up]
  · have tz : Model.roundAt fmt z .towardZero ≤ z :=
      ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1 hz).2.1
    rw [side, ite_eq_right (by decide)]; linarith only [tz]

/-- Roundings keep the order, on either side. -/
theorem side_mono (m : Mode) {a b : ℝ} (h : 0 ≤ side m * (b - a)) :
    0 ≤ side m * (Model.roundAt fmt b m - Model.roundAt fmt a m) := by
  rcases side_cases m with e | e <;> rw [e] at h ⊢
  · have := Model.roundAt_mono fmt (show a ≤ b by linarith only [h]) m; linarith only [this]
  · have := Model.roundAt_mono fmt (show b ≤ a by linarith only [h]) m; linarith only [this]

/-! ## Relative errors, without the underflow term -/

/-- A zero or a normal value rounds with a relative error. -/
theorem relM (m : Mode) {z : ℝ} (h : z = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |z|) :
    |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ 52 * |z| := by
  rcases h with rfl | h
  · rw [roundAtM_of_onGrid m onGrid_zero]; simp
  · refine (roundAtM_relErr m h).trans (le_of_eq ?_)
    rw [show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num]

/-- `x` is a multiple of `2^k`. -/
def MulOf (k : ℤ) (x : ℝ) : Prop := ∃ n : ℤ, x = n * 2 ^ k

theorem MulOf.weaken {k l : ℤ} {x : ℝ} (h : MulOf k x) (hl : l ≤ k) : MulOf l x := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = l + d := ⟨(k - l).toNat, by omega⟩
  refine ⟨n * 2 ^ d, ?_⟩
  rw [hd, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring

theorem MulOf.add {k : ℤ} {x y : ℝ} (hx : MulOf k x) (hy : MulOf k y) : MulOf k (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; ring⟩

theorem MulOf.neg {k : ℤ} {x : ℝ} (hx : MulOf k x) : MulOf k (-x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨-a, by push_cast; ring⟩

theorem MulOf.sub {k : ℤ} {x y : ℝ} (hx : MulOf k x) (hy : MulOf k y) : MulOf k (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem MulOf.mul {k l : ℤ} {x y : ℝ} (hx : MulOf k x) (hy : MulOf l y) : MulOf (k + l) (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by rw [zpow_add₀ (by norm_num)]; push_cast; ring⟩

/-- A multiple of `2^k` is zero or at least `2^k`. -/
theorem MulOf.zero_or {k : ℤ} {x : ℝ} (h : MulOf k x) : x = 0 ∨ (2 : ℝ) ^ k ≤ |x| := by
  obtain ⟨n, rfl⟩ := h
  by_cases c : n = 0
  · left; rw [c]; simp
  · right
    rw [abs_mul, abs_of_pos (two_zpow_pos k), ← Int.cast_abs]
    have : (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs c
    exact le_mul_of_one_le_left (two_zpow_pos k).le this

theorem MulOf.rel (m : Mode) {k : ℤ} (hk : -1022 ≤ k) {x : ℝ} (h : MulOf k x) :
    |Model.roundAt fmt x m - x| ≤ 1 / 2 ^ 52 * |x| :=
  relM m (h.zero_or.imp id fun h => (zpow_le_zpow_right₀ (by norm_num) hk).trans h)

theorem mulOf_grid {x : ℝ} (h : OnGrid x) : MulOf (-1074) x := by
  obtain ⟨n, e, rfl, -, he⟩ := h
  exact MulOf.weaken ⟨n, rfl⟩ he

theorem mulOf_of_le {x : ℝ} (h : OnGrid x) {E : ℤ} (hx : (2 : ℝ) ^ E ≤ |x|) : MulOf (E - 52) x :=
  exists_int_of_le h E hx

/-- A sum of two binary64 values rounds with a relative error. -/
theorem relM_add (m : Mode) {x y : ℝ} (hx : OnGrid x) (hy : OnGrid y) :
    |Model.roundAt fmt (x + y) m - (x + y)| ≤ 1 / 2 ^ 52 * |x + y| := by
  rcases lt_or_ge |x + y| ((2 : ℝ) ^ (-1022 : ℤ)) with c | c
  · obtain ⟨n, hn⟩ := (mulOf_grid hx).add (mulOf_grid hy)
    have hn' : |n| < 2 ^ 52 := by
      rw [hn, abs_mul, abs_of_pos (two_zpow_pos _), show (-1022 : ℤ) = (52 : ℕ) + (-1074) by norm_num,
        zpow_add₀ (by norm_num), zpow_natCast, ← Int.cast_abs] at c
      exact_mod_cast lt_of_mul_lt_mul_right c (two_zpow_pos _).le
    rw [hn, roundAtM_of_onGrid m (onGrid_of_int n (-1074) (hn'.trans (by norm_num)) le_rfl), sub_self, abs_zero]
    positivity
  · exact relM m (.inr c)

theorem relM_sub (m : Mode) {x y : ℝ} (hx : OnGrid x) (hy : OnGrid y) :
    |Model.roundAt fmt (x - y) m - (x - y)| ≤ 1 / 2 ^ 52 * |x - y| := by
  have := relM_add m hx (onGrid_neg hy); rwa [← sub_eq_add_neg] at this

/-! ## The ending -/

/-- `h − D·r`. -/
noncomputable def rootFix (m : Mode) (p E : Binary64) : Binary64 :=
  let h := ExecFloat.Binary.sqrt p m
  let D := ExecFloat.Binary.sub (ExecFloat.Binary.fma h h (-p) m) E m
  ExecFloat.Binary.fma (-D) (rootSeed p) h m

/-- `rootFix` of two variables. -/
def rootFixIR {Γ : List Ty} (p E : Var Γ .f64) : Exp Γ .f64 :=
  .note (.rem "\nsqrt(p + E) in a directed mode. p was rounded to one side only, so h = sqrt(p) is on that side \
      too, and D = h^2 - (p + E) is a sum of terms of one sign. r, from the word of p, is 1/(2*sqrt(p)) or up to 9% \
      more: h - D*r passes the root by a fraction of an ulp, and the last rounding goes back towards it.") <|
    .let_ "r" (.ofBits64 (.isub (.word 0x5fd8010000000000#64) (.shr (.bits64 (.var p)) 1)))
  (.let_ "h" (.sqrt64 (.var p.succ))
  (.let_ "D" (.sub64 (.fma64 (v# 0) (v# 0) (.neg64 (.var p.succ.succ))) (.var E.succ.succ))
    (.fma64 (.neg64 (v# 0)) (v# 2) (v# 1))))

theorem rootFixIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (p E : Var Γ .f64) (ρ : Env Γ) :
    (rootFixIR p E).evalM m pool ρ = rootFix m (ρ.get p) (ρ.get E) := rfl

/-- The step `t' = D'·r` against `t`, the distance from `h` to the root, all on the side of the mode: `w = √p`
(`k = 2r·w` the seed's ratio), `t ≤ 2.6` units of `w`. -/
private theorem step_real {w h v r D t : ℝ} (w0 : 0 < w) (r0 : 0 < r) (t0 : 0 ≤ t)
    (k1 : 1 + 1 / 2 ^ 13 ≤ 2 * r * w) (k2 : 2 * r * w ≤ 11 / 10)
    (hh : |h - w| ≤ 1 / 2 ^ 50 * w) (hv : |v - w| ≤ 1 / 2 ^ 50 * w)
    (ht : t ≤ 27 / 10 / 2 ^ 52 * w) (hD : |D - t * (h + v)| ≤ 1 / 2 ^ 38 * (t * (h + v))) :
    t ≤ D * r ∧ D * r ≤ t + 1 / 2 ^ 53 * (6 / 10) * w := by
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  have a1 : (2 - 1 / 2 ^ 48) * w ≤ h + v := by linarith only [h1, v1, w0]
  have a2 : h + v ≤ (2 + 1 / 2 ^ 48) * w := by linarith only [h2, v2, w0]
  have b1 : 1 + 1 / 2 ^ 14 ≤ (h + v) * r := by
    have := mul_le_mul_of_nonneg_right a1 r0.le
    linarith only [this, k1, k2]
  have b2 : (h + v) * r ≤ 1101 / 1000 := by
    have := mul_le_mul_of_nonneg_right a2 r0.le
    linarith only [this, k1, k2]
  have c1 := mul_le_mul_of_nonneg_right d1 r0.le
  have c2 := mul_le_mul_of_nonneg_right d2 r0.le
  have e1 := mul_le_mul_of_nonneg_left b1 t0
  have e2 := mul_le_mul_of_nonneg_left b2 t0
  constructor
  · linarith only [c1, e1, e2, t0]
  · linarith only [c2, e1, e2, t0, ht, w0]

/-- **The ending**: with `p` on the side of the mode from `S`, within three units, and `E` close to `S − p`
relatively, a result within an ulp of `√S`. -/
theorem rootFix_spec {m : Mode} (hm : Directed m) {p E : Binary64} (fp : Fin64 p) (fE : Fin64 E) {S : ℝ}
    (p0 : (2 : ℝ) ^ (-800 : ℤ) ≤ val p) (p1 : val p ≤ 2 ^ (1010 : ℤ))
    (hs : 0 ≤ side m * (val p - S)) (hS : |val p - S| ≤ 32 / 10 / 2 ^ 52 * val p)
    (hE : |val E - (S - val p)| ≤ 1 / 2 ^ 40 * |S - val p|) :
    Fin64 (rootFix m p E) ∧ |val (rootFix m p E) - Real.sqrt S| ≤ ulp (Real.sqrt S) ∧
      |val (rootFix m p E) - Real.sqrt S| ≤ 1 / 2 ^ 40 * Real.sqrt S := by
  set P := val p with hP
  have P0 : 0 < P := (two_zpow_pos _).trans_le p0
  have big : 16 * (2 : ℝ) ^ (1010 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have one_le : (1 : ℝ) ≤ 2 ^ (1010 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have p0' : ((2 : ℝ) ^ (-400 : ℤ)) ^ 2 ≤ P := by
    rw [← zpow_natCast (2 ^ (-400 : ℤ)) 2, ← zpow_mul]; exact p0
  have tiny : (2 : ℝ) ^ (-401 : ℤ) * 2 = 2 ^ (-400 : ℤ) := by
    rw [show (-400 : ℤ) = -401 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  have tiny0 := two_zpow_pos (-401)
  have n1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-400 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  generalize hT : (2 : ℝ) ^ (1010 : ℤ) = T at p1 big one_le
  -- the seed
  obtain ⟨fr, r0, k1, k2⟩ := rootSeed_spec fp
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -800)).trans p0)
  -- the root of `p`
  obtain ⟨fh, vh⟩ := sqrtM_spec m fp P0.le
  set w := Real.sqrt P with hw
  have w0 : 0 < w := Real.sqrt_pos.2 P0
  have ww : w ^ 2 = P := Real.sq_sqrt P0.le
  have w1 : (2 : ℝ) ^ (-400 : ℤ) ≤ w := Real.le_sqrt_of_sq_le p0'
  have w2 : w ≤ T := by
    rw [hw, Real.sqrt_le_left (by linarith only [one_le])]
    nlinarith only [p1, one_le]
  have eh := relM m (z := w) (.inr (by rw [abs_of_pos w0]; exact n1022.trans w1))
  have sh := side_round hm w0.le
  rw [← vh] at eh sh
  rw [abs_of_pos w0] at eh
  -- the root of `S`
  have hS2 := abs_le.1 hS
  have S0 : 0 < S := by linarith only [hS2.2, P0]
  set v := Real.sqrt S with hv
  have v0 : 0 < v := Real.sqrt_pos.2 S0
  have vv : v ^ 2 = S := Real.sq_sqrt S0.le
  have fac : (w - v) * (w + v) = P - S := by rw [← ww, ← vv]; ring
  have sv : 0 ≤ side m * (w - v) := by
    have : 0 ≤ side m * (w - v) * (w + v) := by rw [mul_assoc, fac]; exact hs
    exact nonneg_of_mul_nonneg_left this (add_pos w0 v0)
  have ev : |w - v| ≤ 161 / 100 / 2 ^ 52 * w := by
    have a : |w - v| * (w + v) ≤ 32 / 10 / 2 ^ 52 * w * w := by
      rw [← abs_of_pos (add_pos w0 v0), ← abs_mul, fac, mul_assoc, ← sq, ww]; exact hS
    have b : |w - v| ≤ 32 / 10 / 2 ^ 52 * w := by
      refine le_of_mul_le_mul_right (le_trans ?_ a) w0
      exact mul_le_mul_of_nonneg_left (by linarith only [v0]) (abs_nonneg _)
    have c : (2 - 1 / 2 ^ 50) * w ≤ w + v := by linarith only [(abs_le.1 b).2, w0]
    have d := (mul_le_mul_of_nonneg_left c (abs_nonneg (w - v))).trans a
    refine le_of_mul_le_mul_right ?_ w0
    have e0 := mul_nonneg (abs_nonneg (w - v)) w0.le
    have e1 := mul_le_mul_of_nonneg_right b w0.le
    linarith only [d, e0, e1, mul_pos w0 w0]
  unfold rootFix
  dsimp only
  set h := ExecFloat.Binary.sqrt p m with hhd
  obtain ⟨h1, h2⟩ := abs_le.1 eh
  have hpos : 0 < val h := by linarith only [h1, w0]
  have hlo : (2 : ℝ) ^ (-401 : ℤ) ≤ val h := by linarith only [h1, w0, w1, tiny]
  have ssq := side_sq m
  set t := side m * (val h - v) with ht
  have t0 : 0 ≤ t := by rw [ht]; linarith only [sh, sv]
  have sab : ∀ x : ℝ, |side m * x| = |x| := fun x => by
    rcases side_cases m with e | e <;> rw [e] <;> simp
  have t1 : t ≤ 27 / 10 / 2 ^ 52 * w := by
    have : t = |(val h - w) + (w - v)| := by
      rw [show val h - w + (w - v) = val h - v by ring, ← sab, abs_of_nonneg t0]
    rw [this]; exact (abs_add_le _ _).trans (by linarith only [eh, ev, w0])
  -- the residual of the root
  have X0 : 0 ≤ side m * (val h * val h - P) := by
    have : side m * (val h * val h - P) = side m * (val h - w) * (val h + w) := by rw [← ww]; ring
    rw [this]; exact mul_nonneg sh (add_pos hpos w0).le
  have hwh : val h * val h ≤ 2 * P := by
    have := mul_le_mul (show val h ≤ 5 / 4 * w by linarith only [h2, w0])
      (show val h ≤ 5 / 4 * w by linarith only [h2, w0]) hpos.le (by linarith only [w0])
    rw [← ww]; linarith only [this, mul_pos w0 w0]
  have hh0 := mul_pos hpos hpos
  have gh := onGrid_val fh
  have gp := onGrid_val fp
  obtain ⟨fX, vX⟩ := fmaM_val m fh fh (neg_fin fp) (by
    rw [val_neg fp, ← sub_eq_add_neg, ← hP, abs_le]
    constructor <;> linarith only [hwh, hh0, P0, p1, big, one_le])
  rw [val_neg fp, ← sub_eq_add_neg, ← hP] at vX
  have mh := mulOf_of_le gh (E := -401) (by rwa [abs_of_pos hpos])
  have mp := mulOf_of_le gp (E := -800) (by rwa [abs_of_pos P0])
  have eX := ((mh.mul mh).sub (mp.weaken (l := -401 - 52 + (-401 - 52)) (by norm_num))).rel m (by norm_num)
  rw [← hP, ← vX] at eX
  set X := ExecFloat.Binary.fma h h (-p) m with hXd
  set δ := S - P with hδ
  have aX : |val h * val h - P| = side m * (val h * val h - P) := by rw [← sab, abs_of_nonneg X0]
  have aδ : |δ| = side m * (P - S) := by rw [hδ, abs_sub_comm, ← sab, abs_of_nonneg hs]
  have hT0 : t * (val h + v) = |val h * val h - P| + |δ| := by
    rw [aX, aδ, ht, ← vv]; ring
  have bX : |val X| ≤ 3 * P := by
    have a := abs_sub_abs_le_abs_sub (val X) (val h * val h - P)
    have b : |val h * val h - P| ≤ P := by rw [abs_le]; constructor <;> linarith only [hwh, hh0]
    linarith only [a, b, eX, P0]
  have bδ : |δ| ≤ P := by rw [hδ, abs_sub_comm]; linarith only [hS, P0]
  have bE : |val E| ≤ 2 * P := by
    have a := abs_sub_abs_le_abs_sub (val E) δ
    linarith only [a, hE, bδ, P0]
  obtain ⟨fD, vD⟩ := subM_spec m fX fE ((abs_sub _ _).trans (by linarith only [bX, bE, p1, big, one_le, P0]))
  have eD := relM_sub m (onGrid_val fX) (onGrid_val fE)
  rw [← vD] at eD
  set D := ExecFloat.Binary.sub X E m with hDd
  have hD : |side m * val D - t * (val h + v)| ≤ 1 / 2 ^ 38 * (t * (val h + v)) := by
    have e1 : side m * val D - t * (val h + v) =
        side m * ((val D - (val X - val E)) + (val X - (val h * val h - P)) - (val E - δ)) := by
      rw [ht, hδ, ← vv]; ring
    have a := abs_sub (val D - (val X - val E) + (val X - (val h * val h - P))) (val E - δ)
    have b := abs_add_le (val D - (val X - val E)) (val X - (val h * val h - P))
    have c : |val X - val E| ≤ 2 * (|val h * val h - P| + |δ|) := by
      have c1 := abs_sub (val X) (val E)
      have c2 := abs_sub_abs_le_abs_sub (val X) (val h * val h - P)
      have c3 := abs_sub_abs_le_abs_sub (val E) δ
      linarith only [c1, c2, c3, eX, hE, abs_nonneg (val h * val h - P), abs_nonneg δ]
    rw [e1, sab, hT0]
    linarith only [a, b, c, eD, eX, hE, abs_nonneg (val h * val h - P), abs_nonneg δ]
  obtain ⟨s1, s2⟩ := step_real w0 r0 t0 k1 k2 (by linarith only [eh, w0] : |val h - w| ≤ 1 / 2 ^ 50 * w)
    (by rw [abs_sub_comm]; linarith only [ev, w0]) t1 hD
  set r := val (rootSeed p) with hr
  clear_value t D X δ
  obtain ⟨ev1, ev2⟩ := abs_le.1 ev
  -- the last rounding
  set z := -val D * r + val h with hz
  have sz : side m * (z - v) = t - side m * val D * r := by rw [hz, ht]; ring
  have az : |z - v| ≤ 1 / 2 ^ 53 * (6 / 10) * w := by
    rw [← sab, sz, abs_le]; constructor <;> linarith only [s1, s2, w0]
  obtain ⟨z1, z2⟩ := abs_le.1 az
  have z0 : 0 ≤ z := by linarith only [z1, ev2, w0]
  obtain ⟨fR, vR⟩ := fmaM_val m (neg_fin fD) fr fh (by
    rw [val_neg fD, ← hz, abs_of_nonneg z0]; linarith only [z2, ev1, w0, w2, big, one_le])
  rw [val_neg fD, ← hz] at vR
  refine ⟨fR, ?_⟩
  rw [vR]
  have a1 := side_round hm z0
  have a2 := side_mono m (a := z) (b := v) (by
    have : side m * (v - z) = -(side m * (z - v)) := by ring
    rw [this, sz]; linarith only [s1])
  have vn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := by
    rw [abs_of_pos v0]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-401 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, ev2, w1, w0, tiny]
  have a3 := relM m (.inr vn)
  have a4 : |Model.roundAt fmt v m - v| ≤ ulp v := by
    rw [Model.roundAt_eq_round]
    exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ _
  have a5 := ulp_ge v
  rw [abs_of_pos v0] at a3 a5
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; norm_num] at a5
  have up : side m * (Model.roundAt fmt z m - v) ≤ |Model.roundAt fmt v m - v| := by
    have : side m * (Model.roundAt fmt v m - v) ≤ |Model.roundAt fmt v m - v| := by
      rw [← sab]; exact le_abs_self _
    linarith only [this, a2]
  have lo : -(1 / 2 ^ 53 * (6 / 10) * w) ≤ side m * (Model.roundAt fmt z m - v) := by
    have b := neg_abs_le (side m * (z - v))
    rw [sab] at b
    linarith only [a1, b, az]
  constructor
  · rw [← sab, abs_le]; constructor
    · linarith only [lo, a5, ev2, w0]
    · exact up.trans a4
  · rw [← sab, abs_le]; constructor
    · linarith only [lo, ev2, w0]
    · linarith only [up, a3, v0]

end Mathri.F64
