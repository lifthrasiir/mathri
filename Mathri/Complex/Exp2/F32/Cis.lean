/-
`cos(y·log B)` and `sin(y·log B)` in binary64 for every binary32 `y`, relatively within about
`2^-27`: the reduction of `Mathri.Complex.Exp2.F32.Red`, then `sinpi` and `cospi`, correctly rounded,
at the rest `p` (at most `3/8` half turns), and the quadrant.
-/
module

public import Mathri.Complex.Exp2.F32.Red
public import Mathri.Complex.Word
public import Mathri.Pi.Spec
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F64.Exact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Complex.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

/-- The constants of one base `B`: the table of `Red`, and the word of `log B/π`. -/
structure RedTab where
  hi : List (BitVec 64)
  lo : List (BitVec 32)
  cw : ℕ

/-- What the constants of a base satisfy, `g = 2·log B/π`. -/
def RedTab.OK (T : RedTab) (g : ℝ) : Prop :=
  (Fin64 (F64.d64 T.cw) ∧ |val (F64.d64 T.cw)| ≤ 1) ∧ ∀ y : Binary32, F32.Fin32 y →
    (F32.val y ≠ 0 → ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x3f000000 →
      RedOK g |F32.val y| (F64.extF (ExecFloat.Binary.abs y) * F64.d64 T.cw) 0) ∧
    (∀ w : BitVec 32, w.toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 → ¬ w.toNat < 0x3f000000 →
      RedOK g |F32.val y| (F64.cvt64F (redR (redX T.hi T.lo w)) * F64.d64 wM63)
        (redX T.hi T.lo w >>> 62).toNat)

/-! ## The program -/

/-- `redX` of the word `v# 0`. -/
def redXE {Γ : List Ty} (T : RedTab) : Exp (.u32 :: Γ) .u64 :=
  .note (.rem "M*g in quarter turns from the words hi, lo of g at this exponent, plus half of one.") <|
  .let_ "M" (.zext (.iadd (.and (v# 0) (.word 0x7fffff#32)) (.word 0x800000#32)))
    (.let_ "i" (.shr (v# 1) 23)
      (.iadd (.iadd (.imul (v# 1) (.table "" T.hi (v# 0)))
        (.shr (.imul (v# 1) (.zext (.table "" T.lo (v# 0)))) 32)) (.word 0x2000000000000000#64)))

/-- The rest `p` in half turns and the quadrant `k` of `|y|·log B`, `y = v# 0`. -/
def redE (T : RedTab) : Exp [.f32] (.tup [.f64, .u64]) :=
  .let_ "w" (mag32 (v# 0))
    (.ite (.ult (v# 0) (.word 0x3f000000#32))
      (.note (.rem "Below 1/2 the rest is |y|*g itself, in quadrant 0.") <|
        .tcons (.mul64 (.ext (.abs (v# 1))) (.f64 T.cw)) (.tcons (.word 0#64) .tnil))
      (.note (.rem "The rest, in units of 2^-63 half turns, and the quadrant, the top two bits of X.") <|
        .let_ "X" (redXE T)
        (.tcons (.mul64 (.cvt64 (.isub (.and (v# 0) (.word 0x3fffffffffffffff#64))
            (.word 0x2000000000000000#64))) (.f64 wM63))
          (.tcons (.shr (v# 0) 62) .tnil))))

/-- The parts from `k = v# 0`, `p = v# 1`, `y = v# 2`. -/
def outE (s c : Fn1D) : Exp [.u64, .f64, .f32] (.tup [.f64, .f64]) :=
  .let_ "c" (call1 c (v# 1)) (.let_ "s" (call1 s (v# 2))
    (.let_ "even" (.eq (.and (v# 2) (.word 1#64)) (.word 0#64))
      (.note (.rem "The quadrant k exchanges cosine and sine where it is odd, and sets the signs.") <|
      .let_ "a" (.ite (v# 0) (v# 2) (v# 1)) (.let_ "b" (.ite (v# 1) (v# 2) (v# 3))
        (pairE
          (.ite (.eq (.and (.iadd (v# 5) (.word 1#64)) (.word 2#64)) (.word 0#64)) (v# 1)
            (.neg64 (v# 1)))
          (.note (.rem "The sine is odd in y; the reduction was of |y|.") <|
          .let_ "sn" (.ite (.eq (.and (v# 5) (.word 2#64)) (.word 0#64)) (v# 0) (.neg64 (v# 0)))
            (.ite (isNegE (v# 8)) (.neg64 (v# 0)) (v# 0))))))))

/-- `(cos(y·log B), sin(y·log B))`, `y = v# 0`. -/
def cisBody (s c : Fn1D) (T : RedTab) : Exp [.f32] (.tup [.f64, .f64]) :=
  .note (.rem "|y|*g = k/2 + p half turns, g = 2 log(B)/pi; then cospi and sinpi of p.") <|
  .unpack (names := ["p", "k"]) (redE T) (outE s c)

/-! ## What it computes -/

/-- The quadrant of `(cos, sin)`. -/
def quad (k : BitVec 64) (C S : Binary64) : Binary64 × Binary64 :=
  let a := if decide (k &&& 1#64 = 0#64) = true then C else S
  let b := if decide (k &&& 1#64 = 0#64) = true then S else C
  (if decide ((k + 1#64) &&& 2#64 = 0#64) = true then a else -a,
    if decide (k &&& 2#64 = 0#64) = true then b else -b)

def redP (T : RedTab) (y : Binary32) : Binary64 × BitVec 64 :=
  let w := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32
  if decide (w.toNat < (0x3f000000#32).toNat) = true then
    (F64.extF (ExecFloat.Binary.abs y) * F64.d64 T.cw, 0#64)
  else (F64.cvt64F (redR (redX T.hi T.lo w)) * F64.d64 wM63, redX T.hi T.lo w >>> 62)

def cis (s c : Fn1D) (T : RedTab) (y : Binary32) : Binary64 × Binary64 :=
  (((cisBody s c T).eval (.cons y .nil)).1, ((cisBody s c T).eval (.cons y .nil)).2.1)

private theorem redE_eval (T : RedTab) (y : Binary32) :
    (redE T).eval (.cons y .nil) = ((redP T y).1, (redP T y).2, ()) := by
  unfold redP
  by_cases h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32).toNat <
      (0x3f000000#32).toNat
  · simp only [h, decide_true, ite_true]
    exact ite_eq_left (decide_eq_true h)
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact ite_eq_right (fun h' => h (of_decide_eq_true h'))

private theorem outE_eval (s c : Fn1D) (k : BitVec 64) (p : Binary64) (y : Binary32) :
    (outE s c).eval (.cons (t := .u64) k (.cons (t := .f64) p (.cons (t := .f32) y .nil))) =
      ((quad k (c.run p) (s.run p)).1,
        (if (isNegE (v# 0)).eval (.cons y .nil) = true then -(quad k (c.run p) (s.run p)).2
          else (quad k (c.run p) (s.run p)).2), ()) := by rfl

theorem cis_eval (s c : Fn1D) (T : RedTab) (y : Binary32) :
    cis s c T y =
      ((quad (redP T y).2 (c.run (redP T y).1) (s.run (redP T y).1)).1,
        if (isNegE (v# 0)).eval (.cons y .nil) = true then
          -(quad (redP T y).2 (c.run (redP T y).1) (s.run (redP T y).1)).2
        else (quad (redP T y).2 (c.run (redP T y).1) (s.run (redP T y).1)).2) := by
  have h : (cisBody s c T).eval (.cons y .nil) = (outE s c).eval
    (Env.pushT ((redE T).eval (.cons y .nil)) (.cons y .nil)) := rfl
  rw [redE_eval] at h
  generalize redP T y = r at h ⊢
  have h2 := h.trans (outE_eval s c r.2 r.1 y)
  unfold cis
  rw [h2]

/-! ## The quadrant -/

theorem quad_spec {k : BitVec 64} (hk : k.toNat < 4) {j : ℤ} (hj : j % 4 = k.toNat) {ρ κ : ℝ}
    {C S : Binary64} (hC : Rel C (Real.cos (Real.pi * ρ)) κ)
    (hS : Rel S (Real.sin (Real.pi * ρ)) κ) :
    Rel (quad k C S).1 (Real.cos (Real.pi * ρ + j * (Real.pi / 2))) κ ∧
      Rel (quad k C S).2 (Real.sin (Real.pi * ρ + j * (Real.pi / 2))) κ := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, j = 4 * q + k.toNat := ⟨j / 4, by omega⟩
  have e : Real.pi * ρ + j * (Real.pi / 2) =
      Real.pi * ρ + (k.toNat : ℝ) * (Real.pi / 2) + q * (2 * Real.pi) := by
    rw [hq]; push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hk' : k = BitVec.ofNat 64 k.toNat := by simp
  generalize k.toNat = K at hk hk' ⊢
  subst hk'
  interval_cases K
  · have : quad (BitVec.ofNat 64 0) C S = (C, S) := rfl
    rw [this, Nat.cast_zero, zero_mul, add_zero]; exact ⟨hC, hS⟩
  · have : quad (BitVec.ofNat 64 1) C S = (-S, C) := rfl
    rw [this, Nat.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨hS.neg, hC⟩
  · have : quad (BitVec.ofNat 64 2) C S = (-C, -S) := rfl
    rw [this, show Real.pi * ρ + ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi * ρ + Real.pi by
      push_cast; ring, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨hC.neg, hS.neg⟩
  · have : quad (BitVec.ofNat 64 3) C S = (S, -C) := rfl
    rw [this, show Real.pi * ρ + ((3 : ℕ) : ℝ) * (Real.pi / 2) =
      Real.pi * ρ + Real.pi / 2 + Real.pi by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
    exact ⟨hS, hC.neg⟩

/-- The lower bounds, in the quadrant. -/
theorem quad_low {k : BitVec 64} (hk : k.toNat < 4) {j : ℤ} (hj : j % 4 = k.toNat) {θ b : ℝ}
    (hC : b ≤ |Real.cos θ|) (hS : b ≤ |Real.sin θ|) :
    |Real.cos (θ + j * (Real.pi / 2))| ≥ b ∧ |Real.sin (θ + j * (Real.pi / 2))| ≥ b := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, j = 4 * q + k.toNat := ⟨j / 4, by omega⟩
  have e : θ + j * (Real.pi / 2) = θ + (k.toNat : ℝ) * (Real.pi / 2) + q * (2 * Real.pi) := by
    rw [hq]; push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  generalize k.toNat = K at hk
  interval_cases K
  · rw [Nat.cast_zero, zero_mul, add_zero]; exact ⟨hC, hS⟩
  · rw [Nat.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg]
    exact ⟨hS, hC⟩
  · rw [show θ + ((2 : ℕ) : ℝ) * (Real.pi / 2) = θ + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.sin_add_pi, abs_neg, abs_neg]
    exact ⟨hC, hS⟩
  · rw [show θ + ((3 : ℕ) : ℝ) * (Real.pi / 2) = θ + Real.pi / 2 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg,
      abs_neg, abs_neg]
    exact ⟨hS, hC⟩

/-! ## The rest -/

/-- The relative error of both parts. -/
noncomputable def κ : ℝ := 1 / 2 ^ 27

theorem sin_low {t : ℝ} (h : |t| ≤ 1 / 2) : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 2 * u ≤ Real.sin (Real.pi * u) := fun u h0 h1 => by
    have := Real.mul_le_sin (x := Real.pi * u) (mul_nonneg Real.pi_pos.le h0)
      (by have := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le; linarith only [this])
    rwa [show 2 / Real.pi * (Real.pi * u) = 2 * u by field_simp] at this
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    exact (key t h0 h).trans (le_abs_self _)
  · rw [abs_of_nonpos h0] at h ⊢
    have := key (-t) (by linarith only [h0]) h
    rw [show Real.pi * -t = -(Real.pi * t) by ring, Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

theorem cos_low {t : ℝ} (h : |t| ≤ 1 / 2) : 1 - 2 * |t| ≤ Real.cos (Real.pi * t) := by
  have := Real.one_sub_mul_le_cos (x := Real.pi * |t|) (by positivity)
    (by have := mul_le_mul_of_nonneg_left h Real.pi_pos.le; linarith only [this])
  rw [show 2 / Real.pi * (Real.pi * |t|) = 2 * |t| by field_simp] at this
  rcases abs_choice t with e | e
  · rw [e] at this ⊢; exact this
  · rw [e] at this ⊢
    rw [show Real.pi * -t = -(Real.pi * t) by ring, Real.cos_neg] at this
    exact this

/-- `cospi` and `sinpi` at the rest. -/
theorem trig_rest {s c : Fn1D} (hs : Mathri.Pi.SinPiSpec64 s.run none)
    (hc : Mathri.Pi.CosPiSpec64 c.run none) {p : Binary64} {ρ : ℝ} (fp : Fin64 p)
    (h0 : 1 / 2 ^ 160 ≤ |ρ|) (h1 : |ρ| ≤ 3 / 8) (h2 : |val p - ρ| ≤ 5 / 4 / 2 ^ 28 * |ρ|)
    (h3 : |val p - ρ| ≤ 1 / 2 ^ 50) :
    Rel (c.run p) (Real.cos (Real.pi * ρ)) κ ∧ Rel (s.run p) (Real.sin (Real.pi * ρ)) κ ∧
      1 / 2 ^ 159 ≤ |Real.cos (Real.pi * ρ)| ∧ 1 / 2 ^ 159 ≤ |Real.sin (Real.pi * ρ)| := by
  have a1 := abs_sub_abs_le_abs_sub (val p) ρ
  have a2 := abs_sub_abs_le_abs_sub ρ (val p)
  rw [abs_sub_comm] at a2
  have hp1 : |val p| < 1 / 2 := by norm_num at h3 ⊢; linarith only [a1, h3, h1]
  have hp0 : 0 < |val p| := by norm_num at h0 h2; linarith only [a2, h2, h0]
  have hpi : ∀ t : ℝ, |Real.pi * val p - Real.pi * ρ| ≤ t → True := fun _ _ => trivial
  have hd : |Real.pi * val p - Real.pi * ρ| = Real.pi * |val p - ρ| := by
    rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  have pi1 := Real.pi_lt_d2
  have pi0 := Real.pi_pos
  have hdρ : Real.pi * |val p - ρ| ≤ 3.15 * |val p - ρ| :=
    mul_le_mul_of_nonneg_right pi1.le (abs_nonneg _)
  have sl := sin_low (h1.trans (by norm_num))
  have cl := cos_low (h1.trans (by norm_num))
  have cl0 : 1 / 4 ≤ |Real.cos (Real.pi * ρ)| := by
    refine le_trans ?_ (le_abs_self _); linarith only [cl, h1]
  -- the arguments off the exact cases
  have ni : ∀ n : ℤ, val p ≠ n := fun n hn => by
    rw [hn] at hp0 hp1
    have : n ≠ 0 := by rintro rfl; simp at hp0
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs this
    linarith only [this, hp1]
  have nh : ∀ n : ℤ, val p ≠ n + 1 / 2 := fun n hn => by
    rw [hn, abs_lt] at hp1
    have b1 : (-1 : ℝ) < n := by linarith only [hp1.1]
    have b2 : (n : ℝ) < 0 := by linarith only [hp1.2]
    have b1' : -1 < n := by exact_mod_cast b1
    have b2' : n < 0 := by exact_mod_cast b2
    omega
  have sc := Real.abs_sin_le_one (Real.pi * ρ)
  have cc := Real.abs_cos_le_one (Real.pi * ρ)
  have zc := Real.abs_cos_sub_cos_le (Real.pi * val p) (Real.pi * ρ)
  have zs := Real.abs_sin_sub_sin_le (Real.pi * val p) (Real.pi * ρ)
  rw [hd] at zc zs
  norm_num at h0 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Rel.of_op (k := 1 / 2 ^ 40) (by norm_num) ?_ (.inr (nml_of ?_ ?_))
      (fun _ => hc.1 p fp nh) (by unfold κ; norm_num)
    · norm_num; linarith only [zc, hdρ, h3, cl0]
    · exact le_trans (by norm_num) cl0
    · exact cc.trans (by norm_num)
  · refine Rel.of_op (k := 63 / 32 / 2 ^ 28) (by norm_num) ?_ (.inr (nml_of ?_ ?_))
      (fun _ => hs.1 p fp ni) (by unfold κ; norm_num)
    · norm_num; linarith only [zs, hdρ, h2, sl]
    · norm_num; linarith only [sl, h0]
    · exact sc.trans (by norm_num)
  · exact le_trans (by norm_num) cl0
  · norm_num; linarith only [sl, h0]

/-! ## The two parts -/

/-- The cosine at `y = ±0` is 1. -/
theorem cis_one {s c : Fn1D} (_hs : Mathri.Pi.SinPiSpec64 s.run none)
    (hc : Mathri.Pi.CosPiSpec64 c.run none) {T : RedTab} {L : ℝ} (hT : T.OK (2 * L / Real.pi))
    {y : Binary32} (hy : F32.Fin32 y) (h0 : F32.val y = 0) :
    Fin64 (cis s c T y).1 ∧ val (cis s c T y).1 = 1 := by
  have hw : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits y % 2 ^ 31 := F32.ax_toNat y
  have hz := F32.word_zero hy h0
  have hr : redP T y = (F64.extF (ExecFloat.Binary.abs y) * F64.d64 T.cw, 0#64) := by
    unfold redP
    simp only [hw, hz]
    rfl
  obtain ⟨fa, va⟩ := F64.ext_spec (F32.abs_fin hy)
  rw [F32.val_abs hy, h0, abs_zero] at va
  have fp := F64.mul_fin fa hT.1.1 (by rw [va, zero_mul, abs_zero]; positivity)
  have vp := F64.mul_val fp
  rw [va, zero_mul, F64.roundAt_of_onGrid F64.onGrid_zero] at vp
  have hcp := hc.1 _ fp (fun n hn => by
    rw [vp] at hn
    have b : (2 : ℝ) * n = -1 := by linarith only [hn]
    have b' : 2 * n = -1 := by exact_mod_cast b
    omega)
  rw [vp, mul_zero, Real.cos_zero] at hcp
  replace hcp : Fin64 _ ∧ val _ = Formats.BinaryInterchange.Model.roundAt F64.fmt 1 := hcp
  rw [F64.roundAt_of_onGrid F64.onGrid_one] at hcp
  have hq0 : ∀ C S, (quad 0#64 C S).1 = C := fun _ _ => rfl
  rw [← hq0 (c.run _) (s.run (F64.extF (ExecFloat.Binary.abs y) * F64.d64 T.cw))] at hcp
  rw [cis_eval, hr]
  exact hcp

theorem cis_spec {s c : Fn1D} (hs : Mathri.Pi.SinPiSpec64 s.run none)
    (hc : Mathri.Pi.CosPiSpec64 c.run none) {T : RedTab} {L : ℝ} (hT : T.OK (2 * L / Real.pi))
    {y : Binary32} (hy : F32.Fin32 y) :
    (Rel (cis s c T y).1 (Real.cos (F32.val y * L)) κ ∧
      1 / 2 ^ 159 ≤ |Real.cos (F32.val y * L)|) ∧
    (F32.val y ≠ 0 → Rel (cis s c T y).2 (Real.sin (F32.val y * L)) κ ∧
      1 / 2 ^ 159 ≤ |Real.sin (F32.val y * L)|) := by
  have hw : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits y % 2 ^ 31 := F32.ax_toNat y
  rw [cis_eval]
  by_cases h0 : F32.val y = 0
  · refine ⟨?_, fun h => absurd h0 h⟩
    have h := cis_one hs hc hT hy h0
    rw [cis_eval] at h
    rw [h0, zero_mul, Real.cos_zero]
    refine ⟨⟨h.1, ?_⟩, by norm_num⟩
    rw [h.2, sub_self, abs_zero]
    unfold κ; positivity
  · obtain ⟨p, k, hr, hOK⟩ : ∃ p k, redP T y = (p, k) ∧
        RedOK (2 * L / Real.pi) |F32.val y| p k.toNat := by
      by_cases hb : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffff#32).toNat <
          (0x3f000000#32).toNat
      · exact ⟨_, _, ite_eq_left (decide_eq_true hb), (hT.2 y hy).1 h0 (by rw [← hw]; exact hb)⟩
      · exact ⟨_, _, ite_eq_right (fun h' => hb (of_decide_eq_true h')), (hT.2 y hy).2 _ hw hb⟩
    rw [hr]
    obtain ⟨fp, j, hj, ⟨b0, b1⟩, b2, b3⟩ := hOK
    obtain ⟨rc, rs, lc, ls⟩ := trig_rest hs hc fp b0 b1 b2 b3
    have hk : k.toNat < 4 := by omega
    obtain ⟨q1, q2⟩ := quad_spec hk hj rc rs
    have ea : Real.pi * ((|F32.val y| * (2 * L / Real.pi) - j) / 2) + j * (Real.pi / 2) =
        |F32.val y| * L := by
      have := Real.pi_ne_zero
      field_simp; ring
    rw [ea] at q1 q2
    have la := le_abs_self (F32.val y)
    have key : |Real.cos (Real.pi * ((|F32.val y| * (2 * L / Real.pi) - j) / 2) +
          j * (Real.pi / 2))| ≥ 1 / 2 ^ 159 ∧
        |Real.sin (Real.pi * ((|F32.val y| * (2 * L / Real.pi) - j) / 2) +
          j * (Real.pi / 2))| ≥ 1 / 2 ^ 159 := quad_low hk hj lc ls
    rw [ea] at key
    have hsgn := F32.val_word_sign y hy
    have hn := isNegE_iff (.cons y .nil) (v# 0)
    by_cases hneg : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits y
    · have ey : F32.val y * L = -(|F32.val y| * L) := by
        rw [abs_of_nonpos (hsgn.2.1 hneg)]; ring
      rw [ey, Real.cos_neg, Real.sin_neg, abs_neg]
      refine ⟨⟨q1, key.1⟩, fun _ => ⟨?_, key.2⟩⟩
      have := q2.neg
      simp only [hn.2 hneg, ite_true]
      exact this
    · have ey : F32.val y * L = |F32.val y| * L := by
        rw [abs_of_nonneg (hsgn.1 (not_le.1 hneg))]
      rw [ey]
      refine ⟨⟨q1, key.1⟩, fun _ => ⟨?_, key.2⟩⟩
      have : ¬ (isNegE (v# 0)).eval (.cons y .nil) = true := fun h => hneg (hn.1 h)
      simp only [this]
      exact q2

end Mathri.Complex.Exp2
