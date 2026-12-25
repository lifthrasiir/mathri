/-
`cos(y·log B)` and `sin(y·log B)` in binary64 for every binary64 `y`, relatively within
`4.3·2^-53`: the reduction of `Mathri.Complex.Exp2.F64.Red`, then `sinpi` and `cospi`, correctly rounded,
at the rest `p` (at most a quarter of a half turn), and the quadrant. The sine is left out below
`|y| = 2^-90`, where the callers use `y·log B` itself.
-/
module

public import Mathri.Complex.Exp2.F64.Red
public import Mathri.Complex.Exp2.F32.Cis
public import Mathri.Complex.Word
public import Mathri.Pi.Spec
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Complex.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

/-! ## The program -/

/-- `win`, of the shift `v# 0`. -/
def winE {Γ : List Ty} (T : List (BitVec 64)) : Exp (.u64 :: Γ) (.tup [.u64, .u64, .u64]) :=
  let wd {Δ : List Ty} (r r' a b : Exp Δ .u64) : Exp Δ .u64 := .or (.shrv a r) (.shlv (.shl b 1) r')
  .note (.rem "Three words of the table from bit s on: word q = s/64 on, shifted right by r = s%64.") <|
  .let_ "q" (.trunc (.shr (v# 0) 6)) (.let_ "r" (.and (v# 1) (.word 63#64))
    (.let_ "rp" (.isub (.word 63#64) (v# 0))
    (.let_ "t0" (.table "" T (v# 2)) (.let_ "t1" (.table "" T (.iadd (v# 3) (.word 1#32)))
      (.let_ "t2" (.table "" T (.iadd (v# 4) (.word 2#32)))
      (.let_ "t3" (.table "" T (.iadd (v# 5) (.word 3#32)))
        (.tcons (wd (v# 5) (v# 4) (v# 3) (v# 2)) (.tcons (wd (v# 5) (v# 4) (v# 2) (v# 1))
          (.tcons (wd (v# 5) (v# 4) (v# 1) (v# 0)) .tnil)))))))))

/-- `prod`: `M = v# 3`, `w₀ = v# 2`, `w₁ = v# 1`, `w₂ = v# 0`. -/
def prodE {Γ : List Ty} : Exp (.u64 :: .u64 :: .u64 :: .u64 :: Γ) (.tup [.u64, .u64]) :=
  .note (.rem "The two words of M*(w0, w1, w2) that hold the quarter turns and the rest.") <|
  .let_ "h0" (.umulhi (v# 3) (v# 2)) (.let_ "a" (.iadd (.imul (v# 4) (v# 2)) (v# 0))
    (.tcons (.iadd (.iadd (.imul (v# 5) (v# 2)) (.umulhi (v# 5) (v# 3)))
      (.ite (.ult (v# 0) (v# 1)) (.word 1#64) (.word 0#64))) (.tcons (v# 0) .tnil)))

/-- `restP` and the quadrant, from `X = v# 0` and `A = v# 1` (the low word of `prod`). -/
def restE {Γ : List Ty} : Exp (.u64 :: .u64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "The rest, at most 1/4 half turn, from X*2^-63 + A*2^-127; k is the top two bits of X.") <|
  .tcons (.add64
    (.mul64 (.cvt64 (.iadd (.isub (.and (v# 0) (.word 0x3fffffffffffffff#64))
      (.word 0x2000000000000000#64)) (.shr (v# 1) 63))) (.f64 wM63))
    (.mul64 (.cvt64 (v# 1)) (.f64 wM127))) (.tcons (.shr (v# 0) 62) .tnil)

/-- `redE64` from `1/4` up, from `ax = v# 0`. -/
def bigE64 (T : List (BitVec 64)) : Exp [.u64, .f64] (.tup [.f64, .u64]) :=
  .note (.rem "|y|*g from the significand M and the words of g that matter at its exponent.") <|
  .let_ "shift" (.isub (.word 2046#64) (.shr (v# 0) 52))
    (.let_ "M" (.iadd (.and (v# 1) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
      (.unpack (names := ["w0", "w1", "w2"]) (.let_ "wshift" (v# 1) (winE T))
        (.unpack (names := ["hi", "A"]) prodE
        -- half a quarter turn added, so that the top two bits of `X` round to the nearest `k`
        (.let_ "X" (.iadd (v# 1) (.word 0x2000000000000000#64)) restE))))

/-- The rest and the quadrant of `|y|·log B`, `y = v# 0`. -/
def redE64 (D : RedTab64) : Exp [.f64] (.tup [.f64, .u64]) :=
  .let_ "ax" (mag64 (v# 0))
    (.ite (.ult (v# 0) (.word 0x3fd0000000000000#64))
      (.note (.rem "Below 1/4 the rest is |y|*g itself, in quadrant 0.") <|
        .tcons (.mul64 (.ofBits64 (v# 0)) (.f64 D.cw)) (.tcons (.word 0#64) .tnil))
      (bigE64 D.T))

/-- The parts from `k = v# 0`, `p = v# 1`, `y = v# 2`. -/
def outE64 (s c : Fn1D) : Exp [.u64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "c" (call1 c (v# 1)) (.let_ "s" (call1 s (v# 2))
    (.let_ "even" (.eq (.and (v# 2) (.word 1#64)) (.word 0#64))
      (.note (.rem "The quadrant k exchanges cosine and sine where it is odd, and sets the signs.") <|
      .let_ "a" (.ite (v# 0) (v# 2) (v# 1)) (.let_ "b" (.ite (v# 1) (v# 2) (v# 3))
        (pairE
          (.ite (.eq (.and (.iadd (v# 5) (.word 1#64)) (.word 2#64)) (.word 0#64)) (v# 1)
            (.neg64 (v# 1)))
          (.note (.rem "The sine is odd in y; the reduction was of |y|.") <|
          .let_ "sn" (.ite (.eq (.and (v# 5) (.word 2#64)) (.word 0#64)) (v# 0) (.neg64 (v# 0)))
            (.ite (isNeg64E (v# 8)) (.neg64 (v# 0)) (v# 0))))))))

/-- `(cos(y·log B), sin(y·log B))`, `y = v# 0`. -/
def cisBody64 (s c : Fn1D) (D : RedTab64) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "|y|*g = k/2 + p half turns, g = 2 log(B)/pi; then cospi and sinpi of p.") <|
  .unpack (names := ["p", "k"]) (redE64 D) (outE64 s c)

/-! ## What it computes -/

def cis64 (s c : Fn1D) (D : RedTab64) (y : Binary64) : Binary64 × Binary64 :=
  (((cisBody64 s c D).eval (.cons y .nil)).1, ((cisBody64 s c D).eval (.cons y .nil)).2.1)

/-- The word of `|y|`. -/
abbrev axW (y : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64

private theorem winE_eval {Γ : List Ty} (T : List (BitVec 64)) (s : BitVec 64) (ρ : Env Γ) :
    (winE T).eval (.cons (t := .u64) s ρ) = ((win T s).1, (win T s).2.1, (win T s).2.2, ()) := by rfl

private theorem prodE_eval {Γ : List Ty} (M w0 w1 w2 : BitVec 64) (ρ : Env Γ) :
    prodE.eval (.cons (t := .u64) w2 (.cons (t := .u64) w1 (.cons (t := .u64) w0
      (.cons (t := .u64) M ρ)))) = ((prod M w0 w1 w2).1, (prod M w0 w1 w2).2, ()) := by rfl

private theorem restE_eval {Γ : List Ty} (X A : BitVec 64) (ρ : Env Γ) :
    restE.eval (.cons (t := .u64) X (.cons (t := .u64) A ρ)) = (restP X A, X >>> 62, ()) := by rfl

private theorem bigE64_eval (T : List (BitVec 64)) (ax : BitVec 64) (y : Binary64) :
    (bigE64 T).eval (.cons (t := .u64) ax (.cons (t := .f64) y .nil)) =
      (let w := win T (2046#64 - ax >>> 52)
       let P := prod ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) w.1 w.2.1 w.2.2
       (restP (P.1 + 0x2000000000000000#64) P.2, (P.1 + 0x2000000000000000#64) >>> 62, ())) := by
  dsimp only
  let ρ : Env [.u64, .u64, .u64, .f64] :=
    .cons (t := .u64) ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64)
      (.cons (t := .u64) (2046#64 - ax >>> 52) (.cons (t := .u64) ax (.cons (t := .f64) y .nil)))
  have h1 : (bigE64 T).eval (.cons (t := .u64) ax (.cons (t := .f64) y .nil)) =
      (Exp.unpack prodE (.let_ "X" (.iadd (v# 1) (.word 0x2000000000000000#64)) restE)).eval
        (Env.pushT ((winE T).eval (.cons (t := .u64) (2046#64 - ax >>> 52) ρ)) ρ) := by rfl
  rw [h1, winE_eval]
  generalize win T (2046#64 - ax >>> 52) = w
  have h2 : (Exp.unpack prodE (.let_ "X" (.iadd (v# 1) (.word 0x2000000000000000#64)) restE)).eval
        (Env.pushT (ts := [.u64, .u64, .u64]) (w.1, w.2.1, w.2.2, ()) ρ) =
      (Exp.let_ "X" (.iadd (v# 1) (.word 0x2000000000000000#64)) restE).eval
        (Env.pushT (ts := [.u64, .u64]) (prodE.eval (.cons (t := .u64) w.2.2 (.cons (t := .u64) w.2.1
          (.cons (t := .u64) w.1 ρ)))) (.cons (t := .u64) w.2.2 (.cons (t := .u64) w.2.1
          (.cons (t := .u64) w.1 ρ)))) := by rfl
  rw [h2, prodE_eval]
  generalize prod _ w.1 w.2.1 w.2.2 = P
  have h3 : ∀ σ : Env [.u64, .u64, .u64, .u64, .u64, .u64, .f64],
      (Exp.let_ "X" (.iadd (v# 1) (.word 0x2000000000000000#64)) restE).eval
        (Env.pushT (ts := [.u64, .u64]) (P.1, P.2, ()) σ) =
      restE.eval (.cons (t := .u64) (P.1 + 0x2000000000000000#64) (.cons (t := .u64) P.2
        (.cons (t := .u64) P.1 σ))) := fun _ => by rfl
  rw [h3, restE_eval]

private theorem redE64_eval (D : RedTab64) (y : Binary64) :
    (redE64 D).eval (.cons y .nil) = ((redP64 D (axW y)).1, (redP64 D (axW y)).2, ()) := by
  unfold redP64
  by_cases h : (axW y).toNat < (0x3fd0000000000000#64).toNat
  · rw [ite_eq_left (decide_eq_true h)]
    exact ite_eq_left (decide_eq_true h)
  · rw [ite_eq_right (fun h' => h (of_decide_eq_true h'))]
    exact (ite_eq_right (fun h' => h (of_decide_eq_true h'))).trans (bigE64_eval D.T (axW y) y)

private theorem outE64_eval (s c : Fn1D) (k : BitVec 64) (p y : Binary64) :
    (outE64 s c).eval (.cons (t := .u64) k (.cons (t := .f64) p (.cons (t := .f64) y .nil))) =
      ((quad k (c.run p) (s.run p)).1,
        (if (isNeg64E (v# 0)).eval (.cons y .nil) = true then -(quad k (c.run p) (s.run p)).2
          else (quad k (c.run p) (s.run p)).2), ()) := by rfl

theorem cis64_eval (s c : Fn1D) (D : RedTab64) (y : Binary64) :
    cis64 s c D y =
      ((quad (redP64 D (axW y)).2 (c.run (redP64 D (axW y)).1) (s.run (redP64 D (axW y)).1)).1,
        if (isNeg64E (v# 0)).eval (.cons y .nil) = true then
          -(quad (redP64 D (axW y)).2 (c.run (redP64 D (axW y)).1) (s.run (redP64 D (axW y)).1)).2
        else
          (quad (redP64 D (axW y)).2 (c.run (redP64 D (axW y)).1) (s.run (redP64 D (axW y)).1)).2) := by
  have h : (cisBody64 s c D).eval (.cons y .nil) = (outE64 s c).eval
    (Env.pushT ((redE64 D).eval (.cons y .nil)) (.cons y .nil)) := rfl
  rw [redE64_eval] at h
  generalize redP64 D (axW y) = r at h ⊢
  have h2 := h.trans (outE64_eval s c r.2 r.1 y)
  unfold cis64
  rw [h2]

/-! ## The rest -/

/-- The relative error of both parts. -/
noncomputable def κ64 : ℝ := 43 / 10 * u

private theorem cos_rest {c : Fn1D} (hc : Mathri.Pi.CosPiSpec64 c.run none) {p : Binary64} {ρ : ℝ}
    (fp : Fin64 p) (h1 : |ρ| ≤ 251 / 1000) (h3 : |val p - ρ| ≤ 51 / 100 * u) :
    Rel (c.run p) (Real.cos (Real.pi * ρ)) κ64 ∧ 1 / 2 ^ 159 ≤ |Real.cos (Real.pi * ρ)| := by
  have hu : u = 1 / 9007199254740992 := by unfold u; norm_num
  rw [hu] at h3
  have a1 := abs_sub_abs_le_abs_sub (val p) ρ
  have hp1 : |val p| < 1 / 2 := by linarith only [a1, h3, h1]
  have cl := cos_low (h1.trans (by norm_num))
  have cl0 : 498 / 1000 ≤ |Real.cos (Real.pi * ρ)| := by
    refine le_trans ?_ (le_abs_self _); linarith only [cl, h1]
  have nh : ∀ n : ℤ, val p ≠ n + 1 / 2 := fun n hn => by
    rw [hn, abs_lt] at hp1
    have b1 : (-1 : ℝ) < n := by linarith only [hp1.1]
    have b2 : (n : ℝ) < 0 := by linarith only [hp1.2]
    have b1' : -1 < n := by exact_mod_cast b1
    have b2' : n < 0 := by exact_mod_cast b2
    omega
  have zc := Real.abs_cos_sub_cos_le (Real.pi * val p) (Real.pi * ρ)
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at zc
  have hdρ : Real.pi * |val p - ρ| ≤ 3.1416 * |val p - ρ| :=
    mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (abs_nonneg _)
  refine ⟨Rel.of_op (k := 323 / 100 * u) (by rw [hu]; norm_num) ?_ (.inr (nml_of ?_ ?_))
      (fun _ => hc.1 p fp nh) (by unfold κ64; rw [hu]; norm_num), le_trans (by norm_num) cl0⟩
  · rw [hu]; linarith only [zc, hdρ, h3, cl0]
  · exact le_trans (by norm_num) cl0
  · exact (Real.abs_cos_le_one _).trans (by norm_num)

private theorem sin_rest {s : Fn1D} (hs : Mathri.Pi.SinPiSpec64 s.run none) {p : Binary64} {ρ : ℝ}
    (fp : Fin64 p) (h0 : 1 / 2 ^ 160 ≤ |ρ|) (h1 : |ρ| ≤ 251 / 1000)
    (h2 : |val p - ρ| ≤ 201 / 100 * u * |ρ|) :
    Rel (s.run p) (Real.sin (Real.pi * ρ)) κ64 ∧ 1 / 2 ^ 159 ≤ |Real.sin (Real.pi * ρ)| := by
  have hu : u = 1 / 9007199254740992 := by unfold u; norm_num
  rw [hu] at h2
  have hρ0 : 0 < |ρ| := lt_of_lt_of_le (by positivity) h0
  have a1 := abs_sub_abs_le_abs_sub (val p) ρ
  have a2 := abs_sub_abs_le_abs_sub ρ (val p)
  rw [abs_sub_comm] at a2
  have hp1 : |val p| < 1 / 2 := by linarith only [a1, h2, h1]
  have hp0 : 0 < |val p| := by linarith only [a2, h2, hρ0]
  have sl := sin_low (h1.trans (by norm_num))
  have ni : ∀ n : ℤ, val p ≠ n := fun n hn => by
    rw [hn] at hp0 hp1
    have : n ≠ 0 := by rintro rfl; simp at hp0
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs this
    linarith only [this, hp1]
  have zs := Real.abs_sin_sub_sin_le (Real.pi * val p) (Real.pi * ρ)
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at zs
  have hdρ : Real.pi * |val p - ρ| ≤ 3.1416 * |val p - ρ| :=
    mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (abs_nonneg _)
  have l0 : 1 / 2 ^ 159 ≤ |Real.sin (Real.pi * ρ)| := by
    norm_num at h0 ⊢; linarith only [sl, h0]
  refine ⟨Rel.of_op (k := 317 / 100 * u) (by rw [hu]; norm_num) ?_ (.inr (nml_of ?_ ?_))
      (fun _ => hs.1 p fp ni) (by unfold κ64; rw [hu]; norm_num), l0⟩
  · rw [hu]; linarith only [zs, hdρ, h2, sl, hρ0]
  · exact le_trans (by norm_num) l0
  · exact (Real.abs_sin_le_one _).trans (by norm_num)

/-! ## The two parts -/

private theorem quad_zero {j : ℤ} (hj : j % 4 = 0) (θ : ℝ) :
    Real.cos (θ + j * (Real.pi / 2)) = Real.cos θ := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, j = 4 * q := ⟨j / 4, by omega⟩
  rw [show θ + ((4 * q : ℤ) : ℝ) * (Real.pi / 2) = θ + q * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

theorem cis64_spec {s c : Fn1D} (hs : Mathri.Pi.SinPiSpec64 s.run none)
    (hc : Mathri.Pi.CosPiSpec64 c.run none) {D : RedTab64} {L : ℝ} (hD : D.OK (2 * L / Real.pi))
    {y : Binary64} (hy : Fin64 y) :
    (Rel (cis64 s c D y).1 (Real.cos (val y * L)) κ64 ∧ 1 / 2 ^ 159 ≤ |Real.cos (val y * L)|) ∧
      (1 / 2 ^ 90 ≤ |val y| → Rel (cis64 s c D y).2 (Real.sin (val y * L)) κ64 ∧
        1 / 2 ^ 159 ≤ |Real.sin (val y * L)|) := by
  have hw : (axW y).toNat = ExecFloat.Binary.toNatBits y % 2 ^ 63 := F64.word64_abs_toNat y
  obtain ⟨⟨fp, j, hj, b1, b2, b3⟩, b4⟩ := red64_spec hD hy hw
  rw [cis64_eval]
  generalize redP64 D (axW y) = r at *
  obtain ⟨p, k⟩ := r
  simp only [] at fp hj b1 b2 b3 b4 ⊢
  have hk : k.toNat < 4 := by clear hw; omega
  obtain ⟨rc, lc⟩ := cos_rest hc fp b1 b2
  have ea : Real.pi * ((|val y| * (2 * L / Real.pi) - j) / 2) + j * (Real.pi / 2) = |val y| * L := by
    have := Real.pi_ne_zero
    field_simp; ring
  have hsgn := F64.val_word_sign y hy
  have hn := isNeg64E_iff (.cons y .nil) (v# 0)
  generalize (|val y| * (2 * L / Real.pi) - j) / 2 = ρ at *
  -- the parts for `|y|`
  have habs : (Rel (quad k (c.run p) (s.run p)).1 (Real.cos (|val y| * L)) κ64 ∧
      1 / 2 ^ 159 ≤ |Real.cos (|val y| * L)|) ∧
      (1 / 2 ^ 90 ≤ |val y| → Rel (quad k (c.run p) (s.run p)).2 (Real.sin (|val y| * L)) κ64 ∧
        1 / 2 ^ 159 ≤ |Real.sin (|val y| * L)|) := by
    rw [← ea]
    by_cases h : 1 / 2 ^ 90 ≤ |val y|
    · have q := sin_rest hs fp (b3 h).1 b1 (b3 h).2
      have q1 := quad_spec hk hj rc q.1
      have q2 := quad_low hk hj lc q.2
      exact ⟨⟨q1.1, q2.1⟩, fun _ => ⟨q1.2, q2.2⟩⟩
    · obtain rfl := b4 h
      rw [quad_zero hj]
      exact ⟨⟨rc, lc⟩, fun h' => absurd h' h⟩
  by_cases hneg : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits y
  · have ey : val y * L = -(|val y| * L) := by
      rw [abs_of_nonpos (hsgn.2.1 hneg)]; ring
    rw [ey, Real.cos_neg, Real.sin_neg, abs_neg, ite_eq_left (hn.2 hneg)]
    exact ⟨habs.1, fun h => ⟨(habs.2 h).1.neg, (habs.2 h).2⟩⟩
  · have ey : val y * L = |val y| * L := by
      rw [abs_of_nonneg (hsgn.1 (not_le.1 hneg))]
    rw [ey, ite_eq_right (fun h => hneg (hn.1 h))]
    exact habs

/-- The cosine at `y = ±0` is 1. -/
theorem cis64_one {s c : Fn1D} (hc : Mathri.Pi.CosPiSpec64 c.run none) {D : RedTab64}
    (hD : Fin64 (F64.d64 D.cw)) {y : Binary64} (hy : Fin64 y) (h0 : val y = 0) :
    Fin64 (cis64 s c D y).1 ∧ val (cis64 s c D y).1 = 1 := by
  have hw : (axW y).toNat = ExecFloat.Binary.toNatBits y % 2 ^ 63 := F64.word64_abs_toNat y
  have hz : axW y = 0#64 := BitVec.eq_of_toNat_eq (by rw [hw, F64.sp64_zero hy h0]; rfl)
  have hr : redP64 D 0#64 = (F64.d64 F64.wZero64 * F64.d64 D.cw, 0#64) := rfl
  rw [cis64_eval, hz, hr]
  obtain ⟨fz, vz⟩ := F64.sp64_zero64
  have fp := F64.mul_fin fz hD (by rw [vz, zero_mul, abs_zero]; positivity)
  have vp := F64.mul_val fp
  rw [vz, zero_mul, F64.roundAt_of_onGrid F64.onGrid_zero] at vp
  have hcp := hc.1 _ fp (fun n hn => by
    rw [vp] at hn
    have b : (2 : ℝ) * n = -1 := by linarith only [hn]
    have b' : 2 * n = -1 := by exact_mod_cast b
    omega)
  rw [vp, mul_zero, Real.cos_zero] at hcp
  replace hcp : Fin64 _ ∧ val _ = Formats.BinaryInterchange.Model.roundAt F64.fmt 1 := hcp
  rw [F64.roundAt_of_onGrid F64.onGrid_one] at hcp
  have hq0 : ∀ C S, (quad 0#64 C S).1 = C := fun _ _ => rfl
  simp only [hq0]
  exact hcp

end Mathri.Complex.Exp2
