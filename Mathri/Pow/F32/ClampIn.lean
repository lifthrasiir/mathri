/-
The certified interval versions of the binary32 `pow`, `powr` and `pown`: a kernel that runs the same operations on
every common argument, in front of a whole certified program, called cold (`Mathri.Pow.F64.front2`), with FMA or
without (`nf`).

`t = y·log2|x|` is clamped to `[-154.6875, 154.6875]` and the exponential of `Mathri.Pow.F32.FastEnds` runs on every
input (`encIR`). The ends are the binary32 neighbours of `2^t` cut to `[2^-149, largest finite]`
(`Mathri.Pow.F32.cutSat`), so that they are right for an overflow and an underflow too; the flag is not `0` where the result may be subnormal and
next to a binary32 (`encC_spec`). Arguments of every
magnitude mix tiny, common and huge `t`, which no branch predictor can tell.

`pownfIn` runs on `|x|` and gives the ends the sign of `x^n` (`signK`). It answers `n = 0` and `n = 1`, where `x^n` is a
binary32 and the test of the neighbours fails: `1` at both ends before the kernel, for a positive normal `x`, and `x`
at both ends by a select after it (`exact1K`).
-/
module

public import Mathri.Pow.F32.FastFns
public import Mathri.Pow.F32.ClampFns
public import Mathri.Pow.F32.ClampCR
public import Mathri.Pow.F32.Sat
import Mathri.Pow.F32.FastEndsSpec
import Mathri.Pow.F32.CR.Fma.FastExp
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.CR.Fma.FastRedN
import Mathri.Pow.F32.Shell
import Mathri.F32.EndsX
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Neg
import Mathri.F64.Cvt
import Mathri.Pow.F64.CR.SpecN

@[expose] public section

namespace Mathri.Pow.F32.Clamp

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F32.Fast
open Mathri.F32 (wordOf)
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64 (front2 front2_eval maIR maIR_eval)
open Mathri.Pow.F64.Lite (Poly)
open Mathri.Pow.F32.Fast.FRed (tC tC_ok)

set_option exponentiation.threshold 2000

/-! ## The kernel -/

/-- `154.6875` and `-154.6875`, where the exponential passes the test of the neighbours. -/
def wPi : Nat := 0x4063560000000000
def wMi : Nat := 0xc063560000000000

/-- `t` clamped to `[-154.6875, 154.6875]`. -/
def clampI (t : Binary64) : Binary64 :=
  let th := if decide (t < d64 wPi) then t else d64 wPi
  if decide (th < d64 wMi) then d64 wMi else th

/-- The ends and the flag from `E` and `tc`, that `t` clamped. -/
def encV (e t tc : Binary64) : Binary32 × Binary32 × BitVec 64 × Unit :=
  let z := nbr (wNear e t)
  (if decide (z.1 < fMax) then z.1 else fMax, if decide (z.2.1 < fMin) then fMin else z.2.1,
    z.2.2.1 ||| (if rng loS szW tc = true then 1#64 else 0#64), ())

/-- The kernel on `[kt, w, y, …]`. -/
def encIR (nf : Bool) (E : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f32, .f32, .u64]) :=
  -- w2: [kt, w, y]; t: [w2, kt, w, y]
  .note (.rem "t = y*(kt + log2(1 + w)) = y*log2|x|") <|
  .let_ "w2" (.mul64 (v# 1) (v# 1))
  (.let_ "t" (.mul64 (v# 3) (maIR nf (v# 0) ((tC nf).QIR (v# 2) (v# 0))
    (maIR nf (v# 2) (.f64 Mathri.Pow.F64.Fs.wC1h) (v# 1))))
  -- th: [t, …]; tc: [th, t, …]; v: [tc, th, t, …]; n: [v, tc, …]
  (.note (.rem "tc: t clamped to [-154.6875, 154.6875], so that the exponential runs on every argument; v holds tc") <|
   .note (.rem "rounded to a multiple of 2^-7") <|
  .let_ "th" (.ite (.lt64 (v# 0) (.f64 wPi)) (v# 0) (.f64 wPi))
  (.let_ "tc" (.ite (.lt64 (v# 0) (.f64 wMi)) (.f64 wMi) (v# 0))
  (.let_ "v" (.add64 (v# 0) (.f64 wS))
  (.let_ "n" (.bits64 (v# 0))
  -- [E, T, r, n, v, tc, th, t, …]
  (expIR nf (tC nf) E
    (.note (.rem "e: the word of E, or for a tiny t one between 1 and its neighbour on the side of t") <|
    .let_ "at" (.ofBits64 (.and (.bits64 (v# 7)) (.word 0x7fffffffffffffff#64)))
    (.let_ "e1" (.ite (.lt64 (v# 8) (.f64 0)) (.word 0x3feffffff0000000#64) (.word 0x3ff0000010000000#64))
    (.let_ "e0" (.bits64 (v# 2))
    -- [e0, e1, at, E, T, r, n, v, tc, th, t, …]
    (.let_ "e" (.ite (.lt64 (v# 2) (.f64 0x3e10000000000000)) (v# 1) (v# 0))
    (.unpack (names := ["lo0", "hi0", "flag0"]) nbrIR
    -- [flag0, hi0, lo0, e, e0, e1, at, E, T, r, n, v, tc, th, t, …]
    (.note (.rem "An overflow or an underflow cuts the ends to [2^-149, largest finite]; sub is 1 where") <|
     .note (.rem "the result may be subnormal (-151.5 <= t < -125).") <|
    .let_ "fmin" (.f32 1)
    (.let_ "sub" (.ite (.ult (.isub (v# 11) (.word loS)) (.word szW)) (.word 1#64) (.word 0#64))
    -- [sub, fmin, flag0, hi0, lo0, e, e0, e1, at, E, T, r, n, …]
    (.tcons (.ite (.lt (v# 4) (.f32 0x7f7fffff)) (v# 4) (.f32 0x7f7fffff))
      (.tcons (.ite (.lt (v# 3) (v# 1)) (v# 1) (v# 3)) (.tcons (.or (v# 2) (v# 0)) .tnil))))))))))))))))

/-- The `t` of the kernel before the clamp. -/
def tIn (nf : Bool) (y w kt : Binary64) : Binary64 := y * kL nf (tC nf) w kt

set_option maxRecDepth 20000 in
theorem encIR_eval (nf : Bool) (E : List (BitVec 64)) {Γ : List Ty} (y w kt : Binary64) (ρ : Env Γ) :
    (encIR nf E).evalP P0 (.cons kt (.cons w (.cons y ρ))) =
      encV (fkEP (tC nf).P E (clampI (tIn nf y w kt)) nf) (tIn nf y w kt) (clampI (tIn nf y w kt)) := by
  unfold encIR expIR
  simp only [Exp.evalP, Env.get, (tC nf).evQ, (tC nf).evP, maIR_eval, nbrIR_eval, Env.pushT, List.reverseAux]
  rfl

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (d64 w) ∧ val (d64 w) = q := of_decodes h

/-- What the clamp gives. -/
theorem clampI_spec {t : Binary64} (ft : Fin64 t) :
    Fin64 (clampI t) ∧ -155 ≤ val (clampI t) ∧ val (clampI t) ≤ 155 ∧
      (-154 ≤ val t → val t < 154 → clampI t = t) ∧ (val t ≤ -152 → val (clampI t) ≤ -152) ∧
      (1285 / 10 ≤ val t → 1285 / 10 ≤ val (clampI t)) := by
  have hP : Fin64 (d64 wPi) ∧ 154 ≤ val (d64 wPi) ∧ val (d64 wPi) ≤ 155 := by
    have := cst (w := wPi) (q := 2475 / 16) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num, by rw [this.2]; norm_num⟩
  have hM : Fin64 (d64 wMi) ∧ -155 ≤ val (d64 wMi) ∧ val (d64 wMi) ≤ -154 := by
    have := cst (w := wMi) (q := -2475 / 16) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num, by rw [this.2]; norm_num⟩
  obtain ⟨fP, p1, p2⟩ := hP
  obtain ⟨fM, m1, m2⟩ := hM
  unfold clampI
  generalize d64 wPi = P at *
  generalize d64 wMi = M at *
  have q1 : decide (t < P) = true ↔ val t < val P := by rw [decide_eq_true_iff, lt_iff ft fP]
  have q2 : decide (t < M) = true ↔ val t < val M := by rw [decide_eq_true_iff, lt_iff ft fM]
  have q3 : ¬ decide (P < M) = true := by
    rw [decide_eq_true_iff, lt_iff fP fM]; exact not_lt.2 (by linarith only [p1, m2])
  by_cases a : val t < val P
  · rw [ite_eq_left (q1.2 a)]
    by_cases b : val t < val M
    · rw [ite_eq_left (q2.2 b)]
      exact ⟨fM, m1, by linarith only [m2], fun c _ => absurd c (not_le.2 (b.trans_le m2)),
        fun _ => by linarith only [m2], fun c => absurd c (not_le.2 (by linarith only [b, m2]))⟩
    · rw [ite_eq_right (mt q2.1 b)]
      exact ⟨ft, m1.trans (not_lt.1 b), a.le.trans p2, fun _ _ => rfl, id, id⟩
  · rw [ite_eq_right (mt q1.1 a), ite_eq_right q3]
    have a := not_lt.1 a
    exact ⟨fP, by linarith only [p1], p2, fun _ c => absurd c (not_lt.2 (p1.trans a)),
      fun c => absurd c (not_le.2 (by linarith only [a, p1])), fun _ => by linarith only [p1]⟩

private theorem two_half {X : ℝ} {k : ℤ} (h : (k : ℝ) + 1 / 2 ≤ X) :
    (2 : ℝ) ^ k * (14 / 10) ≤ (2 : ℝ) ^ X := by
  refine le_trans ?_ (Mathri.Real.two_rpow_le h)
  rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]
  refine mul_le_mul_of_nonneg_left ?_ (two_zpow_pos _).le
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by norm_num)

set_option maxRecDepth 8000 in
/-- **The ends** where the flag is `0`. -/
theorem encV_spec {T : List (BitVec 64)} (hT : p0TabOK T = true) (nf : Bool) {X Y L g : ℝ}
    {t : Binary64} (ft : Fin64 t) (hX : |X - Y * L| ≤ 1 / 2 ^ 51 * |Y * L|)
    (ht : TOK X Y L (115 / 100 / 2 ^ 46 + 1 / 2 ^ 60) (val t) g)
    (h : (encV (fkEP (tC nf).P (fkExp T) (clampI t) nf) t (clampI t)).2.2.1 = 0#64) :
    F32.EnclX (encV (fkEP (tC nf).P (fkExp T) (clampI t) nf) t (clampI t)).1
      (encV (fkEP (tC nf).P (fkExp T) (clampI t) nf) t (clampI t)).2.1 ((2 : ℝ) ^ X) := by
  obtain ⟨fc, c1, c2, cid, clo, chi⟩ := clampI_spec ft
  have k4 : 652 / 1000 / 2 ^ 40 ≤ (1 / 2 ^ 17 : ℝ) := by norm_num
  by_cases tiny : decide ((ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&&
      0x7fffffffffffffff#64).toNat : Binary64) < d64 0x3e10000000000000) = true
  · -- next to `1`: the cut changes nothing
    have ht30 : |val t| < 1 / 2 ^ 30 := by
      have c := cst (w := 0x3e10000000000000) (q := 1 / 2 ^ 30) (by decide +kernel)
      obtain ⟨va, fa⟩ := abs_t ft
      have := (lt_iff fa c.1).1 (of_decide_eq_true tiny)
      rw [va, c.2] at this
      exact this.trans_le (by norm_num)
    obtain ⟨t1, t2⟩ := abs_lt.1 ht30
    have e : clampI t = t := cid (by linarith only [t1]) (by linarith only [t2])
    rw [e] at h ⊢
    have hr : rng loN szN t = true := decide_eq_true (range_of ft (a := -16127) (by norm_num) (by decide) (by decide)
      (by push_cast; linarith only [t1]) (by rw [show szN.toNat = 32383 from rfl]; push_cast; linarith only [t2]))
    obtain ⟨fe, b1, b2, err⟩ := fkN_spec hT nf (tC_ok nf) (by positivity) (by norm_num) (by positivity) k4
      (ρ := 1 / 2 ^ 38) (by norm_num) ft hX ht hr
    have H := endIN_spec ft ht.hX ht.t0 ⟨fe, b1, b2, err⟩ (BitVec.or_eq_zero_iff.1 h).1
    unfold encV
    generalize fkEP (tC nf).P (fkExp T) t nf = E at H ⊢
    unfold wNear at H ⊢
    rw [ite_eq_left tiny] at H ⊢
    by_cases s : decide (t < d64 0) = true
    · rw [ite_eq_left s] at H ⊢
      have q : ∀ z : BitVec 64, z = 0x3feffffff0000000#64 →
          (if decide ((nbr z).1 < fMax) then (nbr z).1 else fMax) = (nbr z).1 ∧
            (if decide ((nbr z).2.1 < fMin) then fMin else (nbr z).2.1) = (nbr z).2.1 := by
        intro z hz; subst hz; decide +kernel
      obtain ⟨q1, q2⟩ := q _ rfl
      dsimp only; rw [q1, q2]; exact H
    · rw [ite_eq_right s] at H ⊢
      have q : ∀ z : BitVec 64, z = 0x3ff0000010000000#64 →
          (if decide ((nbr z).1 < fMax) then (nbr z).1 else fMax) = (nbr z).1 ∧
            (if decide ((nbr z).2.1 < fMin) then fMin else (nbr z).2.1) = (nbr z).2.1 := by
        intro z hz; subst hz; decide +kernel
      obtain ⟨q1, q2⟩ := q _ rfl
      dsimp only; rw [q1, q2]; exact H
  obtain ⟨g1, g2⟩ := BitVec.or_eq_zero_iff.1 h
  have nw : ¬ rng loS szW (clampI t) = true := fun c => by rw [ite_eq_left c] at g2; exact absurd g2 (by decide)
  clear h g2
  dsimp only [wNear] at g1
  rw [ite_eq_right tiny] at g1
  have ends : ∀ e, (encV e t (clampI t)).1 = (cutSat e).1 ∧ (encV e t (clampI t)).2.1 = (cutSat e).2 := by
    intro e
    unfold encV wNear
    rw [ite_eq_right tiny]
    exact ⟨rfl, rfl⟩
  rw [(ends _).1, (ends _).2]
  clear ends tiny
  obtain ⟨fe, e0, lo, hi⟩ := far_exp hT nf (tC_ok nf) k4 fc c1 c2
  have E1 : (2 : ℝ) ^ (-200 : ℤ) ≤ val (fkEP (tC nf).P (fkExp T) (clampI t) nf) := by
    have := Mathri.Real.two_rpow_le c1
    rw [show (-155 : ℝ) = ((-155 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int] at this
    refine le_trans (by norm_num) ((mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 9999 / 10000)).trans lo)
  have E2 : val (fkEP (tC nf).P (fkExp T) (clampI t) nf) ≤ 2 ^ (200 : ℤ) := by
    have := two_le (X := val (clampI t)) (k := 155) (by rw [show ((155 : ℤ) : ℝ) = 155 by norm_num]; exact c2)
    exact (hi.trans (mul_le_mul_of_nonneg_left this (by norm_num))).trans (by norm_num)
  have ok : F32.CutOK (fkEP (tC nf).P (fkExp T) (clampI t) nf) := by
    by_contra c
    exact absurd ((ite_eq_right (mt of_decide_eq_true c)).symm.trans g1) (by decide)
  clear g1
  by_cases h : rng loA szA t = true
  · have e : clampI t = t := by
      obtain ⟨r1, r2⟩ := range_to ft (a := -19584) (by norm_num) (by decide) (by decide) (of_decide_eq_true h)
      rw [show szA.toNat = 36096 from rfl] at r2
      push_cast at r1 r2
      exact cid (by linarith only [r1]) (by linarith only [r2])
    rw [e] at ok nw E1 E2 ⊢
    obtain ⟨-, -, err⟩ := fk_spec hT nf (tC_ok nf) (by positivity) (by norm_num) (by positivity) k4
      (ρ := 1 / 2 ^ 38) (by norm_num) ft hX ht h
    rw [e] at fe e0
    have nw' : ¬ (-19392 / 128 + 1 / 256 ≤ val t ∧ val t ≤ -16000 / 128 - 3 / 256) := fun g =>
      nw (decide_eq_true (range_of ft (a := -19392) (by norm_num) (by decide) (by decide)
        (by push_cast; exact g.1) (by rw [show szW.toNat = 3392 from rfl]; push_cast; linarith only [g.2])))
    have ab := abs_le.1 err
    rcases lt_or_ge (val t) (-19392 / 128 + 1 / 256) with low | low
    · have Xl : X ≤ -1514 / 10 := x_le ht.hX low.le (by norm_num) (by norm_num)
      have V2 : (2 : ℝ) ^ X ≤ 8 / 10 * (1 / 2 ^ 151) := by
        refine (Mathri.Real.two_rpow_le Xl).trans ?_
        rw [show (-1514 / 10 : ℝ) = ((-151 : ℤ) : ℝ) + (-(4 / 10) : ℝ) by norm_num, Mathri.Real.two_rpow_add,
          Mathri.Real.two_rpow_int, mul_comm, show (2 : ℝ) ^ (-151 : ℤ) = 1 / 2 ^ 151 by norm_num]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
        have : (8 / 10 : ℝ)⁻¹ ≤ 1 + 4 / 10 * (1 - 1 / 2 : ℝ) + 1 / 20 := by norm_num
        have p5 : ((2 : ℝ) ^ (4 / 10 : ℝ)) ^ 5 = 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra c
        have := pow_lt_pow_left₀ (not_le.1 c) (by positivity) (by norm_num : 5 ≠ 0)
        rw [p5] at this; norm_num at this
      rw [cutSat_low fe E1 (by linarith only [ab.2, V2, e0]) ok]
      exact low_in (by linarith only [Xl])
    · have high : -16000 / 128 - 3 / 256 < val t := by
        by_contra c
        exact nw' ⟨low, not_lt.1 c⟩
      have Xh : -1255 / 10 ≤ X := by
        have := (abs_le.1 ht.hX).1
        rcases le_or_gt 0 (val t) with s | s
        · rw [abs_of_nonneg s] at this; linarith only [this, s]
        · rw [abs_of_neg s] at this; linarith only [this, s, high]
      refine cutSat_spec fe ?_ E2 err ok
      have V1 := two_half (k := -126) (by push_cast; linarith only [Xh] : ((-126 : ℤ) : ℝ) + 1 / 2 ≤ X)
      have p := two_zpow_pos (-126)
      generalize (2 : ℝ) ^ (-126 : ℤ) = A at *
      linarith only [ab.1, V1, p]
  have h' : ¬ (-19584 / 128 + 1 / 256 ≤ val t ∧ val t ≤ 16512 / 128 - 3 / 256) := fun g =>
    h (decide_eq_true (range_of ft (a := -19584) (by norm_num) (by decide) (by decide)
      (by push_cast; exact g.1) (by rw [show szA.toNat = 36096 from rfl]; push_cast; linarith only [g.2])))
  rcases lt_or_ge (val t) 0 with g0 | g0
  · have g : val t ≤ -152 := by
      by_contra hc
      exact h' ⟨by linarith only [not_le.1 hc], by linarith only [g0]⟩
    have V : (2 : ℝ) ^ val (clampI t) ≤ 2 ^ (-152 : ℤ) :=
      two_le (by rw [show ((-152 : ℤ) : ℝ) = -152 by norm_num]; exact clo g)
    rw [cutSat_low fe E1 ((hi.trans (mul_le_mul_of_nonneg_left V (by norm_num))).trans (by norm_num)) ok]
    exact low_in (x_le ht.hX g (by norm_num) (by norm_num))
  · have g : 1285 / 10 ≤ val t := by
      by_contra hc
      exact h' ⟨by linarith only [g0], by linarith only [not_le.1 hc]⟩
    have V := two_half (k := 128) (by push_cast; linarith only [chi g] : ((128 : ℤ) : ℝ) + 1 / 2 ≤ val (clampI t))
    have B := two_zpow_pos 128
    rw [cutSat_high fe (by
      generalize (2 : ℝ) ^ (128 : ℤ) = A at *
      linarith only [lo, V, B]) E2 ok]
    exact high_in (x_ge ht.hX g (by norm_num) (by norm_num))

/-! ## Behind any reduction -/

/-- The reduction and the kernel: the binary32 neighbours of `2^X`, and a flag that is `0` where they are. -/
def encC {α : Ty} (R : FRed α) (E : List (BitVec 64)) (nf : Bool := false) :
    Exp [α, .f32] (.tup [.f32, .f32, .u64]) :=
  .unpack (names := ["y", "w", "kt"]) R.red (encIR nf E)

theorem encC_spec {α : Ty} {R : FRed α} {X : Binary32 → α.denote → ℝ} {T : List (BitVec 64)} {nf : Bool}
    (hR : R.OK X) (hT : p0TabOK T = true) {x : Binary32} {a : α.denote}
    (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((encC R (fkExp T) nf).evalP P0 (.cons a (.cons x .nil))).2.2.1 = 0#64) :
    F32.EnclX ((encC R (fkExp T) nf).evalP P0 (.cons a (.cons x .nil))).1
      ((encC R (fkExp T) nf).evalP P0 (.cons a (.cons x .nil))).2.1 ((2 : ℝ) ^ X x a) := by
  obtain ⟨L, H, fy, hy0, hy, hX⟩ := hR x a hg
  obtain ⟨ft, ht⟩ := t_spec nf (tC_ok nf) (by positivity) (by norm_num) H fy hy0 hy hX
  have e : (encC R (fkExp T) nf).evalP P0 (.cons a (.cons x .nil)) = _ := encIR_eval nf (fkExp T) _ _ _ _
  rw [e] at h ⊢
  exact encV_spec hT nf ft hX ht h

/-! ## `powf`: `|x|` -/

/-- The guard of `powfIn`: that of the correctly rounded `powf` (`powfGc`), `|x|` not `1` and `y` not `0`. -/
def powfGa : Exp [.f32, .f32] .bool :=
  .note (.rem "|x| normal, finite and not 1, y finite and not 0, and x > 0 or |y| >= 2^24, where y is an") <|
  .note (.rem "even integer and x^y = |x|^y") <|
  .let_ "ax" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ "ay" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ "lo" (.and (.isub (.word 0#32) (.shr (.bits (v# 3)) 31)) (.word 0x4b800000#32))
  -- [lo, ay, ax, y, x]
  (.eq (.or (.or (.ite (.ult (.isub (v# 2) (.word 0x00800000#32)) (.word 0x7f000000#32)) (.word 0#32) (.word 1#32))
      (.ite (.ult (.isub (v# 1) (v# 0)) (.isub (.word 0x7f800000#32) (v# 0))) (.word 0#32) (.word 1#32)))
    (.or (.ite (.eq (v# 2) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32))
      (.ite (.eq (v# 1) (.word 0#32)) (.word 1#32) (.word 0#32)))) (.word 0#32))))

private theorem abs_ne_one {x : Binary32} (fa : F32.Fin32 (ExecFloat.Binary.abs x))
    (b : wordOf x &&& 0x7fffffff#32 ≠ 0x3f800000#32) : F32.val (ExecFloat.Binary.abs x) ≠ 1 := fun e => b (by
  have := congrArg ExecFloat.Binary.toNatBits (eq_one fa e)
  rw [one_bits, F32.toNatBits_abs32] at this
  apply BitVec.eq_of_toNat_eq
  rw [F32.ax_toNat]; exact this)

private theorem bit_zero {c : Prop} [Decidable c] (h : (if c then 1#32 else 0#32) = 0#32) : ¬ c := fun g => by
  rw [ite_eq_left g] at h; exact absurd h (by decide)

theorem powfGa_dom {x y : Binary32} (h : powfGa.evalP P0 (.cons y (.cons x .nil)) = true) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ 2 ^ 23 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 255 * 2 ^ 23 ∧
      F32.val (ExecFloat.Binary.abs x) ≠ 1 ∧ F32.Fin32 y ∧ F32.val y ≠ 0 ∧
      (F32.val x < 0 → ∃ m : ℤ, F32.val y = 2 * m) := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 (of_decide_eq_true h)
  obtain ⟨h3, h4⟩ := BitVec.or_eq_zero_iff.1 h2
  obtain ⟨fx, x0, x1, x2, fy, ev⟩ := powfGc_dom (x := x) (y := y) (decide_eq_true h1)
  refine ⟨fx, x0, x1, x2, abs_ne_one (word_pos x1 x2).1 (mt decide_eq_true (bit_zero h3)), fy, fun e => ?_, ev⟩
  refine bit_zero h4 (decide_eq_true (BitVec.eq_of_toNat_eq ?_))
  change (wordOf y &&& 0x7fffffff#32).toNat = 0
  rw [F32.ax_toNat]
  by_contra c
  exact (F32.val_word_sign y fy).2.2.1 c e

/-- `y` as a binary64 and the logarithm of `|x|`. -/
def powfRedI (T : List (BitVec 64)) (nf : Bool) : FRed .f32 := ⟨powfGa, (powfRedA T nf).red⟩

variable {R Lh Ll E : List (BitVec 64)}

theorem powfRedI_ok {nf : Bool} (hL : l64TabOK R Lh Ll = true) :
    (powfRedI (fkTab R Lh Ll) nf).OK fun x y => F32.val y * Real.logb 2 (F32.val (ExecFloat.Binary.abs x)) := by
  intro x y h
  obtain ⟨-, -, x1, x2, x4, fy, y0, -⟩ := powfGa_dom h
  obtain ⟨fe, ve⟩ := ext_spec fy
  have e := powfRedA_eval (fkTab R Lh Ll) nf x y
  change (powfRedI (fkTab R Lh Ll) nf).red.evalP P0 (.cons y (.cons x .nil)) = _ at e
  rw [e]
  exact ⟨_, fkW_ok nf hL x1 x2 x4, fe, by rw [ve]; exact le_trans (by norm_num) (tiny_le fy y0),
    by rw [ve]; exact abs_le_128 fy, by rw [ve, sub_self, abs_zero]; positivity⟩

theorem powfRedI_X {x y : Binary32} (h : powfGa.evalP P0 (.cons y (.cons x .nil)) = true) :
    (2 : ℝ) ^ (F32.val y * Real.logb 2 (F32.val (ExecFloat.Binary.abs x))) = powR (F32.val x) (F32.val y) := by
  obtain ⟨fx, x0, x1, x2, -, -, -, ev⟩ := powfGa_dom h
  rw [two_X (word_pos x1 x2).2.1, F32.val_abs fx]
  rcases lt_or_gt_of_ne x0 with g | g
  · obtain ⟨m, hm⟩ := ev g
    have e : F32.val y = ((2 * m : ℤ) : ℝ) := by rw [hm]; push_cast; ring
    rw [e, powR_int, powR_int, (even_two_mul m).zpow_abs]
  · rw [abs_of_pos g]

/-! ## `pownf`: `|x|`, and the sign of `x^n` -/

/-- The guard of `pownfIn`: `|x|` normal and not `1`, `n ≠ 0`. -/
def pownfGa : Exp [.u64, .f32] .bool :=
  .eq (.or (.or (.ite (.ult (.isub (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x00800000#32))
      (.word 0x7f000000#32)) (.word 0#32) (.word 1#32))
    (.ite (.eq (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#32) (.word 0#32))) (.word 0#32)

theorem pownfGa_dom {x : Binary32} {n : BitVec 64} (h : pownfGa.evalP P0 (.cons n (.cons x .nil)) = true) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ 2 ^ 23 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 255 * 2 ^ 23 ∧
      F32.val (ExecFloat.Binary.abs x) ≠ 1 ∧ n ≠ 0#64 := by
  obtain ⟨h12, h3⟩ := BitVec.or_eq_zero_iff.1 (of_decide_eq_true h)
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h12
  have a : ((wordOf x &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat := by
    by_contra g
    exact absurd ((ite_eq_right (mt of_decide_eq_true g)).symm.trans h1) (by decide : (1#32 : BitVec 32) ≠ 0#32)
  have b : wordOf x &&& 0x7fffffff#32 ≠ 0x3f800000#32 := mt decide_eq_true (bit_zero h2)
  have c : n ≠ 0#64 := mt decide_eq_true (bit_zero h3)
  obtain ⟨fx, x0, x1, x2⟩ := abs_normal a
  exact ⟨fx, x0, x1, x2, abs_ne_one (word_pos x1 x2).1 b, c⟩

/-- `n` as a binary64 and the logarithm of `|x|`. -/
def pownfRedI (T : List (BitVec 64)) (nf : Bool) : FRed .u64 := ⟨pownfGa, (pownfRedA T nf).red⟩

theorem pownfRedI_ok {nf : Bool} (hL : l64TabOK R Lh Ll = true) :
    (pownfRedI (fkTab R Lh Ll) nf).OK fun x n => n.toInt * Real.logb 2 (F32.val (ExecFloat.Binary.abs x)) := by
  intro x n h
  obtain ⟨-, -, x1, x2, x4, h0⟩ := pownfGa_dom h
  obtain ⟨fy, ey, y0, by'⟩ := cvt64_near h0
  have e := pownfRedA_eval (fkTab R Lh Ll) nf x n
  change (pownfRedI (fkTab R Lh Ll) nf).red.evalP P0 (.cons n (.cons x .nil)) = _ at e
  rw [e]
  exact ⟨_, fkW_ok nf hL x1 x2 x4, fy, le_trans (by norm_num) y0, by'.trans (by norm_num), cvt_mul' ey _⟩

/-- The ends with the sign of `x^n`, on `[n, x]`: negated and swapped for a negative `x` and an odd `n`. -/
def signK (k : Exp [.u64, .f32] (.tup [.f32, .f32, .u64])) : Exp [.u64, .f32] (.tup [.f32, .f32, .u64]) :=
  .unpack (names := ["loa", "hia", "flaga"]) k
    (.note (.rem "x^n has the sign of x for an odd n: the ends negated and swapped") <|
    .let_ "sg" (.and (.bits (v# 4)) (.shl (.trunc (v# 3)) 31))
    -- [sg, flaga, hia, loa, n, x]
    (.let_ "nlo" (.ofBits (.xor (.bits (v# 2)) (.word 0x80000000#32)))
    (.let_ "nhi" (.ofBits (.xor (.bits (v# 4)) (.word 0x80000000#32)))
    (.tcons (.ite (.eq (v# 2) (.word 0#32)) (v# 5) (v# 1))
      (.tcons (.ite (.eq (v# 2) (.word 0#32)) (v# 4) (v# 0)) (.tcons (v# 3) .tnil))))))

theorem signK_eval (k : Exp [.u64, .f32] (.tup [.f32, .f32, .u64])) {x : Binary32} (fx : F32.Fin32 x)
    (x0 : F32.val x ≠ 0) (n : BitVec 64) :
    (signK k).evalP P0 (.cons n (.cons x .nil)) =
      let z := k.evalP P0 (.cons n (.cons x .nil))
      if F32.val x < 0 ∧ n.toInt % 2 = 1 then (-z.2.1, -z.1, z.2.2.1, ()) else (z.1, z.2.1, z.2.2.1, ()) := by
  have hs := sign_word fx x0 n
  unfold signK
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, F32.ofNatBits_xor_sign, decide_eq_true_eq]
  change (if wordOf x &&& (n.setWidth 32 <<< 31) = 0#32 then _ else _,
    if wordOf x &&& (n.setWidth 32 <<< 31) = 0#32 then _ else _, _, ()) = _
  rw [hs]
  by_cases c : F32.val x < 0 ∧ n.toInt % 2 = 1
  · rw [ite_eq_left c, ite_eq_left c, ite_eq_right (by decide), ite_eq_right (by decide)]
  · rw [ite_eq_right c, ite_eq_right c, ite_eq_left rfl, ite_eq_left rfl]

theorem signK_flag (k : Exp [.u64, .f32] (.tup [.f32, .f32, .u64])) {x : Binary32} (fx : F32.Fin32 x)
    (x0 : F32.val x ≠ 0) (n : BitVec 64) :
    ((signK k).evalP P0 (.cons n (.cons x .nil))).2.2.1 = (k.evalP P0 (.cons n (.cons x .nil))).2.2.1 := by
  rw [signK_eval k fx x0]
  dsimp only
  split_ifs <;> rfl

/-- The ends of `x^n` from those of `|x|^n`. -/
theorem signK_spec {k : Exp [.u64, .f32] (.tup [.f32, .f32, .u64])} {x : Binary32} (fx : F32.Fin32 x)
    (x0 : F32.val x ≠ 0) (n : BitVec 64)
    (h : F32.EnclX (k.evalP P0 (.cons n (.cons x .nil))).1 (k.evalP P0 (.cons n (.cons x .nil))).2.1
      (|F32.val x| ^ n.toInt)) :
    F32.EnclX ((signK k).evalP P0 (.cons n (.cons x .nil))).1 ((signK k).evalP P0 (.cons n (.cons x .nil))).2.1
      (F32.val x ^ n.toInt) := by
  rw [signK_eval k fx x0]
  dsimp only
  split_ifs with c
  · obtain ⟨g, o⟩ := c
    have ho : Odd n.toInt := Int.odd_iff.2 o
    have := F32.enclX_neg h
    rwa [abs_of_neg g, ho.neg_zpow, neg_neg] at this
  · have e : F32.val x ^ n.toInt = |F32.val x| ^ n.toInt := by
      rcases lt_or_gt_of_ne x0 with g | g
      · have he : Even n.toInt := Int.even_iff.2 (by
          have : ¬ n.toInt % 2 = 1 := fun o => c ⟨g, o⟩
          omega)
        rw [he.zpow_abs]
      · rw [abs_of_pos g]
    rw [e]; exact h

/-! ## The certified functions -/

private theorem one32 : F32.Fin32 (ExecFloat.Binary.ofNatBits pw32.one : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits pw32.one : Binary32) = 1 := by
  have := of_toRat32' (v := ExecFloat.Binary.ofNatBits pw32.one) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

variable (hL : l64TabOK R Lh Ll = true) (hE : p0TabOK E = true)

variable (name slowName thm : String)

private theorem powfGa_patch {x y : Binary32} (h : powfGa.evalP P0 (.cons y (.cons x .nil)) = true) (z : Binary32) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ F32.Fin32 y ∧ (F32.val x < 0 → IsInt (F32.val y)) ∧
      (F32.val y = 0 ∨ ExecFloat.Binary.toNatBits x = pw32.one → z = ExecFloat.Binary.ofNatBits pw32.one) := by
  obtain ⟨fx, x0, -, -, x1, fy, y0, ev⟩ := powfGa_dom h
  refine ⟨fx, x0, fy, fun g => ?_, fun g => (g.elim y0 fun c => x1 (abs_one_of_bits c)).elim⟩
  obtain ⟨m, hm⟩ := ev g
  exact ⟨2 * m, by rw [hm]; push_cast; ring⟩

def powfIn (C : CertifiedPowfIn) (nf : Bool := false) : CertifiedPowfIn where
  fn := ⟨name, front2 powfGa (encC (powfRedI (fkTab R Lh Ll) nf) (fkExp E) nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, Exp.evalP P0 (front2 powfGa (encC (powfRedI (fkTab R Lh Ll) nf) (fkExp E) nf) slowName C.fn.body)
        (.cons y (.cons x .nil)) = _ := fun x y => front2_eval powfGa slowName _ C.fn.body _
    obtain ⟨c1, c2, c3⟩ := C.sound
    refine ⟨fun x y hd => ?_, PowEnds.patchExact c2 nan_fin32 one_bits fun x y => ?_,
      PowEnds.patchExact c3 nan_fin32 one_bits fun x y => ?_⟩
    · unfold Fn2I.run Exp.eval
      simp only [e]
      split_ifs with h
      · have := encC_spec (nf := nf) (powfRedI_ok (nf := nf) hL) hE h.1 h.2
        rwa [powfRedI_X h.1] at this
      · exact c1 x y hd
    · unfold Fn2I.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr (powfGa_patch h.1 _)
      · exact .inl rfl
    · unfold Fn2I.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr (powfGa_patch h.1 _)
      · exact .inl rfl

def powrfIn (C : CertifiedPowrfIn) (nf : Bool := false) : CertifiedPowrfIn where
  fn := ⟨name, front2 powfG' (encC (powfRed (fkTab R Lh Ll) nf) (fkExp E) nf) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x y, Exp.evalP P0 (front2 powfG' (encC (powfRed (fkTab R Lh Ll) nf) (fkExp E) nf) slowName C.fn.body)
        (.cons y (.cons x .nil)) = _ := fun x y => front2_eval powfG' slowName _ C.fn.body _
    obtain ⟨c1, c2, c3⟩ := C.sound
    refine ⟨fun x y hd => ?_, powrEnds_patch c2 fun x y => ?_, powrEnds_patch c3 fun x y => ?_⟩
    · unfold Fn2I.run Exp.eval
      simp only [e]
      split_ifs with h
      · have := encC_spec (nf := nf) (powfRed_ok (nf := nf) hL) hE h.1 h.2
        rwa [two_X (powfG'_ends h.1).2.1] at this
      · exact c1 x y hd
    · unfold Fn2I.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl
    · unfold Fn2I.run Exp.eval; simp only [e]
      split_ifs with h
      · exact .inr h.1
      · exact .inl rfl

/-- `1` at both ends for `n = 0` and a positive normal `x`; `body` elsewhere. -/
def exact0 (body : Exp [.u64, .f32] (.tup [.f32, .f32])) : Exp [.u64, .f32] (.tup [.f32, .f32]) :=
  .ite (.eq (.or (.ite (.eq (v# 0) (.word 0#64)) (.word 0#32) (.word 1#32))
      (.ite (.ult (.isub (.bits (v# 1)) (.word 0x00800000#32)) (.word 0x7f000000#32)) (.word 0#32)
        (.word 1#32))) (.word 0#32))
    (.tcons (.f32 0x3f800000) (.tcons (.f32 0x3f800000) .tnil)) body

/-- `x` at both ends for `n = 1`, with the flag `0`; what `k` gives for the other `n`. -/
def exact1K (k : Exp [.u64, .f32] (.tup [.f32, .f32, .u64])) : Exp [.u64, .f32] (.tup [.f32, .f32, .u64]) :=
  .unpack (names := ["lo", "hi", "flag"]) k
    (.let_ "one" (.eq (v# 3) (.word 1#64)) (.tcons (.ite (v# 0) (v# 5) (v# 3)) (.tcons (.ite (v# 0) (v# 5) (v# 2))
    (.tcons (.ite (v# 0) (.word 0#64) (v# 1)) .tnil))))

/-- The test of `exact0`. -/
def is0 (x : Binary32) (n : BitVec 64) : Bool := decide (((if decide (n = 0#64) then 0#32
  else 1#32) ||| (if decide ((wordOf x - 0x00800000#32).toNat < (0x7f000000#32).toNat) then 0#32
    else 1#32)) = 0#32)

theorem exact0_eval (body : Exp [.u64, .f32] (.tup [.f32, .f32])) (x : Binary32) (n : BitVec 64)
    {z : Binary32 × Binary32 × Unit} (hz : body.evalP P0 (.cons n (.cons x .nil)) = z) :
    (exact0 body).evalP P0 (.cons n (.cons x .nil)) = if is0 x n = true then
      (ExecFloat.Binary.ofNatBits pw32.one, ExecFloat.Binary.ofNatBits pw32.one, ()) else z := by
  subst hz; rfl

theorem exact1K_eval (k : Exp [.u64, .f32] (.tup [.f32, .f32, .u64])) (x : Binary32) (n : BitVec 64) :
    (exact1K k).evalP P0 (.cons n (.cons x .nil)) = if n = 1#64 then (x, x, 0#64, ()) else
      ((k.evalP P0 (.cons n (.cons x .nil))).1, (k.evalP P0 (.cons n (.cons x .nil))).2.1,
        (k.evalP P0 (.cons n (.cons x .nil))).2.2.1, ()) := by
  simp only [exact1K, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> rfl

def pownfIn (C : CertifiedPownfIn) (nf : Bool := false) : CertifiedPownfIn where
  fn := ⟨name, exact0 (front2 pownfGa (exact1K (signK (encC (pownfRedI (fkTab R Lh Ll) nf) (fkExp E) nf)))
    slowName C.fn.body)⟩
  theorem_ := thm
  sound := by
    have e := fun x n => exact0_eval _ x n (front2_eval pownfGa slowName (exact1K (signK
      (encC (pownfRedI (fkTab R Lh Ll) nf) (fkExp E) nf))) C.fn.body (pool := P0) (.cons n (.cons x .nil)))
    obtain ⟨c1, c2, c3⟩ := C.sound
    have ends : ∀ {g : Binary32 × Binary32 → Binary32}, (∀ z, g (z, z) = z) →
        PownEnds32 (fun x n => g (C.fn.run x n)) →
        PownEnds32 (fun x n => g (Fn2NI.run ⟨name, exact0 (front2 pownfGa
          (exact1K (signK (encC (pownfRedI (fkTab R Lh Ll) nf) (fkExp E) nf))) slowName C.fn.body)⟩ x n)) := by
      intro g hz hc
      refine PownEnds.patchExact hc nan_fin32 fun x n => ?_
      unfold Fn2NI.run Exp.eval
      simp only [e]
      split_ifs with h1 h2
      · left; rw [of_decide_eq_true (or2 h1).1]; exact (hz _).trans (hc.1 x).symm
      · exact .inr ⟨(pownfGa_dom h2.1).1, (pownfGa_dom h2.1).2.1, fun h0 => absurd h0 (pownfGa_dom h2.1).2.2.2.2.2⟩
      · exact .inl rfl
    refine ⟨fun x n fx hx => ?_, ends (g := Prod.fst) (fun _ => rfl) c2, ends (g := Prod.snd) (fun _ => rfl) c3⟩
    unfold Fn2NI.run Exp.eval
    simp only [e]
    split_ifs with h1 h2
    · rw [of_decide_eq_true (or2 h1).1]
      have := F32.enclX_self one32.1
      rw [one32.2] at this
      simpa using this
    · obtain ⟨hg, hf⟩ := h2
      rw [exact1K_eval] at hf ⊢
      by_cases hn : n = 1#64
      · rw [ite_eq_left hn, hn, show (1#64).toInt = 1 from rfl, zpow_one]; exact F32.enclX_self fx
      rw [ite_eq_right hn] at hf ⊢
      obtain ⟨-, x0, x1, x2, -, -⟩ := pownfGa_dom hg
      refine signK_spec fx x0 n ?_
      have hf' := (signK_flag (encC (pownfRedI (fkTab R Lh Ll) nf) (fkExp E) nf) fx x0 n).symm.trans hf
      have := encC_spec (nf := nf) (pownfRedI_ok (nf := nf) hL) hE hg hf'
      rw [two_X (word_pos x1 x2).2.1, powR_int, F32.val_abs fx] at this
      exact this
    · exact c1 x n fx hx


end Mathri.Pow.F32.Clamp
