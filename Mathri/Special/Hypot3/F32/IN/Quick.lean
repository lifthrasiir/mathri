/-
The fast path of `mathri_hypot3f_in`, as that of `mathri_hypotf_in` (`Mathri.Hypot.F32.IN.Quick`): the root
`r` of `hypot3f_cr`, within `2.01·2^-53·h` of `h` (`root_spec`), and the neighbour test
(`Mathri.F32.NbrAt`):

    s = (X² + Y²) + Z², r = √s
    w = half a binary32 unit of the binade of √s (from the exponent of s), less a 2^-24th part
    lo = (float)(r - w);  hi = (float)(r + w)
    [lo, hi] if they are neighbours in one binade, x, y and z are finite and one is not below 2^-124 in
    magnitude, else slow(x, y, z)

`slow` is a whole `hypot3f_in` (`inFn`), called cold: where `h` is a binary32 or as close to one (one argument
alone, `1, 2, 2`), on about one other triple in `2^24`, and out of the range.
-/
module

public import Mathri.Special.Hypot3.F32.IN.Proof
public import Mathri.F32.NbrAt
public import Mathri.Hypot.F32.IN.Quick
import Mathri.Hypot.F32.Words
import Mathri.F32.Bits
import Mathri.F64.Err
import Mathri.F64.Cvt
import Mathri.F64.Sign
import Mathri.Hypot.F32.CR.Core
import Mathri.F64.Interval
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Hypot3.F32

open Mathri.F64 hiding wordVal wordVal_le wordVal_lt
open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Hypot.F32
open Mathri.F32 (nbrF32S sqrtScale sqrtScaleIR wordVal wordVal_le wordVal_lt)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- `24·2^52 + δ·2^53` for `δ = 2^-24`. -/
def wNbr3 : BitVec 64 := 0x0180000020000000#64

/-- `1 + 2^-26`. -/
def wRaise : BitVec 64 := 0x3ff0000004000000#64

/-! ## The program -/

/-- The largest of the words of `|x|`, `|y|`, `|z|`. -/
def topW (x y z : Binary32) : BitVec 32 :=
  let m := if decide ((wAbs x).toNat < (wAbs y).toNat) then wAbs y else wAbs x
  if decide (m.toNat < (wAbs z).toNat) then wAbs z else m

/-- The test: `lo` and `hi` are neighbours in one binade (`Mathri.F32.nbrOK32`), the largest word `h` is in the
range, and at most one of `a`, `b`, `c` is 0. -/
def quickOK (a b c h : BitVec 32) (lo hi : Binary32) : Prop :=
  ((((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits hi) -
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits lo) + 1#32) &&& 0xfffffffd#32) |||
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits lo) ^^^
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits hi)) >>> 23)) |||
    ((((h + 0x00800000#32) ||| (h - 0x01800000#32)) |||
      (((a - 1#32) &&& (b - 1#32)) ||| ((c - 1#32) &&& ((a - 1#32) ||| (b - 1#32))))) >>> 31)) = 0#32

instance (a b c h : BitVec 32) (lo hi : Binary32) : Decidable (quickOK a b c h lo hi) := by
  unfold quickOK; infer_instance

/-- `h²·(1 + 2^-26)`. -/
def raise (h : BitVec 32) : Binary64 :=
  extF (ofW h) * extF (ofW h) * ExecFloat.Binary.ofNatBits wRaise.toNat

/-- The sum of the squares, or `raise` if that is larger. -/
def quickS (x y z : Binary32) : Binary64 := maxW (sqF x + sqF y + sqF z) (raise (topW x y z))

/-- The ends around `r`. -/
def quickEnds (x y z : Binary32) : Binary32 × Binary32 :=
  nbrF32S wNbr3 (sqrtScale (bits64 (quickS x y z))) (ExecFloat.Binary.sqrt (quickS x y z))

/-- The Lean model. -/
def quickF (x y z : Binary32) : Binary32 × Binary32 :=
  if quickOK (wAbs x) (wAbs y) (wAbs z) (topW x y z) (quickEnds x y z).1 (quickEnds x y z).2 then
    quickEnds x y z
  else inF x y z

/-- The context of the test: `[s, t, Z, Y, X, c, H, h, m, wz, wy, wx, z, y, x]`. -/
abbrev QCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u32, .u32, .u32, .f32, .f32, .f32]

/-- The root, the ends and the test, around `slow`. -/
def quickTail (slow : Exp [.f32, .f32, .f32] (.tup [.f32, .f32])) : Exp QCtx (.tup [.f32, .f32]) :=
  -- r: [r, s, …]
  .let_ "r" (.sqrt64 (v# 0))
  -- w: [w, r, s, …]
  (.let_ "w" (.note (.rem "lo, hi = r -+ w, rounded: they enclose the root if they are neighbours.") <|
      nbrHalfIR wNbr3 (sqrtScaleIR (.bits64 (v# 1))))
  -- lo: [lo, w, r, …]
  (.let_ "lo" (.rnd (.sub64 (v# 1) (v# 0)))
  -- hi: [hi, lo, w, r, s, t, Z, Y, X, c, H, h, m, wz, wy, wx, z, y, x]
  (.let_ "hi" (.rnd (.add64 (v# 2) (v# 1)))
  -- nx, ny: [ny, nx, hi, lo, …]
  (.let_ "nx" (.note (.rem "Neighbours, h finite and at least 2^-124, two arguments not 0; else the slow path.") <|
      .isub (v# 15) (.word 1#32))
  (.let_ "ny" (.isub (v# 15) (.word 1#32))
  (.ite (.expect (.eq (.or (.or (.and (.iadd (.isub (.bits (v# 2)) (.bits (v# 3))) (.word 1#32))
        (.word 0xfffffffd#32))
      (.shr (.xor (.bits (v# 3)) (.bits (v# 2))) 23))
      (.shr (.or (.or (.iadd (v# 13) (.word 0x00800000#32)) (.isub (v# 13) (.word 0x01800000#32)))
        (.or (.and (v# 1) (v# 0)) (.and (.isub (v# 15) (.word 1#32)) (.or (v# 1) (v# 0))))) 31))
      (.word 0#32)) true)
    (.tcons (v# 3) (.tcons (v# 2) .tnil))
    (.call (ps := [.f32, .f32, .f32]) (params := ["x", "y", "z"]) "hypot3f_in_slow" .cold slow
      (.tcons (v# 20) (.tcons (v# 19) (.tcons (v# 18) .tnil))))))))))

/-- The program around `slow`. -/
def quickBody (slow : Exp [.f32, .f32, .f32] (.tup [.f32, .f32])) :
    Exp [.f32, .f32, .f32] (.tup [.f32, .f32]) :=
  -- [z, y, x]; wx: [wx, z, y, x]
  .let_ "wx" (.note (.rem "h: the largest of wx, wy, wz, the bits of |x|, |y|, |z|.") <|
      .and (.bits (v# 2)) (.word 0x7fffffff#32))
  (.let_ "wy" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  (.let_ "wz" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  -- m: [m, wz, wy, wx, z, y, x]
  (.let_ "m" (.ite (.ult (v# 2) (v# 1)) (v# 1) (v# 2))
  -- h: [h, m, wz, wy, wx, z, y, x]
  (.let_ "h" (.ite (.ult (v# 0) (v# 1)) (v# 1) (v# 0))
  -- H: [H, h, m, wz, wy, wx, z, y, x]
  (.let_ "H" (.note (.rem "\nr = sqrt(X^2 + Y^2 + Z^2) in binary64. A sum next to the largest square alone is raised, so") <|
      .note (.rem "that r is above its root, inside the interval that holds the result too.") <|
      .ext (.ofBits (v# 0)))
  -- c: [c, H, h, m, wz, wy, wx, z, y, x]
  (.let_ "c" (.mul64 (.mul64 (v# 0) (v# 0)) (.ofBits64 (.word wRaise)))
  (.let_ "X" (.ext (.abs (v# 9)))
  (.let_ "Y" (.ext (.abs (v# 9)))
  -- Z: [Z, Y, X, c, …]
  (.let_ "Z" (.ext (.abs (v# 9)))
  -- t: [t, Z, Y, X, c, …]
  (.let_ "t" (.add64 (.add64 (.mul64 (v# 2) (v# 2)) (.mul64 (v# 1) (v# 1))) (.mul64 (v# 0) (v# 0)))
  -- s: [s, t, …]
  (.let_ "s" (maxIR (v# 0) (v# 4))
  (quickTail slow))))))))))))

/-- The program. -/
def quickFn : Fn3I := ⟨"mathri_hypot3f_in", quickBody inFn.body⟩

/- The kernel is never to see `inFn.body` while it evaluates a program: hence any `slow`. -/
private theorem quickTail_eval (slow : Exp [.f32, .f32, .f32] (.tup [.f32, .f32])) (s t Z Y X c H : Binary64)
    (h m wz wy wx : BitVec 32) (z y x : Binary32) :
    let r := (quickTail slow).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons s (.cons t (.cons Z (.cons Y (.cons X (.cons c (.cons H (.cons h (.cons m (.cons wz (.cons wy
        (.cons wx (.cons z (.cons y (.cons x .nil)))))))))))))))
    let u := slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))
    let q := nbrF32S wNbr3 (sqrtScale (bits64 s)) (ExecFloat.Binary.sqrt s)
    (r.1, r.2.1) = if quickOK wx wy wz h q.1 q.2 then q else (u.1, u.2.1) := by
  intro r u q
  simp only [r, u, q, quickTail, nbrHalfIR, sqrtScaleIR, F32.halfExpIR, Exp.evalP, Env.get, Env.pushT,
    decide_eq_true_eq]
  unfold nbrF32S quickOK nbrHalf sqrtScale F32.halfExp rndF bits64
  dsimp only
  split_ifs <;> rfl

private theorem quickBody_eval (slow : Exp [.f32, .f32, .f32] (.tup [.f32, .f32])) (x y z : Binary32) :
    let r := (quickBody slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))
    let t := slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))
    (r.1, r.2.1) = if quickOK (wAbs x) (wAbs y) (wAbs z) (topW x y z) (quickEnds x y z).1 (quickEnds x y z).2 then
      quickEnds x y z else (t.1, t.2.1) := by
  exact quickTail_eval slow (quickS x y z) _ _ _ _ _ _ (topW x y z) _ (wAbs z) (wAbs y) (wAbs x) z y x

theorem quickFn_run : quickFn.run = quickF := by
  funext x y z
  have h := quickBody_eval inFn.body x y z
  have e : ((inFn.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))).1,
      (inFn.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))).2.1) =
      inF x y z := by rw [← inFn_run]; rfl
  dsimp only at h
  rw [e] at h
  exact h

/-! ## The range -/

private theorem and_hi {a b : BitVec 32} (h : (a &&& b).toNat < 2 ^ 31) :
    a.toNat < 2 ^ 31 ∨ b.toNat < 2 ^ 31 := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  have k : (a &&& b).msb = true := by
    rw [BitVec.msb_and, BitVec.msb_eq_decide, BitVec.msb_eq_decide]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [BitVec.msb_eq_decide, decide_eq_true_eq] at k
  omega

private theorem quickOK_spec {a b c h : BitVec 32} {lo hi : Binary32} (hh : h.toNat < 2 ^ 31) (hk : quickOK a b c h lo hi) :
    F32.nbrOK32 lo hi ∧ (3 * 2 ^ 23 ≤ h.toNat ∧ h.toNat < 0x7f800000) ∧
      (0 < a.toNat ∨ 0 < b.toNat) ∧ (0 < c.toNat ∨ (0 < a.toNat ∧ 0 < b.toNat)) := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 hk
  refine ⟨h1, ?_⟩
  have h3 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_or, BitVec.toNat_or,
    BitVec.toNat_or, show (0#32).toNat = 0 from rfl] at h3
  have k := Nat.lt_of_div_eq_zero (by norm_num) h3
  have k1 := Nat.left_le_or.trans_lt k
  have k2 := Nat.right_le_or.trans_lt k
  have k3 := Nat.left_le_or.trans_lt k1
  have k4 := Nat.right_le_or.trans_lt k1
  have k5 := Nat.left_le_or.trans_lt k2
  have k6 := Nat.right_le_or.trans_lt k2
  have pos : ∀ {w : BitVec 32}, (w - 1#32).toNat < 2 ^ 31 → 0 < w.toNat := fun {w} h' => by
    rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl] at h'; omega
  rw [BitVec.toNat_add, show (0x00800000#32).toNat = 2 ^ 23 from rfl] at k3
  rw [BitVec.toNat_sub, show (0x01800000#32).toNat = 3 * 2 ^ 23 from rfl] at k4
  refine ⟨by omega, (and_hi k5).imp pos pos, ?_⟩
  rcases and_hi k6 with h | h
  · exact .inl (pos h)
  · rw [BitVec.toNat_or] at h
    exact .inr ⟨pos (Nat.left_le_or.trans_lt h), pos (Nat.right_le_or.trans_lt h)⟩

/-! ## The enclosure -/

/-- **The ends around `√s` enclose `√N` strictly** when they pass the test. -/
private theorem root_encl {s : Binary64} {N : ℝ} (fs : Fin64 s) (hN : (2 : ℝ) ^ (-248 : ℤ) ≤ N)
    (s2 : val s ≤ 2 ^ (900 : ℤ)) (hs : |val s - N| ≤ (2 * 2 ^ (-53 : ℤ) + (2 ^ (-53 : ℤ)) ^ 2) * N)
    (hn : F32.nbrOK32 (nbrF32S wNbr3 (sqrtScale (bits64 s)) (ExecFloat.Binary.sqrt s)).1
      (nbrF32S wNbr3 (sqrtScale (bits64 s)) (ExecFloat.Binary.sqrt s)).2) :
    (F32.EnclX (nbrF32S wNbr3 (sqrtScale (bits64 s)) (ExecFloat.Binary.sqrt s)).1
        (nbrF32S wNbr3 (sqrtScale (bits64 s)) (ExecFloat.Binary.sqrt s)).2 (Real.sqrt N) ∧
      F32.val (nbrF32S wNbr3 (sqrtScale (bits64 s)) (ExecFloat.Binary.sqrt s)).1 < Real.sqrt N ∧
      Real.sqrt N < F32.val (nbrF32S wNbr3 (sqrtScale (bits64 s)) (ExecFloat.Binary.sqrt s)).2) ∧
      F32.Fin32 (nbrF32S wNbr3 (sqrtScale (bits64 s)) (ExecFloat.Binary.sqrt s)).1 ∧
      F32.Fin32 (nbrF32S wNbr3 (sqrtScale (bits64 s)) (ExecFloat.Binary.sqrt s)).2 := by
  have h0 := (two_zpow_pos (-248)).trans_le hN
  have s250 : (2 : ℝ) ^ (-250 : ℤ) ≤ val s := by
    have c : 2 * (2 : ℝ) ^ (-53 : ℤ) + (2 ^ (-53 : ℤ)) ^ 2 ≤ 1 / 2 := by norm_num
    have a := (abs_le.1 (hs.trans (mul_le_mul_of_nonneg_right c h0.le))).1
    have d : (2 : ℝ) ^ (-248 : ℤ) = 4 * 2 ^ (-250 : ℤ) := by
      rw [show (-248 : ℤ) = 2 + -250 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [d] at hN
    linarith only [a, hN, two_zpow_pos (-250)]
  obtain ⟨fr, vr, -, e⟩ := root_err fs
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans s250) hs
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hN)
  set r := ExecFloat.Binary.sqrt s
  have r1 : (2 : ℝ) ^ (-125 : ℤ) ≤ val r := by
    have g : OnGrid ((2 : ℝ) ^ (-125 : ℤ)) := ⟨1, -125, by norm_num, by norm_num, by omega⟩
    rw [vr, ← roundAt_of_onGrid g]
    refine Model.roundAt_mono fmt (Real.le_sqrt_of_sq_le ?_)
    rw [← zpow_natCast, ← zpow_mul, show (-125 : ℤ) * ((2 : ℕ) : ℤ) = -250 by norm_num]; exact s250
  have r0 : 0 < val r := (two_zpow_pos _).trans_le r1
  obtain ⟨fe, e0, e1, e2⟩ := F32.sqrtScale_spec fs
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans s250)
  have er := roundAt_err (Real.sqrt (val s))
  rw [← vr, u_val, abs_of_nonneg (Real.sqrt_nonneg _)] at er
  have q900 : Real.sqrt (val s) ≤ 2 ^ (450 : ℤ) := by
    rw [Real.sqrt_le_left (two_zpow_pos _).le, ← zpow_natCast, ← zpow_mul,
      show (450 : ℤ) * ((2 : ℕ) : ℤ) = 900 by norm_num]
    exact s2
  set q := Real.sqrt (val s)
  set E := val (sqrtScale (bits64 s))
  have hη : η ≤ 1 / 2 ^ 60 * val r := by
    have k : η ≤ 1 / 2 ^ 60 * 2 ^ (-125 : ℤ) := by norm_num [η]
    exact k.trans (mul_le_mul_of_nonneg_left r1 (by norm_num))
  have er' := abs_le.1 er
  have q1 : q ≤ val r * (1 + 1 / 2 ^ 40) := by linarith only [er'.1, hη, r0, e0, e1]
  have q2 : val r * (1 - 1 / 2 ^ 40) ≤ q := by linarith only [er'.2, hη, r0, e0, e1]
  have hH0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  set H := Real.sqrt N
  have p53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [p53] at e
  have e' := abs_le.1 e
  have hH : H ≤ val r * (1 + 1 / 2 ^ 40) := by linarith only [e'.1, hH0]
  refine F32.nbr_enclX32P (D := 2 ^ 29) (ε := 201 / 100 / 2 ^ 53) (by decide) (by norm_num)
    (by norm_num) fe fr ?_ ?_ r1 ?_ ?_ ?_ hn
  · rw [abs_of_pos r0, abs_of_pos e0]; linarith only [q2, e2, e0, r0]
  · rw [abs_of_pos r0, abs_of_pos e0]; linarith only [q1, e1, e0, r0]
  · have : (2 : ℝ) ^ (450 : ℤ) * 2 ≤ 2 ^ (1000 : ℤ) := by norm_num
    linarith only [this, q2, q900, r0]
  · rw [abs_of_pos r0]; linarith only [e, hH, r0]
  · rw [abs_of_pos r0, abs_of_pos e0]
    norm_num
    linarith only [q2, e2, e0, r0]

/-- The larger of two words is that of the larger value. -/
private theorem topW_spec {x y z : Binary32} (h : (topW x y z).toNat < 0x7f800000) :
    (F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z) ∧
      ((wAbs x).toNat ≤ (topW x y z).toNat ∧ (wAbs y).toNat ≤ (topW x y z).toNat ∧
        (wAbs z).toNat ≤ (topW x y z).toNat) ∧
      (topW x y z = wAbs x ∨ topW x y z = wAbs y ∨ topW x y z = wAbs z) := by
  rw [Mathri.Hypot.F32.fin_iff_wAbs, Mathri.Hypot.F32.fin_iff_wAbs, Mathri.Hypot.F32.fin_iff_wAbs]
  have a : ((wAbs x).toNat ≤ (topW x y z).toNat ∧ (wAbs y).toNat ≤ (topW x y z).toNat ∧
      (wAbs z).toNat ≤ (topW x y z).toNat) ∧
      (topW x y z = wAbs x ∨ topW x y z = wAbs y ∨ topW x y z = wAbs z) := by
    unfold topW
    simp only [decide_eq_true_eq]
    split_ifs <;> simp only [true_or, or_true, and_true] <;> omega
  exact ⟨by omega, a⟩

/-- The value of the raised square. -/
private theorem raise_spec {h : BitVec 32} (h1 : 3 * 2 ^ 23 ≤ h.toNat) (h2 : h.toNat < 0x7f800000) :
    Fin64 (raise h) ∧ ExecFloat.Binary.toNatBits (raise h) < 2 ^ 63 ∧ val (raise h) ≤ 2 ^ (900 : ℤ) ∧
      |val (raise h) - F32.val (ofW h) ^ 2 * (1 + 1 / 2 ^ 26)| ≤
        2 ^ (-53 : ℤ) * (F32.val (ofW h) ^ 2 * (1 + 1 / 2 ^ 26)) := by
  obtain ⟨fX, vX⟩ := val_word32 h2
  change F32.Fin32 (ofW h) at fX
  change F32.val (ofW h) = _ at vX
  have e : raise h = sqF (ofW h) * ExecFloat.Binary.ofNatBits wRaise.toNat := by
    unfold raise sqF X64; rw [abs_ofW (by omega)]
  obtain ⟨f, v⟩ := sqF_spec fX
  have fk : Fin64 (ExecFloat.Binary.ofNatBits wRaise.toNat : Binary64) := by decide +kernel
  have vk : val (ExecFloat.Binary.ofNatBits wRaise.toNat : Binary64) = 1 + 1 / 2 ^ 26 := by
    have q : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits wRaise.toNat : Binary64) =
      some (1 + 1 / 2 ^ 26) := by decide +kernel
    have := ExecFloat.Binary.toReal_of_toRat?_eq_some q
    unfold val; rw [this]; norm_num
  have X0 : (2 : ℝ) ^ (-248 : ℤ) ≤ F32.val (ofW h) ^ 2 := by
    have a : (2 : ℝ) ^ (-124 : ℤ) ≤ F32.val (ofW h) := by
      rw [vX, wordVal_normal (by omega)]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (F32.wordAbs32_bounds _).1
    have := pow_le_pow_left₀ (two_zpow_pos _).le a 2
    rwa [← zpow_natCast, ← zpow_mul, show (-124 : ℤ) * ((2 : ℕ) : ℤ) = -248 by norm_num] at this
  have X1 : F32.val (ofW h) ^ 2 ≤ 2 ^ (256 : ℤ) := (sq_le fX).trans (le_of_eq (by
    rw [← zpow_natCast, ← zpow_mul]; rfl))
  have T : (4 : ℝ) * 2 ^ (256 : ℤ) ≤ 2 ^ (900 : ℤ) := by
    rw [show (900 : ℤ) = 256 + 644 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have T' : (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p0 := two_zpow_pos (-248)
  have p1 := two_zpow_pos (256)
  have g : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-248 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  set Q := F32.val (ofW h) ^ 2
  have hv : val (sqF (ofW h)) * val (ExecFloat.Binary.ofNatBits wRaise.toNat : Binary64) =
      Q * (1 + 1 / 2 ^ 26) := by rw [v, vk]
  have q0 : 0 < Q * (1 + 1 / 2 ^ 26) := by linarith only [X0, p0]
  have fr : Fin64 (raise h) := e ▸ mul_fin f fk (by
    rw [hv, abs_of_pos q0]; linarith only [X1, T, T', p1])
  have vr : val (raise h) = Model.roundAt fmt (Q * (1 + 1 / 2 ^ 26)) := by
    rw [← hv]; rw [e] at fr ⊢; exact mul_val fr
  have er := rel_err (z := Q * (1 + 1 / 2 ^ 26)) (.inr (g.trans (X0.trans (by linarith only [X0, p0]))))
  rw [← vr] at er
  have er' := abs_le.1 er
  have u : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 := by norm_num
  have u' := mul_le_mul_of_nonneg_right u q0.le
  refine ⟨fr, ?_, by linarith only [er'.2, u', X1, T, p1], er⟩
  by_contra c
  have := (val_word_sign (raise h) fr).2.1 (not_lt.1 c)
  linarith only [this, er'.1, u', q0]

/-- **The ends enclose the root strictly** when they pass the test. -/
private theorem quick_encl {x y z : Binary32}
    (hk : quickOK (wAbs x) (wAbs y) (wAbs z) (topW x y z) (quickEnds x y z).1 (quickEnds x y z).2) :
    (F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z) ∧
    0 < F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2 ∧
    F32.EnclX (quickEnds x y z).1 (quickEnds x y z).2 (norm3 (F32.val x) (F32.val y) (F32.val z)) := by
  have T : ∀ x : Binary32, (wAbs x).toNat < 2 ^ 31 := fun x => by
    rw [Mathri.Hypot.F32.wAbs_toNat]; omega
  have ht : (topW x y z).toNat < 2 ^ 31 := by
    have := T x
    have := T y
    have := T z
    unfold topW; dsimp only; split_ifs <;> assumption
  obtain ⟨hn, ⟨h1, h2⟩, n1, n2⟩ := quickOK_spec ht hk
  obtain ⟨⟨fx, fy, fz⟩, le, hor⟩ := topW_spec h2
  obtain ⟨fX, vX⟩ := val_word32 h2
  change F32.Fin32 (ofW _) at fX
  change F32.val (ofW _) = _ at vX
  -- the largest value is below the root
  have pos : ∀ {n : ℕ}, 0 < n → 0 < wordVal n := fun h => (wordVal_nonneg 0).trans_lt (wordVal_lt h)
  have hlt : F32.val (ofW (topW x y z)) ^ 2 < F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2 := by
    rw [vX, ← sq_abs (F32.val x), ← sq_abs (F32.val y), ← sq_abs (F32.val z),
      Mathri.Hypot.F32.abs_val_wAbs fx, Mathri.Hypot.F32.abs_val_wAbs fy, Mathri.Hypot.F32.abs_val_wAbs fz]
    have qx := sq_nonneg (wordVal (wAbs x).toNat)
    have qy := sq_nonneg (wordVal (wAbs y).toNat)
    have qz := sq_nonneg (wordVal (wAbs z).toNat)
    have two : ∀ {n : ℕ}, 0 < n → 0 < wordVal n ^ 2 := fun h => pow_pos (pos h) 2
    rcases hor with h | h | h <;> rw [h]
    · rcases n2 with k | k
      · linarith only [two k, qy]
      · linarith only [two k.2, qz]
    · rcases n2 with k | k
      · linarith only [two k, qx]
      · linarith only [two k.1, qz]
    · rcases n1 with k | k
      · linarith only [two k, qy]
      · linarith only [two k, qx]
  obtain ⟨fR, wR, R9, eR⟩ := raise_spec h1 h2
  have X0 : (2 : ℝ) ^ (-124 : ℤ) ≤ F32.val (ofW (topW x y z)) := by
    rw [vX, wordVal_normal (by omega)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (F32.wordAbs32_bounds _).1
  have Xp : 0 < F32.val (ofW (topW x y z)) := (two_zpow_pos _).trans_le X0
  have Q0 : (2 : ℝ) ^ (-248 : ℤ) ≤ F32.val (ofW (topW x y z)) ^ 2 := by
    have := pow_le_pow_left₀ (two_zpow_pos _).le X0 2
    rwa [← zpow_natCast, ← zpow_mul, show (-124 : ℤ) * ((2 : ℕ) : ℤ) = -248 by norm_num] at this
  have N0 := (two_zpow_pos (-248)).trans_le (Q0.trans hlt.le)
  refine ⟨⟨fx, fy, fz⟩, N0, ?_⟩
  obtain ⟨⟨ft, t1, t9, et⟩, -⟩ := sum_spec fx fy fz N0
  have wt : ExecFloat.Binary.toNatBits (sqF x + sqF y + sqF z) < 2 ^ 63 := by
    by_contra c
    have := (val_word_sign _ ft).2.1 (not_lt.1 c)
    exact absurd (this.trans_lt (two_zpow_pos _)) (not_lt.2 t1)
  -- the larger of the two
  obtain ⟨fs, vs⟩ : Fin64 (quickS x y z) ∧ val (quickS x y z) =
      max (val (sqF x + sqF y + sqF z)) (val (raise (topW x y z))) := by
    unfold quickS maxW word
    simp only [decide_eq_true_eq, toNat_ofNat_bits]
    split_ifs with h
    · refine ⟨fR, (max_eq_right ?_).symm⟩
      rw [val_eq_wordVal ft wt, val_eq_wordVal fR wR]; exact F64.wordVal_le h.le
    · refine ⟨ft, (max_eq_left ?_).symm⟩
      rw [val_eq_wordVal ft wt, val_eq_wordVal fR wR]; exact F64.wordVal_le (not_lt.1 h)
  unfold quickEnds at hn ⊢
  unfold norm3
  set X := ofW (topW x y z)
  set N := F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2
  have hs : |val (quickS x y z) - max N (F32.val X ^ 2 * (1 + 1 / 2 ^ 26))| ≤
      (2 * 2 ^ (-53 : ℤ) + (2 ^ (-53 : ℤ)) ^ 2) * max N (F32.val X ^ 2 * (1 + 1 / 2 ^ 26)) := by
    have k0 : (0 : ℝ) ≤ 2 * 2 ^ (-53 : ℤ) + (2 ^ (-53 : ℤ)) ^ 2 := by positivity
    have k1 : (2 : ℝ) ^ (-53 : ℤ) ≤ 2 * 2 ^ (-53 : ℤ) + (2 ^ (-53 : ℤ)) ^ 2 := by
      have := two_zpow_pos (-53)
      linarith only [this, sq_nonneg ((2 : ℝ) ^ (-53 : ℤ))]
    rw [vs]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact et.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) k0)
    · exact eR.trans ((mul_le_mul_of_nonneg_right k1 (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) k0))
  obtain ⟨⟨E, e1, e2⟩, fl, fh⟩ := root_encl fs ((Q0.trans hlt.le).trans (le_max_left _ _))
    (vs ▸ max_le t9 R9) hs hn
  rcases le_total (F32.val X ^ 2 * (1 + 1 / 2 ^ 26)) N with h | h
  · rw [max_eq_left h] at E; exact E
  · refine enclX_clamp (X := X) E e1 e2 fl fh fX Xp (Real.lt_sqrt_of_sq_lt hlt)
      (Real.sqrt_le_sqrt (le_max_left _ _)) ?_
    rw [max_eq_right h, Real.sqrt_lt' (by have := two_zpow_pos (-24); positivity)]
    have p := pow_pos Xp 2
    rw [show F32.val X + 2 ^ (-24 : ℤ) * F32.val X = F32.val X * (1 + 2 ^ (-24 : ℤ)) by ring, mul_pow]
    exact mul_lt_mul_of_pos_left (by norm_num) p

/-- **`hypot3f_in` encloses strictly**, with the fast path. -/
theorem quickF_spec : Spec32In quickF := by
  obtain ⟨hin, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := inF_spec
  have off : ∀ {x y z : Binary32}, ¬ ((F32.Fin32 x ∧ F32.Fin32 y ∧ F32.Fin32 z) ∧
      0 < F32.val x ^ 2 + F32.val y ^ 2 + F32.val z ^ 2) → quickF x y z = inF x y z := fun h => by
    unfold quickF; exact ite_eq_right fun k => h ⟨(quick_encl k).1, (quick_encl k).2.1⟩
  have ninf : ∀ {x : Binary32}, Hypot.IsInf32 x → ¬ F32.Fin32 x := by
    rintro x (h | h) <;> subst h <;> decide
  have nnan : ∀ {x : Binary32}, ExecFloat.Binary.isNaN x = true → ¬ F32.Fin32 x := fun {x} hx h => by
    have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
    exact Bool.false_ne_true (h1.symm.trans h)
  have oInf : ∀ {x y z : Binary32}, Hypot.IsInf32 x ∨ Hypot.IsInf32 y ∨ Hypot.IsInf32 z →
      quickF x y z = inF x y z := fun h => off fun k => h.elim (fun h => ninf h k.1.1)
    fun h => h.elim (fun h => ninf h k.1.2.1) fun h => ninf h k.1.2.2
  have oNan : ∀ {x y z : Binary32}, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true ∨
      ExecFloat.Binary.isNaN z = true → quickF x y z = inF x y z := fun h => off fun k =>
    h.elim (fun h => nnan h k.1.1) fun h => h.elim (fun h => nnan h k.1.2.1) fun h => nnan h k.1.2.2
  have oZero : ∀ {x y z : Binary32}, F32.val x = 0 → F32.val y = 0 → F32.val z = 0 →
      quickF x y z = inF x y z := fun hx hy hz => off fun k => by
    have := k.2
    rw [hx, hy, hz] at this
    norm_num at this
  refine ⟨fun x y z fx fy fz => ?_, ⟨fun x y z h => ?_, fun x y z h h' => ?_, fun x y z fx fy fz hx hy hz => ?_⟩,
    ⟨fun x y z h => ?_, fun x y z h h' => ?_, fun x y z fx fy fz hx hy hz => ?_⟩⟩
  · unfold quickF
    split_ifs with hk
    · exact (quick_encl hk).2.2
    · exact hin x y z fx fy fz
  · simp only [oInf h]; exact a1 x y z h
  · simp only [oNan h]; exact a2 x y z h h'
  · simp only [oZero hx hy hz]; exact a3 x y z fx fy fz hx hy hz
  · simp only [oInf h]; exact b1 x y z h
  · simp only [oNan h]; exact b2 x y z h h'
  · simp only [oZero hx hy hz]; exact b3 x y z fx fy fz hx hy hz

end Mathri.Special.Hypot3.F32
