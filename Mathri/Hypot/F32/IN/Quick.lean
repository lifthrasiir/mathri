/-
The fast path of `mathri_hypotf_in` in round-to-nearest: the kernel of `mathri_hypotf_cr`, `r = √(X² + Y²)`
in binary64 within `1.51·2^-53·H` of `H` (`rF_err`), and the neighbour test (`Mathri.F32.NbrAt`), on the
sorted words `h ≥ l` of `|x|` and `|y|` (`Mathri.Hypot.F32.sortIR`):

    X = |h|, Y = max(|l|, 2^-13·X)
    s = X·X + Y·Y, r = √s
    w = half a binary32 unit of the binade of √s (from the exponent of s), less a 2^-25th part
    lo = (float)(r - w);  hi = (float)(r + w)
    [lo, hi] if they are neighbours in one binade, l ≠ 0 and 2^-125 ≤ |h| < ∞, else slow(x, y)

A small `|l|` leaves the norm just above `X`, too near for the test; `2^-13·X` in its place puts `H` well
inside the interval from `X` to the next binary32, which holds the norm too (`enclX_clamp`). So pairs of
any ratio take the one path, and the one test at its end serves the range as well.

`slow` is a whole `hypotf_in`, called cold: where the norm is a binary32 or as close to one (`lo = hi`:
`y = 0`, `3, 4, 5`), on about one other pair in `2^25`, and out of the range. No FMA.
-/
module

public import Mathri.Hypot.F32.Err
public import Mathri.Hypot.F32.Words
public import Mathri.Hypot.Spec
public import Mathri.F32.NbrAt
public import Mathri.Promise.DualIn
import Mathri.F32.Bits
import Mathri.F32.EndsX
import Mathri.F32.Special
import Mathri.F32.Dual
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 hiding wordVal wordVal_le wordVal_lt
open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nbrF32S sqrtScale sqrtScaleIR wordVal wordVal_le wordVal_lt)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- `24·2^52 + δ·2^53` for `δ = 2^-25`. -/
def wNbrHF : BitVec 64 := 0x0180000010000000#64

/-- `13·2^23`. -/
def wClampIn : BitVec 32 := 0x06800000#32

/-! ## The program -/

/-- The test: `lo` and `hi` are neighbours in one binade (`Mathri.F32.nbrOK32`), and the words `l` and `h`
are in the range. -/
def inOK (l h : BitVec 32) (lo hi : Binary32) : Prop :=
  ((((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits hi) -
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits lo) + 1#32) &&& 0xfffffffd#32) |||
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits lo) ^^^
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits hi)) >>> 23)) |||
    (((l - 1#32) ||| ((h - 0x01000000#32) ||| (h + 0x00800000#32))) >>> 31)) = 0#32

instance (l h : BitVec 32) (lo hi : Binary32) : Decidable (inOK l h lo hi) := by
  unfold inOK; infer_instance

/-- `X` or `Y` from its word. -/
def ofW (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-- `X·X + Y·Y` in binary64. -/
def sW (X Y : Binary32) : Binary64 := extF X * extF X + extF Y * extF Y

/-- The ends from the sorted words. -/
def inEnds (l h : BitVec 32) : Binary32 × Binary32 :=
  nbrF32S wNbrHF (sqrtScale (bits64 (sW (ofW h) (ofW (clampW wClampIn l h)))))
    (ExecFloat.Binary.sqrt (sW (ofW h) (ofW (clampW wClampIn l h))))

/-- The Lean model. -/
def hfInF (slow : Binary32 → Binary32 → Binary32 × Binary32) (x y : Binary32) : Binary32 × Binary32 :=
  let l := loW (wAbs x) (wAbs y)
  let h := hiW (wAbs x) (wAbs y)
  if inOK l h (inEnds l h).1 (inEnds l h).2 then inEnds l h else slow x y

/-- The program on the sorted words, in the context `[l, h, c, wy, wx, y, x]`. -/
def inBodyIR (slow : Fn2I) (slowName : String) : Exp SCtx (.tup [.f32, .f32]) :=
  -- Y: [Y, l, h, …]
  .let_ "Y" (.note (.rem "\nr = sqrt(X^2 + Y^2) in binary64; a tiny Y is raised, so that r is above X.") <|
      .ext (.ofBits (clampIR wClampIn (v# 0) (v# 1))))
  -- X: [X, Y, l, h, …]
  (.let_ "X" (.ext (.ofBits (v# 2)))
  -- s: [s, X, Y, l, h, …]
  (.let_ "s" (.add64 (.mul64 (v# 0) (v# 0)) (.mul64 (v# 1) (v# 1)))
  -- r: [r, s, …]
  (.let_ "r" (.sqrt64 (v# 0))
  -- w: [w, r, s, …]
  (.let_ "w" (.note (.rem "lo, hi = r -+ w, rounded: they enclose h if they are neighbours.") <|
      nbrHalfIR wNbrHF (sqrtScaleIR (.bits64 (v# 1))))
  -- lo: [lo, w, r, …]
  (.let_ "lo" (.rnd (.sub64 (v# 1) (v# 0)))
  -- hi: [hi, lo, w, r, s, X, Y, l, h, c, wy, wx, y, x]
  (.let_ "hi" (.rnd (.add64 (v# 2) (v# 1)))
  (.ite (.expect (.note (.rem "Neighbours, with l not 0 and h finite; else the slow path.") <|
      .eq (.or (.or (.and (.iadd (.isub (.bits (v# 0)) (.bits (v# 1))) (.word 1#32))
        (.word 0xfffffffd#32))
      (.shr (.xor (.bits (v# 1)) (.bits (v# 0))) 23))
      (.shr (.or (.isub (v# 7) (.word 1#32))
        (.or (.isub (v# 8) (.word 0x01000000#32)) (.iadd (v# 8) (.word 0x00800000#32)))) 31))
      (.word 0#32)) true)
    (.tcons (v# 1) (.tcons (v# 0) .tnil))
    (.call (ps := [.f32, .f32]) (params := ["x", "y"]) slowName .cold slow.body
      (.tcons (v# 13) (.tcons (v# 12) .tnil))))))))))

/-- The program. -/
def hfInFn (slow : Fn2I) (slowName name : String) : Fn2I := ⟨name, sortIR (inBodyIR slow slowName)⟩

theorem hfInFn_run (slow : Fn2I) (slowName name : String) (x y : Binary32) :
    (hfInFn slow slowName name).run x y = hfInF slow.run x y := by
  rw [Fn2I.run, show (hfInFn slow slowName name).body = sortIR _ from rfl, Exp.eval, sortIR_eval]
  unfold inBodyIR sEnv hfInF
  generalize loW (wAbs x) (wAbs y) = l
  generalize hiW (wAbs x) (wAbs y) = h
  unfold nbrHalfIR sqrtScaleIR F32.halfExpIR clampIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  unfold inEnds nbrF32S inOK nbrHalf sqrtScale F32.halfExp clampW ofW sW rndF extF bits64
  dsimp only
  split_ifs <;> rfl

/-! ## The range -/

private theorem inOK_spec {l h : BitVec 32} {lo hi : Binary32} (hl : l.toNat < 2 ^ 31)
    (hh : h.toNat < 2 ^ 31) (hk : inOK l h lo hi) :
    F32.nbrOK32 lo hi ∧ 1 ≤ l.toNat ∧ 2 * 2 ^ 23 ≤ h.toNat ∧ h.toNat < 0x7f800000 := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 hk
  refine ⟨h1, ?_⟩
  have h3 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_or, BitVec.toNat_or,
    show (0#32).toNat = 0 from rfl] at h3
  -- each of the three is below `2^31`
  have k := Nat.lt_of_div_eq_zero (by norm_num) h3
  have k1 := Nat.left_le_or.trans_lt k
  have k2 := Nat.right_le_or.trans_lt k
  have k3 := Nat.left_le_or.trans_lt k2
  have k4 := Nat.right_le_or.trans_lt k2
  rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl] at k1
  rw [BitVec.toNat_sub, show (0x01000000#32).toNat = 2 * 2 ^ 23 from rfl] at k3
  rw [BitVec.toNat_add, show (0x00800000#32).toNat = 2 ^ 23 from rfl] at k4
  clear h1 h2 h3 hk k k2
  omega

private theorem abs_ofW {w : BitVec 32} (h : w.toNat < 2 ^ 31) : ExecFloat.Binary.abs (ofW w) = ofW w := by
  have e := ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs (ofW w))
  refine e.symm.trans (congrArg _ ?_)
  rw [F32.toNatBits_abs32, ofW, F32.bits_lt32 _ w.isLt, Nat.mod_eq_of_lt h]

private theorem sW_eq {X Y : BitVec 32} (hX : X.toNat < 2 ^ 31) (hY : Y.toNat < 2 ^ 31) :
    sW (ofW X) (ofW Y) = sF (ofW X) (ofW Y) := by
  unfold sW sF sqF X64; rw [abs_ofW hX, abs_ofW hY]

/-- **The ends enclose the norm of `X` and `Y` strictly** when they pass the test. -/
private theorem ends_encl {X Y : Binary32} (fX : F32.Fin32 X) (fY : F32.Fin32 Y)
    (hX : (2 : ℝ) ^ (-125 : ℤ) ≤ F32.val X)
    (hn : F32.nbrOK32 (nbrF32S wNbrHF (sqrtScale (bits64 (sF X Y))) (rF X Y)).1
      (nbrF32S wNbrHF (sqrtScale (bits64 (sF X Y))) (rF X Y)).2) :
    (F32.EnclX (nbrF32S wNbrHF (sqrtScale (bits64 (sF X Y))) (rF X Y)).1
        (nbrF32S wNbrHF (sqrtScale (bits64 (sF X Y))) (rF X Y)).2 (norm (F32.val X) (F32.val Y)) ∧
      F32.val (nbrF32S wNbrHF (sqrtScale (bits64 (sF X Y))) (rF X Y)).1 < norm (F32.val X) (F32.val Y) ∧
      norm (F32.val X) (F32.val Y) < F32.val (nbrF32S wNbrHF (sqrtScale (bits64 (sF X Y))) (rF X Y)).2) ∧
      F32.Fin32 (nbrF32S wNbrHF (sqrtScale (bits64 (sF X Y))) (rF X Y)).1 ∧
      F32.Fin32 (nbrF32S wNbrHF (sqrtScale (bits64 (sF X Y))) (rF X Y)).2 := by
  obtain ⟨fr, vr, -⟩ := rF_spec fX fY
  obtain ⟨fs, vs⟩ := sF_spec fX fY
  have hX2 : (2 : ℝ) ^ (-250 : ℤ) ≤ F32.val X ^ 2 + F32.val Y ^ 2 := by
    have := pow_le_pow_left₀ (two_zpow_pos _).le hX 2
    rw [← zpow_natCast, ← zpow_mul, show (-125 : ℤ) * ((2 : ℕ) : ℤ) = -250 by norm_num] at this
    linarith only [this, sq_nonneg (F32.val Y)]
  have h0 : 0 < F32.val X ^ 2 + F32.val Y ^ 2 := (two_zpow_pos _).trans_le hX2
  have e := rF_err fX fY h0
  have gp : ∀ k : ℤ, -1000 ≤ k → OnGrid ((2 : ℝ) ^ k) := fun k hk =>
    ⟨1, k, by norm_num, by norm_num, by omega⟩
  have hs1 : (2 : ℝ) ^ (-250 : ℤ) ≤ val (sF X Y) := by
    rw [vs, ← roundAt_of_onGrid (gp (-250) (by norm_num))]
    exact Model.roundAt_mono fmt hX2
  have r1 : (2 : ℝ) ^ (-125 : ℤ) ≤ val (rF X Y) := by
    rw [vr, ← roundAt_of_onGrid (gp (-125) (by norm_num))]
    refine Model.roundAt_mono fmt (Real.le_sqrt_of_sq_le ?_)
    rw [← zpow_natCast, ← zpow_mul, show (-125 : ℤ) * ((2 : ℕ) : ℤ) = -250 by norm_num]; exact hs1
  have r0 : 0 < val (rF X Y) := (two_zpow_pos _).trans_le r1
  obtain ⟨fe, e0, e1, e2⟩ := F32.sqrtScale_spec fs
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hs1)
  -- `r = RN(√s)`
  have er := roundAt_err (Real.sqrt (val (sF X Y)))
  rw [← vr, u_val, abs_of_nonneg (Real.sqrt_nonneg _)] at er
  have hN2 : norm (F32.val X) (F32.val Y) ≤ 2 ^ (130 : ℤ) := by
    unfold norm
    rw [Real.sqrt_le_left (two_zpow_pos _).le]
    have a := sq_le fX
    have b := sq_le fY
    refine (add_le_add a b).trans ?_
    norm_num
  set q := Real.sqrt (val (sF X Y))
  set E := val (sqrtScale (bits64 (sF X Y)))
  have hη : η ≤ 1 / 2 ^ 60 * val (rF X Y) := by
    have k : η ≤ 1 / 2 ^ 60 * 2 ^ (-125 : ℤ) := by norm_num [η]
    exact k.trans (mul_le_mul_of_nonneg_left r1 (by norm_num))
  have er' := abs_le.1 er
  have q1 : q ≤ val (rF X Y) * (1 + 1 / 2 ^ 40) := by linarith only [er'.1, hη, r0, e0, e1]
  have q2 : val (rF X Y) * (1 - 1 / 2 ^ 40) ≤ q := by linarith only [er'.2, hη, r0, e0, e1]
  have hN0 : 0 ≤ norm (F32.val X) (F32.val Y) := Real.sqrt_nonneg _
  set H := norm (F32.val X) (F32.val Y)
  have p53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [p53] at e
  have e' := abs_le.1 e
  have hH : H ≤ val (rF X Y) * (1 + 1 / 2 ^ 40) := by linarith only [e'.1, hN0]
  refine F32.nbr_enclX32P (D := 2 ^ 28) (ε := 151 / 100 / 2 ^ 53) (by decide) (by norm_num)
    (by norm_num) fe fr ?_ ?_ r1 ?_ ?_ ?_ hn
  · rw [abs_of_pos r0, abs_of_pos e0]; linarith only [q2, e2, e0, r0]
  · rw [abs_of_pos r0, abs_of_pos e0]; linarith only [q1, e1, e0, r0]
  · have : (2 : ℝ) ^ (130 : ℤ) * 2 ≤ 2 ^ (1000 : ℤ) := by norm_num
    linarith only [this, e'.2, hN0, hN2]
  · rw [abs_of_pos r0]; linarith only [e, hH, r0]
  · rw [abs_of_pos r0, abs_of_pos e0]
    norm_num
    linarith only [q2, e2, e0, r0]

/-! ## The clamp -/

/-- **From `H` to `N`**, both above the binary32 `X` by less than its unit. -/
theorem enclX_clamp {lo hi X : Binary32} {N H : ℝ} (E : F32.EnclX lo hi H) (h1 : F32.val lo < H)
    (h2 : H < F32.val hi) (fl : F32.Fin32 lo) (fh : F32.Fin32 hi) (fX : F32.Fin32 X)
    (X0 : 0 < F32.val X) (hXN : F32.val X < N) (hNH : N ≤ H)
    (hH : H < F32.val X + 2 ^ (-24 : ℤ) * F32.val X) : F32.EnclX lo hi N := by
  have hz := E.1.2.2
  have a : F32.val X ≤ F32.val lo := by
    by_contra hc
    exact hz X fX (.inr ⟨fl, not_le.1 hc⟩) (.inr ⟨fh, hXN.trans_le (hNH.trans h2.le)⟩)
  have b : F32.val lo ≤ F32.val X := by
    by_contra hc
    have := F32.gap (F32.onGrid_val fX) (F32.onGrid_val fl) X0 (not_le.1 hc)
    linarith only [this, hH, h1]
  have l1 : F32.val lo < N := b.trans_lt hXN
  have l2 : N < F32.val hi := hNH.trans_lt h2
  refine F32.enclX_of ⟨.inr ⟨fl, l1.le⟩, .inr ⟨fh, l2.le⟩, hz⟩
    (fun z fz k => hz z fz (.inr ⟨fl, by rw [k]; exact l1⟩) (.inr ⟨fh, by rw [k]; exact l2⟩))
    (fun _ _ k => ?_) (fun _ _ k => ?_)
  · rw [k] at a; exact absurd X0 (not_lt.2 a)
  · rw [k] at l2; linarith only [l2, X0, hXN]

/-- The word `13·2^23` below is at most `2^-12` of the value. -/
private theorem clamp_le {h : ℕ} (h1 : 13 * 2 ^ 23 < h) :
    wordVal (h - 13 * 2 ^ 23) ≤ wordVal h / 2 ^ 12 := by
  rw [wordVal_normal (n := h) (by omega)]
  by_cases hc : 14 * 2 ^ 23 ≤ h
  · rw [wordVal_normal (by omega), wordAbs32_shift (a := h) (b := h - 13 * 2 ^ 23) (k := -13)
      (by omega) (by omega)]
    have := (two_zpow_pos _).le.trans (F32.wordAbs32_bounds h).1
    norm_num
    linarith only [this]
  · have a := (F32.wordAbs32_bounds h).1
    have b := wordVal_le (show h - 13 * 2 ^ 23 ≤ 2 ^ 23 by omega)
    rw [wordVal_normal le_rfl, show F32.wordAbs32 (2 ^ 23) = 2 ^ (-126 : ℤ) by
      unfold F32.wordAbs32; norm_num] at b
    rw [show h / 2 ^ 23 = 13 by omega] at a
    refine b.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right a (by norm_num)))
    norm_num

/-- **The ends enclose the norm strictly** when they pass the test. -/
private theorem hfEnds_encl {l h : BitVec 32} (hlh : l.toNat ≤ h.toNat) (hh : h.toNat < 2 ^ 31)
    (hk : inOK l h (inEnds l h).1 (inEnds l h).2) :
    F32.EnclX (inEnds l h).1 (inEnds l h).2 (norm (wordVal h.toNat) (wordVal l.toNat)) := by
  obtain ⟨hn, l1, h1, h2⟩ := inOK_spec (by omega) hh hk
  have hc := clampW_spec (K := wClampIn) (k := 13) rfl (by norm_num) hlh hh
  have hY : (clampW wClampIn l h).toNat < 0x7f800000 := by
    rcases hc with ⟨e, -⟩ | ⟨e, -, -⟩ <;> rw [e] <;> omega
  obtain ⟨fX, vX⟩ := val_word32 h2
  obtain ⟨fY, vY⟩ := val_word32 hY
  unfold inEnds at hn ⊢
  rw [sW_eq hh (by omega)] at hn ⊢
  have hX : (2 : ℝ) ^ (-125 : ℤ) ≤ F32.val (ofW h) := by
    unfold ofW
    rw [vX, wordVal_normal (by omega)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (F32.wordAbs32_bounds _).1
  obtain ⟨⟨E, e1, e2⟩, fl, fh⟩ := ends_encl (X := ofW h) (Y := ofW (clampW wClampIn l h)) fX fY hX hn
  have hX0 : 0 < F32.val (ofW h) := (two_zpow_pos _).trans_le hX
  have eN : norm (F32.val (ofW h)) (F32.val (ofW (clampW wClampIn l h))) =
      norm (wordVal h.toNat) (wordVal (clampW wClampIn l h).toNat) := by unfold ofW; rw [vX, vY]
  rw [eN] at E e1 e2
  rcases hc with ⟨e, -⟩ | ⟨e, c1, c2⟩
  · rw [e] at E ⊢; exact E
  · have vX' : F32.val (ofW h) = wordVal h.toNat := vX
    have l0 : 0 < wordVal l.toNat := (wordVal_nonneg 0).trans_lt (wordVal_lt (by omega))
    have hYX := clamp_le c1
    rw [← e] at hYX
    have hlY := (wordVal_lt c2).le
    refine enclX_clamp (X := ofW h) E e1 e2 fl fh fX hX0 ?_ ?_ ?_
    · rw [vX'] at hX0 ⊢
      exact Real.lt_sqrt_of_sq_lt (by linarith only [pow_pos l0 2])
    · exact Real.sqrt_le_sqrt (by linarith only [pow_le_pow_left₀ l0.le hlY 2])
    · rw [vX'] at hX0 ⊢
      have k := pow_le_pow_left₀ (wordVal_nonneg _) hYX 2
      unfold norm
      generalize wordVal h.toNat = X at *
      rw [Real.sqrt_lt' (by have := two_zpow_pos (-24); nlinarith only [this, hX0])]
      have p := mul_pos hX0 hX0
      norm_num at k ⊢
      nlinarith only [k, p]

/-- **The program encloses strictly**, given a slow path that does. -/
theorem hfInFn_spec {slow : Fn2I} (hS : HypotSpec32In slow.run) (slowName name : String) :
    HypotSpec32In (hfInFn slow slowName name).run := by
  rw [show (hfInFn slow slowName name).run = hfInF slow.run from
    funext₂ (hfInFn_run slow slowName name)]
  obtain ⟨hin, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hS
  have hw : ∀ x y : Binary32, (hiW (wAbs x) (wAbs y)).toNat < 2 ^ 31 := fun x y => by
    unfold hiW; split_ifs <;> rw [wAbs_toNat] <;> omega
  -- in the range both arguments are finite and nonzero
  have rng : ∀ {x y : Binary32}, hfInF slow.run x y ≠ slow.run x y →
      F32.Fin32 x ∧ F32.Fin32 y ∧ ¬ (F32.val x = 0 ∧ F32.val y = 0) := fun {x y} h => by
    have hk : inOK (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))
        (inEnds (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))).1
        (inEnds (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))).2 := by
      by_contra hc; exact h (by unfold hfInF; exact ite_eq_right hc)
    obtain ⟨-, l1, -, h2⟩ := inOK_spec (lt_of_le_of_lt (lo_le_hi _ _) (hw x y)) (hw x y) hk
    obtain ⟨fx, fy⟩ := (fin_iff_hi x y).1 h2
    refine ⟨fx, fy, fun ⟨zx, _⟩ => ?_⟩
    have e := abs_val_wAbs fx
    rw [zx, abs_zero] at e
    have : (loW (wAbs x) (wAbs y)).toNat ≤ (wAbs x).toNat := by unfold loW; split_ifs <;> omega
    exact absurd (wordVal_lt (show 0 < (wAbs x).toNat by omega)) (not_lt.2 (e ▸ wordVal_nonneg 0))
  have ninf : ∀ {x : Binary32}, IsInf32 x → ¬ F32.Fin32 x := by
    rintro x (h | h) <;> subst h <;> decide
  have nnan : ∀ {x : Binary32}, ExecFloat.Binary.isNaN x = true → ¬ F32.Fin32 x := fun {x} hx h => by
    have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
    exact Bool.false_ne_true (h1.symm.trans h)
  have oInf : ∀ {x y : Binary32}, IsInf32 x ∨ IsInf32 y → hfInF slow.run x y = slow.run x y := fun h => by
    by_contra hr
    exact h.elim (fun h => ninf h (rng hr).1) fun h => ninf h (rng hr).2.1
  have oNan : ∀ {x y : Binary32}, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
      hfInF slow.run x y = slow.run x y := fun h => by
    by_contra hr
    exact h.elim (fun h => nnan h (rng hr).1) fun h => nnan h (rng hr).2.1
  have oZero : ∀ {x y : Binary32}, F32.val x = 0 → F32.val y = 0 →
      hfInF slow.run x y = slow.run x y := fun hx hy => by
    by_contra hr; exact (rng hr).2.2 ⟨hx, hy⟩
  refine ⟨fun x y fx fy => ?_, ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩,
    ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩⟩
  · unfold hfInF
    dsimp only
    split_ifs with hk
    · rw [norm_sorted fx fy]; exact hfEnds_encl (lo_le_hi _ _) (hw x y) hk
    · exact hin x y fx fy
  · simp only [oInf h]; exact a1 x y h
  · simp only [oNan h]; exact a2 x y h h'
  · simp only [oZero hx hy]; exact a3 x y fx fy hx hy
  · simp only [oInf h]; exact b1 x y h
  · simp only [oNan h]; exact b2 x y h h'
  · simp only [oZero hx hy]; exact b3 x y fx fy hx hy

end Mathri.Hypot.F32
