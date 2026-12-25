/-
**`pown_cr` with FMA on the natural-logarithm fast path**, as `pow_cr` (`Mathri.Pow.F64.LnCR.pzFastIR`).

`pznFastIR` runs on `pq64FastNCRW` (positive normal `x ≠ 1`, `0 < |n| ≤ 2^53`) with `y = n` as a
binary64 (exact), `pfT`, `|th| < 1012` and Ziv's test `pzE`; otherwise it calls a correctly rounded
`pown` program `slowBody`, cold.

* `pzn_ends`: the special values are `slowBody`'s, which the fast path never meets;
* `pzPownCR`: a `CertifiedPownCR` around one for `slowBody`.
-/
module

public import Mathri.Pow.F64.CR.LnWrap
public import Mathri.Pow.F64.CR.FnN
public import Mathri.F64.Cvt
import Mathri.Pow.F64.CR.LnZiv
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F64.Shell
import Mathri.Pow.F64.P0.Spec
import Mathri.F64.Scale
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F64.LnCR

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Ln (pfT pfTIR pfThOK pfLnIR_eval)
open Mathri.Log2 (L64Words L64Inst l64OrdOK)
open Mathri.Exp2 (E64Words P0FastInst wP1)

/-- **`pown_cr` with FMA**: on `pq64FastNCRW` and `|th| < 1012`, the low end of Ziv's test on
`y = n` when both ends agree; otherwise a cold call of `slowBody`. -/
def pznFastIR (L : L64Words) (T : List (BitVec 64)) (slowName : String)
    (slowBody : Exp [.u64, .f64] .f64) : Exp [.u64, .f64] .f64 :=
  .note (.rem "Fast path of correctly rounded pown, for normal x > 0,") <|
  .note (.rem "x != 1 and 0 < |n| <= 2^53,") <|
  .note (.rem "where n is exact as a binary64; everything else goes to the slow function") <|
  .ite (pq64FastNCRIR (.bits64 (v# 1)) (v# 0))
    -- [n, x]; y: [y, n, x]; [x, y, n, x]
    (.let_ "y" (.cvt64 (v# 0))
    (.let_ "" (v# 2)
    (.note (.rem "th + tl ~ n log2(x)") <| .unpack (names := ["th", "tl"]) (pfTIR L)
    -- [tl, th, x, y, n, x]
    (.note (.rem "Only where |th| < 1012: no overflow or subnormal result") <|
     .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wP1))
      (.unpack (names := ["lo", "hi"]) (.let_ "" (v# 1) (pzEIR T))
        -- [hi, lo, tl, th, x, y, n, x]
        (.note (.rem "The two ends of Ziv's test agree: that is the correctly rounded x^n") <|
         .ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
          (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody
            (.tcons (v# 7) (.tcons (v# 6) .tnil)))))
      (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody
        (.tcons (v# 5) (.tcons (v# 4) .tnil)))))))
    (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- What `pznFastIR` computes, around `slow`. -/
def pznRun (L : L64Words) (T : List (BitVec 64)) (slow : Binary64 → BitVec 64 → Binary64)
    (x : Binary64) (n : BitVec 64) : Binary64 :=
  if pq64FastNCRW (word64 x) n then
    if pfThOK (pfT L x (cvt64F n)).1 then
      if decide (word64 (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).1 =
          word64 (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).2)
      then (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).1 else slow x n
    else slow x n
  else slow x n

/-- Whether a run of `pznFastIR` fails: only in `slow`. -/
def pznFails (L : L64Words) (T : List (BitVec 64)) (slow : Binary64 → BitVec 64 → Bool)
    (x : Binary64) (n : BitVec 64) : Bool :=
  if pq64FastNCRW (word64 x) n then
    if pfThOK (pfT L x (cvt64F n)).1 then
      if decide (word64 (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).1 =
          word64 (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).2)
      then false else slow x n
    else slow x n
  else slow x n

/-! ## The program -/

set_option maxRecDepth 100000 in
private theorem pfTIR_eval (W : L64Words) {Γ : List Ty} (x y : Binary64) (ρ : Env Γ) :
    (pfTIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons y ρ)) =
      ((pfT W x y).1, (pfT W x y).2, ()) := by
  simp only [pfTIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pfLnIR_eval]
  rfl

set_option maxRecDepth 100000 in
theorem pznFastIR_eval (L : L64Words) (T : List (BitVec 64)) (slowName : String)
    (slowBody : Exp [.u64, .f64] .f64) (x : Binary64) (n : BitVec 64) :
    (pznFastIR L T slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons x .nil)) =
      pznRun L T (fun x n => slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons x .nil))) x n := by
  simp only [pznFastIR, pznRun, pfThOK, pq64FastNCRIR, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, pfTIR_eval, pzEIR_eval]
  rfl

set_option maxRecDepth 100000 in
theorem pznFastIR_fails (L : L64Words) (T : List (BitVec 64)) (slowName : String)
    (slowBody : Exp [.u64, .f64] .f64) (x : Binary64) (n : BitVec 64) :
    (pznFastIR L T slowName slowBody).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons x .nil)) =
      pznFails L T (fun x n => slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons x .nil))) x n := by
  have h1 : ∀ ρ : Env [.f64, .f64, .u64, .f64],
      (pfTIR L).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
    Exp.failsP_of_hasFail _ _ rfl
  have h2 : ∀ ρ : Env [.f64, .f64, .f64, .f64, .f64, .u64, .f64],
      (pzEIR T).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
    Exp.failsP_of_hasFail _ _ rfl
  simp only [pznFastIR, pznFails, pfThOK, pq64FastNCRIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, pfTIR_eval, pzEIR_eval, h1, h2, Bool.false_or, Bool.or_false, ite_self]
  rfl

/-! ## The fast path -/

private theorem bv64_or_eq_zero {a b : BitVec 64} (h : (a ||| b) = 0#64) : a = 0#64 ∧ b = 0#64 := by
  constructor <;> (ext i; have hi := congrArg (fun v => v[i]) h; simp only [BitVec.getElem_or,
    BitVec.getElem_zero, Bool.or_eq_false_iff] at hi; simp [hi])

theorem fastN_spec {ux n : BitVec 64} (h : pq64FastNCRW ux n = true) :
    0x0010000000000000 ≤ ux.toNat ∧ ux.toNat < 0x7ff0000000000000 ∧ pncSmall n = true ∧
      ux ≠ 0x3ff0000000000000#64 ∧ n ≠ 0#64 := by
  unfold pq64FastNCRW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h123, h4⟩ := bv64_or_eq_zero h
  obtain ⟨h12, h3⟩ := bv64_or_eq_zero h123
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h12
  have hx : (ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat := by
    by_contra hc; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
    exact absurd h1 (by decide)
  have hn : pncSmall n = true := by
    unfold pncSmall; rw [decide_eq_true_iff]
    by_contra hc; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
    exact absurd h2 (by decide)
  have hne0 : n ≠ 0#64 := by intro heq; simp [heq] at h4
  have hu := ux.isLt
  rw [BitVec.toNat_sub] at hx
  simp only [show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl] at hx
  refine ⟨?_, ?_, hn, fun heq => by simp [heq] at h3, hne0⟩ <;> omega

set_option maxRecDepth 100000 in
/-- **The fast path**: when Ziv's test passes, its result is `RN(x^n)`, normal; `x` is positive
normal and `|n| ≤ 2^53`. -/
theorem pzn_fast {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    {x : Binary64} {n : BitVec 64} (hf : pq64FastNCRW (word64 x) n = true)
    (ht : pfThOK (pfT L x (cvt64F n)).1 = true)
    (he : decide (word64 (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).1 =
      word64 (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).2) = true) :
    Fin64 x ∧ val x ≠ 0 ∧ |n.toInt| ≤ 2 ^ 53 ∧ |val x ^ n.toInt| < ovf64 ∧
      Fin64 (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).1 ∧
      val (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).1 =
        Model.roundAt fmt (val x ^ n.toInt) ∧
      2 ^ 52 ≤ ExecFloat.Binary.toNatBits (pzE T (pfT L x (cvt64F n)).1 (pfT L x (cvt64F n)).2).1 %
        2 ^ 63 := by
  obtain ⟨hx1, hx2, hs, -, -⟩ := fastN_spec hf
  obtain ⟨fx, hpos, hlo⟩ := pz_x hx1 hx2
  have hle : |n.toInt| ≤ 2 ^ 53 := (pncSmall_iff n).1 hs
  obtain ⟨fy, vy⟩ := cvt64_small hle
  have hy : |val (cvt64F n)| ≤ 2 ^ 64 := by
    rw [vy]
    have : ((|n.toInt| : ℤ) : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hle
    rw [← Int.cast_abs]; linarith only [this]
  have hpw : powR (val x) (val (cvt64F n)) = val x ^ n.toInt := by
    unfold powR; rw [vy, Real.rpow_intCast]
  obtain ⟨hov, fz, hz, hn⟩ := pz_fastV hL hord hT fx hpos hlo fy hy ht he
  rw [hpw] at hov hz
  exact ⟨fx, hpos.ne', hle, hov, fz, hz, hn⟩

/-- Off the fast path, `pznRun` is `slow`. -/
theorem pzn_off {L : L64Words} {T : List (BitVec 64)} {slow : Binary64 → BitVec 64 → Binary64}
    {x : Binary64} {n : BitVec 64} (h : Fin64 x → 0 < val x → n ≠ 0#64 → False) :
    pznRun L T slow x n = slow x n := by
  unfold pznRun
  cases hf : pq64FastNCRW (word64 x) n
  · rfl
  · obtain ⟨hx1, hx2, -, -, hn0⟩ := fastN_spec hf
    obtain ⟨fx, hpos, -⟩ := pz_x hx1 hx2
    exact (h fx hpos hn0).elim

/-- **`pown`'s special values** of `pznRun` are those of `slow`, which the fast path never
meets. -/
theorem pzn_ends {L : L64Words} {T : List (BitVec 64)} {slow : Binary64 → BitVec 64 → Binary64}
    (h : PownEnds64 slow) : PownEnds64 (pznRun L T slow) := by
  dsimp only [PownEnds64, PownEnds, PZero, PInf] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x => ?_, fun x n hn hn0 => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 => ?_⟩
  · rw [pzn_off (n := 0) fun _ _ h0 => h0 rfl]; exact h1 x
  · rw [pzn_off fun fx _ _ => nan_not_fin hn fx]; exact h2 x n hn hn0
  · rw [pzn_off fun _ hp _ => hp.ne' hx.2]; exact h3 x n hx hn0
  · rw [pzn_off fun fx _ _ => Bool.false_ne_true (hx.1.symm.trans fx)]; exact h4 x n hx hn0

/-- On the fast path, a run is correctly rounded. -/
theorem pzn_exact {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    {slow : Binary64 → BitVec 64 → Binary64} {slowF : Binary64 → BitVec 64 → Bool}
    {x : Binary64} {n : BitVec 64}
    (hslow : slowF x n = false → RN64 (slow x n) (val x ^ n.toInt))
    (hf : pznFails L T slowF x n = false) :
    RN64 (pznRun L T slow x n) (val x ^ n.toInt) := by
  unfold pznRun
  unfold pznFails at hf
  split_ifs at hf ⊢ with h1 h2 h3
  · obtain ⟨-, -, -, hov, fz, hz, -⟩ := pzn_fast hL hord hT h1 h2 h3
    exact ⟨fun _ => ⟨fz, hz⟩, fun h => absurd h (not_le.2 hov)⟩
  all_goals exact hslow hf

theorem pzn_noFail {L : L64Words} {T : List (BitVec 64)} {slowF : Binary64 → BitVec 64 → Bool}
    {x : Binary64} {n : BitVec 64} (h : slowF x n = false) : pznFails L T slowF x n = false := by
  unfold pznFails
  split_ifs <;> first | rfl | exact h

/-! ## The function -/

/-- **`pown_cr` on the fast path**, around a correctly rounded `pown` `C` as the C function
`slowName`. -/
def pzPownCR {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    (slowName thm : String) (C : CertifiedPownCR) : CertifiedPownCR where
  fn := ⟨"mathri_pown_cr", pznFastIR L T slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have hev : ∀ x n, Fn2ND.run ⟨"mathri_pown_cr", pznFastIR L T slowName C.fn.body⟩ x n =
        pznRun L T C.fn.run x n := fun x n => pznFastIR_eval L T slowName C.fn.body x n
    have hfl : ∀ x n, Fn2ND.fails ⟨"mathri_pown_cr", pznFastIR L T slowName C.fn.body⟩ x n =
        pznFails L T C.fn.fails x n := fun x n => pznFastIR_fails L T slowName C.fn.body x n
    refine ⟨fun x n fx hx0 hf => ?_, ?_, fun x n h1 h2 => ?_⟩
    · rw [hev]; rw [hfl] at hf
      exact pzn_exact hL hord hT (fun h => C.sound.1 x n fx hx0 h) hf
    · rw [show Fn2ND.run ⟨"mathri_pown_cr", pznFastIR L T slowName C.fn.body⟩ =
          pznRun L T C.fn.run from funext fun x => funext fun n => hev x n]
      exact pzn_ends C.sound.2.1
    · rw [hfl]; exact pzn_noFail (C.sound.2.2 x n h1 h2)

end Mathri.Pow.F64.LnCR
