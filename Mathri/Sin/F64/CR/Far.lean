/-
The correctly rounded binary64 `sin` and `cos` outside the first stage's range (`Mathri.Sin.F64.CR.QuickFn`),
with FMA in round-to-nearest: below `lo` the result is `x`, or `1` for `cos`; from `2^30` up the Payne–Hanek
reduction and the kernel of `Mathri.Sin.F64.AnyMode.Full`, which hold in every mode, and a rounding test.
What the test does not decide, and any other input, goes to a program of the same function, called cold.
This one is not, so a vector runs it once on all its lanes there.
-/
module

public import Mathri.Sin.F64.AnyMode.Full
public import Mathri.Sin.F64.CR.QuickFn
import Mathri.Sin.F64.AnyMode.FullSpec
import Mathri.Sin.F64.CR.Tiny
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The word of `2^30`. -/
def wFar : BitVec 64 := 0x41d0000000000000#64

/-- The result `h + l` where the test passes, else `s`. -/
def farSel (h l s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wAhE2) h l)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wAhE2) h l)) then h + l
  else s

/-- The function, over `slow`. -/
noncomputable def farF (ws : List (BitVec 64)) (cos : Bool) (lo : BitVec 64) (slow : Binary64 → Binary64)
    (x : Binary64) : Binary64 :=
  if alt64Cond lo x then if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x
  else if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wFar).toNat <
      (wAnInf - wFar).toNat then
    farSel (ahHL ws .nearest (if cos then 64#32 else 0#32) x).1 (ahHL ws .nearest (if cos then 64#32 else 0#32) x).2
      (slow x)
  else slow x

/-! ## The program -/

/-- `ahHL` from `2^30` up, on `[ax, ux, x]`. -/
def farHLIR (ws : List (BitVec 64)) (off : BitVec 32) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"]) phRedIR
    (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "trig64_any_head" .hot
      (ahKerIR ws) (.tcons (.iadd (v# 2) (.word off)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

private theorem farHLIR_eval (ws : List (BitVec 64)) (off : BitVec 32) (x : Binary64) (hc : ¬ alt64Cond wAnHi x) :
    (farHLIR ws off).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((ahHL ws .nearest off x).1, (ahHL ws .nearest off x).2, ()) := by
  have h := phRedIR_evalM .nearest x
  have e : ahRed .nearest x = phRed .nearest x := by unfold ahRed; rw [ite_eq_right hc]
  rw [← Exp.evalM_nearest]
  simp only [farHLIR, Exp.evalM]
  rw [h]
  simp only [Env.pushT, List.reverseAux, Env.get, ahKerIR_evalM, ahHL, e]

/-- The body around `hl`, the program of `(h, l)`. -/
def farBody (cos : Bool) (lo : BitVec 64) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (sname : String)
    (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Outside the range of the first stage: the tiny and the huge inputs.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.ult (v# 0) (.word lo))
      (.note (.rem (if cos then "cos x rounds to 1." else "sin x rounds to x."))
        (if cos then .f64 0x3ff0000000000000 else .flag .underflow (v# 2) (v# 2)))
      (.ite (.expect (.ult (.isub (v# 0) (.word wFar)) (.word (wAnInf - wFar))) true)
        (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) hl
          (.note (.rem "Rounding test: y = h + l is the result if h + l moved down and up by more than its \
              error rounds to the same double.") <|
            .let_ "y" (.add64 (v# 1) (v# 0))
          (.let_ "lb" (.add64 (v# 2) (.fma64 (v# 2) (.neg64 (.f64 wAhE2)) (v# 1)))
          (.let_ "ub" (.add64 (v# 3) (.fma64 (v# 3) (.f64 wAhE2) (v# 2)))
            (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 2)
              (qkSlow sname slow (v# 7)))))))
        (qkSlow sname slow (v# 2)))))

/-- The program. -/
def farFn (ws : List (BitVec 64)) (cos : Bool) (lo : BitVec 64) (name sname : String) (slow : Fn1D) : Fn1D :=
  ⟨name, farBody cos lo (farHLIR ws (if cos then 64#32 else 0#32)) sname slow.body⟩

private theorem farBody_eval (cos : Bool) (lo : BitVec 64) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]))
    (sname : String) (slow : Exp [.f64] .f64) (x h l : Binary64)
    (e : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wFar).toNat <
      (wAnInf - wFar).toNat → hl.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = (h, l, ())) :
    (farBody cos lo hl sname slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if alt64Cond lo x then if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x
      else if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wFar).toNat <
          (wAnInf - wFar).toNat then
        farSel h l (slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil))
      else slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  unfold env3 at e
  unfold farBody alt64Cond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, qkSlow_eval]
  by_cases h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < lo.toNat
  · rw [ite_eq_left h1, ite_eq_left h1]; cases cos <;> rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wFar).toNat <
      (wAnInf - wFar).toNat
  · rw [ite_eq_left h2, ite_eq_left h2]
    erw [e h2]
    rfl
  · rw [ite_eq_right h2, ite_eq_right h2]

private theorem far_range {x : Binary64}
    (h : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wFar).toNat <
      (wAnInf - wFar).toNat) : ¬ alt64Cond wAnHi x ∧ ¬ alt64Cond wAnLo x ∧ alt64Cond wAnInf x := by
  unfold alt64Cond
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, word64_abs_toNat, show wFar.toNat = 1053 * 2 ^ 52 from rfl,
    show (wAnInf - wFar).toNat = 994 * 2 ^ 52 from rfl] at h
  rw [word64_abs_toNat, show wAnHi.toNat = 1052 * 2 ^ 52 from rfl, show wAnLo.toNat = 996 * 2 ^ 52 from rfl,
    show wAnInf.toNat = 2047 * 2 ^ 52 from rfl]
  omega

theorem farFn_run (ws : List (BitVec 64)) (cos : Bool) (lo : BitVec 64) (name sname : String) (slow : Fn1D)
    (x : Binary64) : (farFn ws cos lo name sname slow).run x = farF ws cos lo slow.run x :=
  farBody_eval cos lo _ sname slow.body x _ _ fun h => farHLIR_eval ws _ x (far_range h).1

/-! ## The promise -/

/-- Where the far stage answers by itself: the tiny inputs, and a value rounded to nearest. -/
theorem farF_cases {T : D1Tab} {cos : Bool} {lo : BitVec 64} {slow : Binary64 → Binary64} {x : Binary64} {v : ℝ}
    (near : 1 / 2 ^ 27 ≤ |val x| → Fin64 x → NearDD (ExecFloat.Binary.ofNatBits wAhE2)
      (ahHL T.ws .nearest (if cos then 64#32 else 0#32) x).1 (ahHL T.ws .nearest (if cos then 64#32 else 0#32) x).2
      v (408 / 2 ^ 69) (371 / 2 ^ 69)) (low : 1 / 2 ^ 27 ≤ |val x| → Fin64 x → 1 / 2 ^ 61 ≤ |v|) (high : |v| ≤ 1) :
    farF T.ws cos lo slow x = slow x ∨
      (alt64Cond lo x ∧ farF T.ws cos lo slow x =
        if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x) ∨
      (Fin64 x ∧ 1 / 2 ^ 27 ≤ |val x| ∧ Fin64 (farF T.ws cos lo slow x) ∧
        val (farF T.ws cos lo slow x) = Model.roundAt fmt v) := by
  unfold farF
  generalize ahHL T.ws .nearest (if cos then 64#32 else 0#32) x = P at near ⊢
  by_cases h1 : alt64Cond lo x
  · rw [ite_eq_left h1]; exact .inr (.inl ⟨h1, rfl⟩)
  rw [ite_eq_right h1]
  by_cases h3 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wFar).toNat <
      (wAnInf - wFar).toNat
  swap
  · rw [ite_eq_right h3]; exact .inl rfl
  rw [ite_eq_left h3]
  unfold farSel
  by_cases h4 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wAhE2) P.1 P.2)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wAhE2) P.1 P.2))
  swap
  · rw [ite_eq_right h4]; exact .inl rfl
  rw [ite_eq_left h4]
  obtain ⟨-, r2, r3⟩ := far_range h3
  have hx := anInf_cond r3
  have hlo := (anLo_cond hx).2 r2
  have H := near hlo hx
  obtain ⟨f, e⟩ := qk_test H.fh H.fl H.fE H.hE (by norm_num) (by norm_num) (by norm_num) H.hv H.hl
    (le_trans (by norm_num) (low hlo hx)) (high.trans (by norm_num)) (by rw [qk_eq_of_bits h4])
  exact .inr (.inr ⟨hx, hlo, f, e⟩)

/-- **`sin`**: correctly rounded over a correctly rounded `slow`. -/
theorem farSin_spec (name sname : String) {slow : Fn1D} (hs : SinSpec64CR slow.run) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) :
    SinSpec64CR (farFn T.ws false 0x3e50000000000000#64 name sname slow).run := by
  have key := fun x => farF_cases (T := T) (cos := false) (lo := 0x3e50000000000000#64) (slow := slow.run) (x := x)
    (v := Real.sin (val x)) (fun hlo hx => (ahSin_near hok hcr .nearest hx hlo).1) (fun hlo hx => sin_low_all hx hlo)
    (Real.abs_sin_le_one _)
  have lo : ∀ {x : Binary64}, Fin64 x → alt64Cond 0x3e50000000000000#64 x → |val x| < 1 / 2 ^ 26 := by
    intro x hx h
    unfold alt64Cond at h
    rw [word64_abs_toNat, show (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 from rfl] at h
    have := abs_lt_of_word hx (T := 997) (by norm_num) (by have := toNatBits_lt64 x; omega)
    rwa [show (2 : ℝ) ^ (((997 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 26 by norm_num] at this
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> rw [farFn_run]
  · rcases key x with h | ⟨h1, h⟩ | ⟨-, -, h1, h2⟩
    · rw [h]; exact hs.1 x hx
    · rw [h]
      refine ⟨hx, ?_⟩
      change val x = _
      by_cases h0 : val x = 0
      · rw [h0, Real.sin_zero]; exact (Model.roundAt_zero fmt .nearest).symm
      · exact (roundAt_sin_tiny64 (onGrid_val hx) h0 (lo hx h1)).symm
    · exact ⟨h1, h2⟩
  · rcases key x with h | ⟨h1, -⟩ | ⟨h, -⟩
    · rw [h]; exact hs.2.1 x hx
    · exact absurd (anInf_cond (lt_trans h1 (by decide))) hx
    · exact absurd h hx
  · rcases key x with h | ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]; exact hs.2.2 x hx h0
    · rw [h]; rfl
    · rw [h0, abs_zero] at h; norm_num at h

end Mathri.Sin
