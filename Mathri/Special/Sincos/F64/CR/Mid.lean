/-
What the rounding test of `sincos` does not decide goes first to a second kernel, twice as long and about six times as
accurate (`Mathri.Sin.F64.AnyMode.MidFn`), with a test of its own, and only then to the slow path: `midSlow` puts it in
front of the slow path of one function and keeps the promise of that.
-/
module

public import Mathri.Special.Sincos.F64.CR.Fn
public import Mathri.Sin.F64.AnyMode.MidFn

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The name of its test. -/
def midBoundsName (fma : Bool) : String := if fma then "trig64_any_stage2_bounds" else "trig64_any_nf_stage2_bounds"

/-- The program `S` behind `hl`, on `[x]`, and its test. -/
def midSlow (fma : Bool) (name sname : String) (hl : Exp [.f64] (.tup [.f64, .f64])) (S : Fn1D) : Fn1D := ⟨name,
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64))) (.word wAnLo)) (.word (wAnInf - wAnLo))) true)
    (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) hl (testedIR fma wMidE (midBoundsName fma) sname S.body
      (v# 1) (v# 0) (v# 4)))
    (.call (ps := [.f64]) (params := ["x"]) sname .cold S.body (.tcons (v# 0) .tnil))⟩

theorem midSlow_runM (fma : Bool) (name sname : String) {hl : Exp [.f64] (.tup [.f64, .f64])} (S : Fn1D) (m : Mode)
    (x : Binary64) {HL : Binary64 × Binary64}
    (h : hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (HL.1, HL.2, ())) :
    (midSlow fma name sname hl S).runM m x =
      if inMid x then tested fma m (ExecFloat.Binary.ofNatBits wMidE) HL.1 HL.2 (S.runM m x) else S.runM m x := by
  unfold midSlow Fn1D.runM inMid
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs
  · erw [h]
    simp only [Env.pushT, List.reverseAux]
    rw [testedIR_evalM (X := x) (hX := fun _ _ => rfl)]
    rfl
  · rfl

/-- **What holds of the slow path and of every rounding holds of the two together.** -/
theorem midSlow_cases {fma : Bool} {name sname : String} {hl : Exp [.f64] (.tup [.f64, .f64])} {S : Fn1D} {m : Mode}
    {x : Binary64} {HL : Binary64 × Binary64} {v : ℝ}
    (h : hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (HL.1, HL.2, ()))
    (near : Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wMidE) HL.1 HL.2 v (108 / 2 ^ 69) (70 / 2 ^ 69)) :
    (midSlow fma name sname hl S).runM m x = S.runM m x ∨
      (Fin64 x ∧ 1 / 2 ^ 27 ≤ |val x| ∧ IsRound m v ((midSlow fma name sname hl S).runM m x)) := by
  rw [midSlow_runM fma name sname S m x h]
  by_cases hc : inMid x
  · rw [ite_eq_left hc]
    obtain ⟨hx, h'⟩ := (mid_iff x).1 hc
    have hlo := (anLo_cond hx).2 h'
    unfold tested
    split_ifs with h1
    exacts [.inr ⟨hx, hlo, bnd_spec (near hx hlo) h1⟩, .inl rfl]
  · exact .inl (ite_eq_right hc)

/-- **To nearest, the sine.** -/
theorem midSlow_sin {fma : Bool} {name sname : String} {hl : Exp [.f64] (.tup [.f64, .f64])} {S : Fn1D}
    {HL : Binary64 → Binary64 × Binary64}
    (h : ∀ x, hl.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ((HL x).1, (HL x).2, ()))
    (near : ∀ {x}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wMidE) (HL x).1 (HL x).2 (Real.sin (val x)) (108 / 2 ^ 69) (70 / 2 ^ 69))
    (H : SinSpec64CR (S.runM .nearest)) : SinSpec64CR ((midSlow fma name sname hl S).runM .nearest) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;>
    rcases midSlow_cases (fma := fma) (name := name) (sname := sname) (S := S) (h x) near with e | ⟨a, b, c⟩
  · rw [e]; exact H.1 x hx
  · exact rn_of_isRound (Real.abs_sin_le_one _) c
  · rw [e]; exact H.2.1 x hx
  · exact absurd a hx
  · rw [e]; exact H.2.2 x hx h0
  · rw [h0, abs_zero] at b; norm_num at b

/-- **To nearest, the cosine.** -/
theorem midSlow_cos {fma : Bool} {name sname : String} {hl : Exp [.f64] (.tup [.f64, .f64])} {S : Fn1D}
    {HL : Binary64 → Binary64 × Binary64}
    (h : ∀ x, hl.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ((HL x).1, (HL x).2, ()))
    (near : ∀ {x}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wMidE) (HL x).1 (HL x).2 (Real.cos (val x)) (108 / 2 ^ 69) (70 / 2 ^ 69))
    (H : Cos.CosSpec64CR (S.runM .nearest)) : Cos.CosSpec64CR ((midSlow fma name sname hl S).runM .nearest) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    rcases midSlow_cases (fma := fma) (name := name) (sname := sname) (S := S) (h x) near with e | ⟨a, b, c⟩
  · rw [e]; exact H.1 x hx
  · exact rn_of_isRound (Real.abs_cos_le_one _) c
  · rw [e]; exact H.2 x hx
  · exact absurd a hx

/-- **In a directed mode, both.** -/
theorem midSlow_dir {fma : Bool} {n1 n2 n3 n4 : String} {hls hlc : Exp [.f64] (.tup [.f64, .f64])} {S C : Fn1D} {m : Mode}
    {HS HC : Binary64 → Binary64 × Binary64}
    (es : ∀ x, hls.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ((HS x).1, (HS x).2, ()))
    (ec : ∀ x, hlc.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ((HC x).1, (HC x).2, ()))
    (ns : ∀ {x}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wMidE) (HS x).1 (HS x).2 (Real.sin (val x)) (108 / 2 ^ 69) (70 / 2 ^ 69))
    (nc : ∀ {x}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wMidE) (HC x).1 (HC x).2 (Real.cos (val x)) (108 / 2 ^ 69) (70 / 2 ^ 69))
    (H : Spec64Dir m fun x => (S.runM m x, C.runM m x)) :
    Spec64Dir m fun x => ((midSlow fma n1 n2 hls S).runM m x, (midSlow fma n3 n4 hlc C).runM m x) := by
  have cs := fun x => midSlow_cases (fma := fma) (name := n1) (sname := n2) (S := S) (es x) ns
  have cc := fun x => midSlow_cases (fma := fma) (name := n3) (sname := n4) (S := C) (ec x) nc
  obtain ⟨ds, dc, dn, dz⟩ := H
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> dsimp only
  · rcases cs x with e | ⟨-, -, c⟩
    · rw [e]; exact ds x hx h0
    · exact c
  · rcases cc x with e | ⟨-, -, c⟩
    · rw [e]; exact dc x hx
    · exact c
  · rcases cs x with e | ⟨a, -, -⟩
    · rcases cc x with e' | ⟨a, -, -⟩
      · rw [e, e']; exact dn x hx
      · exact absurd a hx
    · exact absurd a hx
  · rcases cs x with e | ⟨-, b, -⟩
    · rw [e]; exact dz x hx h0
    · rw [h0, abs_zero] at b; norm_num at b

end Mathri.Special.Sincos
