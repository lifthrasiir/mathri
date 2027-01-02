/-
The binary64 `sincos` in round-to-nearest: for `2^-26 ≤ |x| < 2^30` the first stages of `mathri_sin_cr` and
`mathri_cos_cr` (`Mathri.Sin.qkFn`) on one reduction, each with the rounding test and the second stage of its function.
So each result is that of a program of one result (`quickIR_eval`), whose promise it keeps. Other inputs, and the
other modes, go to a program of every mode (`Mathri.Special.Sincos.crBody`), which is right to nearest too, but longer.
-/
module

public import Mathri.Special.Sincos.Spec
public import Mathri.Sin.F64.CR.QuickFn
public import Mathri.Cos.F64.CR.QuickFn
public import Mathri.IR.ModeIn
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `Mathri.Sin.qkSel`, in the context `[x, ax, l, h]`. -/
def quickSel (sname : String) (slow : Exp [.f64] .f64) : Exp [.f64, .u64, .f64, .f64] .f64 :=
  .note (.rem "Rounding test: y = h + l is the result if h + (l - 1.5*2^-62*h) and h + (l + 1.5*2^-62*h) round to the \
      same double.") <|
  .let_ "y" (.add64 (v# 3) (v# 2))
  (.let_ "lb" (.add64 (v# 4) (.fma64 (v# 4) (.neg64 (.f64 wqE)) (v# 3)))
  (.let_ "ub" (.add64 (v# 5) (.fma64 (v# 5) (.f64 wqE) (v# 4)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      (.note (.rem "The short reduction is precise enough only for |x| below about 2^37*|y|.") <|
       .ite (.expect (.ult (v# 4) (.iadd (.and (.bits64 (v# 2)) (.word (0x7fffffffffffffff#64)))
          (.word (0x0250000000000000#64)))) true)
        (v# 2) (qkSlow sname slow (v# 3)))
      (.note (.rem "The test failed: the second, full stage.") (qkSlow sname slow (v# 3))))))

private theorem quickSel_eval (sname : String) (slow : Exp [.f64] .f64) (x l h : Binary64) (ax : BitVec 64) :
    (quickSel sname slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons ax (.cons l (.cons h .nil)))) =
      qkSel ax h l (slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) := by
  simp only [quickSel, Exp.evalP, Env.get, qkSlow_eval, decide_eq_true_eq]
  rfl

/-- `quickSel`, called. -/
def quickSelIR {Γ : List Ty} (name sname : String) (slow : Exp [.f64] .f64) (h l : Exp Γ .f64) (ax : Exp Γ .u64)
    (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .u64, .f64]) (params := ["h", "l", "ax", "x"]) name .hot (quickSel sname slow)
    (.tcons h (.tcons l (.tcons ax (.tcons x .tnil))))

theorem quickSelIR_eval {Γ : List Ty} (name sname : String) (slow : Exp [.f64] .f64) (h l : Exp Γ .f64) (ax : Exp Γ .u64)
    (x : Exp Γ .f64) (ρ : Env Γ) :
    (quickSelIR name sname slow h l ax x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      qkSel (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (h.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (l.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) :=
  quickSel_eval sname slow _ _ _ _

/-- The program: `S`, `C` the second stages, `any` the program of every mode. -/
def quickIR (ws : List (BitVec 64)) (S C : Exp [.f64] .f64) (any : Exp [.f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Round-to-nearest: a short stage with a rounding test for each result.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e50000000000000#64)) (.word (0x41d0000000000000#64 - 0x3e50000000000000#64))) true)
    (.note (.rem "x = k*pi/128 + rh + rl with k = round(x*128/pi), in the low bits of kf0.") <|
      .let_ "kf0" (.fma64 (v# 1) (.f64 wMK) (.f64 wC))
    (.let_ "kf" (.sub64 (v# 0) (.f64 wC))
    (.let_ "rh" (.fma64 (v# 0) (.f64 wNP1) (v# 3))
    (.let_ "rl" (.mul64 (v# 1) (.f64 wqNP2))
    (.let_ "r" (.add64 (v# 1) (v# 0))
    (.let_ "i" (.trunc (.bits64 (v# 4)))
    (.unpack (ts := [.f64, .f64]) (names := ["hs", "ls"]) (qkCall ws (v# 0) (v# 3) (v# 2) (v# 1))
    (.note (.rem "cos x = sin(x + pi/2): 64 rows on.") <|
     .unpack (ts := [.f64, .f64]) (names := ["hc", "lc"]) (qkCall ws (.iadd (v# 2) (.word 64#32)) (v# 5) (v# 4) (v# 3))
      -- [lc, hc, ls, hs, i, r, rl, rh, kf, kf0, ax, x]
      (.tcons (quickSelIR "sincos_cr_quick_sin" "sin_cr_stage2" S (v# 3) (v# 2) (v# 10) (v# 11))
        (.tcons (quickSelIR "sincos_cr_quick_cos" "cos_cr_stage2" C (v# 1) (v# 0) (v# 10) (v# 11)) .tnil))))))))))
    (.call (ps := [.f64]) (params := ["x"]) "sincos_cr_any" .dontCare any (.tcons (v# 1) .tnil)))

/-- `2^-26 ≤ |x| < 2^30`, on the word. -/
def inQuick (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 0x3e50000000000000#64).toNat <
    (0x41d0000000000000#64 - 0x3e50000000000000#64).toNat

instance (x : Binary64) : Decidable (inQuick x) := by unfold inQuick; infer_instance

/-- **In the range the results are those of the two programs of one result.** -/
theorem quickIR_eval (ws : List (BitVec 64)) (S C : Fn1D) (any : Exp [.f64] (.tup [.f64, .f64])) (x : Binary64) :
    (quickIR ws S.body C.body any).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if inQuick x then ((qkFn "" 0x3e50000000000000#64 0#32 ws "" "" S S).run x,
        (qkFn "" 0x3e40000000000000#64 64#32 ws "" "" C C).run x, ())
      else any.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  by_cases h : inQuick x
  · have h1 := h
    unfold inQuick at h1
    have h2 : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 0x3e40000000000000#64).toNat <
        (0x41d0000000000000#64 - 0x3e40000000000000#64).toNat := by
      generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = a at h1
      rw [BitVec.toNat_sub] at h1 ⊢
      rw [show (0x3e50000000000000#64).toNat = 0x3e50000000000000 from rfl,
        show (0x41d0000000000000#64 - 0x3e50000000000000#64).toNat = 0x0380000000000000 from rfl] at h1
      rw [show (0x3e40000000000000#64).toNat = 0x3e40000000000000 from rfl,
        show (0x41d0000000000000#64 - 0x3e40000000000000#64).toNat = 0x0390000000000000 from rfl]
      omega
    rw [ite_eq_left h, qkFn_run, qkFn_run, ite_eq_left h1, ite_eq_left h2]
    unfold quickIR qkHL
    rw [BitVec.add_zero]
    simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, h1, decide_true, ite_true, qkCall_eval, quickSelIR_eval]
    simp only [qkRed]
    rfl
  · rw [ite_eq_right h]
    unfold inQuick at h
    unfold quickIR
    simp only [Exp.evalP, Env.get, h, decide_false, Bool.false_eq_true, ite_false]
    rfl

/-- `quickIR` to nearest, `any` in the other modes. -/
def quickFn (ws : List (BitVec 64)) (S C : Fn1D) (any : Fn1DI) (name : String) : Fn1DI := ⟨name,
  .ite (.expect .isRn true) (quickIR ws S.body C.body any.body)
    (.call (ps := [.f64]) (params := ["x"]) "sincos_cr_any" .dontCare any.body (.tcons (v# 0) .tnil))⟩

/-- **The program keeps the promise in every mode** when `any` does, and the second stages keep theirs. -/
theorem quickFn_spec {S C : Fn1D} (hs : SinSpec64CR S.run) (hc : Cos.CosSpec64CR C.run) {any : Fn1DI}
    (ha : ∀ m, Spec64CRM m (any.runM m)) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (name : String) (m : Mode) :
    Spec64CRM m ((quickFn T.ws S C any name).runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have e : ∀ x, (quickFn T.ws S C any name).runM .nearest x =
        if inQuick x then ((qkFn "" 0x3e50000000000000#64 0#32 T.ws "" "" S S).run x,
          (qkFn "" 0x3e40000000000000#64 64#32 T.ws "" "" C C).run x) else any.runM .nearest x := by
      intro x
      have q := quickIR_eval T.ws S C any.body x
      rw [← Exp.evalM_nearest, ← Exp.evalM_nearest] at q
      unfold quickFn Fn1DI.runM
      simp only [Exp.evalM, decide_true, ite_true]
      rw [q]
      split_ifs <;> rfl
    have s1 := qkSin_spec "" "" "" hs hs hok hcr
    have c1 := Cos.qkCos_spec "" "" "" hc hc hok hcr
    obtain ⟨⟨a1, a2, a3⟩, b1, b2⟩ := (ha .nearest).1 rfl
    refine ⟨fun _ => ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩,
      fun h => by simp at h⟩ <;> simp only [e] <;> split_ifs
    exacts [s1.1 x hx, a1 x hx, s1.2.1 x hx, a2 x hx, s1.2.2 x hx h0, a3 x hx h0, c1.1 x hx, b1 x hx, c1.2 x hx, b2 x hx]
  · have e : (quickFn T.ws S C any name).runM m = any.runM m := by
      funext x
      unfold quickFn Fn1DI.runM
      simp only [Exp.evalM, hm, decide_false, Bool.false_eq_true, ite_false]
      rfl
    rw [e]; exact ha m

end Mathri.Special.Sincos
