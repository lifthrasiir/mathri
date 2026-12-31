/-
The strict interval programs select between two tests on the degree-six
kernel. In nearest-even the existing neighbor test applies. In directed
modes agreement gives the correctly rounded point and the probes locate
the other end. The integer program handles all misses and special inputs.
-/
module

public import Mathri.Cbrt.F64.IN.Directed
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cbrt.F64.InDir

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Cbrt FloatLib.Floats

set_option maxHeartbeats 600000
set_option maxRecDepth 20000

def test (l h p n : BitVec 64) : BitVec 64 :=
  (l ^^^ h) ||| (((p ^^^ n) ^^^ 1#64) &&& 1#64)

private theorem passed {l h p n : BitVec 64} (he : test l h p n = 0#64) : l = h ∧ p ≠ n := by
  unfold test at he
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff] at he
  refine ⟨he.1, fun eq => ?_⟩
  rw [eq, BitVec.xor_self] at he
  exact absurd he.2 (by decide)

def accept (m : Mode) (fma : Bool) (w : BitVec 64) : BitVec 64 :=
  test (bits64 (Directed.lo m fma w)) (bits64 (Directed.hi m fma w))
    (bits64 (probe m (dG w))) (bits64 (reverseProbe m (dG w)))

def result (m : Mode) (fma : Bool) (slow : Binary64 → Binary64 × Binary64)
    (x : Binary64) : Binary64 × Binary64 :=
  if dNormal (bits64 x) then
    if accept m fma (bits64 x) = 0 then pair m (dG (bits64 x)) (Directed.lo m fma (bits64 x))
    else slow x
  else slow x

private theorem remaining {m : Mode} (hn : m ≠ .nearest) (ha : m ≠ .nearestAway) :
    m = .down ∨ m = .up ∨ m = .towardZero ∨ m = .away := by
  cases m <;> first | contradiction | decide

theorem result_spec {slow : Binary64 → Binary64 × Binary64} (hS : CbrtSpec64In slow)
    (m : Mode) (hm : m ≠ .nearest) (fma : Bool) : CbrtSpec64In (result m fma slow) := by
  obtain ⟨hin, hinf, hninf, hnan, hz⟩ := hS
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → result m fma slow x = slow x := by
    intro x hx
    unfold result
    rw [ite_eq_right (fun h => hx ⟨(w_red h).1, (w_red h).2.1⟩)]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold result
    split_ifs with h he
    · obtain ⟨ha, hd⟩ := passed he
      have hna : m ≠ .nearestAway := by
        rintro rfl
        obtain ⟨-, -, _, _, R⟩ := w_red h
        exact hd (congrArg bits64 (near_eq R.fg R.g1 R.g2))
      exact directed_encl m (remaining hm hna)
        fma h ha
    · exact hin x hx
    · exact hin x hx
  · rw [hslow _ (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [hslow _ (fun h => absurd h.1 (by decide))]; exact hninf
  · rw [hslow x (fun h => sp64_nan_not_fin hx h.1)]; exact hnan x hx
  · rw [hslow x (fun h => h.2 h0)]; exact hz x hx h0

/-- Check agreement and opposite low bits of the two probes. -/
def checkIR {Γ : List Ty} (l h g : Exp Γ .f64) : Exp Γ .bool :=
  let p : Exp Γ .u64 := .bits64 (.add64 g (.f64 0x0010000000000000))
  let n : Exp Γ .u64 := .bits64 (.sub64 g (.f64 0x0010000000000000))
  .eq (.or (.xor (.bits64 l) (.bits64 h))
    (.and (.xor (.xor p n) (.word 1#64)) (.word 1#64))) (.word 0#64)

def finishIR {Γ : List Ty} (g : Var Γ .f64) :
    Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "d" (.note (.rem "Signed word step on upper rounding, zero on lower rounding.")
    (.isub (.bits64 (.add64 (.var g.succ) (.f64 0x0010000000000000))) (.bits64 (.var g.succ)))) <|
  .let_ "low" (.isub (.bits64 (v# 1)) (v# 0)) <|
  .let_ "step" (.or (.isub (.word 0#64) (.shr (.bits64 (.var g.succ.succ.succ)) 63)) (.word 1#64)) <|
  .tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (.iadd (v# 1) (v# 0))) .tnil)

def nFn (slow : Fn1DI) (slowName name : String) : Fn1DI := ⟨name,
  .let_ "w" (.bits64 (v# 0)) <|
  .let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    (n6LetsIR (desc := "\nP ~= cbrt(x)/g - 1, within 25*2^-64.") <|
      (.let_ "eps" (.f64 (Directed.eps false)) <|
       .let_ "lo" (.add64 (v# 6) (.mul64 (v# 6) (.sub64 (v# 1) (v# 0)))) <|
       .ite (.expect (checkIR (v# 0) (.add64 (v# 7)
         (.mul64 (v# 7) (.add64 (v# 2) (v# 1)))) (v# 7)) true)
         (finishIR (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
         (slow.cold slowName (v# 14))))
    (slow.cold slowName (v# 2))⟩

def dFn (slow : Fn1DI) (slowName name : String) : Fn1DI := ⟨name,
  .let_ "w" (.bits64 (v# 0)) <|
  .let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    (d6LetsIR (desc := "\nP ~= cbrt(x)/g - 1, within 25*2^-64.") <|
      (.let_ "eps" (.f64 (Directed.eps true)) <|
       .let_ "lo" (.fma64 (v# 4) (.sub64 (v# 1) (v# 0)) (v# 4)) <|
       .ite (.expect (checkIR (v# 0) (.fma64 (v# 5)
         (.add64 (v# 2) (v# 1)) (v# 5)) (v# 5)) true)
         (finishIR (.succ (.succ (.succ (.succ .zero)))))
         (slow.cold slowName (v# 12))))
    (slow.cold slowName (v# 2))⟩

theorem nFn_runM (m : Mode) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (nFn slow slowName name).runM m x = result m false (slow.runM m) x := by
  unfold nFn Fn1DI.runM n6LetsIR dGLetsIR checkIR finishIR Fn1DI.cold result
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  by_cases h : dNormal (bits64 x)
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h)]
    by_cases he : accept m false (bits64 x) = 0
    · rw [ite_eq_left he]
      split
      · rfl
      · next hne => exact (hne he).elim
    · rw [ite_eq_right he]
      split
      · next heq => exact (he heq).elim
      · rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

theorem dFn_runM (m : Mode) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (dFn slow slowName name).runM m x = result m true (slow.runM m) x := by
  unfold dFn Fn1DI.runM d6LetsIR dGLetsIR dSigIR dRIR checkIR finishIR Fn1DI.cold result
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  by_cases h : dNormal (bits64 x)
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h)]
    by_cases he : accept m true (bits64 x) = 0
    · rw [ite_eq_left he]
      split
      · rfl
      · next hne => exact (hne he).elim
    · rw [ite_eq_right he]
      split
      · next heq => exact (he heq).elim
      · rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- A uniform mode test ahead of both kernels, including in the vector program. -/
def choose (fast dir : Fn1DI) : Fn1DI :=
  ⟨fast.name, .ite .isRn fast.body dir.body⟩

theorem choose_spec (m : Mode) {fast dir : Fn1DI} (hf : CbrtSpec64In fast.run)
    (hd : m ≠ .nearest → CbrtSpec64In (dir.runM m)) : CbrtSpec64In ((choose fast dir).runM m) := by
  have e : (choose fast dir).runM m = if m = .nearest then fast.run else dir.runM m := by
    funext x
    split_ifs with h
    · subst h; rw [← Fn1DI.runM_nearest fast]; simp only [Fn1DI.runM, choose, Exp.evalM]; rfl
    · simp only [Fn1DI.runM, choose, Exp.evalM, h, decide_false]; rfl
  rw [e]
  split
  · exact hf
  · next h => exact hd h

end Mathri.Cbrt.F64.InDir
