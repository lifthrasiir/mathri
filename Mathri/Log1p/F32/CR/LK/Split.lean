/-
The scalar `log1pf`, `log2p1f` and `log10p1f` with FMA (docs/log1pf.md): the kernel `LK` at `1 + x` for
`|x| ≥ 2^-7`, as `Mathri.Log.LK.log1pFn`, but with the small arm of `Mathri.Log1p.F32.CR.LK.Arms` in line
for `2^-120 < |x| < 2^-7`, where `log1pFn` calls its slow program:

    |x| ≥ 2^-7:   k = the kernel at 1 + x       rnd k,  if it is rnd (k + 2^-38)
    otherwise:    k = the polynomial at x       rnd (k - k·2^-41), if it is rnd (k + k·2^-41)
    else f(x)

For `log1pf` (`tn`) a product serves `|x| < 2^-25`, in every mode (`Mathri.Log1p.tinyArmIR`). The two arms are
apart, unlike those of `armFn`, which are for lanes: the typical inputs run the code of `log1pFn`.
-/
module

public import Mathri.Log1p.F32.CR.LK.ArmsFn
public import Mathri.Log.F32.CR.LK.OnePlus

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The small arm alone -/

/-- `2^-120 < |x| < 2^-7`. The bound is not a power of two, so that the C compiler does not share part of the
test with `opTest`'s, in front of the typical inputs. -/
def smTest (x : Binary32) : Bool :=
  decide (((wordF x &&& 0x7fffffff#32) - 0x03800001#32).toNat < (0x387fffff#32).toNat)

theorem smTest_arm {x : Binary32} (h : smTest x = true) : armTest x = true ∧ armSmall x = true := by
  have hn : (wordF x &&& 0x7fffffff#32).toNat = (wordF x).toNat % 2 ^ 31 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 31
  have hw : (wordF x).toNat < 2 ^ 32 := (wordF x).isLt
  unfold smTest at h
  rw [decide_eq_true_eq, BitVec.toNat_sub, hn, show (0x03800001#32).toNat = 0x03800001 from rfl,
    show (0x387fffff#32).toNat = 0x387fffff from rfl] at h
  constructor
  · unfold armTest
    rw [ite_eq_left (by
      rw [BitVec.toNat_sub, hn, show (0x03800000#32).toNat = 0x03800000 from rfl,
        show (0x7c000000#32).toNat = 0x7c000000 from rfl]
      omega), decide_eq_true_eq, show (0xbf800000#32).toNat = 0xbf800000 from rfl]
    omega
  · unfold armSmall
    rw [decide_eq_true_eq, hn, show (0x3c000000#32).toNat = 0x3c000000 from rfl]
    omega

/-- The small arm where its test holds and its ends agree, else `f`. -/
def smF (m : Mode) (S : SmWords) (f : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if smTest x then
    if rndM m (lpMaM false m (smKerM false m S (extM m x)) (f64w wSmN) (smKerM false m S (extM m x))) =
        rndM m (lpMaM false m (smKerM false m S (extM m x)) (f64w wSmE) (smKerM false m S (extM m x))) then
      rndM m (lpMaM false m (smKerM false m S (extM m x)) (f64w wSmN) (smKerM false m S (extM m x)))
    else f x
  else f x

/-- It is `armShell` there. -/
theorem smF_eq (m : Mode) (W : Words) (S : SmWords) (f : Binary32 → Binary32) (x : Binary32) :
    smF m S f x = if smTest x then armShell false m W S f x else f x := by
  unfold smF
  by_cases h : smTest x = true
  · obtain ⟨h1, h2⟩ := smTest_arm h
    rw [ite_eq_left h, ite_eq_left h]
    unfold armShell armLo armHi armKer
    simp only [h1, h2, ↓reduceIte]
  · rw [ite_eq_right h, ite_eq_right h]

theorem smF_isRound (m : Mode) {W : Words} {S : SmWords} {lam : ℝ} (hW : OK lam W) (hS : SmOK lam S)
    {f : Binary32 → Binary32} {x : Binary32} (h0 : F32.val x ≠ 0)
    (hf : F32.IsRound m (lam * Real.log (1 + F32.val x)) (f x)) :
    F32.IsRound m (lam * Real.log (1 + F32.val x)) (smF m S f x) := by
  rw [smF_eq m W]
  split_ifs
  · exact armShell_isRound false m hW hS h0 hf
  · exact hf

theorem smF_else (m : Mode) (S : SmWords) {f : Binary32 → Binary32} {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ -1 < F32.val x ∧ F32.val x ≠ 0)) : smF m S f x = f x := by
  unfold smF
  rw [ite_eq_right fun ht => h ?_]
  obtain ⟨hx, h1, h2, -⟩ := armTest_spec (smTest_arm ht).1
  exact ⟨hx, h1, fun h0 => by rw [h0, abs_zero] at h2; norm_num at h2⟩

/-! ## The program -/

/-- `x` off `|x| ≥ 2^-7`, in the context `[ux, x]`: the small arm in front of the slow program. -/
def smBodyIR (S : SmWords) (slow : String) (f : Fn1) : Exp [.u32, .f32] .f32 :=
  .note (.rem "|x| < 2^-7: the result lies in k*(1 -+ 2^-41). If both ends round to the same number,") <|
  .note (.rem "it is the result.") <|
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x03800001#32)) (.word 0x387fffff#32))
    (.let_ "X" (.ext (v# 1))
    (.let_ "k" (smKerIR false S)
    (.let_ "A" (.rnd (lpMaIR false (v# 0) (.f64 wSmN) (v# 0)))
    (.let_ "B" (.rnd (lpMaIR false (v# 1) (.f64 wSmE) (v# 1)))
    (.ite (.expect (.eq (.bits (v# 1)) (.bits (v# 0))) true) (v# 1) (slowIR slow f (v# 5)))))))
    (slowIR slow f (v# 1))

/-- The function that runs where `|x| < 2^-7` or `x` is special. It is one of its own, in line, so that its
constants are not loaded for the other inputs. -/
def smFn (tn : Bool) (S : SmWords) (f : Fn1) (slow name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (if tn then Mathri.Log1p.tinyArmIR (v# 1) (smBodyIR S slow f) else smBodyIR S slow f)⟩

/-- The logarithm of `1 + x` in the base `W`, with the slow program `f`. -/
def splitFn (tn : Bool) (W : Words) (S : SmWords) (f : Fn1) (slow small name : String) : Fn1 :=
  lkFn W opTestIR (.add64 (.f64 wOne64) (.ext (v# 1))) f slow
    (.call (ps := [.f32]) (params := ["x"]) small .hot (smFn tn S f slow small).body (.tcons (v# 1) .tnil)) name

private theorem bits_eq (y z : Binary32) : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) =
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) ↔ y = z := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt y),
    Nat.mod_eq_of_lt (F32.bits32_lt z)] at h'
  rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h', ExecFloat.Binary.ofNatBits_toNatBits]

private theorem smBodyIR_evalM (m : Mode) (S : SmWords) (slow : String) (f : Fn1) (x : Binary32) :
    (smBodyIR S slow f).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = smF m S (f.runM m) x := by
  unfold smBodyIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, lpMaIR_evalM, smKerIR_evalM, slowIR_evalM, bits_eq]
  unfold smF smTest
  simp only [decide_eq_true_eq]
  rfl

/-- **The program in the mode `m` is the model.** -/
theorem splitFn_runM (tn : Bool) (m : Mode) (W : Words) (S : SmWords) (f : Fn1) (slow small name : String) :
    (splitFn tn W S f slow small name).runM m =
      lkShell m W opTest (opArg m) (f.runM m) (armSlow tn m (smF m S (f.runM m))) :=
  lkFn_runM m W f slow name (fun x => by
    simp only [opTestIR, Exp.evalM, Env.get, decide_eq_true_eq]; rfl) (fun _ => rfl) (fun x => by
    cases tn
    · exact smBodyIR_evalM m S slow f x
    · exact Mathri.Log1p.tinyArmIR_evalM m rfl (smBodyIR_evalM m S slow f x))

/-- **The rounding of `λ·log(1 + x)`**, where `f x` and `g x` are. -/
theorem splitShell_isRound (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {f g : Binary32 → Binary32}
    {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x)
    (hf : F32.IsRound m (lam * Real.log (1 + F32.val x)) (f x))
    (hg : F32.IsRound m (lam * Real.log (1 + F32.val x)) (g x)) :
    F32.IsRound m (lam * Real.log (1 + F32.val x)) (lkShell m W opTest (opArg m) f g x) := by
  cases ht : opTest x with
  | false => rw [lkShell_rest m W _ f g ht]; exact hg
  | true =>
    have e : lkShell m W opTest (opArg m) f g x = lkShell m W opTest (opArg m) f f x := by
      unfold lkShell; rw [ite_eq_left ht, ite_eq_left ht]
    rw [e]
    exact opShell_isRound m h hx h1 hf

/-- On the zeros and off the domain the program is `g`. -/
theorem splitShell_else (m : Mode) (W : Words) (f g : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ -1 < F32.val x ∧ F32.val x ≠ 0)) :
    lkShell m W opTest (opArg m) f g x = g x :=
  lkShell_rest m W _ f g (by rw [Bool.eq_false_iff]; exact fun ht => h (opTest_spec ht))

end Mathri.Log.LK
