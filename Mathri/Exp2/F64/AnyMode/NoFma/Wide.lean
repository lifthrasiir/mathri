/-
The program of the directed modes of a binary64 exponential `_pN` without FMA, on every finite `x`
(`Mathri.Exp2.wideFn`):

    2^-56 ≤ |x| < B   the program of every mode, `fast`
    else              the shell `Mathri.Exp2.e64ShellIRG` (trivial results by the word) around the accurate
                      path of `_cr`, in integer arithmetic, so the same in every mode

(`wideF`). The accurate path is taken only next to the overflow and underflow ends of the range, where
`fast` is not proved.
-/
module

public import Mathri.Exp2.F64.Fn
public import Mathri.IR.Mode64
public import Mathri.Promise.Alt64
public import Mathri.Exp2.F64.CR.LinAcc
public import Mathri.IR.LinMode
public import Mathri.F64.Quick
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.Mode
import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The model uses `fast` from 2^-56 to the word `B`, and the shell elsewhere. -/
noncomputable def wideF (B : BitVec 64) (fast far : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if alt64Cond B x ∧ ¬alt64Cond wTiny64 x then fast x else far x

/-- The shell in any mode, around a main path of the mode. -/
theorem e64ShellIRG_evalM (m : Mode) (pool : Nat → Binary32) (hi lo : BitVec 64)
    {main : Exp MainCtx .f64} {intExact : Bool} {mainF : Binary64 → Binary64}
    (hm : ∀ (x : Binary64) (ax : BitVec 64),
      main.evalM m pool (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
        (.cons x .nil)))) = mainF x)
    (x : Binary64) :
    (e64ShellIRG hi lo main intExact).evalM m pool (.cons x .nil) = e64ShellG hi lo mainF x := by
  unfold e64ShellIRG e64ShellG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hm, ite_self]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = ux
  by_cases h1 : (ux &&& 0x7fffffffffffffff#64).toNat < hi.toNat <;>
  by_cases h2 : ux.toNat < (0x8000000000000000#64).toNat <;>
  by_cases h3 : ux.toNat < lo.toNat <;>
  simp only [h1, h2, h3, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true]

/-- For finite inputs outside the working range, the end result is a word.
Trigger the two range flags on their respective sides, with zero elsewhere. -/
def wideEndIR : Exp [.f64] .f64 :=
  let large (lo : BitVec 64) : Exp [.f64] .bool :=
    .ult (.isub (.bits64 (v# 0)) (.word lo)) (.word 0x3f50000000000000#64)
  .flag .overflow (.ite (large 0x40a0000000000000#64) (.f64 0x7fe0000000000000) (.f64 0)) <|
  .flag .underflow (.ite (large 0xc0a0000000000000#64) (.f64 1) (.f64 0)) <|
  .ite (F64.smallE 0x3c70000000000000) (.f64 wOne64)
    (.ite F64.posE (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 0))

private theorem wideEndIR_eq (m : Mode) (pool : ℕ → Binary32) (hi lo B : BitVec 64)
    (hB : 0x3c70000000000000 < B.toNat ∧ B.toNat < 0x40a0000000000000)
    (hhi : 0x3c70000000000000 ≤ hi.toNat ∧ hi.toNat ≤ 0x40a0000000000000)
    (hlo : lo.toNat ≤ 0xc0a0000000000000)
    (main : Binary64 → Binary64) (x : Binary64)
    (hout : ¬(alt64Cond B x ∧ ¬alt64Cond wTiny64 x))
    (h : (F64.quickCond B.toNat 0x40a0000000000000).evalM m pool (.cons x .nil) = true) :
    wideEndIR.evalM m pool (.cons x .nil) = e64ShellG hi lo main x := by
  obtain ⟨hx, he⟩ := F64.quickCond_spec (by omega) hB.2 (by decide) h
  have hw := toNatBits_lt64 x
  have hf := (fin_iff_word64 x).1 hx
  have h1 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  have h2 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have h3 : wTiny64.toNat = 0x3c70000000000000 := rfl
  unfold alt64Cond at hout
  rw [word64_abs_toNat, h3] at hout
  unfold e64ShellG wideEndIR F64.smallE F64.axE F64.posE
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, word64_toNat, word64_abs_toNat, h1, h2, h3,
    show (BitVec.ofNat 64 0x3c70000000000000).toNat = 0x3c70000000000000 from rfl]
  split_ifs <;> first | rfl | omega

/-- Drop the sign with a single shift and check both ends with one unsigned comparison. -/
def wideRange (b : ℕ) : Exp [.f64] .bool :=
  .ult (.isub (.shl (.bits64 (v# 0)) 1) (.word 0x78e0000000000000#64))
    (.word (.ofNat 64 (2 * b - 0x78e0000000000000)))

theorem wideRange_iff (m : Mode) (pool : ℕ → Binary32) (x : Binary64)
    {b : ℕ} (hs : 0x3c70000000000000 < b) (hb : b < 2^63) :
    (wideRange b).evalM m pool (.cons x .nil) = true ↔
      0x3c70000000000000 ≤ ExecFloat.Binary.toNatBits x % 2^63 ∧
      ExecFloat.Binary.toNatBits x % 2^63 < b := by
  refine decide_eq_true_iff.trans ?_
  change BitVec.toNat ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <<< 1) - 0x78e0000000000000#64)
      < (BitVec.ofNat 64 (2 * b - 0x78e0000000000000)).toNat ↔ _
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, word64_toNat,
    show (0x78e0000000000000#64).toNat = 0x78e0000000000000 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * b - 0x78e0000000000000 < 2^64)]
  omega

/-- The program. The far path is a function of its own: inlined, it would make the fast one save registers. -/
def wideFn (hi lo B : BitVec 64) (fast : Exp [.f64] .f64) (acc : Exp (.u64 :: MainCtx) .f64)
    (intExact : Bool) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (wideRange B.toNat) true)
    fast
    (.ite (F64.quickCond B.toNat 0x40a0000000000000) wideEndIR <|
    .note (.rem "Beyond the fast program's range: the accurate path next to its ends.") <|
      .call (ps := [.f64]) (params := ["x"]) ((name.dropPrefix "mathri_").toString ++ "_frame_far") .dontCare
        (e64ShellIRG hi lo (.let_ "uw" (v# 2) acc) intExact) (.tcons (v# 0) .tnil))⟩

/-- `wideFn` in the mode `m`, from the models of its two paths. -/
theorem wideFn_runM (m : Mode) {hi lo B : BitVec 64} {fast : Exp [.f64] .f64}
    {acc : Exp (.u64 :: MainCtx) .f64} {intExact : Bool} {fastF accF : Binary64 → Binary64}
    (name : String)
    (hf : ∀ x : Binary64,
      fast.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = fastF x)
    (ha : ∀ (x : Binary64) (ax : BitVec 64),
      acc.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits x)) (.cons x (.cons ax (.cons (BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits x)) (.cons x .nil))))) = accF x)
    (hB : 0x3c70000000000000 < B.toNat ∧ B.toNat < 0x40a0000000000000)
    (hhi : 0x3c70000000000000 ≤ hi.toNat ∧ hi.toNat ≤ 0x40a0000000000000)
    (hlo : lo.toNat ≤ 0xc0a0000000000000)
    (x : Binary64) :
    (wideFn hi lo B fast acc intExact name).runM m x = wideF B fastF (e64ShellG hi lo accF) x := by
  have hs := e64ShellIRG_evalM m (fun w => ExecFloat.Binary.ofNatBits w) hi lo
    (main := .let_ "uw" (v# 2) acc) (intExact := intExact) (mainF := accF)
    (fun x ax => by simp only [Exp.evalM, Env.get, ha]) x
  have hcond : (wideRange B.toNat).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ↔
        alt64Cond B x ∧ ¬alt64Cond wTiny64 x := by
    rw [wideRange_iff _ _ _ hB.1 (hB.2.trans (by decide))]
    unfold alt64Cond
    rw [word64_abs_toNat, show wTiny64.toNat = 0x3c70000000000000 from rfl]
    omega
  unfold wideFn Fn1D.runM wideF
  simp only [Exp.evalM, Env.get, Env.pushT, hf, hcond]
  erw [hs]
  split
  · rfl
  · split
    · exact wideEndIR_eq m _ hi lo B hB hhi hlo accF x (by assumption) (by assumption)
    · rfl

/-- `wideF` is `far` wherever `alt64Cond B` does not hold: on the finite `x` with `c ≤ |x|`, on NaN and on
the infinities. -/
theorem wideF_far {B : BitVec 64} {c : ℝ} (hB : ∀ {x : Binary64}, alt64Cond B x → Fin64 x ∧ |val x| < c)
    (fast far : Binary64 → Binary64) :
    (∀ x : Binary64, c ≤ |val x| → wideF B fast far x = far x) ∧
    (∀ x : Binary64, ¬ Fin64 x → wideF B fast far x = far x) :=
  ⟨fun _ h => ite_eq_right fun hc => absurd (hB hc.1).2 (not_lt.2 h),
    fun _ h => ite_eq_right fun hc => h (hB hc.1).1⟩

/-- `ulp v` is at least `2^(k - 52)` from `|v| = 2^k` up. -/
theorem ulp_ge_of_ge {v : ℝ} {k : ℤ} (h : (2 : ℝ) ^ k ≤ |v|) : (2 : ℝ) ^ (k - 52) ≤ ulp v := by
  obtain ⟨c, -, hu, hs, -⟩ := ulp_spec v
  rw [hu]
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt hs)
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The accurate paths of `_cr` are in integer arithmetic. -/
theorem accCallG_noRnd (name : String) (red : ℕ → Lin.Gen (List ℕ)) (D : A64Data) (Γ : List Ty) :
    (accCallG name red D Γ).noRnd = true := by
  have h : (accIRG red D [.u64]).noRnd = true :=
    Lin.compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _
  unfold accCallG
  exact (Bool.and_true _).trans h

end Mathri.Exp2
