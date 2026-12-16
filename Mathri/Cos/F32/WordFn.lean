/-
`cos` on every binary32 input as `Mathri.Cos.F32.Fn` computes it, with one test on the common path,
as `Mathri.Sin.F32.WordFn` does for `sin`:

    if (|x| as a word) < (M as a word):       -- finite and below the cutoff
      Cody–Waite path
    else if (|x| as a word) < 0x7f800000:     -- finite
      Payne–Hanek path
    else: 0x7fc00000

The function is that of `cosFullFn` (`cosWordFn_run`), so `CosSpecFull` carries over
(`cosWordIR_spec`).
-/
module

public import Mathri.Cos.F32.Fn
public import Mathri.Sin.F32.WordFn
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats

/-- The whole program. -/
def cosWordIR (P : CosCWParams) (K : KParams) (Q : PHParams) (lo : ℚ) : Exp [.f32] .f32 :=
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 Q.wM)))
    (cosCWIR P.wIP P.wH P.wSH P.wTWO P.wNONE P.wQ1 P.wQ2 P.wQ3 K.c K.cs)
    (.ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (cosPHIR (phHI lo Q.bmin) (phMID lo Q.bmin) Q.wCh Q.wCl K.c K.cs)
      (.flag .invalid (v# 0) (.ofBits (.word 0x7fc00000#32))))

/-- The function an instance names. -/
def cosWordFn (P : CosCWParams) (K : KParams) (Q : PHParams) (name : String) : Fn1 :=
  ⟨name, cosWordIR P K Q P.lo⟩

set_option maxRecDepth 8000 in
/-- `cosWordFn` computes the function of `cosFullFn`. -/
theorem cosWordFn_run (P : CosCWParams) (K : KParams) (Q : PHParams) (name name' : String)
    (hw1 : 2 ^ 23 ≤ Q.wM) (hw2 : Q.wM < 0x7f800000)
    (hMf : Fin32 (ExecFloat.Binary.ofNatBits Q.wM : Binary32))
    (hMv : val (ExecFloat.Binary.ofNatBits Q.wM : Binary32) = wordAbs32 Q.wM) (x : Binary32) :
    (cosWordFn P K Q name).run x = (cosFullFn P K Q name').run x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hwM : (BitVec.ofNat 32 Q.wM).toNat = Q.wM := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have eF : (cosFullFn P K Q name').run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        (if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits Q.wM : Binary32) then
          (cosCWFn P K name').run x
        else cosPHF (phHI P.lo Q.bmin) (phMID P.lo Q.bmin) (ExecFloat.Binary.ofNatBits Q.wCh)
          (ExecFloat.Binary.ofNatBits Q.wCl)
          (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
            (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) x)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
    unfold cosFullFn Fn1.run Exp.eval cosFullIR
    simp only [Exp.evalP, Env.get, cosPHIR_eval, decide_eq_true_eq]
    rfl
  have eN : (cosWordFn P K Q name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (BitVec.ofNat 32 Q.wM).toNat then
        (cosCWFn P K name').run x
      else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        cosPHF (phHI P.lo Q.bmin) (phMID P.lo Q.bmin) (ExecFloat.Binary.ofNatBits Q.wCh)
          (ExecFloat.Binary.ofNatBits Q.wCl)
          (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
            (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) x
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
    unfold cosWordFn Fn1.run Exp.eval cosWordIR
    simp only [Exp.evalP, Env.get, cosPHIR_eval, decide_eq_true_eq]
    rfl
  rw [eN, eF, word_abs_toNat _ hw, hinf, hwM]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < Q.wM
  · have hfin : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
    have hx : Fin32 x := (fin_iff_word x).2 (by omega)
    have hlt := (abs_lt_iff_word hx hw1 hMf hMv).2 h1
    simp only [h1, hfin, hlt, ite_true]
  · simp only [h1, ite_false]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23
    · have hx : Fin32 x := (fin_iff_word x).2 (by omega)
      have hlt : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits Q.wM : Binary32) :=
        fun h => h1 ((abs_lt_iff_word hx hw1 hMf hMv).1 h)
      simp only [h2, hlt, ite_true, ite_false]
    · simp only [h2, ite_false]

/-- **`cosWordFn` keeps the promise of `cosFullFn`**, under its hypotheses and the word of `M`. -/
theorem cosWordIR_spec (P : CosCWParams) (K : KParams) (Q : PHParams) (name : String)
    (hP : P.ok = true) (hK : K.okB P.B = true) (hQ : Q.okCos P = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2),
      kA K.qc (K.qcs.map (↑)) S + kB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
        P.εk * sinL S)
    (hw1 : 2 ^ 23 ≤ Q.wM) (hw2 : Q.wM < 0x7f800000)
    (hMw : wordAbs32 Q.wM = (P.M : ℝ)) :
    CosSpecFull (cosWordFn P K Q name).run P.p := by
  have h := cosFullIR_spec P K Q name hP hK hQ hlo hhi hq hnum
  simp only [PHParams.okCos, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hQ
  obtain ⟨hdM, -⟩ := hQ
  obtain ⟨hMf, hMv⟩ := of_decodes hdM
  have e : (cosWordFn P K Q name).run = (cosFullFn P K Q name).run :=
    funext (cosWordFn_run P K Q name name hw1 hw2 hMf (by rw [hMv, hMw]))
  rw [e]; exact h

end Mathri.Cos
