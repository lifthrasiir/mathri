/-
`sin` on every binary32 input as `Mathri.Sin.F32.Fn` computes it, with tests that cost less in the
SPMD versions:

    if (|x| as a word) < (M as a word):       -- finite and below the cutoff
      let y = Cody–Waite path without its tiny branch
      |x| < T ? x : y                          -- a select, not a branch
    else if (|x| as a word) < 0x7f800000:     -- finite
      Payne–Hanek path
    else: 0x7fc00000

The first test on the word replaces the finiteness test and the comparison with `M` of the common
path, and the tiny inputs take a select: the SPMD versions run one lane mask test on that path
instead of three. The function is that of `sinFullFn` (`sinWordFn_run`), so `SinSpecFull` carries
over (`sinWordIR_spec`).
-/
module

public import Mathri.Sin.F32.Fn
public import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats

/-- The Cody–Waite path of `sinCWIR`, its tiny inputs by a select on two variables. -/
def sinCWSelIR (wT wIP wSH wP1 wP2 wP3 c : Nat) (cs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem "Cody-Waite: x = kf*pi + r, sin x = (-1)^kf sin r.") <|
  .let_ "y"
    (.let_ "t" (.fma (v# 0) (.f32 wIP) (.f32 wSH))
    (.let_ "kf" (.sub (v# 0) (.f32 wSH))
    (.let_ "r" (.fma (v# 0) (.f32 wP3)
              (.fma (v# 0) (.f32 wP2)
                (.fma (v# 0) (.f32 wP1) (v# 2))))
    (.let_ "sr" (oddPolyIR c cs)
      (.ofBits (.xor (.bits (v# 0)) (.shl (.bits (v# 3)) 31)))))))
    (.note (.rem "Tiny |x| gives x (a select).") <|
    .ite (.lt (.abs (v# 1)) (.f32 wT)) (v# 1) (v# 0))

/-- The whole program. -/
def sinWordIR (P : CWParams) (K : KParams) (Q : PHParams) (lo : ℚ) : Exp [.f32] .f32 :=
  .note (.rem "|x| < M: Cody-Waite; larger finite: Payne-Hanek; inf and NaN: NaN.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 Q.wM)))
    (sinCWSelIR P.wT P.wIP P.wSH P.wP1 P.wP2 P.wP3 K.c K.cs)
    (.ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (sinPHIR (phHI lo Q.bmin) (phMID lo Q.bmin) Q.wCh Q.wCl K.c K.cs)
      (.flag .invalid (v# 0) (.ofBits (.word 0x7fc00000#32))))

/-- The function an instance names. -/
def sinWordFn (P : CWParams) (K : KParams) (Q : PHParams) (name : String) : Fn1 :=
  ⟨name, sinWordIR P K Q P.lo⟩

/-- For a finite `x`, the word test against a positive normal `M` is the comparison `|x| < M`. -/
theorem abs_lt_iff_word {x : Binary32} (hx : Fin32 x) {wM : ℕ} (hw1 : 2 ^ 23 ≤ wM)
    (hMf : Fin32 (ExecFloat.Binary.ofNatBits wM : Binary32))
    (hMv : val (ExecFloat.Binary.ofNatBits wM : Binary32) = wordAbs32 wM) :
    ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits wM : Binary32) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < wM := by
  rw [lt_iff (abs_fin hx) hMf, val_abs hx, hMv]
  obtain ⟨h1, h2, h3⟩ := word_cmp32 hx hw1
  constructor
  · intro h
    by_contra hn
    rcases Nat.lt_or_ge wM (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact absurd (h3 h') (not_lt.2 h.le)
    · exact absurd (h2 (by omega)) (ne_of_lt h)
  · exact h1

set_option maxRecDepth 8000 in
/-- `sinWordFn` computes the function of `sinFullFn`. -/
theorem sinWordFn_run (P : CWParams) (K : KParams) (Q : PHParams) (name name' : String)
    (hw1 : 2 ^ 23 ≤ Q.wM) (hw2 : Q.wM < 0x7f800000)
    (hMf : Fin32 (ExecFloat.Binary.ofNatBits Q.wM : Binary32))
    (hMv : val (ExecFloat.Binary.ofNatBits Q.wM : Binary32) = wordAbs32 Q.wM) (x : Binary32) :
    (sinWordFn P K Q name).run x = (sinFullFn P K Q name').run x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hwM : (BitVec.ofNat 32 Q.wM).toNat = Q.wM := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have eF : (sinFullFn P K Q name').run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        (if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits Q.wM : Binary32) then
          (sinCWFn P K name').run x
        else sinPHF (phHI P.lo Q.bmin) (phMID P.lo Q.bmin) (ExecFloat.Binary.ofNatBits Q.wCh)
          (ExecFloat.Binary.ofNatBits Q.wCl)
          (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
            (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) x)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
    unfold sinFullFn Fn1.run Exp.eval sinFullIR
    simp only [Exp.evalP, Env.get, sinPHIR_eval, decide_eq_true_eq]
    rfl
  have eC : (sinCWFn P K name').run x =
      sinCWF (ExecFloat.Binary.ofNatBits P.wT) (ExecFloat.Binary.ofNatBits P.wIP)
        (ExecFloat.Binary.ofNatBits P.wSH) (ExecFloat.Binary.ofNatBits P.wP1)
        (ExecFloat.Binary.ofNatBits P.wP2) (ExecFloat.Binary.ofNatBits P.wP3)
        (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
          (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) x :=
    sinCWIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wT P.wIP P.wSH
      P.wP1 P.wP2 P.wP3 K.c K.cs x
  have eN : (sinWordFn P K Q name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (BitVec.ofNat 32 Q.wM).toNat then
        sinCWF (ExecFloat.Binary.ofNatBits P.wT) (ExecFloat.Binary.ofNatBits P.wIP)
          (ExecFloat.Binary.ofNatBits P.wSH) (ExecFloat.Binary.ofNatBits P.wP1)
          (ExecFloat.Binary.ofNatBits P.wP2) (ExecFloat.Binary.ofNatBits P.wP3)
          (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
            (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) x
      else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        sinPHF (phHI P.lo Q.bmin) (phMID P.lo Q.bmin) (ExecFloat.Binary.ofNatBits Q.wCh)
          (ExecFloat.Binary.ofNatBits Q.wCl)
          (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
            (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) x
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
    unfold sinWordFn Fn1.run Exp.eval sinWordIR sinCWSelIR
    simp only [Exp.evalP, Env.get, sinPHIR_eval, oddPolyIR_eval, decide_eq_true_eq, sinCWF,
      flipSign]
  rw [eN, eF, eC, word_abs_toNat _ hw, hinf, hwM]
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

/-- **`sinWordFn` keeps the promise of `sinFullFn`**, under its hypotheses and the word of `M`. -/
theorem sinWordIR_spec (P : CWParams) (K : KParams) (Q : PHParams) (name : String)
    (hP : P.ok = true) (hK : K.ok P = true) (hQ : Q.ok P = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2),
      kA K.qc (K.qcs.map (↑)) S + kB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
        P.εk * sinL S)
    (hw1 : 2 ^ 23 ≤ Q.wM) (hw2 : Q.wM < 0x7f800000)
    (hMw : wordAbs32 Q.wM = (P.M : ℝ)) :
    SinSpecFull (sinWordFn P K Q name).run P.p := by
  have h := sinFullIR_spec P K Q name hP hK hQ hlo hhi hq hnum
  simp only [PHParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hQ
  obtain ⟨hdM, -⟩ := hQ
  obtain ⟨hMf, hMv⟩ := of_decodes hdM
  have e : (sinWordFn P K Q name).run = (sinFullFn P K Q name).run :=
    funext (sinWordFn_run P K Q name name hw1 hw2 hMf (by rw [hMv, hMw]))
  rw [e]; exact h

end Mathri.Sin
