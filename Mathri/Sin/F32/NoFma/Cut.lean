/-
`sin` on every binary32 input without FMA, cut at `M`: the FMA-free Cody–Waite program of
`Mathri.Sin.Nf.sinCWNfIR` for `|x| < M` (a word test, as `Mathri.Sin.sinWordIR`), and the
FMA-free correctly rounded `mathri_sinf_nofma` (`Mathri.NoFma.sinfFn`, faithful with no axiom) for
every other input: large arguments, NaN and infinities.
-/
module

public import Mathri.Sin.F32.NoFma.CW
public import Mathri.Sin.F32.NoFma
public import Mathri.Sin.F32.WordFn

@[expose] public section

namespace Mathri.Sin.Nf

open Mathri.F32 Mathri.IR Mathri.Kernel FloatLib.Floats

/-- The word test `|x| < wM` choosing `fast`, else `slow`: the program shared by the cut programs
of `sin` and `cos`. -/
def cutIR (fast slow : Exp [.f32] .f32) (wM : Nat) : Exp [.f32] .f32 :=
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wM)))
    fast slow

/-- What the word test computes: `fast` for finite `|x| < M`, `slow` for every other input. -/
theorem cut_run (fast slow : Exp [.f32] .f32) (wM : Nat) (name fname sname : String) {M : ℚ}
    (hdM : decodes wM M = true) (hw1 : 2 ^ 23 ≤ wM) (hw2 : wM < 0x7f800000)
    (hMw : wordAbs32 wM = (M : ℝ)) :
    (∀ x : Binary32, Fin32 x → (⟨name, cutIR fast slow wM⟩ : Fn1).run x =
      if |val x| < M then (⟨fname, fast⟩ : Fn1).run x else (⟨sname, slow⟩ : Fn1).run x) ∧
    (∀ x : Binary32, ¬ Fin32 x →
      (⟨name, cutIR fast slow wM⟩ : Fn1).run x = (⟨sname, slow⟩ : Fn1).run x) := by
  obtain ⟨hMf, hMv⟩ := of_decodes hdM
  have hbits : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hwM : (BitVec.ofNat 32 wM).toNat = wM := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e : ∀ x : Binary32, (⟨name, cutIR fast slow wM⟩ : Fn1).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (BitVec.ofNat 32 wM).toNat then (⟨fname, fast⟩ : Fn1).run x
      else (⟨sname, slow⟩ : Fn1).run x := by
    intro x
    unfold Fn1.run Exp.eval cutIR
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hlt : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (BitVec.ofNat 32 wM).toNat ↔ |val x| < M := by
      rw [word_abs_toNat _ (hbits x), hwM, ← abs_lt_iff_word hx hw1 hMf (by rw [hMv, hMw]),
        lt_iff (abs_fin hx) hMf, val_abs hx, hMv]
    rw [e x]
    exact if_congr hlt rfl rfl
  · have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((fin_iff_word x).2 h)
    have : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (BitVec.ofNat 32 wM).toNat := by
      rw [word_abs_toNat _ (hbits x), hwM]
      have := hbits x
      omega
    rw [e x]
    simp only [this, ↓reduceIte]

/-- The program: the word test, the FMA-free Cody–Waite path below `M`, `sinf_nofma` elsewhere. -/
def sinNfCutIR (P : CWParams) (K : KParams) (wM : Nat) : Exp [.f32] .f32 :=
  cutIR (sinCWNfIR P.wT P.wIP P.wSH P.wP1 P.wP2 P.wP3 K.c K.cs)
    (Mathri.NoFma.sinfFn "").body wM

def sinNfCutFn (P : CWParams) (K : KParams) (wM : Nat) (name : String) : Fn1 :=
  ⟨name, sinNfCutIR P K wM⟩

/-- **The cut program keeps the promise of its two paths.** -/
theorem sinNfCut_spec (P : CWParams) (K : KParams) (wM : Nat) (name : String)
    (hCW : SinSpec (sinCWNfFn P K name).run P.M P.p) (hdM : decodes wM P.M = true)
    (hw1 : 2 ^ 23 ≤ wM) (hw2 : wM < 0x7f800000) (hMw : wordAbs32 wM = (P.M : ℝ))
    (hM0 : (0 : ℝ) < P.M) (hT : ∀ x : Binary32, Fin32 x → val x = 0 →
      (sinCWNfFn P K name).run x = x) (hp : 0 ≤ P.p) :
    SinSpecFull (sinNfCutFn P K wM name).run P.p := by
  have hFB := Mathri.NoFma.sinf_spec "" P.p hp
  obtain ⟨hfin, hnf⟩ := cut_run (sinCWNfIR P.wT P.wIP P.wSH P.wP1 P.wP2 P.wP3 K.c K.cs)
    (Mathri.NoFma.sinfFn "").body wM name name "" hdM hw1 hw2 hMw
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [show (sinNfCutFn P K wM name).run x = _ from hfin x hx]
    split_ifs with h
    · exact hCW x hx h.le
    · exact hFB.1 x hx
  · intro x hx
    rw [show (sinNfCutFn P K wM name).run x = _ from hnf x hx]
    exact hFB.2.1 x hx
  · intro x hx h0
    rw [show (sinNfCutFn P K wM name).run x = _ from hfin x hx,
      ite_eq_left (by rw [h0, abs_zero]; exact hM0)]
    exact hT x hx h0

end Mathri.Sin.Nf
