/-
`cos` on every binary32 input: the Cody–Waite program of `Mathri.Cos.F32.CWFn` below the cutoff `M`,
the Payne–Hanek path of `Mathri.Cos.F32.PH` above it, and a quiet NaN for NaN and infinities, as
`Mathri.Sin.F32.Fn` for `sin`. The Payne–Hanek constants are those of `sin` (`PHParams`); its
binade rows bound the distance from `2x` to the odd multiples of π through `2^128`, so the
reduction's relative error is taken against `δ/2`.
-/
module

public import Mathri.Cos.F32.CWFn
public import Mathri.Cos.F32.PH
public import Mathri.Sin.F32.Fn
import Mathri.Cos.F32.P0.CW
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats

def _root_.Mathri.Sin.PHParams.okCos (Q : PHParams) (P : CosCWParams) : Bool :=
  decodes Q.wM P.M && decide (1 ≤ Q.bmin) && decide (pow2Q ((Q.bmin : ℤ) - 127) = P.M) &&
  (List.range 256).all (fun b => decide (b < Q.bmin) || decide (254 < b) || phRowOK P.lo P.hi b) &&
  decodes Q.wCh Q.ch && decodes Q.wCl Q.cl &&
  decide (|Q.ch| ≤ 1) && decide (|Q.cl| ≤ Q.CL) && decide (Q.CL ≤ 1) &&
  decide (absDist (P.lo / 2 ^ 63) (P.hi / 2 ^ 63) (Q.ch + Q.cl) ≤ Q.γ) &&
  decide (0 < Q.c0) && decide (Q.c0 ≤ P.lo / 2 ^ 63) &&
  decide (P.hi * (2 ^ 32 + 2 ^ 24) / 2 ^ 95 ≤ Q.κ) &&
  decide (Q.rows.map (·.1) = (List.range Q.rows.length).map (fun i : ℕ => Q.Emin + (i : ℤ))) &&
  Q.rows.all (binadeOK P.lo P.hi Q.δ) && decide (pow2Q Q.Emin + Q.δ ≤ P.lo) &&
  decide (129 ≤ Q.Emin + Q.rows.length) &&
  decide (0 < Q.δ) &&
  decide (((1 + uQ) ^ 2 * (Q.γ + uQ * Q.CL) / Q.c0 + uQ * (2 + uQ)) +
      (Q.κ * ((1 + uQ) ^ 2 * (Q.γ + uQ * Q.CL) / Q.c0 + uQ * (2 + uQ)) +
        ((1 + uQ) * (ηQ * (Q.γ + uQ * Q.CL) + 2 * ηQ) + ηQ + Q.κ)) / (Q.δ / 2) ≤ Q.εred) &&
  decide (P.hi / 2 + Q.κ ≤ Q.B0) &&
  decide (P.rlo ≤ Q.δ / 2 * (1 - Q.εred)) && decide (Q.B0 * (1 + Q.εred) ≤ P.B) &&
  decide (0 < lminQ Q.B0) &&
  decide (P.εk + (1 + P.εk) * Q.εred / lminQ Q.B0 ≤ pow2Q (P.p - 24))

/-- The whole program. -/
def cosFullIR (P : CosCWParams) (K : KParams) (Q : PHParams) (lo : ℚ) : Exp [.f32] .f32 :=
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (.abs (v# 0)) (.f32 Q.wM))
      (cosCWIR P.wIP P.wH P.wSH P.wTWO P.wNONE P.wQ1 P.wQ2 P.wQ3 K.c K.cs)
      (cosPHIR (phHI lo Q.bmin) (phMID lo Q.bmin) Q.wCh Q.wCl K.c K.cs))
    (.flag .invalid (v# 0) (.ofBits (.word 0x7fc00000#32)))

/-- The function an instance names. -/
def cosFullFn (P : CosCWParams) (K : KParams) (Q : PHParams) (name : String) : Fn1 :=
  ⟨name, cosFullIR P K Q P.lo⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem cosFullIR_spec (P : CosCWParams) (K : KParams) (Q : PHParams) (name : String)
    (hP : P.ok = true) (hK : K.okB P.B = true) (hQ : Q.okCos P = true)
    (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t)
    (hnum : ∀ S ∈ Set.Icc (0 : ℝ) ((P.B : ℝ) ^ 2),
      kA K.qc (K.qcs.map (↑)) S + kB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
        P.εk * sinL S) :
    CosSpecFull (cosFullFn P K Q name).run P.p := by
  have hCW := cosCWIR_spec P K name hP hK hlo hhi hq hnum
  simp only [CosCWParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlo0, -, -, -, -, -, -, -, -, -,
    -, -, hrlo0, -, hB4, hB16, -, -, hεk, -⟩ := hP
  have hKr := kernel_of_okB K P.rlo P.B P.εk hK hrlo0 hB4 hB16 hεk hq hnum
  simp only [PHParams.okCos, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hQ
  obtain ⟨hdM, hb1, hbM, hrows, hdCh, hdCl, hch, hcl, hCL1, hγ, hc0, hc0π, hκ, hcover, hbrows,
    hsmall, h129, hδ0, hεred, hB0, hrlo, hB, hL0, hmain⟩ := hQ
  obtain ⟨hMf, hMv⟩ := of_decodes hdM
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hM : ((P.M : ℚ) : ℝ) = 2 ^ ((Q.bmin : ℤ) - 127) := by rw [← hbM, pow2Q_cast]
  -- the program, one branch at a time
  have e : ∀ x : Binary32, (cosFullFn P K Q name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        (if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits Q.wM : Binary32) then
          (cosCWFn P K name).run x
        else cosPHF (phHI P.lo Q.bmin) (phMID P.lo Q.bmin) (ExecFloat.Binary.ofNatBits Q.wCh)
          (ExecFloat.Binary.ofNatBits Q.wCl)
          (oddPolyF (ExecFloat.Binary.ofNatBits K.c)
            (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))) x)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
    intro x
    unfold cosFullFn Fn1.run Exp.eval cosFullIR
    simp only [Exp.evalP, Env.get, cosPHIR_eval, decide_eq_true_eq]
    rfl
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  refine ⟨?_, ?_⟩
  · -- finite inputs
    intro x hx
    have hfw := (fin_iff_word x).1 hx
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    rw [e x, word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_true]
    by_cases hc : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits Q.wM : Binary32)
    · simp only [hc, ite_true]
      have : |val x| < P.M := by
        rw [← hMv, ← val_abs hx]; exact (lt_iff (abs_fin hx) hMf).1 hc
      exact hCW x hx this.le
    simp only [hc, ite_false]
    have hE : (2 : ℝ) ^ ((Q.bmin : ℤ) - 127) ≤ |val x| := by
      rw [← hM, ← hMv, ← val_abs hx]
      exact not_lt.1 (fun h => hc ((lt_iff (abs_fin hx) hMf).2 h))
    obtain ⟨hChf, hChv⟩ := of_decodes hdCh
    obtain ⟨hClf, hClv⟩ := of_decodes hdCl
    have hrows' : ∀ b, Q.bmin ≤ b → b ≤ 254 → phRowOK P.lo P.hi b = true := by
      intro b h1 h2
      have := List.all_eq_true.1 hrows b (List.mem_range.2 (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (h | h) | h
      · omega
      · omega
      · exact h
    have hlo0r : (0 : ℝ) < P.lo := by exact_mod_cast hlo0
    have hγr : |(Q.ch : ℝ) + Q.cl - Real.pi / 2 ^ 63| ≤ (Q.γ : ℝ) := by
      have h := abs_sub_le_absDist (a := Real.pi / 2 ^ 63) (lo := P.lo / 2 ^ 63)
        (hi := P.hi / 2 ^ 63) (Q.ch + Q.cl)
        (by push_cast; exact div_lt_div_of_pos_right hlo (by positivity))
        (by push_cast; exact div_lt_div_of_pos_right hhi (by positivity))
      rw [abs_sub_comm, Rat.cast_add] at h
      exact h.trans (cq hγ)
    have hc0πr : (Q.c0 : ℝ) ≤ Real.pi / 2 ^ 63 := by
      have := cq hc0π; push_cast at this
      exact this.trans (div_le_div_of_nonneg_right hlo.le (by positivity))
    have hκr : Real.pi * (2 ^ 32 + 2 ^ 24) / 2 ^ 95 ≤ (Q.κ : ℝ) := by
      have := cq hκ; push_cast at this
      refine le_trans ?_ this
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hhi.le (by positivity)
    have hdist : ∀ y : Binary32, Fin32 y → (2 : ℝ) ^ ((Q.bmin : ℤ) - 127) ≤ |val y| →
        ∀ m : ℤ, m % 2 = 1 → (((Q.δ / 2 : ℚ)) : ℝ) ≤ |val y - m * (Real.pi / 2)| := by
      intro y hy _ m hm
      have h := dist_half_of_binades hlo hhi Q.Emin Q.rows hcover hbrows hsmall (onGrid_val hy) ?_ m hm
      · push_cast; exact h
      have h1 := abs_val_lt y hy
      have h2 : (2 : ℝ) * 2 ^ (128 : ℤ) ≤ 2 ^ (Q.Emin + Q.rows.length) := by
        rw [← zpow_one_add₀ two_ne_zero]
        exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast h129)
      linarith
    have hεredr : ((1 + u) ^ 2 * ((Q.γ : ℝ) + u * Q.CL) / Q.c0 + u * (2 + u)) +
        (Q.κ * ((1 + u) ^ 2 * ((Q.γ : ℝ) + u * Q.CL) / Q.c0 + u * (2 + u)) +
          ((1 + u) * (η * ((Q.γ : ℝ) + u * Q.CL) + 2 * η) + η + Q.κ)) / (((Q.δ / 2 : ℚ)) : ℝ) ≤
          (Q.εred : ℝ) := by
      have := cq hεred
      push_cast [uQ_cast, ηQ_cast] at this ⊢
      exact this
    have hB0r : Real.pi / 2 + (Q.κ : ℝ) ≤ (Q.B0 : ℝ) := by
      have := cq hB0; push_cast at this; linarith
    have hLr : ∀ t ∈ Set.Icc 0 ((Q.B0 : ℝ) ^ 2), ((lminQ Q.B0 : ℚ) : ℝ) ≤ sinL t := by
      intro t ht
      have h := sinL_anti ht.2
      have e : ((lminQ Q.B0 : ℚ) : ℝ) = sinL ((Q.B0 : ℝ) ^ 2) := by
        unfold lminQ sinL; push_cast; ring
      rw [e]; exact h
    have hrel := cosPH_spec (K := oddPolyF (ExecFloat.Binary.ofNatBits K.c)
        (K.cs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))))
      (ε := ((pow2Q (P.p - 24) : ℚ) : ℝ)) hlo hhi hb1 hrows' hChf hClf hChv hClv
      (by exact_mod_cast hch) (by exact_mod_cast hcl) (by exact_mod_cast hCL1) hγr
      (by exact_mod_cast hc0) hc0πr hκr hKr hdist
      (by have : (0 : ℝ) < Q.δ := by exact_mod_cast hδ0
          push_cast; linarith)
      hεredr hB0r
      (by exact_mod_cast hrlo) (by exact_mod_cast hB) hLr (by exact_mod_cast hL0)
      (by exact_mod_cast hεk) (by exact_mod_cast hmain) x hx hE
    rw [pow2Q_cast] at hrel
    exact ⟨hrel.1, ulp_of_rel hrel.2⟩
  · -- NaN and infinities
    intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    rw [e x, word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide

end Mathri.Cos
