/-
`sin` on every binary32 input, faithfully: the Cody–Waite program of `Mathri.Sin.F32.P0.CWFn` below the cutoff
`M = 2^(bmin-127)`, the Payne–Hanek path of `Mathri.Sin.F32.P0.PH` above it, and a quiet NaN for NaN and
infinities. Both paths share the kernel (`sinQKIR`) and its coefficients; each has its own budget
(`h0`, `λ`, `μ`, `lm`), hence its own four `interval` obligations.
-/
module

public import Mathri.Sin.F32.P0.CWFn
public import Mathri.Sin.F32.P0.PH
public import Mathri.Sin.F32.Fn
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real FloatLib.Floats

/-- The Payne–Hanek path on `x` (variable 0):

    ux = bits(x); G = phG(ux) - 2^61; F = (G & (2^62-1)) - 2^61
    lw = F & (2^37-1); a = cvt(F - lw); b = cvt(lw - (F & (2^13-1))); c = cvt(F & (2^13-1))
    s = a + b; l = (b - (s - a)) + c; l0 = fma(s, Cl, l·Ch); hi = fma(s, Ch, l0)
    lo = fma(s, Ch, -hi) + l0
    the kernel (`sinQKIR`) on hi, lo and (G >> 62) ^ ((ux >> 31) << 1)
-/
def sinQPHIR (HI MID : List (BitVec 64)) (wCh wCl wMH wONE sc : Nat) (scs : List Nat) (cc : Nat)
    (ccs : List Nat) : Exp [.f32] .f32 :=
  .note (.rem "Payne-Hanek: G holds |x|/pi mod 2 in fixed point, its top two bits the quadrant.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "G" (.isub (phGIR HI MID) (.word 0x2000000000000000#64))
  (.let_ "F" (.isub (.and (v# 0) (.word 0x3fffffffffffffff#64)) (.word 0x2000000000000000#64))
  (.note (.rem "\nF, the signed fraction, as three floats a + b + c without rounding.") <|
  .let_ "lw" (.and (v# 0) (.word 0x1fffffffff#64))
  (.let_ "a" (.cvt (.isub (v# 1) (v# 0)))
  (.let_ "b" (.cvt (.isub (v# 1) (.and (v# 2) (.word 0x1fff#64))))
  (.let_ "c" (.cvt (.and (v# 3) (.word 0x1fff#64)))
  (.let_ "s" (.add (v# 2) (v# 1))
  (.let_ "l" (.add (.sub (v# 2) (.sub (v# 0) (v# 3))) (v# 1))
  (.note (.rem "\nThe angle hi + lo = (s + l) * (Ch + Cl), Ch + Cl = pi * 2^-63.") <|
  .let_ "l0" (.fma (v# 1) (.f32 wCl) (.mul (v# 0) (.f32 wCh)))
  (.let_ "hi" (.fma (v# 2) (.f32 wCh) (v# 0))
  (.let_ "lo" (.add (.fma (v# 3) (.f32 wCh) (.neg (v# 0))) (v# 1))
  (.note (.rem "The quadrant of x: that of |x|, with bit 1 flipped for negative x.") <|
  .let_ "q" (.xor (.trunc (.shr (v# 10) 62)) (.shl (.shr (v# 11) 31) 1))
    (sinQKIR wMH wONE sc scs cc ccs)))))))))))))

private theorem sinQPHIR_eval (pool : Nat → Binary32) (HI MID : List (BitVec 64))
    (wCh wCl wMH wONE sc : Nat) (scs : List Nat) (cc : Nat) (ccs : List Nat) (x : Binary32) :
    (sinQPHIR HI MID wCh wCl wMH wONE sc scs cc ccs).evalP pool (.cons x .nil) =
      sinQPF HI MID (pool wCh) (pool wCl) (pool wMH) (pool wONE) (pool sc) (scs.map pool)
        (pool cc) (ccs.map pool) x := by
  simp only [sinQPHIR, Exp.evalP, Env.get, phGIR_eval, sinQKIR_eval, sinQPF, phHiLo, phG4, phF4]
  rfl

/-- The Payne–Hanek constants and the budget of its path. -/
structure QPHParams where
  /-- The word of the cutoff `M`. -/
  wM : Nat
  bmin : ℕ
  wCh : Nat
  wCl : Nat
  κ : ℚ
  /-- Binade rows for every binade of the path, through `2^127`. -/
  Emin : ℤ
  rows : List (ℤ × ℤ × ℤ × ℤ × ℤ)
  δ : ℚ
  B0 : ℚ
  h0 : ℚ
  lam : ℚ
  mu : ℚ
  lm : ℚ

/-- The constants of the conversion (`phHiLo_spec`). -/
def chQ : ℚ := 13176795 / 2 ^ 85
def clQ : ℚ := -6151831 / 2 ^ 109
def phA0 (κ : ℚ) : ℚ := 1 / 2 ^ 68 + κ
def phL0 : ℚ := 1 / 2 ^ 68
def phcA : ℚ := 1 / 2 ^ 43
def phcL : ℚ := 1 / 2 ^ 24 + 1 / 2 ^ 43

def QPHParams.ok (R : QPHParams) (P : QParams) : Bool :=
  decodes R.wM P.M && decide (1 ≤ R.bmin) && decide (pow2Q ((R.bmin : ℤ) - 127) = P.M) &&
  (List.range 256).all (fun b => decide (b < R.bmin) || decide (254 < b) || phRowOK P.lo P.hi b) &&
  decodes R.wCh chQ && decodes R.wCl clQ &&
  decide (absDist (P.lo / 2 ^ 63) (P.hi / 2 ^ 63) (chQ + clQ) ≤ 1 / 2 ^ 110) &&
  decide (P.hi * (2 ^ 32 + 2 ^ 24) / 2 ^ 95 ≤ R.κ) &&
  decide (R.rows.map (·.1) = (List.range R.rows.length).map (fun i : ℕ => R.Emin + (i : ℤ))) &&
  R.rows.all (binadeOK P.lo P.hi R.δ) && decide (pow2Q R.Emin + R.δ ≤ P.lo) &&
  decide (128 ≤ R.Emin + R.rows.length) && decide (R.δ ≤ P.M) &&
  decide (0 < R.h0) && decide (ηQ ≤ R.h0) &&
  decide (R.h0 * (1 + phcA + phcL) + phA0 R.κ + phL0 ≤ R.δ) &&
  decide (phL0 + phcL * R.h0 ≤ R.lam * R.h0) && decide (phcL ≤ R.lam) && decide (R.lam ≤ 1) &&
  decide (phA0 R.κ + phcA * R.h0 ≤ R.mu * R.h0) && decide (phcA ≤ R.mu) &&
  decide (P.hi / 4 + R.κ ≤ R.B0) &&
  decide (R.B0 + phA0 R.κ + phL0 ≤ P.Bh * (1 - phcA - phcL)) && decide (R.B0 ≤ 1) &&
  decide (phL0 + phcL * P.Bh ≤ R.lm) && decide (R.lm ≤ 1)

/-- The whole program. -/
def sinQFullIR (P : QParams) (R : QPHParams) : Exp [.f32] .f32 :=
  .note (.rem "Finite |x| < M: Cody-Waite; larger: Payne-Hanek; inf and NaN: NaN.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (.abs (v# 0)) (.f32 R.wM))
      (sinQIR P.wT P.wIP P.wSH P.wP1 P.wP2 P.wP3 P.wMH P.wONE P.sc P.scs P.cc P.ccs)
      (sinQPHIR (phHI P.lo R.bmin) (phMID P.lo R.bmin) R.wCh R.wCl P.wMH P.wONE P.sc P.scs P.cc
        P.ccs))
    (.flag .invalid (v# 0) (.ofBits (.word 0x7fc00000#32)))

/-- The function an instance names. -/
def sinQFullFn (P : QParams) (R : QPHParams) (name : String) : Fn1 :=
  ⟨name, sinQFullIR P R⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sinQFullIR_spec (P : QParams) (R : QPHParams) (name : String) (hP : P.ok = true)
    (hR : R.ok P = true) (hlo : (P.lo : ℝ) < Real.pi) (hhi : Real.pi < P.hi)
    (hrel : ∀ S ∈ Set.Icc (0 : ℝ) ((P.h1 : ℝ) ^ 2),
      sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns S P.lam (η / P.h0) P.tays P.lm P.Bh P.mu ≤
        2 ^ (-25 : ℤ) * (sinL S - P.lam - P.mu))
    (habs : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh,
      h * sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns (h ^ 2) P.lam (η / P.h0) P.tays P.lm P.Bh P.mu ≤
        2 ^ (-25 : ℤ))
    (habs2 : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh, 1 / 2 ≤ h * sinL (h ^ 2) - P.lm - P.mu * h)
    (hnum : ∀ h ∈ Set.Icc (0 : ℝ) P.Bh,
      cTot (P.qcc : ℝ) (P.qccs.map (↑)) P.Nc h (redL0Q P.Kmax P.p2 P.p3) cLQ
        (redA0Q P.Kmax P.p2 P.p3 P.τ) cAQ P.tayc ≤ 2 ^ (-25 : ℤ))
    (hrel' : ∀ S ∈ Set.Icc (0 : ℝ) ((P.h1 : ℝ) ^ 2),
      sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns S R.lam (η / R.h0) P.tays R.lm P.Bh R.mu ≤
        2 ^ (-25 : ℤ) * (sinL S - R.lam - R.mu))
    (habs' : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh,
      h * sTot (P.qsc : ℝ) (P.qscs.map (↑)) P.Ns (h ^ 2) R.lam (η / R.h0) P.tays R.lm P.Bh R.mu ≤
        2 ^ (-25 : ℤ))
    (habs2' : ∀ h ∈ Set.Icc (P.h1 : ℝ) P.Bh, 1 / 2 ≤ h * sinL (h ^ 2) - R.lm - R.mu * h)
    (hnum' : ∀ h ∈ Set.Icc (0 : ℝ) P.Bh,
      cTot (P.qcc : ℝ) (P.qccs.map (↑)) P.Nc h phL0 phcL (phA0 R.κ) phcA P.tayc ≤
        2 ^ (-25 : ℤ)) :
    SinSpecFull (sinQFullFn P R name).run 0 := by
  have hCW := sinQIR_spec P name hP hlo hhi hrel habs habs2 hnum
  have hP' := hP
  simp only [QParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hP'
  obtain ⟨hdT, -, -, -, -, -, hdMH, hdONE, -, -, -, -, -, -, -, -, -, -, -, -, hlo0, -, -, -, -, -,
    hh0, -, hh0T, -, -, -, -, -, -, -, hBh1, -, -, -, htays, htayc, -, -, hsk, hck⟩ := hP'
  simp only [QPHParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hR
  obtain ⟨hdM, hb1, hbM, hrows, hdCh, hdCl, hγ, hκ, hcover, hbrows, hsmall, h128, hδM, hRh0,
    hRη, hRh0δ, hRlam, hRlamc, hRlam1, hRmu, hRmuc, hRB0, hRBh, hRB01, hRlm, hRlm1⟩ := hR
  obtain ⟨hMf, hMv⟩ := of_decodes hdM
  obtain ⟨hTf, hTv⟩ := of_decodes hdT
  obtain ⟨hMHf, hMHv⟩ := of_decodes hdMH
  obtain ⟨hONEf, hONEv⟩ := of_decodes hdONE
  obtain ⟨hscf, hscv, hscsf, hscsv, hsc1, hscs1, hslen⟩ := of_coeffsOK hsk
  obtain ⟨hccf, hccv, hccsf, hccsv, hcc1, hccs1, hclen⟩ := of_coeffsOK hck
  have cq : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => Rat.cast_le.2 h
  have hM : ((P.M : ℚ) : ℝ) = 2 ^ ((R.bmin : ℤ) - 127) := by rw [← hbM, pow2Q_cast]
  -- the program, one branch at a time
  have e : ∀ x : Binary32, (sinQFullFn P R name).run x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (0x7f800000#32).toNat then
        (if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32) then
          (sinQFn P name).run x
        else sinQPF (phHI P.lo R.bmin) (phMID P.lo R.bmin) (ExecFloat.Binary.ofNatBits R.wCh)
          (ExecFloat.Binary.ofNatBits R.wCl) (ExecFloat.Binary.ofNatBits P.wMH)
          (ExecFloat.Binary.ofNatBits P.wONE) (ExecFloat.Binary.ofNatBits P.sc)
          (P.scs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
          (ExecFloat.Binary.ofNatBits P.cc)
          (P.ccs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
    intro x
    unfold sinQFullFn Fn1.run Exp.eval sinQFullIR
    simp only [Exp.evalP, Env.get, sinQPHIR_eval, decide_eq_true_eq]
    rfl
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- finite inputs
    intro x hx
    rw [zpow_zero, one_mul]
    have hfw := (fin_iff_word x).1 hx
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    rw [e x, word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_true]
    by_cases hc : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32)
    · simp only [hc, ite_true]
      have : |val x| < P.M := by
        rw [← hMv, ← val_abs hx]; exact (lt_iff (abs_fin hx) hMf).1 hc
      have h := hCW x hx this.le
      rw [zpow_zero, one_mul] at h
      exact h
    simp only [hc, ite_false]
    have hE : (2 : ℝ) ^ ((R.bmin : ℤ) - 127) ≤ |val x| := by
      rw [← hM, ← hMv, ← val_abs hx]
      exact not_lt.1 (fun h => hc ((lt_iff (abs_fin hx) hMf).2 h))
    obtain ⟨hChf, hChv⟩ := of_decodes hdCh
    obtain ⟨hClf, hClv⟩ := of_decodes hdCl
    have hrows' : ∀ b, R.bmin ≤ b → b ≤ 254 → phRowOK P.lo P.hi b = true := by
      intro b h1 h2
      have := List.all_eq_true.1 hrows b (List.mem_range.2 (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (h | h) | h
      · omega
      · omega
      · exact h
    have hγr : |13176795 / 2 ^ 85 + -6151831 / 2 ^ 109 - Real.pi / 2 ^ 63| ≤ (1 : ℝ) / 2 ^ 110 := by
      have h := abs_sub_le_absDist (a := Real.pi / 2 ^ 63) (lo := P.lo / 2 ^ 63)
        (hi := P.hi / 2 ^ 63) (chQ + clQ)
        (by push_cast; exact div_lt_div_of_pos_right hlo (by positivity))
        (by push_cast; exact div_lt_div_of_pos_right hhi (by positivity))
      rw [abs_sub_comm] at h
      have := h.trans (cq hγ)
      simp only [chQ, clQ] at this; push_cast at this; exact this
    have hκr : Real.pi * (2 ^ 32 + 2 ^ 24) / 2 ^ 95 ≤ (R.κ : ℝ) := by
      have := cq hκ; push_cast at this
      refine le_trans ?_ this
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hhi.le (by positivity)
    have hdist : ∀ y : Binary32, Fin32 y → (2 : ℝ) ^ ((R.bmin : ℤ) - 127) ≤ |val y| →
        ∀ k : ℤ, k ≠ 0 → (R.δ : ℝ) ≤ |val y - k * Real.pi| := by
      intro y hy _ k hk0
      refine dist_of_binades hlo hhi R.Emin R.rows hcover hbrows hsmall (onGrid_val hy) ?_ k hk0
      exact (abs_val_lt y hy).trans_le (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast h128))
    have hB0r : Real.pi / 4 + (R.κ : ℝ) ≤ R.B0 := by
      have := cq hRB0; push_cast at this; linarith
    have c1 : ((phA0 R.κ : ℚ) : ℝ) = 1 / 2 ^ 68 + R.κ := by simp [phA0]
    have c2 : ((phL0 : ℚ) : ℝ) = 1 / 2 ^ 68 := by simp [phL0]
    have c3 : ((phcA : ℚ) : ℝ) = 1 / 2 ^ 43 := by simp [phcA]
    have c4 : ((phcL : ℚ) : ℝ) = 1 / 2 ^ 24 + 1 / 2 ^ 43 := by simp [phcL]
    have h := sinQP_spec (δ := R.δ) (h0 := R.h0) (lam := R.lam) (lm := R.lm) (mu := R.mu)
      (Bh := P.Bh) (h1 := P.h1) (tays := P.tays) (tayc := P.tayc) (κ := R.κ) (B0 := R.B0)
      (Ns := P.Ns) (Nc := P.Nc)
      hlo hhi hb1 hrows' hChf hClf (by rw [hChv]; simp [chQ]) (by rw [hClv]; simp [clQ]) hγr
      hMHf hONEf (by rw [hMHv]; norm_num) (by rw [hONEv]; norm_num) hscf hscsf
      (by rw [hscv]; exact hsc1) (by rw [← hscsv] at hscs1; simpa using hscs1) (by simpa using hslen)
      hccf hccsf (by rw [hccv]; exact hcc1) (by rw [← hccsv] at hccs1; simpa using hccs1)
      (by simpa using hclen) hκr hdist (by rw [← hM]; exact_mod_cast hδM)
      (by exact_mod_cast hRh0) (by rw [← ηQ_cast]; exact_mod_cast hRη)
      (by have := cq hRh0δ; push_cast [c1, c2, c3, c4] at this; exact this)
      (by have := cq hRlam; push_cast [c2, c4] at this; exact this)
      (by have := cq hRlamc; push_cast [c4] at this; exact this) (by exact_mod_cast hRlam1)
      (by have := cq hRmu; push_cast [c1, c3] at this; linarith)
      (by have := cq hRmuc; push_cast [c3] at this; exact this) hB0r
      (by have := cq hRBh; push_cast [c1, c2, c3, c4] at this; exact this)
      (by have h := cq hBh1; push_cast at h; exact h) (by exact_mod_cast hRB01)
      (by have := cq hRlm; push_cast [c2, c4] at this; exact this) (by exact_mod_cast hRlm1)
      (by exact_mod_cast htays) (by exact_mod_cast htayc)
      (by rw [hscv, hscsv]; exact hrel') (by rw [hscv, hscsv]; exact habs') habs2'
      (by
        intro h hh
        have := hnum' h hh
        rw [c1, c2, c3, c4] at this
        rw [hccv, hccsv]
        simpa using this)
      x hx hE
    exact h
  · -- NaN and infinities
    intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    rw [e x, word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide
  · -- signed zeros
    intro x hx h0
    have hfw := (fin_iff_word x).1 hx
    have hMpos : (0 : ℝ) < P.M := by rw [hM]; positivity
    have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    rw [e x, word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_true]
    have hc : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wM : Binary32) := by
      rw [lt_iff (abs_fin hx) hMf, val_abs hx, h0, abs_zero, hMv]; exact hMpos
    simp only [hc, ite_true]
    have e2 := sinQIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) P.wT P.wIP P.wSH
      P.wP1 P.wP2 P.wP3 P.wMH P.wONE P.sc P.scs P.cc P.ccs x
    have e2' : (sinQFn P name).run x = _ := e2
    rw [e2']
    unfold sinQF
    have hT : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits P.wT : Binary32) := by
      rw [lt_iff (abs_fin hx) hTf, val_abs hx, h0, abs_zero, hTv]
      exact lt_of_lt_of_le (b := ((P.h0 : ℚ) : ℝ)) (by exact_mod_cast hh0) (by exact_mod_cast hh0T)
    simp only [hT, decide_true, ite_true]

end Mathri.Sin
