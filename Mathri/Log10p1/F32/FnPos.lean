/-
The binary32 `log10p1` programs with the division for `x < 0` only (`l1CrDFn`, `l1P0DFn`): the
kernel of `Mathri.Log10p1.l1KerIR` takes `u = a/(1 - a)` for `x < 0` and `u = a` itself otherwise,
in two arms, instead of `u = a/(x < 0 ? 1 - a : 1)`. Dividing by `1` is exact, so each program is
the model of the program it replaces (`l1CrDFn_runM`, `l1P0DFn_runM`), and keeps its theorem
(`l1CrDFn_spec`, `l1P0DFn_spec`); a positive `x` no longer waits for a division.
-/
module

public import Mathri.Log10p1.F32.CR.Spec
public import Mathri.Log10p1.F32.P0.Spec
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `l1KerIR` with the division in the arm of `x < 0` only. -/
def l1KerDIR {Γ : List Ty} (W : CPWords) : Exp (.u32 :: .u32 :: Γ) .f64 :=
  .note (.rem "\nKernel K ~ |log10(1 + x)| in binary64, with a = |x|.") <|
  -- a: [a, key, sw, …]
  .let_ "a" (.ext (.ofBits (.and (v# 0) (.word 0x7fffffff#32))))
  (.ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wTiny)))
    -- t: [t, a, key, sw, …]
    (.note (.rem "|x| < 2^-13: a short Taylor series, K = a*(C1 + x*(C2 + x*(C3 + x*C4)))") <|
      .let_ "t" (.ext (.ofBits (v# 1)))
      (.mul64 (v# 1) (.add64 (.f64 wC1) (.mul64 (v# 0) (.add64 (.f64 wC2)
        (.mul64 (v# 0) (.add64 (.f64 wC3) (.mul64 (v# 0) (.f64 wC4)))))))))
    (.note (.rem "u = a/(1 - a) for x < 0 (1 - a is exact), else a; K = log(1 + u) * (1/ln 10).") <|
     .note (.rem "Only x < 0 pays for the division.") <|
      .mul64 (.let_ "u" (.ite (.ult (v# 1) (v# 2)) (.div64 (v# 0) (.sub64 (.f64 wOne64) (v# 0)))
      (v# 0)) (cpLogIR W)) (.f64 wC1)))

/-- `l1CrIR` on `l1KerDIR`. -/
def l1CrDIR (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "log10(1 + x), correctly rounded in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (v# 0) (.word 0xbf800000#32))
    (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32))
      (.note (.rem "\nExact cases x = 10^k - 1 (k = 1..7): the result is k. Bits 24..27") <|
       .note (.rem "of the word index the two tables.") <|
      .let_ "slot" (.and (.shr (v# 0) 24) (.word 15#32))
        (.ite (.eq (v# 1) (.table "" exW (v# 0))) (.ofBits (.table "" exK (v# 0)))
          (.note (.rem "sw: all ones for negative x, else zero.") <|
            .let_ "sw" (.isub (.word 0#32) (.shr (v# 1) 31)) (.let_ "key" (v# 2)
            (cpExcSIR H E (cpSignIR (l1KerDIR W)))))))
      (.note (.rem "+-0, +inf and NaNs of positive sign: x + x") <| .add (v# 1) (v# 1)))
    (.note (.rem "\nx = -1: -inf, divide-by-zero. x < -1 and NaNs of negative sign: quiet NaN,") <|
     .note (.rem "invalid unless x is a NaN.") <|
     .ite (.eq (v# 0) (.word 0xbf800000#32)) (.div (v# 1) (.f32 0))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))

/-- `l1P0IR` on `l1KerDIR`. -/
def l1P0DIR (W : CPWords) : Exp [.f32] .f32 :=
  .note (.rem "log10(1 + x), faithfully rounded in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (v# 0) (.word 0xbf800000#32))
    (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32))
      (.note (.rem "-1 < x, finite, nonzero. sw: all ones for negative x, else zero.") <|
        .let_ "sw" (.isub (.word 0#32) (.shr (v# 0) 31)) (.let_ "key" (v# 1)
        (.let_ "y" (l1KerDIR W)
          (.note (.rem "\nGive K the sign of x (ux < sw exactly when x < 0), round to binary32.") <|
            F32.rndBIR (.ite (.expect (.ult (v# 1) (v# 2)) false) (.neg64 (v# 0)) (v# 0))))))
      (.note (.rem "+-0, +inf and NaNs of positive sign: x + x") <| .add (v# 1) (v# 1)))
    (.note (.rem "\nx = -1: -inf, divide-by-zero. x < -1 and -NaN: quiet NaN.") <|
     .ite (.eq (v# 0) (.word 0xbf800000#32)) (.div (v# 1) (.f32 0))
      (.ofBits (.word 0x7fc00000#32))))

def l1CrDFn (W : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, l1CrDIR W E H⟩

def l1P0DFn (W : CPWords) (name : String) : Fn1 := ⟨name, l1P0DIR W⟩

/-- The model of `l1KerDIR`. -/
noncomputable def l1KerDM (m : Mode) (W : CPWords) (key sw : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits (key &&& 0x7fffffff#32).toNat)
  if (key &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wTiny).toNat then
    let t := extM m (ExecFloat.Binary.ofNatBits key.toNat)
    mul64M m a (add64M m (f64w wC1) (mul64M m t (add64M m (f64w wC2)
      (mul64M m t (add64M m (f64w wC3) (mul64M m t (f64w wC4)))))))
  else
    mul64M m (cpLogM m W
      (if key.toNat < sw.toNat then div64M m a (sub64M m (f64w wOne64) a) else a)) (f64w wC1)

theorem l1KerDIR_evalM (m : Mode) (W : CPWords) {Γ : List Ty} (key sw : BitVec 32) (ρ : Env Γ) :
    (l1KerDIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons key (.cons sw ρ)) =
      l1KerDM m W key sw := by
  simp only [l1KerDIR, Exp.evalM, Env.get, cpLogIR_evalM, decide_eq_true_eq]
  unfold l1KerDM
  split_ifs <;> rfl

/-- A finite nonzero binary64 divided by `1` is itself. -/
private theorem div_one_self (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : val a ≠ 0)
    (hb : |val a| ≤ 2 ^ (1023 : ℤ)) : div64M m a (f64w wOne64) = a := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fd, vd⟩ := divM_spec m fa f1 (by rw [v1]; norm_num) (by rw [v1, div_one]; exact hb)
  rw [v1, div_one, roundAtM_of_onGrid m (onGrid_val fa)] at vd
  apply Configured.Family.toModel_injective
  exact Model.eq_of_toReal_eq_of_nonzero vd (by rwa [← vd] at h0)

/-- On the words of finite nonzero `x`, the kernels agree. -/
theorem l1KerDM_eq (m : Mode) (W : CPWords) {ux : BitVec 32} (sw : BitVec 32)
    (h : ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat) :
    l1KerDM m W ux sw = l1KerM m W ux sw := by
  unfold l1KerDM l1KerM
  split_ifs with ht hn
  · rfl
  · rfl
  · set w := (ux &&& 0x7fffffff#32).toNat with hw
    have hw31 : w < 2 ^ 31 := by
      rw [hw, BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
    have hw1 : 1 ≤ w ∧ w < 0x7f800000 := by
      rw [BitVec.toNat_sub] at h
      have e1 : (1#32).toNat = 1 := rfl
      have e2 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
      rw [e1, e2, ← hw] at h
      omega
    have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w :=
      F32.toNatBits_ofNatBits32 w (by omega)
    have fb : F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) :=
      F32.fin_of_magword (by rw [hb]; omega)
    have hb0 : F32.val (ExecFloat.Binary.ofNatBits w : Binary32) ≠ 0 :=
      F32.val_ne_zero_of_word fb (by rw [hb]; omega)
    obtain ⟨fa, va⟩ := extM_spec m fb
    have hmax : |F32.val (ExecFloat.Binary.ofNatBits w : Binary32)| ≤ 2 ^ (1023 : ℤ) := by
      have h := F32.abs_val_le_max fb
      have hm : F32.maxR ≤ 2 ^ (1023 : ℤ) := by
        rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) from zpow_natCast _ _]
        norm_num
      exact h.trans hm
    dsimp only
    rw [div_one_self m fa (by rw [va]; exact hb0) (by rw [va]; exact hmax)]

set_option maxRecDepth 8000 in
/-- **`l1CrDFn` in the mode `m` is the model of `mathri_log10p1f_cr`.** -/
theorem l1CrDFn_runM (m : Mode) (W : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E ≠ [] → cpHashOK H E = true) (name : String) (x : Binary32) :
    (l1CrDFn W E H name).runM m x = l1CrF m W E x := by
  unfold l1CrDFn Fn1.runM l1CrDIR l1CrF
  have hold := l1CrFn_runM m W hok name x
  unfold l1CrFn Fn1.runM l1CrIR at hold
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok, cpSignIR,
    l1KerDIR_evalM]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcSIR_evalM m hok, cpSignIR,
    l1KerIR_evalM] at hold
  by_cases h2 : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
      (0x7f7fffff#32).toNat
  · simp only [l1KerDM_eq m W _ h2]
    exact hold
  · simp only [h2, ite_false]

set_option maxRecDepth 8000 in
/-- **`l1P0DFn` in the mode `m` is the model of `mathri_log10p1f_p0`.** -/
theorem l1P0DFn_runM (m : Mode) (W : CPWords) (name : String) (x : Binary32) :
    (l1P0DFn W name).runM m x = l1P0F m W x := by
  unfold l1P0DFn Fn1.runM l1P0DIR l1P0F
  have hold := l1P0Fn_runM m W name x
  unfold l1P0Fn Fn1.runM l1P0IR at hold
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndBIR_evalM, l1KerDIR_evalM]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndBIR_evalM, l1KerIR_evalM] at hold
  by_cases h2 : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
      (0x7f7fffff#32).toNat
  · simp only [l1KerDM_eq m W _ h2]
    exact hold
  · simp only [h2, ite_false]

/-- **`l1CrDFn` rounds `log10(1 + x)` in every mode**, as `l1CrFn_spec`. -/
theorem l1CrDFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK l1Ker W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log10p1fCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : Log10p1Spec32RM m ((l1CrDFn W E H name).runM m) := by
  rw [show (l1CrDFn W E H name).runM m = l1CrF m W E from funext (l1CrDFn_runM m W hok name)]
  exact ⟨fun x hx h1 h0 => l1CrF_isRound h hax m hx h1 h0, l1CrF_ends m W E⟩

/-- **`l1P0DFn` is faithful in every mode**, as `l1P0Fn_spec`. -/
theorem l1P0DFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hw : cpWordsOK W c2 c3 c4 c5 c6 c7 = true) (hP : CPPolyOK c2 c3 c4 c5 c6 c7) (name : String)
    (m : Mode) : Log10p1Spec32 ((l1P0DFn W name).runM m) 0 := by
  rw [show (l1P0DFn W name).runM m = l1P0F m W from funext (l1P0DFn_runM m W name)]
  have := l1P0Fn_spec hw hP name m
  rwa [show (l1P0Fn W name).runM m = l1P0F m W from funext (l1P0Fn_runM m W name)] at this

end Mathri.Log10p1
