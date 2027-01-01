/-
`i0e` and `i1e` in binary64 outside round-to-nearest, in the caller's mode, with FMA: the program `anyE`, its model `ieM` and its
error (`ieM_near`). The pair of the row, for `i1e` times `a·2^-9`, or that over the root from 31 on, ends faithful in every mode by `fixDD`; its scale is
taken out last, exactly.
-/
module

public import Mathri.Special.BesselIn.F64.AnyMode.Fn
public import Mathri.Special.BesselIn.F64.AnyMode.Spec
import Mathri.Special.BesselIn.F64.AnyMode.Run
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselIn.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.BesselI Mathri.Special.BesselI.F64
  Mathri.Special.BesselIn.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn nm wOne)
open Mathri.Special.Shi.F64 (rowCall)

set_option exponentiation.threshold 2000

/-! ## The sum of a pair, times a power of two -/

/-- `(p + l)·C` in the mode. -/
noncomputable def sumM (m : Mode) (p l C : Binary64) : Binary64 := ExecFloat.Binary.mul (fixDD m p l) C m

theorem ulp_rel {Φ : ℝ} (h0 : 1 / 2 ^ 400 ≤ Φ) : ulp Φ ≤ Φ / 2 := by
  have P0 : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  obtain ⟨E, h1, h2⟩ := exists_binade P0.ne'
  rw [abs_of_pos P0] at h1 h2
  have hE : -401 ≤ E := by
    have a : (2 : ℝ) ^ (-400 : ℤ) < 2 ^ (E + 1) := lt_of_le_of_lt (le_trans (le_of_eq (by norm_num)) h0) h2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 a
    omega
  refine (ulp_le_of_lt (E := E + 1) P0.ne' (by omega) (by rwa [abs_of_pos P0])).trans ?_
  have : (2 : ℝ) ^ (E + 1 - 53) ≤ 2 ^ (E - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_sub₀ (by norm_num) E 1, zpow_one] at this
  linarith only [this, h1]

/-- **The sum of a pair**, faithful in the directed modes. -/
theorem fixPr_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {p l : Binary64} {Φ ε ν : ℝ} (hP : Pr p l Φ ε ν) (e0 : ε ≤ 250 / 2 ^ 62)
    (n1 : ν ≤ 5 / 4 / 2 ^ 8) (h0 : 1 / 2 ^ 400 ≤ Φ) (h1 : Φ ≤ 2 ^ 30) :
    Fin64 (fixDD m p l) ∧ |val (fixDD m p l) - Φ| ≤ ulp Φ := by
  have P0 : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  have a1 := hP.err.trans (mul_le_mul_of_nonneg_right e0 P0.le)
  have a2 := hP.lo.trans (mul_le_mul_of_nonneg_right n1 P0.le)
  obtain ⟨b1, b2⟩ := abs_le.1 a1
  obtain ⟨c1, c2⟩ := abs_le.1 a2
  have p0 : 99 / 100 * Φ ≤ val p := by linarith only [b1, c2, P0]
  have p1 : val p ≤ 101 / 100 * Φ := by linarith only [b2, c1, P0]
  have q0 : 0 < val p := by linarith only [p0, P0]
  have z : 2 * (2 : ℝ) ^ (-1000 : ℤ) ≤ Φ := le_trans (by norm_num) h0
  have z0 := two_zpow_pos (-1000)
  refine fixDD_faithful hm hP.fp hP.fq ?_ ?_ ?_ ?_ ?_
  · rw [abs_of_pos q0]; generalize (2 : ℝ) ^ (-1000 : ℤ) = Z at *; linarith only [p0, z, z0]
  · rw [abs_of_pos q0]
    refine le_trans (b := 2 ^ (31 : ℤ)) (by norm_num at h1 ⊢; linarith only [p1, h1]) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  · rw [abs_of_pos q0]; linarith only [a2, p0, P0]
  · rw [abs_of_pos P0]; generalize (2 : ℝ) ^ (-1000 : ℤ) = Z at *; linarith only [z, z0]
  · rw [abs_of_pos P0]; exact a1.trans (mul_le_mul_of_nonneg_right (by norm_num) P0.le)

theorem sumM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {p l C : Binary64} {Φ ε ν : ℝ} (hP : Pr p l Φ ε ν) (e0 : ε ≤ 250 / 2 ^ 62)
    (n1 : ν ≤ 5 / 4 / 2 ^ 8) (h0 : 1 / 2 ^ 400 ≤ Φ) (h1 : Φ ≤ 2 ^ 30) (fC : Fin64 C) {k : ℤ} (vC : val C = 2 ^ k) (k1 : -600 ≤ k) (k2 : k ≤ -1) :
    Close64 (sumM m p l C) (Φ * 2 ^ k) 0 := by
  obtain ⟨f, e⟩ := fixPr_spec hm hP e0 n1 h0 h1
  have P0 : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  have K := two_zpow_pos k
  have u1 := ulp_le_of_lt (v := Φ) (E := 31) P0.ne' (by norm_num) (by rw [abs_of_pos P0]; norm_num at h1 ⊢; linarith only [h1])
  have z0 : (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) := by norm_num
  have y0 : 1 / 2 ^ 400 / 2 ≤ val (fixDD m p l) := by
    have a := (abs_le.1 (e.trans (ulp_rel h0))).1
    linarith only [a, h0]
  have Y0 : 0 < val (fixDD m p l) := lt_of_lt_of_le (by positivity) y0
  have Klo : (2 : ℝ) ^ (-600 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) k1
  have t1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 400 / 2 * 2 ^ (-600 : ℤ) := by
    rw [z0, show (2 : ℝ) ^ (-400 : ℤ) / 2 = 2 ^ (-401 : ℤ) by rw [show (-401 : ℤ) = -400 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num,
      ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big := mul_le_mul y0 Klo (two_zpow_pos _).le Y0.le
  have one : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have yk : val (fixDD m p l) * 2 ^ k ≤ val (fixDD m p l) := by have := mul_le_mul_of_nonneg_left one Y0.le; linarith only [this]
  obtain ⟨f', v'⟩ := mul_two f fC vC (by rw [abs_of_pos Y0]; exact (t1.trans big).trans yk)
    (by rw [abs_of_pos (mul_pos Y0 K)]; exact t1.trans big) k2
  obtain ⟨f2, v2⟩ := mulM_exact m f fC (by
    rw [vC, abs_of_pos (mul_pos Y0 K), show (1023 : ℤ) = 1024 + -1 by norm_num, zpow_add₀ (by norm_num)]
    have h := val_lt_top f
    rw [abs_of_pos Y0] at h
    exact mul_le_mul h.le (zpow_le_zpow_right₀ (by norm_num) k2) K.le (two_zpow_pos _).le) (by rw [vC, ← v']; exact onGrid_val f')
  refine c0 ⟨f2, ?_⟩
  have hΦ : (2 : ℝ) ^ (-1022 : ℤ) ≤ Φ * 2 ^ k := by
    have := mul_le_mul (show 1 / 2 ^ 400 / 2 ≤ Φ by linarith only [h0, P0, div_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400) (by norm_num : (0 : ℝ) ≤ 2)]) Klo (two_zpow_pos _).le P0.le
    exact t1.trans this
  unfold sumM
  rw [v2, vC, ulp_mul_two_zpow k (by rw [abs_of_pos P0]; exact (hΦ.trans (by have := mul_le_mul_of_nonneg_left one P0.le; linarith only [this]))) (by rw [abs_of_pos (mul_pos P0 K)]; exact hΦ),
    ← sub_mul, abs_mul, abs_of_pos K]
  exact mul_le_mul_of_nonneg_right e K.le

/-! ## The model -/

/-- `e^(-a)·I_n(a)` from 31 on. -/
noncomputable def farEM (m : Mode) (T : List (BitVec 64)) (u : BitVec 64) (a : Binary64) : Binary64 :=
  let A := if u.toNat < w500.toNat then a else ExecFloat.Binary.mul a (d64 wm500) m
  let r := ExecFloat.Binary.div (d64 wOne) A m
  let P := farVM m T 115 A r (if u.toNat < w58.toNat then r else d64 0)
  sumM m P.1 P.2 (if u.toNat < w500.toNat then d64 wF else d64 wFb)

/-- `e^(-a)·I_n(a)` below 31. -/
noncomputable def nearEM (m : Mode) (T : List (BitVec 64)) (n : ℕ) (a : Binary64) : Binary64 :=
  let P := dirPM m T (ixY 47 0x8010#32 (ExecFloat.Binary.add (d64 w3) a m)) a
  if n = 0 then sumM m P.1 P.2 (d64 (wS 0))
  else
    let X := ExecFloat.Binary.mul a (d64 wm9) m
    fixDD m (ExecFloat.Binary.mul X P.1 m) (pmXM m X P.1 P.2)

/-- `i0e`, `i1e`. -/
noncomputable def ieM (m : Mode) (T : List (BitVec 64)) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  let g := bw x &&& wSgn
  if (u - wTe).toNat < (wInf - wTe).toNat then
    let v := if u.toNat < w31.toNat then nearEM m T n (ofW u) else farEM m T u (ofW u)
    if n = 0 then v else ofW (bw v ^^^ g)
  else if n = 0 then ofW (if u.toNat < wTe.toNat then wOneB else if u.toNat < wInf.toNat + 1 then 0#64 else wNaN)
  else ofW (if u.toNat < wTe.toNat then bw (ExecFloat.Binary.mul x (d64 wHalf) m) else if u.toNat < wInf.toNat + 1 then g else wNaN)

/-! ## The program -/

section
variable {Γ : List Ty}

/-- `fixDD`, on `[l, p, …]`. -/
def sumFIR : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "y" (.add64 (v# 1) (v# 0)) <|
  .let_ "e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  .add64 (v# 1) (.add64 (v# 0) (v# 0))

/-- `nearEM`, on `[a, …]`. -/
def nearEIR (pre : String) (T : List (BitVec 64)) (n : ℕ) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "a < 31: exp(-a)*I(a), over the power of a that I has, from the row of 3 + a.") <|
  .unpack (names := ["p", "l"]) (rowAMIR pre T) <|
  if n = 0 then .mul64 sumFIR (.f64 (wS 0))
  else
    .let_ "X" (.mul64 (v# 2) (.f64 wm9)) <|
    .let_ "q" (.mul64 (v# 0) (v# 2)) <|
    .let_ "lo" (.fma64 (v# 1) (v# 2) (.fma64 (v# 1) (v# 3) (.neg64 (v# 0)))) <|
    sumFIR

/-- `sumM` with its scale, on `[q, p, t, ra, A, as, a, u, …]`. -/
def farOutMIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: Γ) .f64 :=
  .let_ "c" (.ite (.ult (v# 7) (.word w500)) (.f64 wF) (.f64 wFb)) <|
  .let_ "s" (.let_ "h" (v# 2) (.let_ "lo" (v# 2) sumFIR)) <|
  .mul64 (v# 0) (v# 1)

/-- `farEM`, on `[a, u, …]`. -/
def farEMIR (pre : String) (T : List (BitVec 64)) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .note (.rem "a >= 31: sqrt(a)*exp(-a)*I(a) from the row of 1/a, which is as good as 0 from 2^58 on; 2^-500 keeps the") <|
  .note (.rem "residuals of large a in range.") <|
  .let_ "as" (.mul64 (v# 0) (.f64 wm500)) <|
  .let_ "A" (.ite (.ult (v# 2) (.word w500)) (v# 1) (v# 0)) <|
  .let_ "ra" (.div64 (.f64 wOne) (v# 0)) <|
  .let_ "t" (.ite (.ult (v# 4) (.word w58)) (v# 0) (.f64 0)) <|
  -- [t, ra, A, as, a, u, …]
  .unpack (names := ["p", "q"]) (farVMIR pre T 115) farOutMIR

end

/-- `i0e`, `i1e` in the caller's mode. -/
def anyE (pre : String) (T : List (BitVec 64)) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "u" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wTe)) (.word (wInf - wTe))) true)
    (.let_ "a" (.ofBits64 (v# 0)) <|
     .let_ "v" (.ite (.ult (v# 1) (.word w31)) (nearEIR pre T n) (farEMIR pre T)) <|
      -- [v, a, u, ux, x]
      if n = 0 then v# 0 else .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word wSgn))))
    (if n = 0 then
      .note (.rem "1 next to 0, 0 at infinity; NaN gives NaN.") <|
      .ofBits64 (.ite (.ult (v# 0) (.word wTe)) (.word wOneB) (.ite (.ult (v# 0) (.word (wInf + 1#64))) (.word 0#64) (.word wNaN)))
    else
      .note (.rem "x/2 next to 0, a zero of its sign at infinity; NaN gives NaN.") <|
      .let_ "hb" (.bits64 (.mul64 (v# 2) (.f64 wHalf))) <|
      .let_ "g" (.and (v# 2) (.word wSgn)) <|
      .ofBits64 (.ite (.ult (v# 2) (.word wTe)) (v# 1) (.ite (.ult (v# 2) (.word (wInf + 1#64))) (v# 0) (.word wNaN))))⟩

theorem sumFIR_evalM (m : Mode) {Γ : List Ty} (p l : Binary64) (ρ : Env Γ) :
    sumFIR.evalM m rwPool (.cons l (.cons p ρ)) = fixDD m p l := rfl

private theorem nearEIR_evalM (m : Mode) (pre : String) (T : List (BitVec 64)) (n : ℕ) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (nearEIR pre T n).evalM m rwPool (.cons a ρ) = nearEM m T n a := by
  unfold nearEIR nearEM
  rw [note_evalM, unpack_evalM, rowAMIR_evalM]
  split_ifs <;> rfl

private theorem farOutMIR_evalM (m : Mode) {Γ : List Ty} (q p t r A s a : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    farOutMIR.evalM m rwPool (.cons q (.cons p (.cons t (.cons r (.cons A (.cons s (.cons a (.cons (t := .u64) u ρ)))))))) =
      sumM m p q (if u.toNat < w500.toNat then d64 wF else d64 wFb) := by
  unfold farOutMIR
  rw [let_evalM]
  exact congrArg (fun z : Binary64 => sumM m p q z) (ite_evalM m rfl rfl rfl)

private theorem farEMIR_evalM (m : Mode) (pre : String) (T : List (BitVec 64)) {Γ : List Ty} (a : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (farEMIR pre T).evalM m rwPool (.cons a (.cons (t := .u64) u ρ)) = farEM m T u a := by
  have hA : ∀ s : Binary64, (Exp.ite (.ult (v# 2) (.word w500)) (v# 1) (v# 0) : Exp (.f64 :: .f64 :: .u64 :: Γ) .f64).evalM m rwPool
      (.cons s (.cons a (.cons (t := .u64) u ρ))) = if u.toNat < w500.toNat then a else s := fun s => ite_evalM m rfl rfl rfl
  have hu : ∀ r A s : Binary64, (Exp.ite (.ult (v# 4) (.word w58)) (v# 0) (.f64 0) :
      Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: Γ) .f64).evalM m rwPool
      (.cons r (.cons A (.cons s (.cons a (.cons (t := .u64) u ρ))))) = if u.toNat < w58.toNat then r else d64 0 :=
    fun r A s => ite_evalM m rfl rfl rfl
  unfold farEMIR farEM
  rw [note_evalM, note_evalM, let_evalM, let_evalM, hA, let_evalM, let_evalM, hu]
  show farOutMIR.evalM m rwPool (Env.pushT ((farVMIR pre T 115).evalM m rwPool _) _) = _
  rw [farVMIR_evalM]
  exact farOutMIR_evalM m _ _ _ _ _ _ _ _ _

theorem anyE_runM (pre : String) (T : List (BitVec 64)) (n : ℕ) (name : String) (m : Mode) (x : Binary64) :
    (anyE pre T n name).runM m x = ieM m T n x := by
  unfold anyE ieM Fn1D.runM
  dsimp only
  rw [let_evalM, let_evalM]
  refine ite_evalM m rfl ?_ ?_
  · rw [let_evalM, let_evalM, ite_evalM m (P := (bw x &&& 0x7fffffffffffffff#64).toNat < w31.toNat) rfl (nearEIR_evalM m pre T n _ _) (farEMIR_evalM m pre T _ _ _)]
    split_ifs <;> rfl
  · by_cases h0 : n = 0
    · simp only [h0, ite_true]
      rw [note_evalM]
      exact congrArg ofW (ite_evalM m rfl rfl (ite_evalM m rfl rfl rfl))
    · simp only [h0, ite_false]
      rw [note_evalM, let_evalM, let_evalM]
      exact congrArg ofW (ite_evalM m rfl rfl (ite_evalM m rfl rfl rfl))

/-! ## The errors -/

variable {T : List (BitVec 64)} {n : ℕ} {x : Binary64}

private theorem farEM_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hn : n ≤ 2) (hT : TabM T n) {a : Binary64} (fa : Fin64 a) (h0 : 31 ≤ val a) {u : BitVec 64}
    (hu : WordOK u (val a)) : Close64 (farEM m T u a) (val a ^ n * lapI n 0 (val a)) 0 := by
  obtain ⟨u1, u2, u3, u4⟩ := hu
  have a0 : 0 < val a := by linarith only [h0]
  have hc : w58.toNat < w500.toNat := by decide
  unfold farEM
  dsimp only
  have fin : ∀ {A t C : Binary64} {k : ℤ} {j : ℕ}, Fin64 A → 1 ≤ val A → val A ≤ 2 ^ 540 → val a = val A * (2 ^ j) ^ 2 →
      Fin64 t → ExecFloat.Binary.toNatBits t < 2 ^ 63 → (val t = 0 ∨ 1 / 2 ^ 59 ≤ val t) → val t ≤ 1 / 30 → |val t - 1 / val a| ≤ 67 / 64 / 2 ^ 57 →
      Fin64 C → val C = 2 ^ k → -600 ≤ k → k ≤ -1 → 2 ^ 16 * (2 : ℝ) ^ j * 2 ^ k = 1 →
      Close64 (sumM m (farVM m T 115 A (ExecFloat.Binary.div (d64 wOne) A m) t).1 (farVM m T 115 A (ExecFloat.Binary.div (d64 wOne) A m) t).2 C)
        (val a ^ n * lapI n 0 (val a)) 0 := by
    intro A t C k j fA A0 A1 hA ft ts t0 t1 t2 fC vC k1 k2 hk
    obtain ⟨h, w0, w1⟩ := farPM_spec m hn hT fA A0 A1 ft ts t0 t1 h0 t2
    have s0 : 0 < √(val A) := Real.sqrt_pos.2 (by linarith only [A0])
    have s1 : 1 ≤ √(val A) := Real.one_le_sqrt.2 A0
    have s2 : √(val A) ≤ 2 ^ 270 := Real.sqrt_le_iff.2 ⟨by positivity, A1.trans (le_of_eq (by rw [← pow_mul]))⟩
    have e : √(val a) = √(val A) * 2 ^ j := by rw [hA, Real.sqrt_mul (by linarith only [A0]), Real.sqrt_sq (by positivity)]
    have r := sumM_spec hm h (by norm_num) (by norm_num) (by
      rw [le_div_iff₀ s0]
      exact (mul_le_mul_of_nonneg_left s2 (by positivity)).trans (le_trans (by norm_num) w0))
      ((div_le_self (le_trans (by positivity) w0) s1).trans (w1.trans (by norm_num))) fC vC k1 k2
    have e2 : 2 ^ 16 * (√(val a) * (val a ^ n * lapI n 0 (val a))) / √(val A) * 2 ^ k = val a ^ n * lapI n 0 (val a) := by
      rw [e]
      calc _ = 2 ^ 16 * 2 ^ j * 2 ^ k * (val a ^ n * lapI n 0 (val a)) * (√(val A) / √(val A)) := by ring
        _ = _ := by rw [hk, div_self s0.ne', one_mul, mul_one]
    rwa [e2] at r
  have i0 : 0 < 1 / val a := by positivity
  have zb : ExecFloat.Binary.toNatBits (d64 0) < 2 ^ 63 := by decide +kernel
  have zero : ¬ u.toNat < w58.toNat → |val (d64 0) - 1 / val a| ≤ 67 / 64 / 2 ^ 57 := fun h => by
    rw [k0.2, zero_sub, abs_neg, abs_of_pos i0]
    exact (one_div_le_one_div_of_le (by positivity) (u2 h)).trans (by norm_num)
  by_cases h5 : u.toNat < w500.toNat
  · rw [ite_eq_left h5, ite_eq_left h5]
    have ha5 : val a ≤ 2 ^ 540 := (u3 h5).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    by_cases h58 : u.toNat < w58.toNat
    · rw [ite_eq_left h58]
      obtain ⟨f, fs, r0, r1, r2⟩ := invM_near m fa h0 (u1 h58)
      exact fin (j := 0) fa (by linarith only [h0]) ha5 (by rw [pow_zero, one_pow, mul_one]) f fs (.inr r0) r1 r2 kF.1 kF.2 (by norm_num) (by norm_num) (by norm_num)
    · rw [ite_eq_right h58]
      exact fin (j := 0) fa (by linarith only [h0]) ha5 (by rw [pow_zero, one_pow, mul_one]) k0.1 zb (.inl k0.2) (by rw [k0.2]; norm_num)
        (zero h58) kF.1 kF.2 (by norm_num) (by norm_num) (by norm_num)
  · have h58 : ¬ u.toNat < w58.toNat := fun h => h5 (h.trans hc)
    rw [ite_eq_right h5, ite_eq_right h5, ite_eq_right h58]
    have hb := u4 h5
    have hm' := val_lt_top fa
    rw [abs_of_pos a0] at hm'
    have p5 : (0 : ℝ) < 2 ^ 500 := by positivity
    have ez : (2 : ℝ) ^ (-500 : ℤ) = 1 / 2 ^ 500 := by rw [zpow_neg, one_div]; norm_cast
    have l1 : 1 ≤ val a * 2 ^ (-500 : ℤ) := by rw [ez, mul_one_div, le_div_iff₀ p5, one_mul]; exact hb
    have one : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨fA', vA'⟩ := mul_two fa km500.1 km500.2 (by rw [abs_of_pos a0]; exact one.trans (by linarith only [h0]))
      (by rw [abs_of_pos (mul_pos a0 (two_zpow_pos _))]; exact one.trans l1) (by norm_num)
    have up : val a * 2 ^ (-500 : ℤ) ≤ 2 ^ 524 := by
      rw [ez, mul_one_div, div_le_iff₀ p5, ← pow_add]
      refine hm'.le.trans ?_
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨fA, vA⟩ := mulM_exact m fa km500.1 (by
      rw [km500.2, abs_of_pos (mul_pos a0 (two_zpow_pos _))]
      refine up.trans ?_
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by rw [km500.2, ← vA']; exact onGrid_val fA')
    rw [km500.2] at vA
    refine fin (j := 250) fA (by rw [vA]; exact l1) ?_ ?_ k0.1 zb (.inl k0.2) (by rw [k0.2]; norm_num) (zero h58) kFb.1 kFb.2 (by norm_num) (by norm_num) ?_
    · rw [vA]; exact up.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    · rw [vA, ez, ← pow_mul]; field_simp
    · rw [show (-266 : ℤ) = -((16 + 250 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_add]; field_simp

private theorem nearEM0_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hT : TabM T 0) {a : Binary64} (fa : Fin64 a) (a0 : 0 ≤ val a) (a1 : val a ≤ 31) :
    Close64 (nearEM m T 0 a) (lapI 0 0 (val a)) 0 := by
  obtain ⟨h, h0, h1⟩ := rowM_spec m hT fa a0 a1
  have := sumM_spec hm h (by norm_num) (by norm_num) (le_trans (by norm_num) h0) (h1.trans (by norm_num))
    (kS (n := 0) (by norm_num)).1 (kS (n := 0) (by norm_num)).2 (by simp only [sg]; norm_num) (by simp only [sg]; norm_num)
  rwa [show 2 ^ sg 0 * lapI 0 0 (val a) * 2 ^ (-(sg 0 : ℤ)) = lapI 0 0 (val a) by rw [zpow_neg, zpow_natCast]; field_simp] at this

private theorem nearEM1_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hT : TabM T 1) {a : Binary64} (fa : Fin64 a) (a0 : 1 / 2 ^ 55 ≤ val a) (a1 : val a ≤ 31) :
    Close64 (nearEM m T 1 a) (val a * lapI 1 0 (val a)) 0 := by
  have A0 : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨h, h0, h1⟩ := rowM_spec m hT fa A0.le a1
  have e9 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 2 ^ 9 := by norm_num
  have t : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 64 := by
    rw [show (1 : ℝ) / 2 ^ 64 = 2 ^ (-64 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have x0 : 1 / 2 ^ 64 ≤ val a * 2 ^ (-9 : ℤ) := by rw [e9]; norm_num at a0 ⊢; linarith only [a0]
  obtain ⟨fX', vX'⟩ := mul_two fa km9.1 km9.2 (by rw [abs_of_pos A0]; exact t.trans (le_trans (by norm_num) a0))
    (by rw [abs_of_pos (mul_pos A0 (two_zpow_pos _))]; exact t.trans x0) (by norm_num)
  obtain ⟨fX, vX⟩ := mulM_exact m fa km9.1 (by
    rw [km9.2, e9, abs_of_pos (by positivity)]
    refine le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (1023 : ℤ))
    norm_num; linarith only [a1]) (by rw [km9.2, ← vX']; exact onGrid_val fX')
  rw [km9.2] at vX
  have g := h.mulXM m fX (by rw [vX]; exact le_trans (by norm_num) x0) (by rw [vX, e9]; norm_num; linarith only [a1])
    (le_trans (by norm_num) h0) (h1.trans (by norm_num)) (by norm_num) (by norm_num)
  have P0 : 0 < 2 ^ sg 1 * lapI 1 0 (val a) := lt_of_lt_of_le (by positivity) h0
  have r := fixPr_spec hm g (by norm_num) (by norm_num) (by
      rw [vX]; exact le_trans (by norm_num) (mul_le_mul x0 h0 (by positivity) (mul_pos A0 (two_zpow_pos _)).le)) (by
    refine (mul_le_mul (b := 1) ?_ h1 P0.le (by norm_num)).trans (by norm_num)
    rw [vX, e9]; norm_num; linarith only [a1])
  rw [vX, show val a * 2 ^ (-9 : ℤ) * (2 ^ sg 1 * lapI 1 0 (val a)) = val a * lapI 1 0 (val a) by
    rw [e9, show sg 1 = 9 from rfl]; field_simp] at r
  exact c0 r

/-- `e^(-a)·I_n(a)` next to 0, `n ≤ 1`. -/
private theorem tiny_bd (hn : n ≤ 1) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2 ^ 55) :
    |a ^ n / 2 ^ n - a ^ n * lapI n 0 a| ≤ a ^ n / 2 ^ n * (2 * a) ∧ a ^ n / 2 ^ n * (1 / 2) ≤ a ^ n * lapI n 0 a := by
  have s1 : a ≤ 1 / 4 := a1.trans (by norm_num)
  obtain ⟨l, r⟩ := iR_small n a0 (s1.trans (by norm_num))
  have f1 : (n.factorial : ℝ) = 1 := by interval_cases n <;> norm_num
  rw [f1, div_one] at l r
  have e : a ^ n * lapI n 0 a = Real.exp (-a) * iR n a := by
    rw [iR_eq_lap, show Real.exp (-a) * (a ^ n * (Real.exp a * lapI n 0 a)) = Real.exp (-a) * Real.exp a * (a ^ n * lapI n 0 a) by ring, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  rw [e]
  have q0 : 0 ≤ a ^ n / 2 ^ n := by positivity
  have e0 := Real.add_one_le_exp (-a)
  have e1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [a0])
  have ep := Real.exp_pos (-a)
  have I0 : 0 ≤ iR n a := q0.trans l
  generalize a ^ n / 2 ^ n = q at *
  have a2 : a ^ 2 ≤ a := by rw [sq]; have := mul_le_mul_of_nonneg_left (s1.trans (by norm_num : (1 : ℝ) / 4 ≤ 1)) a0; linarith only [this]
  have qa := mul_nonneg q0 a0
  have qa2 := mul_le_mul_of_nonneg_left a2 q0
  have qs := mul_le_mul_of_nonneg_left s1 q0
  have u := mul_le_mul_of_nonneg_right e1 I0
  have v := mul_le_mul (show 1 - a ≤ Real.exp (-a) by linarith only [e0]) l q0 ep.le
  refine ⟨?_, by linarith only [v, qs, q0]⟩
  rw [abs_le]; constructor <;> linarith only [u, v, r, qa, qa2, q0]

/-- **`i0e` in a directed mode.** -/
theorem i0eM_near {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hT : TabM T 0) (fx : Fin64 x) : Close64 (ieM m T 0 x) (i0eR (val x)) 0 := by
  have hu : (bw x &&& 0x7fffffffffffffff#64).toNat < wInf.toNat := fin_lt fx
  have va := val_abs fx
  have x0 := abs_nonneg (val x)
  obtain ⟨c1, c2⟩ := cmpW fx (c := w31) (by decide) e31
  obtain ⟨t1, t2⟩ := cmpW fx (c := wTe) (by decide) eTe
  rw [i0eR_eq]
  unfold ieM
  dsimp only
  rw [ofW_abs]
  simp only [win (show wTe.toNat ≤ wInf.toNat by decide), ite_true]
  by_cases h : (bw x &&& 0x7fffffffffffffff#64).toNat < wTe.toNat
  · rw [ite_eq_right (by omega), ite_eq_left h]
    obtain ⟨l, r⟩ := tiny_bd (n := 0) (by norm_num) x0 (t1 h)
    have a1 := t1 h
    simp only [pow_zero, div_one, one_mul] at l r
    refine c0 ⟨one_ok.1, ?_⟩
    have := ulp_ge (lapI 0 0 |val x|)
    rw [abs_of_pos (lapI_pos 0 _)] at this
    rw [one_ok.2]; norm_num at this a1; linarith only [this, l, r, a1]
  · rw [ite_eq_left ⟨by omega, hu⟩]
    by_cases h3 : (bw x &&& 0x7fffffffffffffff#64).toNat < w31.toNat
    · rw [ite_eq_left h3, ← va]
      exact nearEM0_spec hm hT (abs_fin fx) (by rw [va]; exact x0) (by rw [va]; exact c1 h3)
    · rw [ite_eq_right h3]
      have h5 := cmpW fx (c := w58) (by decide) e58
      have h6 := cmpW fx (c := w500) (by decide) e500
      have h0 := c2 h3
      rw [← va] at h0 h5 h6 ⊢
      have := farEM_spec hm (by norm_num) hT (abs_fin fx) h0 ⟨h5.1, h5.2, h6.1, h6.2⟩
      rwa [pow_zero, one_mul] at this

/-- **`i1e` in a directed mode.** -/
theorem i1eM_near {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hT : TabM T 1) (fx : Fin64 x) : Close64 (ieM m T 1 x) (i1eR (val x)) 0 := by
  have hu : (bw x &&& 0x7fffffffffffffff#64).toNat < wInf.toNat := fin_lt fx
  have va := val_abs fx
  have x0 := abs_nonneg (val x)
  obtain ⟨c1, c2⟩ := cmpW fx (c := w31) (by decide) e31
  obtain ⟨t1, t2⟩ := cmpW fx (c := wTe) (by decide) eTe
  unfold ieM
  dsimp only
  rw [ofW_abs]
  simp only [win (show wTe.toNat ≤ wInf.toNat by decide), one_ne_zero, ite_false]
  by_cases h : (bw x &&& 0x7fffffffffffffff#64).toNat < wTe.toNat
  · rw [ite_eq_right (by omega), ite_eq_left h, ofW_bw]
    have a1 := t1 h
    obtain ⟨l, r⟩ := tiny_bd (n := 1) le_rfl x0 a1
    rw [pow_one, pow_one] at l r
    rw [← i1eR_abs] at l r
    have e2 : |val x / 2 - i1eR (val x)| = |(|val x| / 2 - i1eR (|val x|))| := by
      rcases le_total 0 (val x) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, i1eR_odd, ← abs_neg]; congr 1; ring
    have k := mul_le_mul_of_nonneg_left a1 x0
    refine half_spec m fx (a1.trans (by norm_num)) ?_ ?_
    · rw [e2]; refine l.trans ?_; linarith only [k, x0]
    · rw [e2]; refine l.trans ?_; linarith only [mul_nonneg x0 x0]
  · rw [ite_eq_left ⟨by omega, hu⟩]
    refine signed fx i1eR_odd ?_
    rw [i1eR_abs]
    by_cases h3 : (bw x &&& 0x7fffffffffffffff#64).toNat < w31.toNat
    · rw [ite_eq_left h3, ← va]
      exact nearEM1_spec hm hT (abs_fin fx) (by rw [va]; exact t2 h) (by rw [va]; exact c1 h3)
    · rw [ite_eq_right h3]
      have h5 := cmpW fx (c := w58) (by decide) e58
      have h6 := cmpW fx (c := w500) (by decide) e500
      have h0 := c2 h3
      rw [← va] at h0 h5 h6 ⊢
      have := farEM_spec hm (by norm_num) hT (abs_fin fx) h0 ⟨h5.1, h5.2, h6.1, h6.2⟩
      rwa [pow_one] at this

end Mathri.Special.BesselIn.F64.AnyMode
