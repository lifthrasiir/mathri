/-
The magic-constant cube root whose polynomial is in `u` itself (degree 3, by Estrin's scheme), with FMA:

    r, u                                          as in `mgCore` (`Magic/Core.lean`)
    P  = u²·(w3·u + w2) + (w1·u + w0)             ≈ u^(-2/3)
    y  = ((x·r)·r)·P                              ≈ ∛x

`P` is the cubic of `Data.ws3` in `d = u - mid`, multiplied out, so the fit is that one's; the subtraction is gone from
the longest chain. In the powers of `u` the terms cancel to about an eighth, which costs bits that only a binary64 result
would miss.
-/
module

public import Mathri.Cbrt.Magic.Core
public import Mathri.Cbrt.Magic.Data
public import Mathri.F64.MulAddM
public import Mathri.F64.Scale
import Mathri.Cbrt.Magic.Err
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Cbrt.Magic

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Real.Cheb Mathri.Cbrt FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The words of the coefficients, constant term first. -/
def dw0 : ℕ := 0x400ae8f075048055
def dw1 : ℕ := 0xc0163b0355b8b626
def dw2 : ℕ := 0x40131b544df574c2
def dw3 : ℕ := 0xbff972aeb14775f4

/-- `P(u)` by Estrin's scheme. -/
noncomputable def estP (m : Mode) (uc : Binary64) : Binary64 :=
  fma64M m (mul64M m uc uc) (fma64M m uc (f64w dw3) (f64w dw2)) (fma64M m uc (f64w dw1) (f64w dw0))

/-- The model of the core. -/
noncomputable def mgCoreD (m : Mode) (x : Binary64) : Binary64 :=
  mul64M m (mul64M m (mul64M m x (mgR (mgIb x))) (mgR (mgIb x))) (estP m (mgU m (mgIb x)))

/-- The core as MathriIR on `x` in `v# 0`. -/
def mgCoreDIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ib: [ib, x, …]
  .let_ "ib" (.note (.rem "Magic-constant cube root: r = magic - word(|x|)/3 ~= |x|^(-1/3).")
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  -- r: [r, ib, x, …]
  (.let_ "r" (.ofBits64 (.isub (.word 0x553c71c71c71c71c#64) (.umulhi (v# 0)
      (.word 0x5555555555555556#64))))
  -- r2: [r2, r, ib, x, …]
  (.let_ "r2" (.mul64 (v# 0) (v# 0))
  -- u: [u, r2, r, ib, x, …]
  (.let_ "u"
      (.note (.rem "u = |x| r^3 is near 0.73; P(u) ~= u^(-2/3); cbrt(x) ~= x r^2 P.")
      (.mul64 (.mul64 (.ofBits64 (v# 2)) (v# 1)) (v# 0)))
    (.mul64 (.mul64 (.mul64 (v# 4) (v# 2)) (v# 2))
      (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 dw3) (.f64 dw2))
        (.fma64 (v# 0) (.f64 dw1) (.f64 dw0)))))))

theorem mgCoreDIR_evalM (m : Mode) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (mgCoreDIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      mgCoreD m x := by
  simp only [mgCoreDIR, Exp.evalM, Env.get]
  rfl

private def dq0 : ℚ := 7574468847501397/2251799813685248
private def dq1 : ℚ := -3128667498371859/562949953421312
private def dq2 : ℚ := 2689036728318561/562949953421312
private def dq3 : ℚ := -1790742260473213/1125899906842624

private theorem ok0 : cbQ dw0 = some dq0 := by decide +kernel
private theorem ok1 : cbQ dw1 = some dq1 := by decide +kernel
private theorem ok2 : cbQ dw2 = some dq2 := by decide +kernel
private theorem ok3 : cbQ dw3 = some dq3 := by decide +kernel

/-- The values of `Data.ws3`. -/
private theorem qs3 : qsOf Data.ws3 = [2781772418907493/2251799813685248, -2546349020977055/2251799813685248, 5861922766916795/4503599627370496, -1790742260473213/1125899906842624] := by decide +kernel

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (f64w w) ∧ |val (f64w w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  refine ⟨f, by rw [show val (f64w w) = _ from v, sub_self, abs_zero], ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this

/-- The multiplied-out cubic is that of `Data.ws3`, to the rounding of its coefficients. -/
private theorem shift {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 4 / 5) :
    |t * t * ((dq3 : ℝ) * t + dq2) + ((dq1 : ℝ) * t + dq0) - pv (qsOf Data.ws3) (t - midQ)| ≤
      1 / 10 ^ 15 := by
  rw [qs3]
  have e : t * t * ((dq3 : ℝ) * t + dq2) + ((dq1 : ℝ) * t + dq0) - pv [2781772418907493/2251799813685248, -2546349020977055/2251799813685248, 5861922766916795/4503599627370496, -1790742260473213/1125899906842624] (t - midQ) =
      (96240125847656010169029849646239835606869017/1606938044258990275541962092341162602522202993782792835301376) + (273240512462647913082227724863/1427247692705959881058285969449495136382746624) * t + (505272979967971/1267650600228229401496703205376) * (t * t) := by
    simp only [pv, dq0, dq1, dq2, dq3, midQ]
    push_cast
    ring
  rw [e]
  have h2 : t * t ≤ 1 := by nlinarith only [h0, h1]
  have h3 : 0 ≤ t * t := mul_nonneg h0 h0
  rw [abs_le]
  constructor <;> linarith only [h0, h1, h2, h3]

/-- **The polynomial** near the cubic of `Data.ws3`, in any mode. -/
theorem estP_err (m : Mode) {uc : Binary64} (fu : Fin64 uc) (h : |val uc - midQ| ≤ 621 / 10000) :
    Fin64 (estP m uc) ∧ |val (estP m uc) - pv (qsOf Data.ws3) (val uc - midQ)| ≤ 1 / 10 ^ 13 := by
  have hm : |(midQ : ℝ) - 7283 / 10000| ≤ 1 / 10 ^ 15 := by rw [abs_le]; norm_num [midQ]
  have a := abs_le.1 h
  have b := abs_le.1 hm
  have t0 : 0 ≤ val uc := by linarith only [a.1, b.1]
  have t1 : val uc ≤ 4 / 5 := by linarith only [a.2, b.2]
  have ht : |val uc| ≤ 4 / 5 := by rwa [abs_of_nonneg t0]
  obtain ⟨f0, e0, b0⟩ := coef ok0 4 (by unfold dq0; norm_num [abs_le])
  obtain ⟨f1, e1, b1⟩ := coef ok1 6 (by unfold dq1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef ok2 5 (by unfold dq2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef ok3 2 (by unfold dq3; norm_num [abs_le])
  push_cast at b0 b1 b2 b3
  have self : |val uc - val uc| ≤ 0 := by rw [sub_self, abs_zero]
  have k2 : |val uc * val uc| ≤ 16 / 25 := (pm ht ht).trans (by norm_num)
  obtain ⟨g2, h2⟩ := mulM_err m fu fu (k2.trans (by norm_num))
  replace h2 := h2.trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left k2 (by norm_num [u] : (0 : ℝ) ≤ 2 * u)) _).trans
      (show _ ≤ (1 : ℝ) / 2 ^ 52 by norm_num [u, η]))
  obtain ⟨g3, h3⟩ := maME m true fu f3 f2 self e3 e2 ht b3 b2 (by norm_num)
  replace h3 := h3.trans (show _ ≤ (1 : ℝ) / 2 ^ 48 by norm_num)
  have k3 : |val uc * (dq3 : ℝ) + dq2| ≤ 7 :=
    (abs_add_le _ _).trans ((add_le_add (pm ht b3) b2).trans (by norm_num))
  obtain ⟨g4, h4⟩ := maME m true fu f1 f0 self e1 e0 ht b1 b0 (by norm_num)
  replace h4 := h4.trans (show _ ≤ (1 : ℝ) / 2 ^ 47 by norm_num)
  have k4 : |val uc * (dq1 : ℝ) + dq0| ≤ 9 :=
    (abs_add_le _ _).trans ((add_le_add (pm ht b1) b0).trans (by norm_num))
  obtain ⟨g5, h5⟩ := maME m true g2 g3 g4 h2 h3 h4 k2 k3 k4 (by norm_num)
  refine ⟨g5, ?_⟩
  have s := shift t0 t1
  change |val (estP m uc) - _| ≤ _ at h5
  replace h5 := h5.trans (show _ ≤ (1 : ℝ) / 2 ^ 44 by norm_num)
  refine (abs_sub_le _ (val uc * val uc * (val uc * (dq3 : ℝ) + dq2) + (val uc * (dq1 : ℝ) + dq0)) _).trans ?_
  rw [mul_comm (val uc) (dq3 : ℝ), mul_comm (val uc) (dq1 : ℝ)] at h5 ⊢
  exact (add_le_add h5 s).trans (by norm_num)

private theorem cubic_le {d : ℝ} (h : |d| ≤ 621 / 10000) : |pv (qsOf Data.ws3) d| ≤ 107 := by
  have step : ∀ (q : ℚ) {y B : ℝ}, |q| ≤ 10 → |y| ≤ B → B ≤ 20 → |(q : ℝ) + d * y| ≤ 20 := fun q y B hq hy hB => by
    have hq' : |(q : ℝ)| ≤ 10 := by have := (Rat.cast_le (K := ℝ)).2 hq; push_cast at this; exact this
    exact (abs_add_le _ _).trans ((add_le_add hq' (pm h (hy.trans hB))).trans (by norm_num))
  rw [qs3]
  simp only [pv]
  refine (step _ (by norm_num [abs_le]) (step _ (by norm_num [abs_le]) (step _ (by norm_num [abs_le])
    (step _ (by norm_num [abs_le]) (B := 0) (by simp) (by norm_num)) le_rfl) le_rfl) le_rfl).trans (by norm_num)

/-- **The error of the core**, in every rounding mode. -/
theorem mgCoreD_err (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52)
    (hv : val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) :
    Fin64 (mgCoreD m x) ∧ |val (mgCoreD m x) - cbrt (val x)| ≤ 3149 / 1000000000 * |cbrt (val x)| := by
  have hpsi : (Data.psi3 : ℝ) = 463 / 50000000 := by norm_num [Data.psi3]
  obtain ⟨f, e⟩ := core_errU m (estP m) (pv (qsOf Data.ws3)) (ψ := 463 / 50000000 * (34 / 100))
    (E := 1 / 10 ^ 13)
    (fun d hd => by have := fit_cbrt Data.fit3_check hd (by rw [hpsi]; norm_num); rwa [hpsi] at this)
    (by norm_num) (by norm_num)
    (fun uc fu h => by
      obtain ⟨f, e⟩ := estP_err m fu h
      refine ⟨f, e, ?_⟩
      exact cubic_le h)
    (by norm_num) (by norm_num) hx h1 h2 hv
  exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

end Mathri.Cbrt.Magic
