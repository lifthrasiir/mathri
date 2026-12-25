/-
The kernel of the binary64 `tan` within 4 ulps without FMA, for the shell of
`Mathri.Sin.F64.NoFma.Short`: the quotient of the rows `(s, sl, c, cl)` and `(c, cl, -s, -sl)` of the
faithful `sin` kernel (`Mathri.Sin.F64.P0.NoFma.Short`) on one set of polynomials. Each is within
`1.44·2^-53` of `sin x` or `cos x`, relatively, and the quotient within `3.9·2^-53` of `tan x`.
-/
module

public import Mathri.Sin.F64.P0.NoFma.Short
public import Mathri.Tan.F64.NoFma.Short
import Mathri.Tan.F64.Short
import Mathri.Sin.F64.ShortLow
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.P9.Kernel

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The kernel. -/
def shn2Tan (ws : List (BitVec 64)) (i : BitVec 32) (kf r1 : Binary64) : Binary64 :=
  shn0Ker ws i kf r1 /
    shn0Row (shWord ws i 2#32) (shWord ws i 3#32) (-shWord ws i 0#32) (-shWord ws i 1#32) (shn0P kf r1).1
      (shn0P kf r1).2.1 (shn0P kf r1).2.2.1 (shn0P kf r1).2.2.2

/-- The end, over `[q, v, z, r, w, cl, c, sl, s, j, r1, kf, i, …]`. -/
def shn2TanE {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "n ~ sin x: c0 is c to the nearest integer, so p = c0*r is exact, and only the last sum") <|
  .note (.rem "rounds at the size of n.") <|
  .let_ "c0" (.sub64 (.add64 (v# 6) (.f64 wC)) (.f64 wC))
  (.let_ "p" (.mul64 (v# 0) (v# 4))
  -- h: [h, p, c0, q, v, z, r, w, cl, c, sl, s, …]
  (.let_ "h" (.add64 (v# 10) (v# 0))
  (.let_ "n" (.add64 (v# 0) (.add64 (.add64 (.mul64 (v# 9) (v# 4)) (.mul64 (.mul64 (v# 11) (v# 5)) (v# 3)))
      (.add64 (.mul64 (.add64 (.sub64 (v# 9) (v# 2)) (v# 8)) (v# 6))
        (.add64 (v# 10) (.add64 (.sub64 (v# 11) (v# 0)) (v# 1))))))
  -- the row of `cos`, on `-s`: [n, h, p, c0, q, v, z, r, w, cl, c, sl, s, …]
  (.note (.rem "The same for cos x, on the row (c, cl, -s, -sl) of a + pi/2.") <|
   .let_ "ms" (.neg64 (v# 12))
  (.let_ "s0" (.sub64 (.add64 (v# 0) (.f64 wC)) (.f64 wC))
  (.let_ "pp" (.mul64 (v# 0) (v# 9))
  -- h': [h', p', s0, -s, n, h, p, c0, q, v, z, r, w, cl, c, sl, s, …]
  (.let_ "hp" (.add64 (v# 13) (v# 0))
    (.div64 (v# 4)
      (.add64 (v# 0) (.add64 (.add64 (.mul64 (v# 3) (v# 9)) (.mul64 (.mul64 (v# 14) (v# 10)) (v# 8)))
        (.add64 (.mul64 (.add64 (.sub64 (v# 3) (v# 2)) (.neg64 (v# 15))) (v# 11))
          (.add64 (v# 13) (.add64 (.sub64 (v# 14) (v# 0)) (v# 1))))))))))))))

theorem shn2Tan_eval (ws : List (BitVec 64)) : D1KerIR (shn0IR ws shn2TanE) (shn2Tan ws) := by
  intro Γ i kf r1 ρ
  simp only [shn0IR, shn2TanE, Exp.evalP, Env.get, shn2Tan, shn0Ker, shn0P, shn0Row, shn0Lo, shnC0, shWord, shnRH,
    shnHiS, shnHiQ, BitVec.add_zero]

/-! ## The quotient -/

/-- One rounding more. -/
private theorem near_rel {y t Y : ℝ} (hY : 1 / 2 ^ 61 ≤ |Y|) (hy : y = Model.roundAt fmt t)
    (ht : |t - Y| ≤ 48 / 10 ^ 18 * |Y|) : |y - Y| ≤ 15905 / 10 ^ 20 * |Y| := by
  have h1 := weaken_η (roundAt_err t)
  have h2 := abs_le_of_sub ht
  rw [hy, show Model.roundAt fmt t - Y = (Model.roundAt fmt t - t) + (t - Y) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, ht, hY]

/-- **The kernel is within 4 ulps.** -/
theorem shn2Tan_ok {T : D1Tab} (hT : ShTab T) : ShnTanOK (shn2Tan T.ws) 2 := fun {i kf rh K k ρ} h hS hC => by
  obtain ⟨fn, t, hv, e⟩ := shn0Ker_near hT h hS
  obtain ⟨g1, g2⟩ := sh_rel_cos K h.hρ
  have g3 := h.rel.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
        (Real.abs_sin_le_one _)) (by positivity))
  obtain ⟨hp, hq⟩ := shn0P_ok h
  have key := shn0Row_spec (sh_row hT h.idx).swap (by
    have := Real.sin_sq_add_cos_sq (K * Real.pi / 128); rw [sq, sq] at this; linarith only [this]) h.bρ hp hq
  rw [neg_mul, ← sub_eq_add_neg, ← Real.cos_add] at key
  obtain ⟨fd, t', hv', e'⟩ := key hC g1 g2 g3 h.bk
  obtain ⟨f, r⟩ := sh_quot (F := 4 / 2 ^ 53) fn fd (near_rel hS hv e) (near_rel hC hv' e') (by norm_num) (by norm_num)
    hS hC (by norm_num)
  exact ⟨f, ulp_of_rel64 r (by norm_num)⟩

end Mathri.Tan
