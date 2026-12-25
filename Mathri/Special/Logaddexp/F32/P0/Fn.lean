/-
The program of `logaddexpf`, in binary64. With `M = max(x, y)`, `m = min(x, y)`:

    d = RN(m - M), at least -200
    R = M + log1p(exp(d))                  exp within 2 ulp, log1p within 1
    if |R| < 2^-14·|M| and M < 0: R = near(M, m)
    the result is R rounded to binary32.

`near` runs where `M` and `log1p` cancel. With `S = e^M + e^m - 1`, `log(e^M + e^m) = log(1 + S)`:

    (h2, l2) ≈ e^m                         `dd`: a double-double, within 2^-92 relative
    M < -2^-13:  (h1, l1) ≈ e^M,  (t, e) = h1 - 1 exactly,  S = (t + h2) + ((l1 + l2) + e)
    else:        S = ((M + h2) + M²/2) + (l2 + M³·(1/6 + M/24 + M²/120 + M³/720))
    R = S - (S/2)·S

`t + h2` and `M + h2` are exact. `dd` is `2^X` of `ddExp2N`, the double-double kernel of the binary64
`exp2`, at `X = Xh + Xl ≈ t/log 2`: `t` is a binary32, and its products by the first two parts of
`1/log 2 ≈ L1 + L2 + L3` are exact. It uses no FMA.
-/
module

public import Mathri.Special.Logaddexp.Spec
public import Mathri.Special.F32.Pair
public import Mathri.F64.Cvt
public import Mathri.F64.TwoSum
public import Mathri.Exp2.F64.Dd.NoFma

@[expose] public section

namespace Mathri.Special.Logaddexp.F32

open Mathri.IR Mathri.F32 Mathri.F32.Pair FloatLib.Floats
open Mathri.F64 (extF rndF d64 wOne64 t2s)
open Mathri.Exp2 (ddExp2N ddExp2NIR ddExp2NIR_eval E64Words)
open Mathri.Log2 (DdWords)

/-- The words of `-200`, `-2^-14`, `-2^-13`, `-1`, `1/2`. -/
def wm200 : Nat := 0xc069000000000000
def wm14 : Nat := 0xbf10000000000000
def wm13 : Nat := 0xbf20000000000000
def wm1 : Nat := 0xbff0000000000000
def wHalf : Nat := 0x3fe0000000000000

/-- `1/log 2 ≈ L1 + L2 + L3`, `L1` and `L2` of at most 29 bits. -/
def wL1 : Nat := 0x3ff7154765000000
def wL2 : Nat := 0x3e05c17f0c000000
def wL3 : Nat := 0xbc2105e004be5b8b

/-- `1/6`, `1/24`, `1/120`, `1/720`. -/
def wC3 : Nat := 0x3fc5555555555555
def wC4 : Nat := 0x3fa5555555555555
def wC5 : Nat := 0x3f81111111111111
def wC6 : Nat := 0x3f56c16c16c16c17

/-! ## The model -/

/-- `t/log 2` as a double-double. -/
def ddX (t : Binary64) : Binary64 × Binary64 :=
  let a := t * d64 wL1
  let b := t * d64 wL2
  let s := a + b
  (s, (b - (s - a)) + t * d64 wL3)

/-- `e^t` as a double-double. -/
noncomputable def dd (E : E64Words) (Q : DdWords) (t : Binary64) : Binary64 × Binary64 :=
  let X := ddX t
  let r := ddExp2N E Q X.1 X.2
  let k := (r.2.2 >>> 12) <<< 52
  (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r.1) + k).toNat,
    r.2.1 * ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 wOne64)) + k).toNat)

/-- `S = e^M + e^m - 1` from `e^M` and `e^m`. -/
def nearA (p1 p2 : Binary64 × Binary64) : Binary64 :=
  let t := t2s p1.1 (d64 wm1)
  (t.1 + p2.1) + ((p1.2 + p2.2) + t.2)

/-- `S` from the series of `e^M - 1` and `e^m`. -/
def nearB (M : Binary64) (p2 : Binary64 × Binary64) : Binary64 :=
  let M2 := M * M
  ((M + p2.1) + M2 * d64 wHalf) +
    (p2.2 + (M2 * M) * (d64 wC3 + M * (d64 wC4 + M * (d64 wC5 + M * d64 wC6))))

/-- `log(1 + S)`. -/
def nearL (S : Binary64) : Binary64 := S - (S * d64 wHalf) * S

/-- `log(e^M + e^m)` near 0. -/
noncomputable def near (E : E64Words) (Q : DdWords) (M m : Binary64) : Binary64 :=
  nearL (if decide (M < d64 wm13) then nearA (dd E Q M) (dd E Q m) else nearB M (dd E Q m))

/-- `M + log1p(exp(m - M))`. -/
def fast (e l : Binary64 → Binary64) (M m : Binary64) : Binary64 :=
  let d := m - M
  M + l (e (if decide (d < d64 wm200) then d64 wm200 else d))

/-- `log(e^M + e^m)` in binary64. -/
noncomputable def la2Z (e l : Binary64 → Binary64) (nr : Binary64 → Binary64 → Binary64)
    (M m : Binary64) : Binary64 :=
  let R := fast e l M m
  let B := M * d64 wm14
  if decide (R < B) then if decide (-B < R) then nr M m else R else R

/-- The kernel on the finite pairs. -/
noncomputable def la2Ker (z : Binary64 → Binary64 → Binary64) (x y : Binary32) : Binary32 :=
  let a := extF x
  let b := extF y
  rndF (z (if decide (a < b) then b else a) (if decide (a < b) then a else b))

/-- The special inputs, around a kernel on the finite pairs. -/
def la2Shell (ker : Binary32 → Binary32 → Binary32) (x y : Binary32) : Binary32 :=
  if decide (((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)).toNat < (0x80000000#32).toNat) then
    ker x y
  else if decide ((0x7f800000#32).toNat < (wAbs x).toNat) then
    ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if decide ((0x7f800000#32).toNat < (wAbs y).toNat) then
    ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if decide (wd x = 0x7f800000#32) then x
  else if decide (wd y = 0x7f800000#32) then y
  else if decide (wd x = 0xff800000#32) then y
  else x

/-! ## The program -/

/-- `dd` on `[t]`. -/
def ddIR (E : E64Words) (Q : DdWords) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- a, b, s: [s, b, a, t]
  .let_ "a" (.mul64 (v# 0) (.f64 wL1))
  (.let_ "b" (.mul64 (v# 1) (.f64 wL2))
  (.let_ "s" (.add64 (v# 1) (v# 0))
  -- Xl: [Xl, s, b, a, t]
  (.let_ "Xl" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (.mul64 (v# 3) (.f64 wL3)))
  -- Xh: [Xh, Xl, …]
  (.let_ "Xh" (v# 1)
  -- [sb, Rl, Rh, …]
  (.unpack (ddExp2NIR E Q)
  -- k: [k, sb, Rl, Rh, …]
  (.let_ "k" (.shl (.shr (v# 0) 12) 52)
    (.tcons (.ofBits64 (.iadd (.bits64 (v# 3)) (v# 0)))
    (.tcons (.mul64 (v# 2) (.ofBits64 (.iadd (.bits64 (.f64 wOne64)) (v# 0)))) .tnil))))))))

/-- `nearA` on `[l2, h2, l1, h1]`. -/
def nearAIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- s, bb: [bb, s, l2, h2, l1, h1]
  .let_ "" (.add64 (v# 3) (.f64 wm1))
  (.let_ "" (.sub64 (v# 0) (v# 4))
    (.add64 (.add64 (v# 1) (v# 3))
      (.add64 (.add64 (v# 4) (v# 2))
        (.add64 (.sub64 (v# 5) (.sub64 (v# 1) (v# 0))) (.sub64 (.f64 wm1) (v# 0))))))

/-- `nearB` on `[l2, h2, m, M]`. -/
def nearBIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (v# 3) (v# 3))
  (.add64 (.add64 (.add64 (v# 4) (v# 2)) (.mul64 (v# 0) (.f64 wHalf)))
    (.add64 (v# 1) (.mul64 (.mul64 (v# 0) (v# 4))
      (.add64 (.f64 wC3) (.mul64 (v# 4) (.add64 (.f64 wC4) (.mul64 (v# 4)
        (.add64 (.f64 wC5) (.mul64 (v# 4) (.f64 wC6))))))))))

/-- `near` on `[m, M]`. -/
def nearIR (E : E64Words) (Q : DdWords) : Exp [.f64, .f64] .f64 :=
  .let_ "" (.ite (.lt64 (v# 1) (.f64 wm13))
      (.unpack (.call (ps := [.f64]) "logaddexpf_dd" .dontCare (ddIR E Q) (.tcons (v# 1) .tnil))
        (.unpack (.call (ps := [.f64]) "logaddexpf_dd" .dontCare (ddIR E Q) (.tcons (v# 2) .tnil))
          nearAIR))
      (.unpack (.call (ps := [.f64]) "logaddexpf_dd" .dontCare (ddIR E Q) (.tcons (v# 0) .tnil))
        nearBIR))
    (.sub64 (v# 0) (.mul64 (.mul64 (v# 0) (.f64 wHalf)) (v# 0)))

/-- `la2Z` on `[m, M]`. `sfx` ends the names of the C functions that depend on `e` and `l`. -/
def la2ZIR (sfx : String) (e l : Exp [.f64] .f64) (nr : Exp [.f64, .f64] .f64) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- d: [d, m, M]
  .let_ "d" (.sub64 (v# 0) (v# 1))
  -- c: [c, d, m, M]
  (.let_ "c" (.ite (.lt64 (v# 0) (.f64 wm200)) (.f64 wm200) (v# 0))
  -- R: [R, c, d, m, M]
  (.let_ "R" (.add64 (v# 3) (.call (ps := [.f64]) ("logaddexpf_log1p" ++ sfx) .hot l
      (.tcons (.call (ps := [.f64]) ("logaddexpf_exp" ++ sfx) .hot e (.tcons (v# 0) .tnil)) .tnil)))
  -- B: [B, R, c, d, m, M]
  (.let_ "B" (.mul64 (v# 4) (.f64 wm14))
    (.ite (.expect (.lt64 (v# 1) (v# 0)) false)
      (.ite (.expect (.lt64 (.neg64 (v# 0)) (v# 1)) false)
        (.call (ps := [.f64, .f64]) "logaddexpf_near" .cold nr
          (.tcons (v# 5) (.tcons (v# 4) .tnil)))
        (v# 1))
      (v# 1)))))

/-- The kernel on `[y, x]`. -/
def la2KerIR (z : Exp [.f64, .f64, .bool, .f64, .f64, .f32, .f32] .f64) :
    Exp [.f32, .f32] .f32 :=
  -- a, b: [b, a, y, x]
  .let_ "" (.ext (v# 1))
  (.let_ "" (.ext (v# 1))
  -- a < b
  (.let_ "" (.lt64 (v# 1) (v# 0))
  -- M: [M, a < b, b, a, y, x]
  (.let_ "M" (.ite (v# 0) (v# 1) (v# 2))
  -- m: [m, M, a < b, b, a, y, x]
  (.let_ "m" (.ite (v# 1) (v# 3) (v# 2)) (.rnd z)))))

/-- The program around a kernel. -/
def la2IR (sfx : String) (ker : Exp [.f32, .f32] .f32) : Exp [.f32, .f32] .f32 :=
  -- wx, wy: [wy, wx, y, x]
  .let_ "" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ "" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
    (.ite (.ult (.or (.iadd (v# 1) (.word 0x800000#32))
        (.iadd (v# 0) (.word 0x800000#32))) (.word 0x80000000#32))
      (.let_ "" (.call (ps := [.f32, .f32]) ("logaddexpf_ker" ++ sfx) .hot ker
          (.tcons (v# 3) (.tcons (v# 2) .tnil)))
        (.flag .underflow (v# 0) (v# 0)))
      (.ite (.ult (.word 0x7f800000#32) (v# 1)) (.ofBits (.word 0x7fc00000#32))
      (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32))
      (.ite (.eq (.bits (v# 3)) (.word 0x7f800000#32)) (v# 3)
      (.ite (.eq (.bits (v# 2)) (.word 0x7f800000#32)) (v# 2)
      (.ite (.eq (.bits (v# 3)) (.word 0xff800000#32)) (v# 2) (v# 3))))))))

/-- The function around a binary64 `exp`, a binary64 `log1p` and the data of `ddExp2N`. -/
def la2Fn (sfx : String) (e l : Fn1D) (E : E64Words) (Q : DdWords) (name : String) : Fn2 :=
  ⟨name, la2IR sfx (la2KerIR (la2ZIR sfx e.body l.body (nearIR E Q)))⟩

attribute [local irreducible] ddExp2N ddExp2NIR ExecFloat.Binary.ofNatBits in
theorem ddIR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) (t : Binary64) :
    (ddIR E Q).evalP pool (.cons t .nil) = ((dd E Q t).1, (dd E Q t).2, ()) := by
  simp only [ddIR, dd, ddX, Exp.evalP, Env.get, Env.pushT, List.reverseAux, ddExp2NIR_eval, d64]

attribute [local irreducible] dd ddIR ExecFloat.Binary.ofNatBits in
theorem nearIR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) (M m : Binary64) :
    (nearIR E Q).evalP pool (.cons m (.cons M .nil)) = near E Q M m := by
  simp only [nearIR, near, nearL, nearA, nearB, nearAIR, nearBIR, t2s, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    ddIR_eval, d64]

private theorem la2ZIR_eval (sfx : String) (e l : Fn1D) (nr : Exp [.f64, .f64] .f64)
    {nrF : Binary64 → Binary64 → Binary64}
    (h : ∀ M m : Binary64, nr.eval (.cons m (.cons M .nil)) = nrF M m) {Γ : List Ty} (M m : Binary64)
    (ρ : Env Γ) :
    (la2ZIR sfx e.body l.body nr).eval (.cons m (.cons M ρ)) = la2Z e.run l.run nrF M m := by
  obtain rfl : nrF = fun M m => nr.eval (.cons m (.cons M .nil)) :=
    funext₂ fun M m => (h M m).symm
  simp only [la2ZIR, la2Z, fast, Fn1D.run, Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, d64]

private theorem la2KerIR_eval (z : Exp [.f64, .f64, .bool, .f64, .f64, .f32, .f32] .f64)
    {zF : Binary64 → Binary64 → Binary64}
    (h : ∀ (M m : Binary64) (ρ : Env [.bool, .f64, .f64, .f32, .f32]),
      z.eval (.cons m (.cons M ρ)) = zF M m) (x y : Binary32) :
    (la2KerIR z).eval (.cons y (.cons x .nil)) = la2Ker zF x y := by
  unfold la2KerIR la2Ker
  simp only [Exp.eval, Exp.evalP, Env.get] at h ⊢
  rw [h]
  simp only [extF, rndF]
  rfl

private theorem la2IR_eval (sfx : String) (ker : Exp [.f32, .f32] .f32) {kerF : Binary32 → Binary32 → Binary32}
    (h : ∀ x y : Binary32, ker.eval (.cons y (.cons x .nil)) = kerF x y) (x y : Binary32) :
    (la2IR sfx ker).eval (.cons y (.cons x .nil)) = la2Shell kerF x y := by
  obtain rfl : kerF = fun x y => ker.eval (.cons y (.cons x .nil)) :=
    funext₂ fun x y => (h x y).symm
  rfl

theorem la2Fn_run (sfx : String) (e l : Fn1D) (E : E64Words) (Q : DdWords) (name : String) (x y : Binary32) :
    (la2Fn sfx e l E Q name).run x y =
      la2Shell (la2Ker (la2Z e.run l.run (near E Q))) x y := by
  rw [Fn2.run, show (la2Fn sfx e l E Q name).body =
    la2IR sfx (la2KerIR (la2ZIR sfx e.body l.body (nearIR E Q))) from rfl]
  exact la2IR_eval sfx _ (la2KerIR_eval _ fun M m ρ =>
    la2ZIR_eval sfx e l (nearIR E Q) (nearIR_eval E Q _) M m ρ) x y

/-! ## The special inputs -/

/-- The main path, on finite inputs. -/
theorem la2Shell_fin (ker : Binary32 → Binary32 → Binary32) {x y : Binary32} (fx : Fin32 x)
    (fy : Fin32 y) : la2Shell ker x y = ker x y := by
  unfold la2Shell
  rw [ite_eq_left (decide_eq_true ((main_iff x y).2 ⟨fx, fy⟩))]

/-- With an infinite input and no NaN: what the tests on the words give. -/
private theorem la2Shell_inf (ker : Binary32 → Binary32 → Binary32) {x y : Binary32}
    (hf : ¬ (Fin32 x ∧ Fin32 y)) (nx : ExecFloat.Binary.isNaN x = false)
    (ny : ExecFloat.Binary.isNaN y = false) :
    la2Shell ker x y = if x = inf32 then x else if y = inf32 then y else if x = ninf32 then y
      else x := by
  have e1 : wd inf32 = 0x7f800000#32 := by decide
  have e2 : wd ninf32 = 0xff800000#32 := by decide
  have h1 : ¬ (0x7f800000#32).toNat < (wAbs x).toNat := fun h => by
    rw [(nan_iff_wAbs x).2 h] at nx; exact Bool.noConfusion nx
  have h2 : ¬ (0x7f800000#32).toNat < (wAbs y).toNat := fun h => by
    rw [(nan_iff_wAbs y).2 h] at ny; exact Bool.noConfusion ny
  unfold la2Shell
  rw [ite_eq_right (fun h => hf ((main_iff x y).1 (of_decide_eq_true h))),
    ite_eq_right (fun h => h1 (of_decide_eq_true h)),
    ite_eq_right (fun h => h2 (of_decide_eq_true h)), ← e1, ← e2]
  simp only [decide_eq_true_eq, wd_eq_iff]

theorem la2Shell_ends (ker : Binary32 → Binary32 → Binary32) :
    LogaddexpEnds32 (la2Shell ker) := by
  have n1 : ExecFloat.Binary.isNaN inf32 = false := by decide
  have n2 : ExecFloat.Binary.isNaN ninf32 = false := by decide
  have ne : ninf32 ≠ inf32 := by decide
  have f1 : ¬ Fin32 inf32 := by decide
  have f2 : ¬ Fin32 ninf32 := by decide
  refine ⟨fun x y h => ?_, fun y hn => ⟨?_, ?_⟩, fun y hn => ⟨?_, ?_⟩⟩
  · unfold la2Shell
    have hf : ¬ (Fin32 x ∧ Fin32 y) := by
      rintro ⟨a, b⟩
      exact h.elim (fun h => nan_not_fin h a) (fun h => nan_not_fin h b)
    rw [ite_eq_right (fun h => hf ((main_iff x y).1 (of_decide_eq_true h)))]
    by_cases hx : (0x7f800000#32).toNat < (wAbs x).toNat
    · rw [ite_eq_left (decide_eq_true hx)]; decide
    · have hy : (0x7f800000#32).toNat < (wAbs y).toNat := (nan_iff_wAbs y).1 (h.resolve_left fun h => hx ((nan_iff_wAbs x).1 h))
      rw [ite_eq_right (fun h => hx (of_decide_eq_true h)), ite_eq_left (decide_eq_true hy)]
      decide
  · rw [la2Shell_inf ker (fun h => f1 h.1) n1 hn, ite_eq_left rfl]
  · rw [la2Shell_inf ker (fun h => f1 h.2) hn n1, ite_eq_left rfl]
    split_ifs with h
    · exact h
    · rfl
  · rw [la2Shell_inf ker (fun h => f2 h.1) n2 hn, ite_eq_right ne, ite_eq_left rfl]
    split_ifs <;> rfl
  · rw [la2Shell_inf ker (fun h => f2 h.2) hn n2, ite_eq_right ne]
    split_ifs with h1 h2
    · rfl
    · exact h2.symm
    · rfl

end Mathri.Special.Logaddexp.F32
