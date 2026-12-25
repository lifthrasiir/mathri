/-
The program of the binary64 `softmax2`. With `M = max(x, y)`, `m = min(x, y)`, `D = m - M ≤ 0` and
`E = e^D`, the result is `1/(1 + E)` for `x ≥ y` and `E/(1 + E)` for `x < y`:

    m/4 - M/4 ≤ -187.5: 1 or +0                     (m - M can overflow)
    (dh, dl) = m - M exactly                        dl = 0 beyond 2^60, where dh is exact
    (Xh, Xl) ≈ (dh + dl)/log 2                      0 for dh ≥ -2^-70
    Xh < -1000: Xh += 128, exactly                  the kernel takes -1021 < Xh
    (Rh + Rl)·2^K ≈ 2^(Xh + Xl)                     `ddExp2N`
    h = Rh·2^K, l = Rl·2^K                          0 after the shift: 1 + E is 1 there
    (s, e) = 1 + h exactly;  sl = e + l
    (nh, nl) = (1, 0), or (Rh, Rl) for x < y
    q = nh/s;  R = q + ((nh - q·s) + (nl - q·sl))/s
    the result is R, or R·2^K (·2^-128 after the shift) for x < y.

Only the last sum rounds noticeably, and the last product where the result is subnormal. No FMA:
the products `dh·(1/log 2)` and `q·s` are Dekker's.
-/
module

public import Mathri.Softmax2.Spec
public import Mathri.F64.Pair
public import Mathri.F64.TwoSum
public import Mathri.F64.FmaN
public import Mathri.Exp2.F64.Dd.NoFma

@[expose] public section

namespace Mathri.Softmax2.F64

open Mathri.IR Mathri.F64 Mathri.F64.Pair FloatLib.Floats
open Mathri.Exp2 (ddExp2N ddExp2NIR ddExp2NIR_eval E64Words)
open Mathri.Log2 (DdWords)

/-- The words of `-187.5`, `1/4`, `-2^-70`, `-1000`, `128`, `2^-128`, `2^60`, `-2^60`. -/
def wm187 : Nat := 0xc067700000000000
def wQuarter : Nat := 0x3fd0000000000000
def wm70 : Nat := 0xbb90000000000000
def wm1000 : Nat := 0xc08f400000000000
def w128 : Nat := 0x4060000000000000
def wP128 : Nat := 0x37f0000000000000
def w60 : Nat := 0x43b0000000000000
def wn60 : Nat := 0xc3b0000000000000

/-- `1/log 2` as a double-double. -/
def wI1 : Nat := 0x3ff71547652b82fe
def wI2 : Nat := 0x3c7777d0ffda0d24

/-! ## The model -/

/-- `(dh + dl)/log 2`. -/
def xpart (dh dl : Binary64) : Binary64 × Binary64 :=
  let ph := dh * d64 wI1
  let b := (dh * d64 wI2 + dkP dh (d64 wI1) ph) + dl * d64 wI1
  let s := ph + b
  (s, b - (s - ph))

/-- The quotient `(nh + nl)/(s + sl)`. -/
def quo (nh nl s sl : Binary64) : Binary64 :=
  let q := nh / s
  q + (resN true q s nh + (nl - q * sl)) / s

/-- The result from the kernel's `(Rh, Rl)`, `sc = 2^K`, whether `Xh` was shifted and whether
`x < y`. -/
def fin (Rh Rl sc : Binary64) (sh sw : Bool) : Binary64 :=
  let g := if sh then d64 0 else sc
  let t := t2s (d64 wOne64) (Rh * g)
  let R := quo (if sw then Rh else d64 wOne64) (if sw then Rl else d64 0) t.1 (t.2 + Rl * g)
  if sw then (R * sc) * (if sh then d64 wP128 else d64 wOne64) else R

/-- The result from `X`. -/
noncomputable def core (E : E64Words) (Q : DdWords) (Xh Xl : Binary64) (sw : Bool) : Binary64 :=
  let sh := decide (Xh < d64 wm1000)
  let r := ddExp2N E Q (if sh then Xh + d64 w128 else Xh) Xl
  fin r.1 r.2.1 (ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 wOne64)) + ((r.2.2 >>> 12) <<< 52)).toNat) sh sw

/-- `m - M` as `(dh, dl)`. -/
def diff (M m : Binary64) : Binary64 × Binary64 :=
  let d := t2s m (-M)
  (d.1, if decide (d64 wn60 < m) then if decide (M < d64 w60) then d.2 else d64 0 else d64 0)

/-- The kernel on `M ≥ m`. -/
noncomputable def ker (E : E64Words) (Q : DdWords) (M m : Binary64) (sw : Bool) : Binary64 :=
  if decide (d64 wm187 < m * d64 wQuarter - M * d64 wQuarter) then
    let d := diff M m
    let X := if decide (d.1 < d64 wm70) then xpart d.1 d.2 else (d64 0, d64 0)
    core E Q X.1 X.2 sw
  else if sw then d64 0 else d64 wOne64

/-- The special inputs, around a kernel on the finite pairs. -/
def sm2Shell (kr : Binary64 → Binary64 → Binary64) (x y : Binary64) : Binary64 :=
  if decide (((wAbs x + 0x10000000000000#64) ||| (wAbs y + 0x10000000000000#64)).toNat <
      (0x8000000000000000#64).toNat) then
    kr x y
  else if decide ((0x7ff0000000000000#64).toNat < (wAbs x).toNat) then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if decide ((0x7ff0000000000000#64).toNat < (wAbs y).toNat) then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if decide (wd x = wd y) then ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if decide (wd x = 0x7ff0000000000000#64) then
    ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64).toNat
  else if decide (wd y = 0xfff0000000000000#64) then
    ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0#64).toNat

/-- The kernel on the finite pairs. -/
noncomputable def sm2Ker (E : E64Words) (Q : DdWords) (x y : Binary64) : Binary64 :=
  ker E Q (if decide (x < y) then y else x) (if decide (x < y) then x else y) (decide (x < y))

/-! ## The program -/

/-- `t2s` on two variables. -/
def t2sIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (.tcons a (.tcons b .tnil))
    (.let_ "" (.add64 (v# 1) (v# 0))
    (.let_ "" (.sub64 (v# 0) (v# 2))
      (.tcons (v# 1) (.tcons (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))
        .tnil))))

theorem t2sIR_eval {Γ : List Ty} (a b : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (t2sIR a b).evalP pool ρ =
      ((t2s (a.evalP pool ρ) (b.evalP pool ρ)).1, (t2s (a.evalP pool ρ) (b.evalP pool ρ)).2, ()) := by
  simp only [t2sIR, t2s, Exp.evalP, Env.get, Env.pushT, List.reverseAux]

/-- `xpart` on `[dl, dh]`. -/
def xpartIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ph: [ph, dl, dh]
  .let_ "ph" (.mul64 (v# 1) (.f64 wI1))
  -- b: [b, ph, dl, dh]
  (.let_ "b" (.add64 (.add64 (.mul64 (v# 2) (.f64 wI2)) (dkPCall (v# 2) (.f64 wI1) (v# 0)))
      (.mul64 (v# 1) (.f64 wI1)))
  -- s: [s, b, ph, …]
  (.let_ "s" (.add64 (v# 1) (v# 0))
    (.tcons (v# 0) (.tcons (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) .tnil))))

/-- `quo` on `[sl, s, nl, nh]`. -/
def quoIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "" (.div64 (v# 3) (v# 1))
    (.add64 (v# 0) (.div64 (.add64 (resNIR true (v# 0) (v# 2) (v# 4))
      (.sub64 (v# 3) (.mul64 (v# 0) (v# 1)))) (v# 2)))

/-- `fin` on `[sc, Rl, Rh, sh, sw]`. -/
def finIR : Exp [.f64, .f64, .f64, .bool, .bool] .f64 :=
  -- g: [g, sc, Rl, Rh, sh, sw]
  .let_ "g" (.ite (v# 3) (.f64 0) (v# 0))
  -- nh, nl: [nl, nh, g, sc, Rl, Rh, sh, sw]
  (.let_ "" (.ite (v# 5) (v# 3) (.f64 wOne64))
  (.let_ "" (.ite (v# 6) (v# 3) (.f64 0))
  -- [e, s, nl, nh, g, sc, Rl, Rh, sh, sw]
  (.unpack (t2sIR (.f64 wOne64) (.mul64 (v# 5) (v# 2)))
  -- sl: [sl, e, s, nl, nh, g, sc, Rl, Rh, sh, sw]
  (.let_ "sl" (.add64 (v# 0) (.mul64 (v# 6) (v# 4)))
  -- R: [R, sl, s, nl, nh, …]
  (.let_ "R" (.unpack (ts := [.f64, .f64, .f64, .f64])
      (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 0) .tnil)))) quoIR)
    (.ite (v# 11)
      (.mul64 (.mul64 (v# 0) (v# 7)) (.ite (v# 10) (.f64 wP128) (.f64 wOne64)))
      (v# 0)))))))

/-- `core` on `[sw, Xl, Xh]`. -/
def coreIR (E : E64Words) (Q : DdWords) : Exp [.bool, .f64, .f64] .f64 :=
  -- sh: [sh, sw, Xl, Xh]
  .let_ "sh" (.lt64 (v# 2) (.f64 wm1000))
  -- [Xl, sh, …] then [Xh', Xl, sh, sw, Xl, Xh]
  (.let_ "Xl" (v# 2)
  (.let_ "r" (.ite (v# 1) (.add64 (v# 4) (.f64 w128)) (v# 4))
  -- [sb, Rl, Rh, Xh', Xl, sh, sw, …]
  (.unpack (ddExp2NIR E Q)
    (.call (ps := [.bool, .bool, .f64, .f64, .f64]) "softmax2_fin" .hot finIR
      (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 2) (.tcons (v# 1)
        (.tcons (.ofBits64 (.iadd (.bits64 (.f64 wOne64)) (.shl (.shr (v# 0) 12) 52)))
          .tnil)))))))))

/-- `diff` on `[M, m]`. -/
def diffIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (t2sIR (v# 1) (.neg64 (v# 0)))
    (.tcons (v# 1) (.tcons (.ite (.lt64 (.f64 wn60) (v# 3))
      (.ite (.lt64 (v# 2) (.f64 w60)) (v# 0) (.f64 0)) (.f64 0)) .tnil))

/-- `ker` on `[y, x]`. -/
def sm2KerIR (E : E64Words) (Q : DdWords) : Exp [.f64, .f64] .f64 :=
  -- sw: [sw, y, x]
  .let_ "sw" (.lt64 (v# 1) (v# 0))
  -- m, M: [M, m, sw, y, x]
  (.let_ "" (.ite (v# 0) (v# 2) (v# 1))
  (.let_ "" (.ite (v# 1) (v# 2) (v# 3))
    (.ite (.lt64 (.f64 wm187)
        (.sub64 (.mul64 (v# 1) (.f64 wQuarter)) (.mul64 (v# 0) (.f64 wQuarter))))
      -- [dl, dh, M, m, sw, y, x]
      (.unpack diffIR
      -- [Xl, Xh, dl, dh, M, m, sw, y, x]
      (.unpack (names := ["Xh", "Xl"]) (.ite (.lt64 (v# 1) (.f64 wm70)) xpartIR (.tcons (.f64 0) (.tcons (.f64 0) .tnil)))
        (.call (ps := [.f64, .f64, .bool]) "softmax2_core" .hot (coreIR E Q)
          (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 6) .tnil))))))
      (.ite (v# 2) (.f64 0) (.f64 wOne64)))))

/-- The program around a kernel. -/
def sm2IR (kr : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  -- wx, wy: [wy, wx, y, x]
  .let_ "" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (.or (.iadd (v# 1) (.word 0x10000000000000#64))
        (.iadd (v# 0) (.word 0x10000000000000#64))) (.word 0x8000000000000000#64))
      (.let_ "" (.call (ps := [.f64, .f64]) "softmax2_ker" .hot kr
          (.tcons (v# 3) (.tcons (v# 2) .tnil)))
        (.flag .underflow (v# 0) (v# 0)))
      (.ite (.ult (.word 0x7ff0000000000000#64) (v# 1)) (.ofBits64 (.word 0x7ff8000000000000#64))
      (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64))
      (.ite (.eq (.bits64 (v# 3)) (.bits64 (v# 2)))
        (.flag .invalid (v# 3) (.ofBits64 (.word 0x7ff8000000000000#64)))
      (.ite (.eq (.bits64 (v# 3)) (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0x3ff0000000000000#64))
      (.ite (.eq (.bits64 (v# 2)) (.word 0xfff0000000000000#64))
        (.ofBits64 (.word 0x3ff0000000000000#64)) (.ofBits64 (.word 0#64)))))))))

/-- The function on the data of `ddExp2N`. -/
def sm2Fn (E : E64Words) (Q : DdWords) (name : String) : Fn2D := ⟨name, sm2IR (sm2KerIR E Q)⟩

private theorem finIR_eval (pool : Nat → Binary32) (Rh Rl sc : Binary64) (sh sw : Bool) :
    finIR.evalP pool (.cons sc (.cons Rl (.cons Rh (.cons sh (.cons sw .nil))))) =
      fin Rh Rl sc sh sw := by
  simp only [finIR, fin, quoIR, quo, t2sIR_eval, resNIR_eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, d64]

attribute [local irreducible] ddExp2N ddExp2NIR fin finIR ExecFloat.Binary.ofNatBits in
private theorem coreIR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) (Xh Xl : Binary64)
    (sw : Bool) : (coreIR E Q).evalP pool (.cons sw (.cons Xl (.cons Xh .nil))) =
      core E Q Xh Xl sw := by
  simp only [coreIR, core, Exp.evalP, Env.get, Env.pushT, List.reverseAux, ddExp2NIR_eval, finIR_eval, d64]

attribute [local irreducible] core coreIR xpart diff t2s ExecFloat.Binary.ofNatBits in
private theorem sm2KerIR_eval (E : E64Words) (Q : DdWords) (x y : Binary64) :
    (sm2KerIR E Q).eval (.cons y (.cons x .nil)) = sm2Ker E Q x y := by
  have hx : ∀ (pool : Nat → Binary32) {Γ : List Ty} (a b : Binary64) (ρ : Env Γ),
      xpartIR.evalP pool (.cons b (.cons a ρ)) = ((xpart a b).1, (xpart a b).2, ()) := by
    intro pool Γ a b ρ
    simp only [xpartIR, xpart, Exp.evalP, Env.get, dkPCall_eval, d64]
  have hd : ∀ (pool : Nat → Binary32) {Γ : List Ty} (m M : Binary64) (ρ : Env Γ),
      diffIR.evalP pool (.cons M (.cons m ρ)) = ((diff M m).1, (diff M m).2, ()) := by
    intro pool Γ m M ρ
    simp only [diffIR, diff, Exp.evalP, Env.get, Env.pushT, List.reverseAux, t2sIR_eval, d64]
  simp only [sm2KerIR, sm2Ker, ker, Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hd, d64]
  split_ifs <;> simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, hx, coreIR_eval]

private theorem sm2IR_eval (kr : Exp [.f64, .f64] .f64) {krF : Binary64 → Binary64 → Binary64}
    (h : ∀ x y : Binary64, kr.eval (.cons y (.cons x .nil)) = krF x y) (x y : Binary64) :
    (sm2IR kr).eval (.cons y (.cons x .nil)) = sm2Shell krF x y := by
  obtain rfl : krF = fun x y => kr.eval (.cons y (.cons x .nil)) :=
    funext₂ fun x y => (h x y).symm
  rfl

theorem sm2Fn_run (E : E64Words) (Q : DdWords) (name : String) (x y : Binary64) :
    (sm2Fn E Q name).run x y = sm2Shell (sm2Ker E Q) x y := by
  rw [Fn2D.run, show (sm2Fn E Q name).body = sm2IR (sm2KerIR E Q) from rfl]
  exact sm2IR_eval _ (sm2KerIR_eval E Q) x y

/-! ## The special inputs -/

/-- The main path, on finite inputs. -/
theorem sm2Shell_fin (ker : Binary64 → Binary64 → Binary64) {x y : Binary64} (fx : Fin64 x)
    (fy : Fin64 y) : sm2Shell ker x y = ker x y := by
  unfold sm2Shell
  rw [ite_eq_left (decide_eq_true ((main_iff x y).2 ⟨fx, fy⟩))]

private theorem not_fin_inf {s : Binary64} (h : s = inf64 ∨ s = ninf64) : ¬ Fin64 s := by
  rcases h with rfl | rfl <;> decide

/-- With an infinite input and no NaN: what the tests on the words give. -/
private theorem sm2Shell_inf (ker : Binary64 → Binary64 → Binary64) {x y : Binary64}
    (hf : ¬ (Fin64 x ∧ Fin64 y)) (nx : ExecFloat.Binary.isNaN x = false)
    (ny : ExecFloat.Binary.isNaN y = false) :
    sm2Shell ker x y = if x = y then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
      else if x = inf64 then one64 else if y = ninf64 then one64 else zero64 := by
  have e1 : wd inf64 = 0x7ff0000000000000#64 := by decide
  have e2 : wd ninf64 = 0xfff0000000000000#64 := by decide
  have h1 : ¬ (0x7ff0000000000000#64).toNat < (wAbs x).toNat := fun h => by
    rw [(nan_iff_wAbs x).2 h] at nx; exact Bool.noConfusion nx
  have h2 : ¬ (0x7ff0000000000000#64).toNat < (wAbs y).toNat := fun h => by
    rw [(nan_iff_wAbs y).2 h] at ny; exact Bool.noConfusion ny
  unfold sm2Shell
  rw [ite_eq_right (fun h => hf ((main_iff x y).1 (of_decide_eq_true h))),
    ite_eq_right (fun h => h1 (of_decide_eq_true h)),
    ite_eq_right (fun h => h2 (of_decide_eq_true h)), ← e1, ← e2]
  simp only [decide_eq_true_eq, wd_eq_iff]
  rfl

theorem sm2Shell_ends (ker : Binary64 → Binary64 → Binary64) :
    Softmax2Ends64 (sm2Shell ker) := by
  have n1 : ExecFloat.Binary.isNaN inf64 = false := by decide
  have n2 : ExecFloat.Binary.isNaN ninf64 = false := by decide
  have ne : inf64 ≠ ninf64 := by decide
  have f1 := not_fin_inf (.inl rfl : inf64 = inf64 ∨ inf64 = ninf64)
  have f2 := not_fin_inf (.inr rfl : ninf64 = inf64 ∨ ninf64 = ninf64)
  refine ⟨fun x y h => ?_, ?_, ?_, fun y hn hy => ⟨?_, ?_⟩, fun y hn hy => ⟨?_, ?_⟩⟩
  · unfold sm2Shell
    have hf : ¬ (Fin64 x ∧ Fin64 y) := by
      rintro ⟨a, b⟩
      exact h.elim (fun h => nan_not_fin h a) (fun h => nan_not_fin h b)
    rw [ite_eq_right (fun h => hf ((main_iff x y).1 (of_decide_eq_true h)))]
    by_cases hx : (0x7ff0000000000000#64).toNat < (wAbs x).toNat
    · rw [ite_eq_left (decide_eq_true hx)]; decide
    · have hy : (0x7ff0000000000000#64).toNat < (wAbs y).toNat := (nan_iff_wAbs y).1 (h.resolve_left fun h => hx ((nan_iff_wAbs x).1 h))
      rw [ite_eq_right (fun h => hx (of_decide_eq_true h)), ite_eq_left (decide_eq_true hy)]
      decide
  · rw [sm2Shell_inf ker (fun h => f1 h.1) n1 n1, ite_eq_left rfl]; decide
  · rw [sm2Shell_inf ker (fun h => f2 h.1) n2 n2, ite_eq_left rfl]; decide
  · rw [sm2Shell_inf ker (fun h => f1 h.1) n1 hn, ite_eq_right (Ne.symm hy), ite_eq_left rfl]
  · rw [sm2Shell_inf ker (fun h => f1 h.2) hn n1, ite_eq_right hy, ite_eq_right hy, ite_eq_right ne]
  · rw [sm2Shell_inf ker (fun h => f2 h.1) n2 hn, ite_eq_right (Ne.symm hy), ite_eq_right ne.symm, ite_eq_right hy]
  · rw [sm2Shell_inf ker (fun h => f2 h.2) hn n2, ite_eq_right hy, ite_eq_left (rfl : ninf64 = ninf64), ite_self]

end Mathri.Softmax2.F64
