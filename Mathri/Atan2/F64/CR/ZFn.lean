/-
The frame of the two-stage correctly rounded binary64 `atan2` and `atan2pi` with FMA around a kernel
(`Z2Ker`: `Mathri.Atan2.atan2ZK`, `Mathri.Atanpi.atan2piZK`), as a Lean model and a MathriIR program, and the proof that the program computes the model and fails only where the
function they fall back on does (`atan2ZIR_run`). For `|x|`, `|y|` with exponents in `[-511, 512]`:

    A = min(|x|, |y|),  B = max(|x|, |y|)
    D = |lg |y| - lg |x||,  lg w = w/2^42 + corr[w/2^45 mod 128] ≈ 1024·(log2 + 1023)
    j = min((D + 16)/32, 225),  the row t ≈ 2^(-j/32), Th + Tl ≈ arctan t  (rows from 225 on are 0)
    σ = the sign of the angle in the result, sign(x)·sign(y)·(|y| > |x| ? -1 : 1)
    C + Cl = 0, ±π/2 or ±π by the quadrant and the octant
    s, L from the kernel, on t, σ·Th, σ·Tl, C, Cl, σ·A, σ·B, A, B

without a branch on the quadrant or the octant. `s + L` is accepted by the test of
`Mathri.Atan.F64.CR.ZTest` with the constant `1 + 2^-9`; a rejected input, `A/B` below about `2^-54`
and every other operand take a cold call of the function the program is given.
-/
module

public import Mathri.Atan.F64.CR.ZFn
public import Mathri.Atan2.F64.CR.ZLog
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- The tables of a function: the rows (`Mathri.Atan2.Z2Row`) and the constants of the 8 quadrants and
octants. -/
structure Z2W where
  T : List (BitVec 64)
  wC : List (BitVec 64)
  wCl : List (BitVec 64)

/-! ## The model -/

/-- An entry of a table of words (modulo the length, as the IR's tables). -/
def z2At (T : List (BitVec 64)) (i : BitVec 64) : BitVec 64 :=
  T.getD ((i.setWidth 32).toNat % T.length) 0

/-- `lg w`, with the corrections `G`. -/
def z2LW (G : List (BitVec 64)) (w : BitVec 64) : BitVec 64 := (w >>> 42) + z2At G (w >>> 45)

/-- `|lg wy - lg wx|`. -/
def z2DW (G : List (BitVec 64)) (wx wy : BitVec 64) : BitVec 64 :=
  let lx := z2LW G wx
  let ly := z2LW G wy
  if decide (ly.toNat < lx.toNat) = true then lx - ly else ly - lx

/-- Four times the row. -/
def z2JW (d : BitVec 64) : BitVec 64 :=
  let j := (d + 16#64) >>> 5
  (if decide (j.toNat < (225#64).toNat) = true then j else 225#64) <<< 2

/-- The sign of the angle, from the words of `x`, `y` and `g = 1` when `|y| > |x|`. -/
def z2Sg (ux uy g : BitVec 64) : BitVec 64 := (ux ^^^ uy ^^^ (g <<< 63)) &&& 0x8000000000000000#64

/-- The quadrant and the octant. -/
def z2Qi (ux uy g : BitVec 64) : BitVec 64 := g ||| ((ux >>> 63) <<< 1) ||| ((uy >>> 63) <<< 2)

/-- `s` and `L`, from the row (with the sign), the constants and the operands. -/
abbrev Z2Ker : Type := Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 →
  Binary64 → Binary64 → Binary64 × Binary64

/-- The first stage on the words of `x`, `y`, `|x|`, `|y|`, around a kernel. -/
def z2Body (W : Z2W) (K : Z2Ker) (ux uy wx wy j g : BitVec 64) : Binary64 × Binary64 :=
  let sg := z2Sg ux uy g
  let q := z2Qi ux uy g
  let fx := d64 wx.toNat
  let fy := d64 wy.toNat
  let a := if decide (fx < fy) = true then fx else fy
  let b := if decide (fx < fy) = true then fy else fx
  K (d64 (z2At W.T j).toNat) (d64 (z2At W.T (j + 1#64) ^^^ sg).toNat)
    (d64 (z2At W.T (j + 2#64) ^^^ sg).toNat) (d64 (z2At W.wC q).toNat) (d64 (z2At W.wCl q).toNat)
    (d64 (bits64 a ^^^ sg).toNat) (d64 (bits64 b ^^^ sg).toNat) a b

/-- Whether the operands are in the first stage's range. -/
def z2In (G : List (BitVec 64)) (wx wy : BitVec 64) : Prop :=
  ((wx - 0x2000000000000000#64) ||| (wy - 0x2000000000000000#64)).toNat < 0x4000000000000000 ∧
    (z2DW G wx wy).toNat < 55296

/-- The first stage's `s` and `L` for `atan2(y, x)`. -/
def z2SL (G : List (BitVec 64)) (W : Z2W) (K : Z2Ker) (y x : Binary64) : Binary64 × Binary64 :=
  z2Body W K (bits64 x) (bits64 y) (absW x) (absW y) (z2JW (z2DW G (absW x) (absW y)))
    ((absW x - absW y) >>> 63)

/-- The first stage accepts its result. -/
def z2Acc (G : List (BitVec 64)) (W : Z2W) (K : Z2Ker) (y x : Binary64) : Prop :=
  z2In G (absW x) (absW y) ∧
    bits64 (ztT (z2SL G W K y x).1 (z2SL G W K y x).2 (d64 wCy)) =
      bits64 (ztY (z2SL G W K y x).1 (z2SL G W K y x).2)

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The context of a kernel: `[cl, c, l, h, t, σ·B, σ·A, B, A, …]`. -/
abbrev Z2Ctx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ

def z2LIR (G : List (BitVec 64)) (w : Exp Γ .u64) : Exp Γ .u64 :=
  .iadd (.shr w 42) (.table "" G (.trunc (.shr w 45)))

/-- `|lg wy - lg wx|`, on `[wy, wx, …]`. -/
def z2DIR (G : List (BitVec 64)) : Exp (.u64 :: .u64 :: Γ) .u64 :=
  -- [lx, wy, wx, …], then [ly, lx, wy, wx, …]
  .let_ "lx" (z2LIR G (v# 1)) (.let_ "ly" (z2LIR G (v# 1))
  -- [d1, ly, lx, …], then [d2, d1, ly, lx, …]
  (.let_ "d1" (.isub (v# 1) (v# 0)) (.let_ "d2" (.isub (v# 1) (v# 2))
  (.ite (.ult (v# 2) (v# 3)) (v# 1) (v# 0)))))

/-- Four times the row, on `[d, …]`. -/
def z2JIR : Exp (.u64 :: Γ) .u64 :=
  .let_ "j" (.note (.rem "Table row j = min((d + 16)/32, 225): t = 2^(-j/32) nears the ratio.")
      (.shr (.iadd (v# 0) (.word 16#64)) 5))
  (.shl (.ite (.ult (v# 0) (.word 225#64)) (v# 0) (.word 225#64)) 2)

/-- The first stage around the kernel `K`, on `[g, j, d, wy, wx, uy, ux, …]`. -/
def z2BodyIR (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) :
    Exp (.u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "\nsg: sign of the angle inside the quadrant; q: quadrant and octant (8 cases).") <|
  .let_ "sg" (.and (.xor (.xor (v# 6) (v# 5)) (.shl (v# 0) 63)) (.word 0x8000000000000000#64))
  -- [sg, g, j, dd, wy, wx, uy, ux]
  (.let_ "q" (.or (.or (v# 1) (.shl (.shr (v# 7) 63) 1)) (.shl (.shr (v# 6) 63) 2))
  -- [q, sg, g, j, dd, wy, wx, uy, ux]
  (.note (.rem "a = min(|x|, |y|) and b = max(|x|, |y|), then both times sg.") <|
  .let_ "fx" (.ofBits64 (v# 6))
  -- [fx, q, sg, g, j, dd, wy, wx, uy, ux]
  (.let_ "fy" (.ofBits64 (v# 6))
  -- [fy, fx, q, sg, g, j, dd, wy, wx, uy, ux]
  (.let_ "a" (.ite (.lt64 (v# 1) (v# 0)) (v# 1) (v# 0))
  -- [a, fy, fx, q, sg, g, j, dd, wy, wx, uy, ux]
  (.let_ "b" (.ite (.lt64 (v# 2) (v# 1)) (v# 1) (v# 2))
  -- [b, a, fy, fx, q, sg, g, j, dd, wy, wx, uy, ux]
  (.let_ "as" (.ofBits64 (.xor (.bits64 (v# 1)) (v# 5)))
  -- [as, b, a, fy, fx, q, sg, g, j, dd, wy, wx, uy, ux]
  (.let_ "bs" (.ofBits64 (.xor (.bits64 (v# 1)) (v# 6)))
  -- [bs, as, b, a, fy, fx, q, sg, g, j, dd, wy, wx, uy, ux]
  (.note (.rem "Row j: t and atan(t) = h + l, with the sign; c + cl = 0, +-pi/2 or +-pi by q.") <|
  .let_ "t" (.ofBits64 (.table "" W.T (.trunc (v# 9))))
  -- [t, bs, as, b, a, fy, fx, q, sg, g, j, dd, wy, wx, uy, ux]
  (.let_ "h" (.ofBits64 (.xor (.table "" W.T (.trunc (.iadd (v# 10) (.word 1#64)))) (v# 8)))
  -- [h, t, bs, as, b, a, fy, fx, q, sg, g, j, dd, wy, wx, uy, …]
  (.let_ "l" (.ofBits64 (.xor (.table "" W.T (.trunc (.iadd (v# 11) (.word 2#64)))) (v# 9)))
  -- [l, h, t, bs, as, b, a, fy, fx, q, sg, g, j, dd, wy, wx, …]
  (.let_ "c" (.ofBits64 (.table "" W.wC (.trunc (v# 9))))
  -- [c, l, h, t, bs, as, b, a, fy, fx, q, sg, g, j, dd, wy, …]
  (.let_ "cl" (.ofBits64 (.table "" W.wCl (.trunc (v# 10))))
  -- [cl, c, l, h, t, bs, as, b, a, fy, fx, q, sg, g, j, dd, …]
  K))))))))))))

end

/-- The test of `s`, `L`, on `[L, s, g, j, d, wy, wx, uy, ux, x, y]`: `rest(y, x)` on a rejected one. -/
def z2SelIR (name : String) (rest : Exp [.f64, .f64] .f64) :
    Exp [.f64, .f64, .u64, .u64, .u64, .u64, .u64, .u64, .u64, .f64, .f64] .f64 :=
  -- [r, L, s, …, x, y]
  .let_ "r" (.note
      (.rem "\nZiv test: accept s + L if rounding it with L scaled by 1 + 2^-9 agrees.")
      (.add64 (v# 1) (v# 0)))
  (.ite (.expect (.eq (.bits64 (.fma64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (.f64 wCy) (v# 0)))
      (.bits64 (v# 0))) true)
    (v# 0)
    (.note (.rem "Rejected: the accurate fallback.") <|
      .call (ps := [.f64, .f64]) (params := ["y", "x"]) name .cold rest
        (.tcons (v# 11) (.tcons (v# 10) .tnil))))

/-- The first stage from the distance `d` of the logarithms, on `[d, wy, wx, uy, ux, x, y]`. -/
def z2MidIR (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) (name : String)
    (rest : Exp [.f64, .f64] .f64) :
    Exp [.u64, .u64, .u64, .u64, .u64, .f64, .f64] .f64 :=
  -- [j, d, wy, wx, …], then [g, j, d, wy, wx, …], then [L, s, g, j, d, wy, wx, uy, ux, x, y]
  .let_ "j4" z2JIR (.let_ "g" (.note
      (.rem "g = 1 when |y| > |x| (second octant)")
      (.shr (.isub (v# 3) (v# 2)) 63))
    (.unpack (names := ["s", "L"]) (z2BodyIR W K) (z2SelIR name rest)))

/-- The two range tests, on `[wy, wx, uy, ux, x, y]`: `rest(y, x)` outside. -/
def z2OutIR (G : List (BitVec 64)) (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64]))
    (name : String) (rest : Exp [.f64, .f64] .f64) :
    Exp [.u64, .u64, .u64, .u64, .f64, .f64] .f64 :=
  .ite (.expect (.ult (.or (.isub (v# 1) (.word 0x2000000000000000#64))
      (.isub (v# 0) (.word 0x2000000000000000#64))) (.word 0x4000000000000000#64)) true)
    (.let_ "d" (z2DIR G)
    (.ite (.expect (.ult (v# 0) (.word 55296#64)) true) (z2MidIR W K name rest)
      (.note (.rem "|lg y - lg x| too large (A/B below about 2^-54): the accurate fallback.") <|
        .call (ps := [.f64, .f64]) (params := ["y", "x"]) name .cold rest
          (.tcons (v# 6) (.tcons (v# 5) .tnil)))))
    (.note
        (.rem "|x| or |y| outside the fast range (exponents -511..512): the accurate fallback.") <|
      .call (ps := [.f64, .f64]) (params := ["y", "x"]) name .cold rest
        (.tcons (v# 5) (.tcons (v# 4) .tnil)))

/-- The two-stage function on `[x, y]`: `rest(y, x)` outside the first stage's range and on a rejected
input. -/
def atan2ZIR (G : List (BitVec 64)) (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64]))
    (name : String) (rest : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  -- [ux, x, y], [uy, ux, x, y], [wx, uy, ux, x, y], [wy, wx, uy, ux, x, y]
  .let_ "ux" (.note (.rem "Two-stage atan2: words of x and y and of their absolute values.")
      (.bits64 (v# 0))) (.let_ "uy" (.bits64 (v# 2))
  (.let_ "wx" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (z2OutIR G W K name rest))))

/-! ## The programs compute the models -/

/-- A kernel's program computes its model. -/
def Z2KOK (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) (k : Z2Ker) : Prop :=
  ∀ (Γ : List Ty) (t h l c cl as bs a b : Binary64) (ρ : Env Γ),
    (K (Γ := Γ)).evalP a64XPool (.cons cl (.cons c (.cons l (.cons h (.cons t (.cons bs (.cons as
      (.cons b (.cons a ρ))))))))) = ((k t h l c cl as bs a b).1, (k t h l c cl as bs a b).2, ())

private theorem z2BodyIR_eval {Γ : List Ty} (W : Z2W)
    {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])} {k : Z2Ker} (hK : Z2KOK K k)
    (g j d wy wx uy ux : BitVec 64) (ρ : Env Γ) :
    (z2BodyIR W K).evalP a64XPool (.cons g (.cons j (.cons d (.cons wy (.cons wx (.cons uy
      (.cons ux ρ))))))) = ((z2Body W k ux uy wx wy j g).1, (z2Body W k ux uy wx wy j g).2, ()) := by
  unfold z2BodyIR
  simp only [Exp.evalP, Env.get, hK _ _ _ _ _ _ _ _ _ _]
  rfl

private theorem z2DIR_eval {Γ : List Ty} (G : List (BitVec 64)) (wy wx : BitVec 64) (ρ : Env Γ) :
    (z2DIR G).evalP a64XPool (.cons wy (.cons wx ρ)) = z2DW G wx wy := rfl

private theorem z2JIR_eval {Γ : List Ty} (d : BitVec 64) (ρ : Env Γ) :
    z2JIR.evalP a64XPool (.cons d ρ) = z2JW d := rfl

/-! ## Failures -/

section
variable {Γ : List Ty} (pool : Nat → Binary32)

private theorem fl_let {nm : String} {s t : Ty} {e : Exp Γ s} {b : Exp (s :: Γ) t} {ρ : Env Γ}
    (h : e.hasFail = false) :
    (Exp.let_ nm e b).failsP pool ρ = b.failsP pool (.cons (e.evalP pool ρ) ρ) := by
  show (e.failsP pool ρ || _) = _
  rw [Exp.failsP_of_hasFail pool e h ρ, Bool.false_or]

private theorem fl_unpack {nms : List String} {ts : List Ty} {t : Ty} {e : Exp Γ (.tup ts)} {b : Exp (ts.reverseAux Γ) t}
    {ρ : Env Γ} (h : e.hasFail = false) :
    (Exp.unpack e b nms).failsP pool ρ = b.failsP pool (Env.pushT (e.evalP pool ρ) ρ) := by
  show (e.failsP pool ρ || _) = _
  rw [Exp.failsP_of_hasFail pool e h ρ, Bool.false_or]

private theorem fl_ite_T {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t} {ρ : Env Γ}
    (h : c.hasFail = false) (hc : c.evalP pool ρ = true) :
    (Exp.ite c a b).failsP pool ρ = a.failsP pool ρ := by
  show (c.failsP pool ρ || (if c.evalP pool ρ = true then _ else _)) = _
  rw [Exp.failsP_of_hasFail pool c h ρ, Bool.false_or, ite_eq_left hc]

private theorem fl_ite_F {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t} {ρ : Env Γ}
    (h : c.hasFail = false) (hc : c.evalP pool ρ = false) :
    (Exp.ite c a b).failsP pool ρ = b.failsP pool ρ := by
  show (c.failsP pool ρ || (if c.evalP pool ρ = true then _ else _)) = _
  rw [Exp.failsP_of_hasFail pool c h ρ, Bool.false_or, ite_eq_right (by rw [hc]; decide)]

end

private theorem z2SelIR_T {name : String} {rest : Exp [.f64, .f64] .f64} {s L x y : Binary64}
    {g j d wy wx uy ux : BitVec 64} (h : bits64 (ztT s L (d64 wCy)) = bits64 (ztY s L)) :
    (z2SelIR name rest).evalP a64XPool (.cons L (.cons s (.cons g (.cons j (.cons d (.cons wy
        (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))))))) = ztY s L ∧
    (z2SelIR name rest).failsP a64XPool (.cons L (.cons s (.cons g (.cons j (.cons d (.cons wy
        (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))))))) = false := by
  unfold z2SelIR
  rw [a64let_eval, fl_let _ rfl]
  constructor
  · refine (a64ite_T _ ?_).trans ?_
    · exact decide_eq_true h
    · rfl
  · refine (fl_ite_T _ rfl ?_).trans ?_
    · exact decide_eq_true h
    · rfl

private theorem z2SelIR_F {name : String} {rest : Exp [.f64, .f64] .f64} {s L x y : Binary64}
    {g j d wy wx uy ux : BitVec 64} (h : ¬ bits64 (ztT s L (d64 wCy)) = bits64 (ztY s L)) :
    (z2SelIR name rest).evalP a64XPool (.cons L (.cons s (.cons g (.cons j (.cons d (.cons wy
        (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))))))) =
      rest.evalP a64XPool (.cons x (.cons y .nil)) ∧
    (z2SelIR name rest).failsP a64XPool (.cons L (.cons s (.cons g (.cons j (.cons d (.cons wy
        (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))))))) =
      rest.failsP a64XPool (.cons x (.cons y .nil)) := by
  unfold z2SelIR
  rw [a64let_eval, fl_let _ rfl]
  constructor
  · refine (a64ite_F _ ?_).trans ?_
    · exact decide_eq_false h
    · rfl
  · refine (fl_ite_F _ rfl ?_).trans ?_
    · exact decide_eq_false h
    · rfl

private theorem z2_unpack_eval {nms : List String} {Δ : List Ty} {t : Ty} (e : Exp Δ (.tup [.f64, .f64]))
    (b : Exp (.f64 :: .f64 :: Δ) t) (ρ : Env Δ) {s L : Binary64}
    (h : e.evalP a64XPool ρ = (s, L, ())) :
    (Exp.unpack e b nms).evalP a64XPool ρ = b.evalP a64XPool (.cons L (.cons s ρ)) := by
  show b.evalP a64XPool (Env.pushT (ts := [.f64, .f64]) (e.evalP a64XPool ρ) ρ) = _
  rw [h]; rfl

private theorem z2_unpack_fails {nms : List String} {Δ : List Ty} {t : Ty} (e : Exp Δ (.tup [.f64, .f64]))
    (b : Exp (.f64 :: .f64 :: Δ) t) (ρ : Env Δ) {s L : Binary64}
    (h : e.evalP a64XPool ρ = (s, L, ())) (he : e.hasFail = false) :
    (Exp.unpack e b nms).failsP a64XPool ρ = b.failsP a64XPool (.cons L (.cons s ρ)) := by
  refine (fl_unpack a64XPool he).trans ?_
  show b.failsP a64XPool (Env.pushT (ts := [.f64, .f64]) (e.evalP a64XPool ρ) ρ) = _
  rw [h]; rfl

/-- A run of a sub-program on `x`, `y`: `ztY s L`, or `rest(y, x)`. -/
private def Z2Run (acc : Prop) (k : Binary64 × Binary64) (rest : Exp [.f64, .f64] .f64) (x y v : Binary64)
    (b : Bool) : Prop :=
  (acc ∧ v = ztY k.1 k.2 ∧ b = false) ∨
    (v = rest.evalP a64XPool (.cons x (.cons y .nil)) ∧
      b = rest.failsP a64XPool (.cons x (.cons y .nil)))

section
variable (G : List (BitVec 64)) (W : Z2W) {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])}
  {k : Z2Ker} (hK : Z2KOK K k) (hKf : ∀ Γ, (K (Γ := Γ)).hasFail = false) (name : String)
  (rest : Exp [.f64, .f64] .f64) (d wy wx uy ux : BitVec 64) (x y : Binary64)
include hK hKf

private theorem z2MidIR_run :
    Z2Run (bits64 (ztT (z2Body W k ux uy wx wy (z2JW d) ((wx - wy) >>> 63)).1
        (z2Body W k ux uy wx wy (z2JW d) ((wx - wy) >>> 63)).2 (d64 wCy)) =
      bits64 (ztY (z2Body W k ux uy wx wy (z2JW d) ((wx - wy) >>> 63)).1
        (z2Body W k ux uy wx wy (z2JW d) ((wx - wy) >>> 63)).2))
      (z2Body W k ux uy wx wy (z2JW d) ((wx - wy) >>> 63)) rest x y
      ((z2MidIR W K name rest).evalP a64XPool
        (.cons d (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))))
      ((z2MidIR W K name rest).failsP a64XPool
        (.cons d (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil)))))))) := by
  have hB : (z2BodyIR W K (Γ := [.f64, .f64])).hasFail = false := by
    simp only [z2BodyIR, Exp.hasFail, hKf, Bool.or_false]
  have hE := z2BodyIR_eval (Γ := [.f64, .f64]) W hK ((wx - wy) >>> 63) (z2JW d) d wy wx uy ux
    (.cons x (.cons y .nil))
  generalize hkl : z2Body W k ux uy wx wy (z2JW d) ((wx - wy) >>> 63) = kl at *
  have e1 : (z2MidIR W K name rest).evalP a64XPool
      (.cons d (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))) =
    (z2SelIR name rest).evalP a64XPool (.cons kl.2 (.cons kl.1 (.cons ((wx - wy) >>> 63) (.cons (z2JW d)
      (.cons d (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))))))) :=
    z2_unpack_eval _ _ _ hE
  have e2 : (z2MidIR W K name rest).failsP a64XPool
      (.cons d (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))) =
    (z2SelIR name rest).failsP a64XPool (.cons kl.2 (.cons kl.1 (.cons ((wx - wy) >>> 63) (.cons (z2JW d)
      (.cons d (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))))))) := by
    unfold z2MidIR
    rw [fl_let _ rfl, fl_let _ rfl]
    exact z2_unpack_fails _ _ _ hE hB
  rw [e1, e2]
  by_cases h3 : bits64 (ztT kl.1 kl.2 (d64 wCy)) = bits64 (ztY kl.1 kl.2)
  · exact Or.inl ⟨h3, z2SelIR_T h3⟩
  · exact Or.inr (z2SelIR_F h3)

private theorem z2OutIR_run :
    Z2Run (z2In G wx wy ∧
        bits64 (ztT (z2Body W k ux uy wx wy (z2JW (z2DW G wx wy)) ((wx - wy) >>> 63)).1
        (z2Body W k ux uy wx wy (z2JW (z2DW G wx wy)) ((wx - wy) >>> 63)).2 (d64 wCy)) =
      bits64 (ztY (z2Body W k ux uy wx wy (z2JW (z2DW G wx wy)) ((wx - wy) >>> 63)).1
        (z2Body W k ux uy wx wy (z2JW (z2DW G wx wy)) ((wx - wy) >>> 63)).2))
      (z2Body W k ux uy wx wy (z2JW (z2DW G wx wy)) ((wx - wy) >>> 63)) rest x y
      ((z2OutIR G W K name rest).evalP a64XPool
        (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil)))))))
      ((z2OutIR G W K name rest).failsP a64XPool
        (.cons wy (.cons wx (.cons uy (.cons ux (.cons x (.cons y .nil))))))) := by
  unfold z2OutIR z2In
  by_cases h1 : ((wx - 0x2000000000000000#64) ||| (wy - 0x2000000000000000#64)).toNat < 0x4000000000000000
  · rw [a64ite_T a64XPool ?_, fl_ite_T a64XPool rfl ?_, a64let_eval, fl_let _ rfl, z2DIR_eval]
    rotate_left
    · exact decide_eq_true h1
    · exact decide_eq_true h1
    by_cases h2 : (z2DW G wx wy).toNat < 55296
    · rw [a64ite_T a64XPool ?_, fl_ite_T a64XPool rfl ?_]
      rotate_left
      · exact decide_eq_true h2
      · exact decide_eq_true h2
      rcases z2MidIR_run W hK hKf name rest (z2DW G wx wy) wy wx uy ux x y with ⟨h3, h4⟩ | h3
      · exact Or.inl ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · exact Or.inr h3
    · rw [a64ite_F a64XPool ?_, fl_ite_F a64XPool rfl ?_]
      · exact Or.inr ⟨rfl, rfl⟩
      · exact decide_eq_false h2
      · exact decide_eq_false h2
  · rw [a64ite_F a64XPool ?_, fl_ite_F a64XPool rfl ?_]
    · exact Or.inr ⟨rfl, rfl⟩
    · exact decide_eq_false h1
    · exact decide_eq_false h1

end

/-- **The program**: `ztY s L` where the first stage accepts, else `rest(y, x)`. -/
theorem atan2ZIR_run (G : List (BitVec 64)) (W : Z2W)
    {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])} {k : Z2Ker} (hK : Z2KOK K k)
    (hKf : ∀ Γ, (K (Γ := Γ)).hasFail = false) (cold : String) (rest : Exp [.f64, .f64] .f64)
    (name name' : String) (y x : Binary64) :
    (z2Acc G W k y x ∧
      (⟨name, atan2ZIR G W K cold rest⟩ : Fn2D).run y x = ztY (z2SL G W k y x).1 (z2SL G W k y x).2 ∧
      (⟨name, atan2ZIR G W K cold rest⟩ : Fn2D).fails y x = false) ∨
    ((⟨name, atan2ZIR G W K cold rest⟩ : Fn2D).run y x = (⟨name', rest⟩ : Fn2D).run y x ∧
      (⟨name, atan2ZIR G W K cold rest⟩ : Fn2D).fails y x = (⟨name', rest⟩ : Fn2D).fails y x) := by
  have e1 : (atan2ZIR G W K cold rest).evalP a64XPool (.cons x (.cons y .nil)) =
      (z2OutIR G W K cold rest).evalP a64XPool (.cons (absW y) (.cons (absW x) (.cons (bits64 y)
        (.cons (bits64 x) (.cons x (.cons y .nil)))))) := rfl
  have e2 : (atan2ZIR G W K cold rest).failsP a64XPool (.cons x (.cons y .nil)) =
      (z2OutIR G W K cold rest).failsP a64XPool (.cons (absW y) (.cons (absW x) (.cons (bits64 y)
        (.cons (bits64 x) (.cons x (.cons y .nil)))))) := by
    unfold atan2ZIR
    rw [fl_let _ rfl, fl_let _ rfl, fl_let _ rfl, fl_let _ rfl]; rfl
  have h := z2OutIR_run G W hK hKf cold rest (absW y) (absW x) (bits64 y) (bits64 x) x y
  rw [← e1, ← e2] at h
  exact h

end Mathri.Atan2
