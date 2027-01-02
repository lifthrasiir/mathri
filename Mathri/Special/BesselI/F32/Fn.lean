/-
`i0f` and `i1f` as MathriIR programs and their Lean models: the power series in `t = h²`, `h = x/2`,
in binary64 (both exact for a binary32 `x`), rounded once to binary32.

    ux = bits(x), ax = ux & 0x7fffffff
    ax < T            rnd(p(t)) or rnd(h·p(t)), p the first n + 1 terms by Horner's scheme,
                      n from the first row (w, n) of the table with ax < w
    ax ≤ ∞            +∞, or ±∞ with the sign of x
    NaN               NaN

`T` is the first word whose result is at least `2^128`. `i1f` returns `x` at `±0`. All the coefficients
are positive, so that every rounding of the scheme adds a relative error only (`Mathri.Special.BesselI.F32.Err`).

The programs for round-to-nearest except `_cr` (`q = true` in `besIR`, `polyIR`) take four coefficients
at a time, a step of Horner's scheme in `t⁴` on a polynomial of degree 3 in `t` by Estrin's scheme
(`Mathri.Special.BesselI.F32.Quad` for the error); `q = false` is Horner's scheme in `t` throughout.
The models of the series take the rounding mode `m` of the operations.
-/
module

public import Mathri.F64.Cvt
public import Mathri.F64.Mode
public import Mathri.IR.Mode
public import Mathri.F32.Word
public import Mathri.F32.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.BesselI

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `a·b + c`, with one rounding or two. -/
def maIR (fm : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  if fm then .fma64 a b c else .add64 (.mul64 a b) c

/-- The model of `maIR`. -/
def maF (m : Mode) (fm : Bool) (a b c : Binary64) : Binary64 :=
  if fm then ExecFloat.Binary.fma a b c m else add64M m (mul64M m a b) c

/-- `t`, `h = x/2`, `|x|`'s word, `x`'s word, `x`. -/
abbrev Ctx : List Ty := [.f64, .f64, .u32, .u32, .f32]

/-- Horner's scheme in `t`, the lowest coefficient first. -/
def hornIR (fm : Bool) (w : Nat) : List Nat → Exp Ctx .f64
  | [] => .f64 w
  | v :: vs => maIR fm (hornIR fm v vs) (v# 0) (.f64 w)

/-- The model of `hornIR`. -/
def hornF (m : Mode) (fm : Bool) (t : Binary64) (w : Nat) : List Nat → Binary64
  | [] => f64w w
  | v :: vs => maF m fm (hornF m fm t v vs) t (f64w w)

/-- Horner's scheme from the value `a` of the terms above the coefficients `ws`, the lowest first. -/
def hornToIR (fm : Bool) (a : Exp Ctx .f64) : List Nat → Exp Ctx .f64
  | [] => a
  | v :: vs => maIR fm (hornToIR fm a vs) (v# 0) (.f64 v)

/-- The number of terms by the size of `|x|`: `n + 1` for the first row `(w, n)` with `ax < w`, else all;
`w` is the coefficient `k`, and the rows are in ascending order. One chain serves every row: the row
`(w, n)` enters it at the coefficient `n`. -/
def segGoIR (fm : Bool) (S : List (BitVec 32 × Nat)) (w : Nat) (ws : List Nat) (k : Nat) :
    Exp Ctx .f64 :=
  match S with
  | [] => hornIR fm w ws
  | r :: rs => if k < r.2 ∧ r.2 - k - 1 < ws.length ∧ rs.all (fun r' => r.2 ≤ r'.2) then
        hornToIR fm (.ite (.ult (v# 2) (.word r.1)) (.f64 (ws.getD (r.2 - k - 1) 0))
          (segGoIR fm rs (ws.getD (r.2 - k - 1) 0) (ws.drop (r.2 - k)) r.2)) (w :: ws.take (r.2 - k - 1))
      else .ite (.ult (v# 2) (.word r.1)) (hornIR fm w (ws.take (r.2 - k))) (segGoIR fm rs w ws k)

/-- `segGoIR` from the coefficient 0. -/
def segIR (fm : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) : Exp Ctx .f64 :=
  segGoIR fm S w ws 0

/-- The model of `segIR`. -/
def segF (m : Mode) (fm : Bool) (ax : BitVec 32) (t : Binary64) (w : Nat) (ws : List Nat) :
    List (BitVec 32 × Nat) → Binary64
  | [] => hornF m fm t w ws
  | r :: rs => if ax.toNat < r.1.toNat then hornF m fm t w (ws.take r.2) else segF m fm ax t w ws rs

/-- The model of `hornToIR`. -/
def hornToF (m : Mode) (fm : Bool) (t a : Binary64) : List Nat → Binary64
  | [] => a
  | v :: vs => maF m fm (hornToF m fm t a vs) t (f64w v)

/-! ## Four coefficients at a time

A segment with the coefficients `cs` below the value `a` of the terms above it takes its top `cs.length % 4`
coefficients by Horner's scheme in `t`, then each group of four as `r·t⁴ + ((c₃t + c₂)t² + (c₁t + c₀))`. -/

/-- `t⁴`, `t²`, then `Ctx`. -/
abbrev CtxQ : List Ty := .f64 :: .f64 :: Ctx

/-- `hornIR` in `CtxQ`. -/
def topQIR (fm : Bool) (w : Nat) : List Nat → Exp CtxQ .f64
  | [] => .f64 w
  | v :: vs => maIR fm (topQIR fm v vs) (v# 2) (.f64 w)

/-- `hornToIR` in `CtxQ`. -/
def hornQIR (fm : Bool) (a : Exp CtxQ .f64) : List Nat → Exp CtxQ .f64
  | [] => a
  | v :: vs => maIR fm (hornQIR fm a vs) (v# 2) (.f64 v)

/-- `(d·t + c)·t² + (b·t + a)`. -/
def grpIR (fm : Bool) (a b c d : Nat) : Exp CtxQ .f64 :=
  maIR fm (maIR fm (.f64 d) (v# 2) (.f64 c)) (v# 1) (maIR fm (.f64 b) (v# 2) (.f64 a))

/-- The model of `grpIR`. -/
def grpF (m : Mode) (fm : Bool) (t t2 : Binary64) (a b c d : Nat) : Binary64 :=
  maF m fm (maF m fm (f64w d) t (f64w c)) t2 (maF m fm (f64w b) t (f64w a))

/-- The polynomial with the coefficients `w :: ws`, the lowest first. -/
def quadIR (fm : Bool) : Nat → List Nat → Exp CtxQ .f64
  | w, c1 :: c2 :: c3 :: c4 :: rest => maIR fm (quadIR fm c4 rest) (v# 0) (grpIR fm w c1 c2 c3)
  | w, ws => topQIR fm w ws

/-- The model of `quadIR`. -/
def quadF (m : Mode) (fm : Bool) (t t2 t4 : Binary64) : Nat → List Nat → Binary64
  | w, c1 :: c2 :: c3 :: c4 :: rest =>
    maF m fm (quadF m fm t t2 t4 c4 rest) t4 (grpF m fm t t2 w c1 c2 c3)
  | w, ws => hornF m fm t w ws

/-- The segment with the coefficients `cs` below `a`. -/
def quadToIR (fm : Bool) (a : Exp CtxQ .f64) : List Nat → Exp CtxQ .f64
  | c0 :: c1 :: c2 :: c3 :: cs => maIR fm (quadToIR fm a cs) (v# 0) (grpIR fm c0 c1 c2 c3)
  | cs => hornQIR fm a cs

/-- The model of `quadToIR`. -/
def quadToF (m : Mode) (fm : Bool) (t t2 t4 a : Binary64) : List Nat → Binary64
  | c0 :: c1 :: c2 :: c3 :: cs =>
    maF m fm (quadToF m fm t t2 t4 a cs) t4 (grpF m fm t t2 c0 c1 c2 c3)
  | cs => hornToF m fm t a cs

/-- `segGoIR` with the segments by `quadToIR`. -/
def segGoQIR (fm : Bool) (S : List (BitVec 32 × Nat)) (w : Nat) (ws : List Nat) (k : Nat) :
    Exp CtxQ .f64 :=
  match S with
  | [] => quadIR fm w ws
  | r :: rs => if k < r.2 ∧ r.2 - k - 1 < ws.length ∧ rs.all (fun r' => r.2 ≤ r'.2) then
        quadToIR fm (.ite (.ult (v# 4) (.word r.1)) (.f64 (ws.getD (r.2 - k - 1) 0))
          (segGoQIR fm rs (ws.getD (r.2 - k - 1) 0) (ws.drop (r.2 - k)) r.2)) (w :: ws.take (r.2 - k - 1))
      else .ite (.ult (v# 4) (.word r.1)) (quadIR fm w (ws.take (r.2 - k))) (segGoQIR fm rs w ws k)

/-- The model of `segGoQIR`. -/
def segGoQ (m : Mode) (fm : Bool) (ax : BitVec 32) (t t2 t4 : Binary64) (S : List (BitVec 32 × Nat))
    (w : Nat) (ws : List Nat) (k : Nat) : Binary64 :=
  match S with
  | [] => quadF m fm t t2 t4 w ws
  | r :: rs => if k < r.2 ∧ r.2 - k - 1 < ws.length ∧ rs.all (fun r' => r.2 ≤ r'.2) then
        quadToF m fm t t2 t4 (if ax.toNat < r.1.toNat then f64w (ws.getD (r.2 - k - 1) 0)
          else segGoQ m fm ax t t2 t4 rs (ws.getD (r.2 - k - 1) 0) (ws.drop (r.2 - k)) r.2)
          (w :: ws.take (r.2 - k - 1))
      else if ax.toNat < r.1.toNat then quadF m fm t t2 t4 w (ws.take (r.2 - k))
      else segGoQ m fm ax t t2 t4 rs w ws k

/-- The polynomial of a program: by `segIR`, or with `q` four coefficients at a time. -/
def polyIR (q fm : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) : Exp Ctx .f64 :=
  if q then .let_ "t2" (.mul64 (v# 0) (v# 0)) (.let_ "t4" (.mul64 (v# 0) (v# 0)) (segGoQIR fm S w ws 0))
  else segIR fm w ws S

/-- The model of `polyIR`. -/
def polyF (m : Mode) (q fm : Bool) (ax : BitVec 32) (t : Binary64) (w : Nat) (ws : List Nat)
    (S : List (BitVec 32 × Nat)) : Binary64 :=
  if q then segGoQ m fm ax t (mul64M m t t) (mul64M m (mul64M m t t) (mul64M m t t)) S w ws 0
  else segF m fm ax t w ws S

/-! ## The program -/

/-- The program: `T` the first word that overflows, `w :: ws` the coefficients, `S` the rows. -/
def besIR (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0)) (.let_ "" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word T))
    (.let_ "" (.mul64 (.ext (v# 2)) (.f64 0x3fe0000000000000)) (.let_ "" (.mul64 (v# 0) (v# 0))
      (if odd then .ite (.eq (v# 2) (.word 0#32)) (v# 4) (.rnd (.mul64 (v# 1) (polyIR q fm w ws S)))
        else .rnd (polyIR q fm w ws S))))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.flag .overflow (.f32 0x7f000000) (.ofBits (infW odd)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (infW odd)) (.ofBits (.word 0x7fc00000#32))))))
where
  /-- `∞`, with the sign of `x` for an odd function. -/
  infW (odd : Bool) : Exp [.u32, .u32, .f32] .u32 :=
    if odd then .or (.and (v# 1) (.word 0x80000000#32)) (.word 0x7f800000#32) else .word 0x7f800000#32

/-- The word of `∞`, with the sign of the word `ux` for an odd function. -/
def infF (odd : Bool) (ux : BitVec 32) : Binary32 :=
  ExecFloat.Binary.ofNatBits
    (if odd then ux &&& 0x80000000#32 ||| 0x7f800000#32 else 0x7f800000#32).toNat

/-- `x/2`. -/
def halfF (m : Mode) (x : Binary32) : Binary64 := mul64M m (extM m x) (f64w 0x3fe0000000000000)

/-- The binary64 that `besIR` rounds. -/
def besY (m : Mode) (q fm odd : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (x : Binary32) : Binary64 :=
  let p := polyF m q fm (F32.wordOf x &&& 0x7fffffff#32) (mul64M m (halfF m x) (halfF m x)) w ws S
  if odd then mul64M m (halfF m x) p else p

/-- The model of `besIR`, in round-to-nearest. -/
def besF (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < T.toNat then
    if odd = true ∧ F32.wordOf x &&& 0x7fffffff#32 = 0#32 then x else rndF (besY .nearest q fm odd w ws S x)
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then infF odd (F32.wordOf x)
  else if F32.wordOf x &&& 0x7fffffff#32 = 0x7f800000#32 then infF odd (F32.wordOf x)
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

private theorem maIR_evalM (m : Mode) (rd : ℕ → Binary32) {Γ : List Ty} (fm : Bool) (a b c : Exp Γ .f64)
    (ρ : Env Γ) : (maIR fm a b c).evalM m rd ρ =
      maF m fm (a.evalM m rd ρ) (b.evalM m rd ρ) (c.evalM m rd ρ) := by
  cases fm <;> rfl

theorem hornIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t X : Binary64) (ax ux : BitVec 32)
    (x : Binary32) (vs : List Nat) :
    ∀ w, (hornIR fm w vs).evalM m rd (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))) =
      hornF m fm t w vs := by
  induction vs with
  | nil => intro w; rfl
  | cons v vs ih =>
    intro w
    rw [hornIR, maIR_evalM, ih v]
    rfl

private theorem hornF_append (m : Mode) (fm : Bool) (t : Binary64) (v : Nat) (vs : List Nat) :
    ∀ (as : List Nat) (w : Nat),
      hornF m fm t w (as ++ v :: vs) = hornToF m fm t (hornF m fm t v vs) (w :: as)
  | [], _ => rfl
  | a :: as, w => by
    show maF m fm (hornF m fm t a (as ++ v :: vs)) t (f64w w) = _
    rw [hornF_append m fm t v vs as a]; rfl

/-- The model of `segGoIR`, each row with a chain of its own. -/
private def segGoF (m : Mode) (fm : Bool) (ax : BitVec 32) (t : Binary64) (w : Nat) (ws : List Nat)
    (k : Nat) : List (BitVec 32 × Nat) → Binary64
  | [] => hornF m fm t w ws
  | r :: rs => if ax.toNat < r.1.toNat then hornF m fm t w (ws.take (r.2 - k))
      else segGoF m fm ax t w ws k rs

private theorem segGoF_zero (m : Mode) (fm : Bool) (ax : BitVec 32) (t : Binary64) (w : Nat)
    (ws : List Nat) : ∀ S, segGoF m fm ax t w ws 0 S = segF m fm ax t w ws S
  | [] => rfl
  | r :: rs => by simp only [segGoF, segF, segGoF_zero m fm ax t w ws rs, Nat.sub_zero]

/-- The rows from `n` on share the chain below the coefficient `n`. -/
private theorem segGoF_append (m : Mode) (fm : Bool) (ax : BitVec 32) (t : Binary64) (w v k : Nat)
    (as vs : List Nat) : ∀ S : List (BitVec 32 × Nat), (∀ r ∈ S, k + as.length + 1 ≤ r.2) →
      segGoF m fm ax t w (as ++ v :: vs) k S =
        hornToF m fm t (segGoF m fm ax t v vs (k + as.length + 1) S) (w :: as)
  | [], _ => hornF_append m fm t v vs as w
  | r :: rs, h => by
    have hr := h r List.mem_cons_self
    have ih := segGoF_append m fm ax t w v k as vs rs fun r' h' => h r' (List.mem_cons_of_mem _ h')
    have e : (as ++ v :: vs).take (r.2 - k) = as ++ v :: vs.take (r.2 - (k + as.length + 1)) := by
      rw [List.take_append, List.take_of_length_le (by omega),
        show r.2 - k - as.length = r.2 - (k + as.length + 1) + 1 by omega, List.take_succ_cons]
    simp only [segGoF]
    split
    · rw [e, hornF_append]
    · exact ih

theorem hornToIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t X : Binary64) (ax ux : BitVec 32)
    (x : Binary32) (a : Exp Ctx .f64) : ∀ vs,
    (hornToIR fm a vs).evalM m rd (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))) =
      hornToF m fm t (a.evalM m rd (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil)))))) vs
  | [] => rfl
  | v :: vs => by
    rw [hornToIR, maIR_evalM, hornToIR_evalM m rd fm t X ax ux x a vs]
    rfl

private theorem segGoIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t X : Binary64)
    (ax ux : BitVec 32) (x : Binary32) :
    ∀ (S : List (BitVec 32 × Nat)) (w : Nat) (ws : List Nat) (k : Nat),
      (segGoIR fm S w ws k).evalM m rd (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))) =
        segGoF m fm ax t w ws k S
  | [], _, _, _ => hornIR_evalM _ _ _ _ _ _ _ _ _ _
  | r :: rs, w, ws, k => by
    rw [segGoIR]
    split
    · rename_i hk
      obtain ⟨h1, h2, h3⟩ := hk
      generalize hv : ws.getD (r.2 - k - 1) 0 = v
      generalize hvs : ws.drop (r.2 - k) = vs
      have hg : ws.getD (r.2 - k - 1) 0 = ws[r.2 - k - 1] := by simp [List.getD, h2]
      have hd : ws.drop (r.2 - k - 1) = v :: vs := by
        rw [List.drop_eq_getElem_cons h2, ← hv, ← hvs, hg,
          show r.2 - k - 1 + 1 = r.2 - k by omega]
      have la : (ws.take (r.2 - k - 1)).length = r.2 - k - 1 := by
        rw [List.length_take]; omega
      have hn : k + (ws.take (r.2 - k - 1)).length + 1 = r.2 := by rw [la]; omega
      have hs : ws = ws.take (r.2 - k - 1) ++ v :: vs := by rw [← hd, List.take_append_drop]
      have hS : ∀ r' ∈ r :: rs, k + (ws.take (r.2 - k - 1)).length + 1 ≤ r'.2 := by
        intro r' hr'
        rw [hn]
        rcases List.mem_cons.1 hr' with e | e
        · rw [e]
        · exact of_decide_eq_true (List.all_eq_true.1 h3 r' e)
      have ih := segGoIR_evalM m rd fm t X ax ux x rs v vs r.2
      have key := segGoF_append m fm ax t w v k (ws.take (r.2 - k - 1)) vs (r :: rs) hS
      rw [← hs, hn] at key
      rw [key, hornToIR_evalM]
      congr 1
      simp only [segGoF, Exp.evalM, Env.get, ih, decide_eq_true_eq, Nat.sub_self, List.take_zero]
      rfl
    · have h := hornIR_evalM m rd fm t X ax ux x (ws.take (r.2 - k)) w
      have ih := segGoIR_evalM m rd fm t X ax ux x rs w ws k
      simp only [segGoF, Exp.evalM, Env.get, h, ih, decide_eq_true_eq]

theorem segIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t X : Binary64) (ax ux : BitVec 32)
    (x : Binary32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    (segIR fm w ws S).evalM m rd (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))) =
      segF m fm ax t w ws S :=
  (segGoIR_evalM m rd fm t X ax ux x S w ws 0).trans (segGoF_zero m fm ax t w ws S)

private theorem topQIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t4 t2 t X : Binary64)
    (ax ux : BitVec 32) (x : Binary32) (vs : List Nat) : ∀ w, (topQIR fm w vs).evalM m rd
      (.cons t4 (.cons t2 (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))))) =
      hornF m fm t w vs := by
  induction vs with
  | nil => intro w; rfl
  | cons v vs ih =>
    intro w
    rw [topQIR, maIR_evalM, ih v]
    rfl

private theorem hornQIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t4 t2 t X : Binary64)
    (ax ux : BitVec 32) (x : Binary32) (a : Exp CtxQ .f64) : ∀ vs, (hornQIR fm a vs).evalM m rd
      (.cons t4 (.cons t2 (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))))) =
      hornToF m fm t (a.evalM m rd
        (.cons t4 (.cons t2 (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil)))))))) vs
  | [] => rfl
  | v :: vs => by
    rw [hornQIR, maIR_evalM, hornQIR_evalM m rd fm t4 t2 t X ax ux x a vs]
    rfl

private theorem grpIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t4 t2 t X : Binary64)
    (ax ux : BitVec 32) (x : Binary32) (a b c d : Nat) : (grpIR fm a b c d).evalM m rd
      (.cons t4 (.cons t2 (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))))) =
      grpF m fm t t2 a b c d := by
  cases fm <;> rfl

private theorem quadIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t4 t2 t X : Binary64)
    (ax ux : BitVec 32) (x : Binary32) (w : Nat) (ws : List Nat) : (quadIR fm w ws).evalM m rd
      (.cons t4 (.cons t2 (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))))) =
      quadF m fm t t2 t4 w ws := by
  fun_induction quadF m fm t t2 t4 w ws with
  | case1 w c1 c2 c3 c4 rest ih =>
    rw [quadIR, maIR_evalM, ih, grpIR_evalM]; rfl
  | case2 w ws h =>
    rw [quadIR]
    · exact topQIR_evalM m rd fm t4 t2 t X ax ux x ws w
    · exact h

private theorem quadToIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t4 t2 t X : Binary64)
    (ax ux : BitVec 32) (x : Binary32) (a : Exp CtxQ .f64) (cs : List Nat) : (quadToIR fm a cs).evalM m rd
      (.cons t4 (.cons t2 (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))))) =
      quadToF m fm t t2 t4
        (a.evalM m rd (.cons t4 (.cons t2 (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))))))
        cs := by
  generalize ha : a.evalM m rd _ = v
  fun_induction quadToF m fm t t2 t4 v cs with
  | case1 c0 c1 c2 c3 cs ih =>
    rw [quadToIR, maIR_evalM, ih, grpIR_evalM]; rfl
  | case2 cs h =>
    rw [quadToIR, hornQIR_evalM, ha]
    exact h

private theorem segGoQIR_evalM (m : Mode) (rd : ℕ → Binary32) (fm : Bool) (t4 t2 t X : Binary64)
    (ax ux : BitVec 32) (x : Binary32) :
    ∀ (S : List (BitVec 32 × Nat)) (w : Nat) (ws : List Nat) (k : Nat),
      (segGoQIR fm S w ws k).evalM m rd
        (.cons t4 (.cons t2 (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))))) =
        segGoQ m fm ax t t2 t4 S w ws k
  | [], _, _, _ => quadIR_evalM _ _ _ _ _ _ _ _ _ _ _ _
  | r :: rs, w, ws, k => by
    rw [segGoQIR, segGoQ]
    split
    · rw [quadToIR_evalM]
      have ih := segGoQIR_evalM m rd fm t4 t2 t X ax ux x rs (ws.getD (r.2 - k - 1) 0)
        (ws.drop (r.2 - k)) r.2
      congr 1
      simp only [Exp.evalM, Env.get, ih, decide_eq_true_eq]
    · have h := quadIR_evalM m rd fm t4 t2 t X ax ux x w (ws.take (r.2 - k))
      have ih := segGoQIR_evalM m rd fm t4 t2 t X ax ux x rs w ws k
      simp only [Exp.evalM, Env.get, h, ih, decide_eq_true_eq]

theorem polyIR_evalM (m : Mode) (rd : ℕ → Binary32) (q fm : Bool) (t X : Binary64) (ax ux : BitVec 32)
    (x : Binary32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    (polyIR q fm w ws S).evalM m rd (.cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))) =
      polyF m q fm ax t w ws S := by
  cases q with
  | false => exact segIR_evalM m rd fm t X ax ux x w ws S
  | true =>
    exact segGoQIR_evalM m rd fm (mul64M m (mul64M m t t) (mul64M m t t)) (mul64M m t t) t X ax ux x S
      w ws 0

theorem besIR_run (name : String) (q fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat)
    (S : List (BitVec 32 × Nat)) :
    (Fn1.mk name (besIR q fm odd T w ws S)).run = besF q fm odd T w ws S := by
  funext x
  rw [← Fn1.runM_nearest]
  have h := fun t X ax ux =>
    polyIR_evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) q fm t X ax ux x w ws S
  unfold Fn1.runM besIR besF besY halfF infF besIR.infW
  dsimp only
  cases odd <;>
  · simp only [Exp.evalM, Env.get, h, decide_eq_true_eq, ite_true, ite_false, Bool.false_eq_true,
      false_and, true_and]
    split_ifs <;> rfl

end Mathri.Special.BesselI
