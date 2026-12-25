/-
The binary64 `exp10m1_in` as a MathriIR program, and its Lean model: `cr`'s shell, paths and words
(`Mathri.Exp10m1.F64.CR.Fn`), with the step toward zero of the interval versions in place of Ziv's
test and of the rounding (`Mathri.Expm1.emZS`), and the ends `endsSF z e` of a truncation `z`
(`e` its word) or of an exact result (`e = 0`, `Mathri.F64.EndsS`):

    ux = bits(x), ax = ux without its sign
    x not finite                      → [-1, -1] for -∞, [x, x] for +∞ and NaN
    otherwise                         → endsSF(z, e), with (z, e):
      ax = 0                          → (x, 0): [x, x]
      ax < 2^-480                     → the accurate path z, (z, bits z)
      ax < 2^-55                      → the tiny path (s, l, w), then the step
      ax < 0x1.bp-6                   → the polynomial path (s, l, w), then the step
      x < 0x1.34413509f79ffp8         → the exp path (s, l, w, K), then the step, scaled by 2^ie
                                        through the word and with the sign of x
      x ≥ 0x1.34413509f79ffp8         → the largest finite binary64
      -0x1.041704c068efp4 < x         → the exp path
      x ≤ -0x1.041704c068efp4         → -1 + 2^-53

The step on `(w, s, l)`: `y = s + l`, `d = (s - y) + l`; when `|d| > |w|`, `stepZ y d` (`y`, or the
binary64 next to it toward zero when `d` has the other sign), else the accurate path on `ux`, which
returns the truncation itself; on the exp path the integers `1 … 15`, where `10^x - 1` is a
binary64, come first (`(10^x - 1, 0)`).
-/
module

public import Mathri.Exp10m1.F64.CR.Fn
public import Mathri.Expm1.F64.IN.Fn
public import Mathri.F64.EndsS
public import Mathri.F64.EndsSIR
public import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.Exp2 Mathri.F64 FloatLib.Floats
open Mathri.Expm1 (emZS emFin wordOf)

/-- The largest finite binary64, the truncation of `10^x - 1` from `1024·log10 2` up. -/
def wMaxZ : Nat := 0x7fefffffffffffff
/-- `-1 + 2^-53`, the truncation of `10^x - 1` from the lower end down. -/
def wM1Z : Nat := 0xbfefffffffffffff

/-- The exact cases: the word of `n` and that of `10^n - 1`, `n = 1 … 15`. -/
def e10m1Ex : List (ℕ × ℕ) :=
  [(0x3ff0000000000000, 0x4022000000000000), (0x4000000000000000, 0x4058c00000000000),
    (0x4008000000000000, 0x408f380000000000), (0x4010000000000000, 0x40c3878000000000),
    (0x4014000000000000, 0x40f869f000000000), (0x4018000000000000, 0x412e847e00000000),
    (0x401c000000000000, 0x416312cfe0000000), (0x4020000000000000, 0x4197d783fc000000),
    (0x4022000000000000, 0x41cdcd64ff800000), (0x4024000000000000, 0x4202a05f1ff80000),
    (0x4026000000000000, 0x42374876e7ff0000), (0x4028000000000000, 0x426d1a94a1ffe000),
    (0x402a000000000000, 0x42a2309ce53ffe00), (0x402c000000000000, 0x42d6bcc41e8fffc0),
    (0x402e000000000000, 0x430c6bf52633fff8)]

/-! ## The Lean model -/

/-- A truncation with its word. -/
def tagZ (z : Binary64) : Binary64 × BitVec 64 := (z, wordOf z)

/-- The exact cases on the word `u`: `(10^n - 1, 0)` at the word of `n`, `r` elsewhere. -/
def exM : List (ℕ × ℕ) → BitVec 64 → Binary64 × BitVec 64 → Binary64 × BitVec 64
  | [], _, r => r
  | (a, b) :: t, u, r => if u = BitVec.ofNat 64 a then (d64 b, 0#64) else exM t u r

/-- The small paths with the step, on `2^-480 ≤ |x| < 0x1.bp-6`. -/
def smallZ (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (zlo : Binary64 → Binary64 → Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  tagZ (if (wordOf x &&& 0x7fffffffffffffff#64).toNat < wT55.toNat then
      (let p := tinyP zlo x; emZS stepZ (acc (wordOf x)) p.2.2 p.1 p.2.1)
    else (let p := polyP hor lo zlo x; emZS stepZ (acc (wordOf x)) p.2.2 p.1 p.2.1))

/-- The exp path with the step, the exact cases and the accurate path. -/
def expZ (ker : Ker64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × BitVec 64 :=
  let p := expP ker x
  let y := p.1 + p.2.1
  let d := p.1 - y + p.2.1
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.2.2.1) &&& 0x7fffffffffffffff#64).toNat <
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) &&& 0x7fffffffffffffff#64).toNat then
    tagZ (emFin x p.2.2.2 (stepZ y (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d))))
  else exM e10m1Ex (wordOf x) (tagZ (acc (wordOf x)))

/-- The truncation (or the exact result) and its sign word, on a finite `x`. -/
def inZ (small ex : Binary64 → Binary64 × BitVec 64) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < wT0.toNat then (if ax = 0#64 then (x, 0#64) else tagZ (acc ux))
  else if ax.toNat < wXT.toNat then small x
  else if ux.toNat < Exp10.wHiT64.toNat then ex x
  else if ux.toNat < (0x8000000000000000#64).toNat then tagZ (d64 wMaxZ)
  else if ux.toNat < wLoN.toNat then ex x
  else tagZ (d64 wM1Z)

/-- The whole function around the paths. -/
def inG (small ex : Binary64 → Binary64 × BitVec 64) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (wordOf x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat then
    endsSF (inZ small ex acc x).1 (inZ small ex acc x).2
  else if wordOf x = 0xfff0000000000000#64 then (mone64, mone64) else (x, x)

/-- `exp10m1_in`, around a kernel, a Horner scheme, the product errors and an accurate path. -/
def inF (ker : Ker64) (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (zlo : Binary64 → Binary64 → Binary64) (acc : BitVec 64 → Binary64) :
    Binary64 → Binary64 × Binary64 :=
  inG (smallZ hor lo zlo acc) (expZ ker acc) acc

/-! ## The program -/

/-- `(z, bits z)` from `z` on top. -/
def tagIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .u64]) :=
  .tcons (v# 0) (.tcons (.bits64 (v# 0)) .tnil)

/-- The word of `1`, the origin of the table index. -/
def wEx1 : BitVec 64 := 0x3ff0000000000000#64

/-- The slot of a word `u` in the tables of the exact cases: `(u - bits(1)) >>> 48` modulo `128`,
the integer part and the top four fraction bits of an `x` from `1` up. -/
def exIdx (u : BitVec 64) : Nat := (((u - wEx1) >>> 48).setWidth 32).toNat % 128

/-- The exact cases as two tables on `exIdx`: at the slot of the word of an integer `n = 1 … 15`,
that word (`exTabX`) and the word of `10^n - 1` (`exTabY`); `0` in the other slots. -/
def exTabX : List (BitVec 64) :=
  (List.range 128).map fun j =>
    match e10m1Ex.find? (fun p => p.1 = 0x3ff0000000000000 + j * 2 ^ 48) with
    | some p => BitVec.ofNat 64 p.1
    | none => 0#64

def exTabY : List (BitVec 64) :=
  (List.range 128).map fun j =>
    match e10m1Ex.find? (fun p => p.1 = 0x3ff0000000000000 + j * 2 ^ 48) with
    | some p => BitVec.ofNat 64 p.2
    | none => 0#64

/-- The exact cases on the word on top of the context, before `r`: one test, `u` against its slot
of `exTabX`, and one load of `exTabY`. -/
def exIR {Γ : List Ty} (r : Exp (.u64 :: Γ) (.tup [.f64, .u64])) :
    Exp (.u64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "Exact cases: x = 1 .. 15, where 10^x - 1 is a double. The tables") <|
  .note (.rem "hold the word of x and of 10^x - 1 in the slot picked by bits of x.") <|
  .ite (.eq (v# 0) (.table "" exTabX (.trunc (.shr (.isub (v# 0) (.word wEx1)) 48))))
    (.tcons (.ofBits64 (.table "" exTabY (.trunc (.shr (.isub (v# 0) (.word wEx1)) 48))))
      (.tcons (.word 0#64) .tnil))
    r

private theorem exM_find (l : List (ℕ × ℕ)) (u : BitVec 64) (r : Binary64 × BitVec 64) :
    exM l u r = match (l.find? fun p => decide (u = BitVec.ofNat 64 p.1)).map (·.2) with
      | some b => (d64 b, 0#64)
      | none => r := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : u = BitVec.ofNat 64 a
    · simp only [exM, h, ite_true, List.find?_cons, decide_true, Option.map_some]
    · simp only [exM, h, ite_false, List.find?_cons, decide_false]
      exact ih

/-- Each listed word sits in its own slot, with its result. -/
private theorem exTab_hit : ∀ p ∈ e10m1Ex,
    exTabX.getD (exIdx (BitVec.ofNat 64 p.1)) 0 = BitVec.ofNat 64 p.1 ∧
      exTabY.getD (exIdx (BitVec.ofNat 64 p.1)) 0 = BitVec.ofNat 64 p.2 ∧ p.2 < 2 ^ 64 := by
  decide +kernel

/-- Every slot holds `0` or a listed word. -/
private theorem exTab_slot : ∀ j : Fin 128,
    exTabX.getD j 0 = 0#64 ∨ ∃ p ∈ e10m1Ex, exTabX.getD j 0 = BitVec.ofNat 64 p.1 := by
  decide +kernel

/-- The word `0` does not sit in its slot. -/
private theorem exTab_zero : exTabX.getD (exIdx 0#64) 0 ≠ 0#64 := by decide +kernel

private theorem exM_first : ∀ p ∈ e10m1Ex, (e10m1Ex.find? fun q => decide
    (BitVec.ofNat 64 p.1 = BitVec.ofNat 64 q.1)).map (·.2) = some p.2 := by
  decide +kernel

/-- **The test picks the exact cases.** -/
private theorem exM_tab (u : BitVec 64) (r : Binary64 × BitVec 64) :
    exM e10m1Ex u r = if u = exTabX.getD (exIdx u) 0 then
      (d64 (exTabY.getD (exIdx u) 0).toNat, 0#64) else r := by
  rw [exM_find]
  by_cases h : u = exTabX.getD (exIdx u) 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hj : exIdx u < 128 := Nat.mod_lt _ (by norm_num)
    rcases exTab_slot ⟨exIdx u, hj⟩ with h0 | ⟨p, hp, hx⟩
    · exfalso
      have hu : u = 0#64 := h.trans h0
      exact exTab_zero (by rw [← hu]; exact h.symm)
    · have hu : u = BitVec.ofNat 64 p.1 := h.trans hx
      obtain ⟨-, hy, hlt⟩ := exTab_hit p hp
      rw [hu, exM_first p hp, hy, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hn : (e10m1Ex.find? fun p => decide (u = BitVec.ofNat 64 p.1)) = none := by
      rw [List.find?_eq_none]
      intro p hp hpu
      have hu : u = BitVec.ofNat 64 p.1 := of_decide_eq_true hpu
      exact h (by rw [hu]; exact (exTab_hit p hp).1.symm)
    rw [hn]; rfl

theorem exIR_eval {Γ : List Ty} (r : Exp (.u64 :: Γ) (.tup [.f64, .u64])) (rF : Binary64 × BitVec 64)
    (u : BitVec 64) (ρ : Env Γ)
    (hr : r.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons u ρ) = (rF.1, rF.2, ())) :
    (exIR r).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons u ρ) =
      ((exM e10m1Ex u rF).1, (exM e10m1Ex u rF).2, ()) := by
  rw [exM_tab]
  simp only [exIR, Exp.evalP, Env.get]
  have hl : ∀ T : List (BitVec 64), T.length = 128 →
      T.getD ((BitVec.setWidth 32 ((u - wEx1) >>> 48)).toNat % T.length) 0 = T.getD (exIdx u) 0 :=
    fun T hT => by rw [hT]; rfl
  rw [hl exTabX rfl, hl exTabY rfl]
  by_cases h : u = exTabX.getD (exIdx u) 0
  · simp only [decide_eq_true h, ite_true, ite_eq_left_of_eq_true _ _ (eq_true h)]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact hr

/-- The step on a triple `(s, l, w)` of the small paths, with the accurate path on `ux`. -/
def smStepIR (t : Exp SmCtx (.tup [.f64, .f64, .f64])) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp SmCtx .f64 :=
  .unpack (names := ["s", "l", "w"]) t
  -- y: [y, w, l, s, zl, zh, ax, ux, x]
  (.let_ "y" (.add64 (v# 2) (v# 1))
  -- d: [d, y, w, l, s, zl, zh, ax, ux, x]
  (.let_ "d" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2))
  (.note (.rem "y = s + l rounded and d its error. If |d| exceeds the width w, the") <|
    .note (.rem "truncation toward zero is y or its neighbour; else the accurate path.") <|
    .ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    (.ofBits64 (.isub (.bits64 (v# 1)) (.shr (.xor (.bits64 (v# 0)) (.bits64 (v# 1))) 63)))
    (.let_ "ux" (v# 8) (acc _)))))

/-- The small paths, in the context `[ax, ux, x]`, with `zloIR` on `[zh, x, …]`. -/
def smallInIR (zloIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64)
    (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.u64, .u64, .f64] (.tup [.f64, .u64]) :=
  -- zh: [zh, ax, ux, x]
  .note (.rem "Small arguments: z = x*log(10) as zh + zl, zh = x*C1H rounded.") <|
  .let_ "zh" (.mul64 (v# 2) (.f64 wL10H))
  -- zl: [zl, zh, ax, ux, x]
  (.let_ "zl" (.add64 (.let_ "x" (v# 3) (.let_ "zh" (v# 1) zloIR)) (.mul64 (v# 3) (.f64 wL10L)))
  (.note (.rem "Tiny path below 2^-55, else the polynomial path; then the step toward zero.") <|
    .let_ "z" (.ite (.ult (v# 2) (.word wT55)) (smStepIR tinyTupIR acc) (smStepIR (polyTupIR horIR loIR) acc))
    tagIR))

/-- The exp path with the step, on `x` on top of `[x, ax, ux, x]`. -/
def expInIR (kerIR : Ker64IR) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64, .u64, .u64, .f64] (.tup [.f64, .u64]) :=
  -- [K, w, l, s, x, …]
  .note (.rem "Exp path with the same step, then scaled by 2^ie (add K) with the sign of x.") <|
  .unpack (names := ["s", "l", "w", "K"]) (expIR kerIR)
  -- y: [y, K, w, l, s, x, …]
  (.let_ "y" (.add64 (v# 3) (v# 2))
  -- d: [d, y, K, w, l, s, x, …]
  (.let_ "d" (.add64 (.sub64 (v# 4) (v# 0)) (v# 3))
  (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- z: [z, d, y, K, w, l, s, x, …]
    (.let_ "z" (.ofBits64 (.isub (.bits64 (v# 1)) (.shr (.xor (.bits64 (v# 0)) (.bits64 (v# 1))) 63)))
    -- r: [r, z, d, y, K, w, l, s, x, …]
    (.let_ "r" (.ofBits64 (.iadd (.bits64 (v# 0)) (v# 3)))
      (.let_ "rs" (.ite (.ult (.bits64 (v# 8)) (.word 0x8000000000000000#64)) (v# 0) (.neg64 (v# 0)))
        tagIR)))
    (.note (.rem "Not decided: exact case or the accurate path.") <|
      .let_ "ux" (.bits64 (v# 6)) (exIR (.let_ "z" (acc _) tagIR))))))

/-- The whole program around the paths. -/
def inIRG (small : Exp [.u64, .u64, .f64] (.tup [.f64, .u64]))
    (ex : Exp [.f64, .u64, .u64, .f64] (.tup [.f64, .u64])) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Interval version of exp10m1: z = truncation of 10^x - 1 toward") <|
  .note (.rem "zero and its word e (0 when z is exact), then the two ends.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.unpack (names := ["z", "e"])
      (.note (.rem "\nFinite x. |x| < 2^-480: x = +-0 is exact, else the accurate path.") <|
        .ite (.ult (v# 0) (.word wT0))
        (.ite (.eq (v# 0) (.word 0#64)) (.tcons (v# 2) (.tcons (.word 0#64) .tnil))
          (.let_ "z" (.let_ "ux" (v# 1) (acc _)) tagIR))
        (.note (.rem "\n|x| < 27/1024: small paths. Beyond: the exp path,") <|
          .note (.rem "the largest finite double above the overflow") <|
          .note (.rem "threshold, or -1 + 2^-53 below the lower end.") <|
          .ite (.ult (v# 0) (.word wXT)) small
          (.ite (.ult (v# 1) (.word Exp10.wHiT64)) (.let_ "x" (v# 2) ex)
            (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.let_ "z" (.f64 wMaxZ) tagIR)
              (.ite (.ult (v# 1) (.word wLoN)) (.let_ "x" (v# 2) ex) (.let_ "z" (.f64 wM1Z) tagIR))))))
      endsSIR)
    (.note (.rem "\n-inf gives [-1, -1]; +inf and NaN give [x, x].") <|
      .ite (.eq (v# 1) (.word 0xfff0000000000000#64))
      (.tcons (.f64 0xbff0000000000000) (.tcons (.f64 0xbff0000000000000) .tnil))
      (.tcons (v# 2) (.tcons (v# 2) .tnil)))))

/-- `exp10m1_in` as a program. -/
def inFn (kerIR : Ker64IR) (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (zloIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64)
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1DI :=
  ⟨name, inIRG (smallInIR zloIR horIR loIR acc) (expInIR kerIR acc) acc⟩

/-! ## The program is the model -/

section
variable {kerIR : Ker64IR} {ker : Ker64} (hk : Ker64IR.Eval kerIR ker)
  {horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {hor : Binary64 → Binary64}
  (hh : ∀ {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
    (horIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = hor x)
  {loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64}
  {lo : Binary64 → Binary64 → Binary64 → Binary64}
  (hl : ∀ {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ),
    (loIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
      lo x hx x2h)
  {zloIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64} {zlo : Binary64 → Binary64 → Binary64}
  (hz : ∀ {Γ : List Ty} (x zh : Binary64) (ρ : Env Γ),
    (zloIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons zh (.cons x ρ)) = zlo x zh)
  {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (ha : AccIR acc accF)

include hk in
private theorem expIR_eval' {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (expIR kerIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      ((expP ker x).1, (expP ker x).2.1, (expP ker x).2.2.1, (expP ker x).2.2.2, ()) := by
  unfold Ker64IR.Eval at hk
  simp only [expIR, expP, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq]

include hk ha in
private theorem expInIR_eval (x : Binary64) (ρ : Env [.u64, .u64, .f64]) :
    (expInIR kerIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      ((expZ ker accF x).1, (expZ ker accF x).2, ()) := by
  unfold AccIR at ha
  simp only [expInIR, expZ, emFin, stepZ, tagZ, tagIR, Exp.evalP, expIR_eval' hk, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq]
  have hr : ∀ {Γ : List Ty} (ρ' : Env Γ),
      (Exp.let_ "z" (acc _) tagIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordOf x) ρ') =
        ((accF (wordOf x), wordOf (accF (wordOf x))).1, (accF (wordOf x), wordOf (accF (wordOf x))).2, ()) :=
    fun ρ' => by simp only [tagIR, Exp.evalP, Env.get, ha]
  split_ifs <;> first | rfl | exact exIR_eval _ _ _ _ (hr _)

include hh hl hz ha in
private theorem smallInIR_eval (x : Binary64) :
    (smallInIR zloIR horIR loIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffffffffffff#64) (.cons (wordOf x) (.cons x .nil))) =
      ((smallZ hor lo zlo accF x).1, (smallZ hor lo zlo accF x).2, ()) := by
  unfold AccIR at ha
  simp only [smallInIR, smStepIR, tinyTupIR, polyTupIR, absIR, tagIR, Exp.evalP, Env.get,
    decide_eq_true_eq, hz, Mathri.Expm1.emPolyIR_eval hh hl, Env.pushT, List.reverseAux, ha]
  unfold smallZ tagZ emZS stepZ
  by_cases h : (wordOf x &&& 0x7fffffffffffffff#64).toNat < wT55.toNat
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]; rfl

include hk hh hl hz ha in
theorem inFn_run (name : String) (x : Binary64) :
    (inFn kerIR horIR loIR zloIR acc name).run x = inF ker hor lo zlo accF x := by
  have hs := smallInIR_eval hh hl hz ha x
  have he := fun (ρ : Env [.u64, .u64, .f64]) => expInIR_eval hk ha x ρ
  unfold AccIR at ha
  unfold inFn Fn1DI.run inIRG inF inG inZ Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ha, hs, he, endsSIR_eval, tagIR, tagZ, Env.pushT,
    List.reverseAux]
  split_ifs <;> rfl

end

end Mathri.Exp10m1
