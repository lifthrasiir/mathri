/-
The program of `crootn_pe4` (`fn`) and what it computes (`body_eval`): `mainV` on finite arguments,
`specialV` at an infinity or a NaN.

For `n = 1` the root is the argument. Otherwise the parts are `R·cos α` and `R·sin α` in some order
(`Mathri.Complex.Rootn.root_mag`):

* The modulus is `R = (c·|z|)^(1/n)·(1/c)^(1/n)`, two calls of the real `rootn`, with a scale
  `c = 2^±600` or 1 that keeps `hypot` far from both ends of the range.
* `α = atan2(A, B)/|n|`. For `n = -1` the larger coordinate is `B`, and for `n = ±2` it is `|x|`, so
  that `α ≤ π/3`: neither part is small beside its argument.
* For `A/B < 2^-450` the small part is `R·(A/B)/|n|`, computed `2^800` times too large.
-/
module

public import Mathri.Complex.Rootn.Promise
public import Mathri.Complex.Sqrt.Sign
public import Mathri.Rootn.Spec
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec
public import Mathri.Atan2.Spec

@[expose] public section

namespace Mathri.Complex.Rootn.F64.PE4

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64 inf64 ninf64 cvt64F)

/-! ## The program -/

/-- A call of a real binary64 function of a binary64 and an integer. -/
def call2n {Γ : List Ty} (f : Fn2ND) (a : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .f64 :=
  .call (ps := [.f64, .u64]) f.name .dontCare f.body (.tcons a (.tcons n .tnil))
    (params := ["x", "n"])

/-- `n < 0`. -/
def negN {Γ : List Ty} (n : Exp Γ .u64) : Exp Γ .bool := .ult (.word 0x7fffffffffffffff#64) n

/-- `n = -1`. -/
def m1E {Γ : List Ty} (n : Exp Γ .u64) : Exp Γ .bool := .eq n (.word 0xffffffffffffffff#64)

/-- `n = ±2`. -/
def pm2E {Γ : List Ty} (n : Exp Γ .u64) : Exp Γ .bool :=
  .ite (.eq n (.word 2#64)) (.bconst true) (.eq n (.word 0xfffffffffffffffe#64))

/-- One of three constants by the size of `m`: from `2^400`, below `2^-400`, between. -/
def scaleE {Γ : List Ty} (m : Exp Γ .f64) (big small mid : Nat) : Exp Γ .f64 :=
  .ite (.lt64 (.f64 0x58f0000000000000) m) (.f64 big)
    (.ite (.lt64 m (.f64 0x26f0000000000000)) (.f64 small) (.f64 mid))

/-- `n = -1`, and `|y|` is the larger coordinate. -/
def tallE {Γ : List Ty} (X Y : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .bool :=
  .ite (m1E n) (.lt64 X Y) (.bconst false)

/-- The abscissa of the angle. -/
def absE {Γ : List Ty} (x X Y : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .f64 :=
  .ite (tallE X Y n) Y (.ite (m1E n) X (.ite (pm2E n) X x))

/-- Whether the parts are exchanged. -/
def swpE {Γ : List Ty} (x X Y : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .bool :=
  .ite (tallE X Y n) (.bconst true) (.ite (pm2E n) (.lt64 x (.f64 0)) (.bconst false))

/-- The parts `R·cos α` and `R·sin α`: `r2 = v# 4`, `r1 = v# 3`, `N = v# 2`, `A = v# 1`, `B = v# 0`. -/
def anglesE {Γ : List Ty} (a : Fn2D) (s c : Fn1D) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.lt64 (v# 1) (.mul64 (v# 0) (.f64 0x23d0000000000000)))
    (.note (.rem "A/B < 2^-450: small part R*(A/B)/|n|, computed 2^800 times too large") <|
    .let_ "R" (.mul64 (v# 3) (v# 4)) (pairE (v# 0)
      (.mul64 (.div64 (.mul64 (.div64 (.mul64 (v# 2) (.f64 0x5c10000000000000))
        (.mul64 (v# 1) (.f64 0x2a10000000000000))) (v# 0)) (v# 3)) (.f64 0x0df0000000000000))))
    (.note (.rem "R*cos(t), R*sin(t) with t = atan2(A, B)/|n|") <|
    .let_ "t" (.div64 (call2 a (v# 1) (v# 0)) (v# 2))
      (pairE (.mul64 (.mul64 (v# 4) (call1 c (v# 0))) (v# 5))
        (.mul64 (.mul64 (v# 4) (call1 s (v# 0))) (v# 5))))

/-- The magnitudes `R·cos α` and `R·sin α` for a finite `z ≠ 0`, `n ∉ {0, 1}`: `X = |x| = v# 1`,
`Y = |y| = v# 0`, `n = v# 2`, `x = v# 4`. -/
def magsE (h a : Fn2D) (g : Fn2ND) (s c : Fn1D) :
    Exp [.f64, .f64, .u64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "m = max(|x|, |y|); k = 2^600, 2^-600 or 1 keeps hypot away from both ends") <|
  .let_ "m" (.ite (.lt64 (v# 1) (v# 0)) (v# 0) (v# 1))
  (.let_ "k" (scaleE (v# 0) 0x1a70000000000000 0x6570000000000000 0x3ff0000000000000)
  (.note (.rem "modulus R = r1*r2 = (k*|z|)^(1/n) * (1/k)^(1/n)") <|
  .let_ "r2" (call2n g (scaleE (v# 1) 0x6570000000000000 0x1a70000000000000 0x3ff0000000000000) (v# 4))
  (.let_ "r1" (call2n g (call2 h (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 1))) (v# 5))
  (.let_ "N" (abs64E (.cvt64 (v# 6)))
  (.note (.rem "angle atan2(A, B)/|n|; A, B exchanged so that for n = -1, +-2 it is <= pi/3") <|
  .let_ "A" (.ite (tallE (v# 6) (v# 5) (v# 7)) (v# 6) (v# 5))
  (.let_ "B" (absE (v# 10) (v# 7) (v# 6) (v# 8))
  (anglesE a s c)))))))

/-- Both parts for a finite `z ≠ 0` and `n ∉ {0, 1}`: `x = v# 2`, `y = v# 1`, `n = v# 0`. -/
def mainE (h a : Fn2D) (g : Fn2ND) (s c : Fn1D) : Exp [.u64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "ax" (abs64E (v# 2)) (.let_ "ay" (abs64E (v# 2))
    (.unpack (names := ["rc", "rs"]) (magsE h a g s c)
      (.note (.rem "signs last: exchange the parts if swp, then signs from x (n = -1), y, n") <|
      .let_ "swp" (swpE (v# 6) (v# 3) (v# 2) (v# 4))
        (.let_ "re" (abs64E (.ite (v# 0) (v# 1) (v# 2)))
          (.let_ "im" (sgE64 (v# 7) (abs64E (.ite (v# 1) (v# 3) (v# 2))))
            (pairE (.ite (m1E (v# 7)) (sgE64 (v# 9) (v# 1)) (v# 1))
              (.ite (negN (v# 7)) (.neg64 (v# 0)) (v# 0))))))))

/-- Both parts at `±0 ± i0`. -/
def zeroE : Exp [.u64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "+-0 +- i0: infinity and divide-by-zero for n < 0, else zero") <|
  .ite (negN (v# 0)) (pairE (.flag .divByZero (v# 2) (.f64 0x7ff0000000000000)) (.neg64 (v# 1)))
    (pairE (.f64 0) (v# 1))

/-- One part is infinite. -/
def anyInfE {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .bool :=
  .ite (isInf64E x) (.bconst true) (isInf64E y)

/-- Both parts where `x` or `y` is infinite or NaN and `n ∉ {0, 1}`. -/
def specialE : Exp [.u64, .f64, .f64] (.tup [.f64, .f64]) :=
  .ite (anyInfE (v# 2) (v# 1))
    (.note (.rem "an infinite part: a signed zero for n < 0") <|
    .ite (negN (v# 0))
      (pairE (.ite (m1E (v# 0)) (sgE64 (v# 2) (.f64 0)) (.f64 0)) (.neg64 (sgE64 (v# 1) (.f64 0))))
    (.note (.rem "n = 2: the cases of csqrt") <|
    .ite (.eq (v# 0) (.word 2#64))
      (.ite (isInf64E (v# 1)) (pairE (.f64 0x7ff0000000000000) (v# 1))
        (.ite (isFin64E (v# 1))
          (.ite (isNInf64E (v# 2)) (pairE (.f64 0) (sgE64 (v# 1) (.f64 0x7ff0000000000000)))
            (pairE (.f64 0x7ff0000000000000) (sgE64 (v# 1) (.f64 0))))
          (.ite (isNInf64E (v# 2)) (pairE (.sub64 (v# 1) (v# 1)) (.f64 0x7ff0000000000000))
            (pairE (.f64 0x7ff0000000000000) (.sub64 (v# 1) (v# 1))))))
      (pairE (.f64 0x7ff0000000000000)
        (.ite (isInf64E (v# 1))
          (.ite (isFin64E (v# 2)) (v# 1) (.ite (isInf64E (v# 2)) (v# 1) (.sub64 (v# 2) (v# 1))))
          (.ite (isFin64E (v# 1))
            (.ite (isNInf64E (v# 2)) (sgE64 (v# 1) (.f64 0x7ff0000000000000)) (sgE64 (v# 1) (.f64 0)))
            (.sub64 (v# 1) (v# 1)))))))
    (.note (.rem "a NaN and no infinity: NaN in both parts") <|
    pairE (.sub64 (v# 2) (v# 1)) (.sub64 (v# 2) (v# 1)))

/-- Finite `x` and `y`. -/
def bothFin64E {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .bool :=
  .expect (.ite (isFin64E x) (isFin64E y) (.bconst false)) true

/-- `crootn` on the certified real functions. -/
def fn (h : Hypot.CertifiedHypotCR) (a : Atan2.CertifiedAtan2CR)
    (g : _root_.Mathri.Rootn.CertifiedRootn) (s : Sin.CertifiedSin64CR)
    (c : Cos.CertifiedCos64CR) : Fn3NDI where
  name := "mathri_crootn_pe4"
  body := .note (.rem "n = 1: z itself; n = 0: NaN") <|
    .ite (.eq (v# 0) (.word 1#64)) (pairE (v# 2) (v# 1))
    (.ite (.eq (v# 0) (.word 0#64)) (pairE (nan64E (v# 2)) (nan64E (v# 2)))
    (.ite (bothFin64E (v# 2) (v# 1))
      (.ite (.ite (isZero64E (v# 2)) (isZero64E (v# 1)) (.bconst false)) zeroE
        (mainE h.fn a.fn g.fn s.fn c.fn))
      (.call (ps := [.f64, .f64, .u64]) "crootn_special" .cold specialE
        (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))) (params := ["x", "y", "n"]))))

/-! ## What it computes -/

abbrev env0 (x y : Binary64) (n : BitVec 64) : Env [.u64, .f64, .f64] :=
  .cons n (.cons y (.cons x .nil))

abbrev env1 (x y X Y : Binary64) (n : BitVec 64) (v : Binary64 × Binary64) :
    Env [.f64, .f64, .f64, .f64, .u64, .f64, .f64] :=
  .cons v.2 (.cons v.1 (.cons Y (.cons X (env0 x y n))))

/-- The binary64 word of a constant. -/
abbrev kw (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

theorem negN_iff {Γ : List Ty} (n : Exp Γ .u64) (ρ : Env Γ) :
    (negN n).eval ρ = true ↔ (n.eval ρ : BitVec 64).toInt < 0 := by
  refine decide_eq_true_iff.trans ?_
  change 0x7fffffffffffffff < (n.eval ρ : BitVec 64).toNat ↔ _
  have := (n.eval ρ : BitVec 64).isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

theorem m1E_iff {Γ : List Ty} (n : Exp Γ .u64) (ρ : Env Γ) :
    (m1E n).eval ρ = true ↔ (n.eval ρ : BitVec 64).toInt = -1 := by
  have e : (m1E n).eval ρ = true ↔ n.eval ρ = 0xffffffffffffffff#64 := decide_eq_true_iff
  rw [show (-1 : ℤ) = (0xffffffffffffffff#64).toInt by decide, BitVec.toInt_inj]
  exact e

theorem pm2E_iff {Γ : List Ty} (n : Exp Γ .u64) (ρ : Env Γ) : (pm2E n).eval ρ = true ↔
    (n.eval ρ : BitVec 64).toInt = 2 ∨ (n.eval ρ : BitVec 64).toInt = -2 := by
  rw [show (2 : ℤ) = (2#64).toInt by decide, show (-(2#64).toInt : ℤ) = (0xfffffffffffffffe#64).toInt by
    decide, BitVec.toInt_inj, BitVec.toInt_inj]
  have h2 : (Exp.eq n (.word 0xfffffffffffffffe#64)).eval ρ = true ↔ n.eval ρ = 0xfffffffffffffffe#64 :=
    decide_eq_true_iff
  have h1 : (Exp.eq n (.word 2#64)).eval ρ = true ↔ n.eval ρ = 2#64 := decide_eq_true_iff
  by_cases h : n.eval ρ = 2#64
  · exact iff_of_true (ite_t (h1.2 h)) (.inl h)
  · refine (Iff.of_eq (congrArg (· = true) (ite_f (fun h' => h (h1.1 h'))))).trans
      (h2.trans ?_)
    exact ⟨.inr, fun h' => h'.resolve_left h⟩

section

variable (h : Hypot.CertifiedHypotCR) (a : Atan2.CertifiedAtan2CR)
  (g : _root_.Mathri.Rootn.CertifiedRootn) (s : Sin.CertifiedSin64CR)
  (c : Cos.CertifiedCos64CR)

/-- `scaleE`. -/
def scaleF (m : Binary64) (big small mid : Nat) : Binary64 :=
  if kw 0x58f0000000000000 < m then kw big else if m < kw 0x26f0000000000000 then kw small else kw mid

/-- `anglesE`. -/
def anglesF (r2 r1 N A B : Binary64) : Binary64 × Binary64 :=
  if A < B * kw 0x23d0000000000000 then
    (r1 * r2, A * kw 0x5c10000000000000 / (B * kw 0x2a10000000000000) * (r1 * r2) / N *
      kw 0x0df0000000000000)
  else (r1 * c.fn.run (a.fn.run A B / N) * r2, r1 * s.fn.run (a.fn.run A B / N) * r2)

/-- `n = -1`, and `|y|` is the larger coordinate. -/
def TallF (X Y : Binary64) (n : BitVec 64) : Prop := n.toInt = -1 ∧ X < Y

/-- Whether the parts are exchanged. -/
def SwpF (x X Y : Binary64) (n : BitVec 64) : Prop :=
  TallF X Y n ∨ ((n.toInt = 2 ∨ n.toInt = -2) ∧ x < kw 0)

instance (X Y : Binary64) (n : BitVec 64) : Decidable (TallF X Y n) := by
  unfold TallF; infer_instance

instance (x X Y : Binary64) (n : BitVec 64) : Decidable (SwpF x X Y n) := by
  unfold SwpF; infer_instance

/-- The coordinates of the angle. -/
def angAF (X Y : Binary64) (n : BitVec 64) : Binary64 := if TallF X Y n then X else Y

def angBF (x X Y : Binary64) (n : BitVec 64) : Binary64 :=
  if TallF X Y n then Y else if n.toInt = -1 ∨ n.toInt = 2 ∨ n.toInt = -2 then X else x

/-- `magsE`. -/
def magsF (x X Y : Binary64) (n : BitVec 64) : Binary64 × Binary64 :=
  let m := if X < Y then Y else X
  let k := scaleF m 0x1a70000000000000 0x6570000000000000 0x3ff0000000000000
  anglesF a s c
    (g.fn.run (scaleF m 0x6570000000000000 0x1a70000000000000 0x3ff0000000000000) n)
    (g.fn.run (h.fn.run (X * k) (Y * k)) n) (abs64F (cvt64F n)) (angAF X Y n) (angBF x X Y n)

/-- The signs, set last. -/
def signsF (x y : Binary64) (n : BitVec 64) (sw : Prop) [Decidable sw] (v : Binary64 × Binary64) :
    Binary64 × Binary64 :=
  let re := abs64F (if sw then v.2 else v.1)
  let im := sg64 y (abs64F (if sw then v.1 else v.2))
  (if n.toInt = -1 then sg64 x re else re, if n.toInt < 0 then -im else im)

/-- Both parts for a finite `z ≠ 0` and `n ∉ {0, 1}`. -/
def mainV (x y : Binary64) (n : BitVec 64) : Binary64 × Binary64 :=
  signsF x y n (SwpF x (abs64F x) (abs64F y) n) (magsF h a g s c x (abs64F x) (abs64F y) n)

/-- A `let` whose value is known. -/
theorem let_ev {nm : String} {Γ : List Ty} {u t : Ty} {e : Exp Γ u} {b : Exp (u :: Γ) t} {ρ : Env Γ} {v : u.denote}
    (hv : e.eval ρ = v) : (Exp.let_ nm e b).eval ρ = b.eval (.cons v ρ) := by rw [← hv]; rfl

/-- A pair as the tuple of the program. -/
def tup (v : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (v.1, v.2, ())

private theorem scale_eval {Γ : List Ty} (m : Exp Γ .f64) (big small mid : Nat) (ρ : Env Γ) :
    (scaleE m big small mid).eval ρ = scaleF (m.eval ρ) big small mid :=
  ite_ev decide_eq_true_iff rfl (ite_ev decide_eq_true_iff rfl rfl)

private theorem tall_iff {Γ : List Ty} (X Y : Exp Γ .f64) (n : Exp Γ .u64) (ρ : Env Γ) :
    (tallE X Y n).eval ρ = true ↔ TallF (X.eval ρ) (Y.eval ρ) (n.eval ρ) := by
  have h2 : (Exp.lt64 X Y).eval ρ = true ↔ X.eval ρ < Y.eval ρ := decide_eq_true_iff
  by_cases k : (n.eval ρ : BitVec 64).toInt = -1
  · refine (Iff.of_eq (congrArg (· = true) (ite_t ((m1E_iff n ρ).2 k)))).trans (h2.trans ?_)
    exact ⟨fun h => ⟨k, h⟩, And.right⟩
  · exact iff_of_false (fun h => Bool.false_ne_true
      ((ite_f (fun h' => k ((m1E_iff n ρ).1 h'))).symm.trans h)) (fun h => k h.1)

private theorem swp_iff {Γ : List Ty} (x X Y : Exp Γ .f64) (n : Exp Γ .u64) (ρ : Env Γ) :
    (swpE x X Y n).eval ρ = true ↔ SwpF (x.eval ρ) (X.eval ρ) (Y.eval ρ) (n.eval ρ) := by
  have h2 : (Exp.lt64 x (.f64 0)).eval ρ = true ↔ x.eval ρ < kw 0 := decide_eq_true_iff
  by_cases k : TallF (X.eval ρ) (Y.eval ρ) (n.eval ρ)
  · exact iff_of_true (ite_t ((tall_iff X Y n ρ).2 k)) (.inl k)
  refine (Iff.of_eq (congrArg (· = true) (ite_f (fun h' => k ((tall_iff X Y n ρ).1 h'))))).trans ?_
  by_cases j : (n.eval ρ : BitVec 64).toInt = 2 ∨ (n.eval ρ : BitVec 64).toInt = -2
  · refine (Iff.of_eq (congrArg (· = true) (ite_t ((pm2E_iff n ρ).2 j)))).trans (h2.trans ?_)
    exact ⟨fun h => .inr ⟨j, h⟩, fun h => (h.resolve_left k).2⟩
  · exact iff_of_false (fun h => Bool.false_ne_true
      ((ite_f (fun h' => j ((pm2E_iff n ρ).1 h'))).symm.trans h)) (fun h => j (h.resolve_left k).1)

private theorem abs_eval {Γ : List Ty} (x X Y : Exp Γ .f64) (n : Exp Γ .u64) (ρ : Env Γ) :
    (absE x X Y n).eval ρ = angBF (x.eval ρ) (X.eval ρ) (Y.eval ρ) (n.eval ρ) := by
  refine ite_ev (tall_iff X Y n ρ) rfl ?_
  by_cases k : (n.eval ρ : BitVec 64).toInt = -1
  · rw [ite_eq_left (.inl k)]; exact ite_t ((m1E_iff n ρ).2 k)
  refine (ite_f (fun h' => k ((m1E_iff n ρ).1 h'))).trans ?_
  by_cases j : (n.eval ρ : BitVec 64).toInt = 2 ∨ (n.eval ρ : BitVec 64).toInt = -2
  · rw [ite_eq_left (.inr j)]; exact ite_t ((pm2E_iff n ρ).2 j)
  · rw [ite_eq_right (not_or.2 ⟨k, j⟩)]; exact ite_f (fun h' => j ((pm2E_iff n ρ).1 h'))

private theorem angles_eval {Γ : List Ty} (r2 r1 N A B : Binary64) (ρ : Env Γ) :
    (anglesE a.fn s.fn c.fn).eval (.cons B (.cons A (.cons N (.cons r1 (.cons r2 ρ))))) =
      tup (anglesF a s c r2 r1 N A B) := by
  unfold anglesF
  rw [apply_ite tup]
  exact ite_ev decide_eq_true_iff rfl rfl

private theorem mags_eval (x y X Y : Binary64) (n : BitVec 64) :
    (magsE h.fn a.fn g.fn s.fn c.fn).eval (.cons Y (.cons X (env0 x y n))) =
      tup (magsF h a g s c x X Y n) := by
  unfold magsE magsF
  refine (let_ev (v := if X < Y then Y else X) (ite_ev decide_eq_true_iff rfl rfl)).trans ?_
  generalize (if X < Y then Y else X) = m
  refine (let_ev (scale_eval (v# 0) _ _ _ _)).trans ?_
  refine (let_ev (v := g.fn.run (scaleF m 0x6570000000000000 0x1a70000000000000 0x3ff0000000000000) n) ?_).trans ?_
  · exact congrArg (fun z => g.fn.run z n) (scale_eval (v# 1) _ _ _ _)
  refine (let_ev (v := g.fn.run (h.fn.run
    (X * scaleF m 0x1a70000000000000 0x6570000000000000 0x3ff0000000000000)
    (Y * scaleF m 0x1a70000000000000 0x6570000000000000 0x3ff0000000000000)) n) rfl).trans ?_
  refine (let_ev (v := abs64F (cvt64F n)) rfl).trans ?_
  refine (let_ev (v := angAF X Y n) (ite_ev (tall_iff (v# 6) (v# 5) (v# 7) _) rfl rfl)).trans ?_
  refine (let_ev (v := angBF x X Y n) (abs_eval (v# 10) (v# 7) (v# 6) (v# 8) _)).trans ?_
  exact angles_eval a s c _ _ _ _ _ _

private theorem signs_eval (x y : Binary64) (n : BitVec 64) (v : Binary64 × Binary64)
    {X Y : Binary64} (sw : Prop) [Decidable sw]
    (hs : (swpE (v# 6) (v# 3) (v# 2) (v# 4)).eval
      (env1 x y X Y n v) = true ↔ sw) :
    (Exp.let_ "swp" (swpE (v# 6) (v# 3) (v# 2) (v# 4))
        (.let_ "re" (abs64E (.ite (v# 0) (v# 1) (v# 2)))
          (.let_ "im" (sgE64 (v# 7) (abs64E (.ite (v# 1) (v# 3) (v# 2))))
            (pairE (.ite (m1E (v# 7)) (sgE64 (v# 9) (v# 1)) (v# 1))
              (.ite (negN (v# 7)) (.neg64 (v# 0)) (v# 0)))))).eval
      (env1 x y X Y n v) = tup (signsF x y n sw v) := by
  generalize hb : (swpE (v# 6) (v# 3) (v# 2) (v# 4)).eval
    (env1 x y X Y n v) = b at hs
  refine (let_ev hb).trans ?_
  unfold signsF
  have hc : ∀ p q : Binary64, (if b = true then p else q) = if sw then p else q := fun p q => by
    by_cases k : sw
    · rw [ite_eq_left k, ite_eq_left (hs.2 k)]
    · rw [ite_eq_right k, ite_eq_right (fun h => k (hs.1 h))]
  refine (let_ev (v := abs64F (if sw then v.2 else v.1)) ?_).trans ?_
  · exact congrArg abs64F (hc v.2 v.1)
  refine (let_ev (v := sg64 y (abs64F (if sw then v.1 else v.2))) ?_).trans ?_
  · exact (sgE64_eval (v# 7) _ _).trans (congrArg (fun z => sg64 y (abs64F z)) (hc v.1 v.2))
  exact congrArg₂ (fun p q => (p, q, ())) (ite_ev (m1E_iff (v# 7) _) (sgE64_eval (v# 9) (v# 1) _) rfl)
    (ite_ev (negN_iff (v# 7) _) rfl rfl)

private theorem main_eval (x y : Binary64) (n : BitVec 64) :
    (mainE h.fn a.fn g.fn s.fn c.fn).eval (env0 x y n) = tup (mainV h a g s c x y n) := by
  unfold mainE mainV
  refine (let_ev (v := abs64F x) rfl).trans ?_
  refine (let_ev (v := abs64F y) rfl).trans ?_
  refine (unpack2 _ _ _ (mags_eval h a g s c x y (abs64F x) (abs64F y) n)).trans ?_
  generalize magsF h a g s c x (abs64F x) (abs64F y) n = v
  have hs := swp_iff (v# 6) (v# 3) (v# 2) (v# 4)
    (env1 x y (abs64F x) (abs64F y) n v)
  exact signs_eval x y n v _ hs

open Classical in
/-- The results at an infinity or a NaN. -/
noncomputable def specialV (x y : Binary64) (n : BitVec 64) : Binary64 × Binary64 × Unit :=
  if Inf64 x ∨ Inf64 y then
    if n.toInt < 0 then (if n.toInt = -1 then sg64 x zero64 else zero64, -sg64 y zero64, ())
    else if n = 2#64 then
      if Inf64 y then (inf64, y, ())
      else if Fin64 y then
        if x = ninf64 then (zero64, sg64 y inf64, ()) else (inf64, sg64 y zero64, ())
      else if x = ninf64 then (y - y, inf64, ()) else (inf64, y - y, ())
    else (inf64, if Inf64 y then (if Fin64 x then y else if Inf64 x then y else x - y)
      else if Fin64 y then (if x = ninf64 then sg64 y inf64 else sg64 y zero64) else y - y, ())
  else (x - y, x - y, ())

open Classical in
private theorem special_eval (x y : Binary64) (n : BitVec 64) :
    specialE.eval (env0 x y n) = specialV x y n := by
  have h1 := isInf64E_iff (env0 x y n) (v# 2)
  have h2 := isInf64E_iff (env0 x y n) (v# 1)
  have n1 := isNInf64E_iff (env0 x y n) (v# 2)
  have f1 := isFin64E_iff (env0 x y n) (v# 2)
  have f2 := isFin64E_iff (env0 x y n) (v# 1)
  have s0 := sgE64_eval (v# 1) (.f64 0) (env0 x y n)
  have si := sgE64_eval (v# 1) (.f64 0x7ff0000000000000) (env0 x y n)
  have hi : (anyInfE (v# 2) (v# 1)).eval (env0 x y n) = true ↔ Inf64 x ∨ Inf64 y := by
    by_cases k : Inf64 x
    · exact iff_of_true (ite_t (h1.2 k)) (.inl k)
    · refine (Iff.of_eq (congrArg (· = true) (ite_f (fun k' => k (h1.1 k'))))).trans (h2.trans ?_)
      exact ⟨.inr, fun k' => k'.resolve_left k⟩
  unfold specialV
  refine ite_ev hi (ite_ev (negN_iff (v# 0) (env0 x y n)) ?_ (ite_ev decide_eq_true_iff ?_ ?_)) rfl
  · exact congrArg₂ (fun a b => (a, -b, ())) (ite_ev (m1E_iff (v# 0) (env0 x y n))
      (sgE64_eval (v# 2) (.f64 0) (env0 x y n)) rfl) s0
  · exact ite_ev h2 rfl (ite_ev f2 (ite_ev n1 (congrArg (fun a => (zero64, a, ())) si)
      (congrArg (fun a => (inf64, a, ())) s0)) (ite_ev n1 rfl rfl))
  · exact congrArg (fun a => (inf64, a, ())) (ite_ev h2 (ite_ev f1 rfl (ite_ev h1 rfl rfl))
      (ite_ev f2 (ite_ev n1 si s0) rfl))

/-- A zero. -/
def Zero (x : Binary64) : Prop := Fin64 x ∧ val x = 0

private theorem zero_iff (x y : Binary64) (n : BitVec 64) :
    (Exp.ite (isZero64E (v# 2)) (isZero64E (v# 1)) (.bconst false)).eval (env0 x y n) = true ↔
      Zero x ∧ Zero y := by
  have h1 := isZero64E_iff (env0 x y n) (v# 2)
  have h2 := isZero64E_iff (env0 x y n) (v# 1)
  by_cases k : Zero x
  · refine (Iff.of_eq (congrArg (· = true) (ite_t (h1.2 k)))).trans (h2.trans ?_)
    exact ⟨fun k' => ⟨k, k'⟩, And.right⟩
  · refine iff_of_false (fun k' => Bool.false_ne_true ((ite_f (fun k'' => k (h1.1 k''))).symm.trans k'))
      (fun k' => k k'.1)

private theorem fin_iff (x y : Binary64) (n : BitVec 64) :
    (bothFin64E (v# 2) (v# 1)).eval (env0 x y n) = true ↔ Fin64 x ∧ Fin64 y := by
  have h1 := isFin64E_iff (env0 x y n) (v# 2)
  have h2 := isFin64E_iff (env0 x y n) (v# 1)
  change (Exp.ite (isFin64E (v# 2)) (isFin64E (v# 1)) (.bconst false)).eval (env0 x y n) = true ↔ _
  by_cases k : Fin64 x
  · refine (Iff.of_eq (congrArg (· = true) (ite_t (h1.2 k)))).trans (h2.trans ?_)
    exact ⟨fun k' => ⟨k, k'⟩, And.right⟩
  · refine iff_of_false (fun k' => Bool.false_ne_true ((ite_f (fun k'' => k (h1.1 k''))).symm.trans k'))
      (fun k' => k k'.1)

open Classical in
/-- The arms of the program. -/
theorem body_eval (x y : Binary64) (n : BitVec 64) :
    (fn h a g s c).body.eval (env0 x y n) =
      if n = 1#64 then (x, y, ()) else if n = 0#64 then
        (kw 0x7ff8000000000000, kw 0x7ff8000000000000, ())
      else if Fin64 x ∧ Fin64 y then
        if Zero x ∧ Zero y then
          if n.toInt < 0 then (inf64, -y, ()) else (zero64, y, ())
        else tup (mainV h a g s c x y n)
      else specialV x y n := by
  refine ite_ev decide_eq_true_iff rfl (ite_ev decide_eq_true_iff rfl
    (ite_ev (fin_iff x y n)
      (ite_ev (zero_iff x y n) (ite_ev (negN_iff (v# 0) (env0 x y n)) rfl rfl)
        (main_eval h a g s c x y n)) (special_eval x y n)))

end

end Mathri.Complex.Rootn.F64.PE4
