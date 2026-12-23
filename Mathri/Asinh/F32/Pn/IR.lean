/-
The binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN` (`Mathri.Asinh.F32.Pn.Fn`) as MathriIR
programs, with their evaluation: `ahAsinhFn` and the like (moderate tier), `agAsinhFn` and the like
(aggressive tier), each the model on the fast path and `slow` on the other inputs.
-/
module

public import Mathri.Asinh.F32.Pn.Fn
public import Mathri.IR
public import Mathri.Log2.F32.PnFn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F32 Mathri.Log2 FloatLib.Floats

/-! ## The programs -/

private theorem ahHornIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lp32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lp32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := ahHornIR_eval f ρ (c' :: cs)
    simp only [lp32HornIR, lp32Horn, Exp.evalP, Env.get, ih]

/-- The kernel, on `aw` and `v` on top of the context. -/
def ahKerIR (P : LP32Words) {Γ : List Ty} : Exp (.u32 :: .f32 :: Γ) .f32 :=
  -- ix: [aw, v]
  .let_ (.bits (v# 1))
  -- kk: [ix, aw, v]
  (.let_ (.shr (.iadd (v# 0) (.word wAdd32)) 23)
  -- z: [kk, ix, aw, v]
  (.let_ (.ofBits (.iadd (.isub (v# 1) (.shl (v# 0) 23)) (.word 0x40000000#32)))
  -- kf: [z, kk, ix, aw, v]
  (.let_ (.sub (.ofBits (.iadd (v# 1) (v# 3))) (.f32 ahMag))
  -- kc: [kf, z, kk, ix, aw, v]
  (.let_ (.mul (v# 0) (.f32 P.wCH))
  -- f: [kc, kf, z, kk, ix, aw, v]
  (.let_ (.sub (v# 2) (.f32 Log2.wOne32))
  -- [f, kc, kf, z, kk, ix, aw, v]
  (.fma (v# 0) (lp32HornIR P.cs) (v# 1)))))))

private theorem ahKerIR_eval (P : LP32Words) {Γ : List Ty} (aw : BitVec 32) (v : Binary32)
    (ρ : Env Γ) : (ahKerIR P).eval (.cons aw (.cons v ρ)) = ahKer P v aw := by
  simp only [ahKerIR, Exp.eval, Exp.evalP, Env.get, ahHornIR_eval]
  rfl

/-- The odd arm, on `a` on top of the context. -/
def ahOddIR (Q : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- t: [a]
  .let_ (.mul (v# 0) (v# 0))
  -- [t, a]
  (.fma (.mul (v# 1) (v# 0)) (lp32HornIR Q) (v# 1))

private theorem ahOddIR_eval (Q : List Nat) {Γ : List Ty} (a : Binary32) (ρ : Env Γ) :
    (ahOddIR Q).eval (.cons a ρ) = ahOdd Q a := by
  simp only [ahOddIR, Exp.eval, Exp.evalP, Env.get, ahHornIR_eval]
  rfl

/-- The small arm of `acoshf`, on `x` on top of the context. -/
def ahAcSIR (R : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- t: [x]
  .let_ (.sub (v# 0) (.f32 Log2.wOne32))
  -- s: [t, x]
  (.let_ (.sqrt (.add (v# 0) (v# 0)))
  -- [s, t, x]
  (.fma (.mul (v# 0) (v# 1)) (.let_ (v# 1) (lp32HornIR R)) (v# 0)))

private theorem ahAcSIR_eval (R : List Nat) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (ahAcSIR R).eval (.cons x ρ) = ahAcS R x := by
  simp only [ahAcSIR, Exp.eval, Exp.evalP, Env.get, ahHornIR_eval]
  rfl

/-- The fast path of `asinhf`, on `x` on top of the context. -/
def ahAsinhIR (W : AhWords) : Exp [.f32] .f32 :=
  -- ax: [x]
  .let_ (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  -- a: [ax, x]
  (.let_ (.ofBits (v# 0))
  -- sm: [a, ax, x]
  (.let_ (.ult (v# 1) (.word 0x3e800000#32))
  -- lg: [sm, a, ax, x]
  (.let_ (.expect (.ult (v# 2) (.word 0x45800000#32)) true)
  -- as: [lg, sm, a, ax, x]
  (.let_ (.ite (v# 1) (v# 2) (.f32 ahZero))
  -- ys: [as, lg, sm, a, ax, x]
  (.let_ (ahOddIR W.qs)
  -- al: [ys, as, lg, sm, a, ax, x]
  (.let_ (.ite (v# 2) (v# 4) (.f32 ahZero))
  -- v0: [al, ys, as, lg, sm, a, ax, x]
  (.let_ (.add (v# 0) (.sqrt (.fma (v# 0) (v# 0) (.f32 Log2.wOne32))))
  -- v: [v0, al, ys, as, lg, sm, a, ax, x]
  (.let_ (.ite (v# 4) (v# 0) (v# 6))
  -- aw: [v, v0, al, ys, as, lg, sm, a, ax, x]
  (.let_ (.ite (v# 5) (.word (adjW 0)) (.word (adjW 1)))
  -- yl: [aw, v, v0, al, ys, as, lg, sm, a, ax, x]
  (.let_ (ahKerIR W.L)
  -- y: [yl, aw, v, v0, al, ys, as, lg, sm, a, ax, x]
  (.let_ (.ite (v# 8) (v# 5) (v# 0))
  -- [y, yl, aw, v, v0, al, ys, as, lg, sm, a, ax, x]
  (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 12)) (.word 0x80000000#32)))))))))))))))

private theorem ahAsinhIR_eval (W : AhWords) (x : Binary32) :
    (ahAsinhIR W).eval (.cons x .nil) = ahAsinhFast W x := by
  simp only [ahAsinhIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerIR W.L).evalP _ _ = _ from ahKerIR_eval W.L _ _ _,
    show (ahOddIR W.qs).evalP _ _ = _ from ahOddIR_eval W.qs _ _]
  rfl

/-- The fast path of `acoshf`. -/
def ahAcoshIR (W : AhWords) : Exp [.f32] .f32 :=
  -- ix: [x]
  .let_ (.bits (v# 0))
  -- sm: [ix, x]
  (.let_ (.expect (.ult (v# 0) (.word 0x3fa00000#32)) false)
  -- lg: [sm, ix, x]
  (.let_ (.expect (.ult (v# 1) (.word 0x45800000#32)) true)
  -- xs: [lg, sm, ix, x]
  (.let_ (.ite (v# 1) (v# 3) (.f32 Log2.wOne32))
  -- ys: [xs, lg, sm, ix, x]
  (.let_ (ahAcSIR W.rc)
  -- xl: [ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 2) (v# 5) (.f32 Log2.wOne32))
  -- v0: [xl, ys, xs, lg, sm, ix, x]
  (.let_ (.add (v# 0) (.sqrt (.fma (v# 0) (v# 0) (.f32 ahMOne))))
  -- v: [v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 4) (v# 0) (v# 7))
  -- aw: [v, v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 5) (.word (adjW 0)) (.word (adjW 1)))
  -- yl: [aw, v, v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (ahKerIR W.L)
  -- [yl, aw, v, v0, xl, ys, xs, lg, sm, ix, x]
  (.ite (v# 8) (v# 5) (v# 0)))))))))))

private theorem ahAcoshIR_eval (W : AhWords) (x : Binary32) :
    (ahAcoshIR W).eval (.cons x .nil) = ahAcoshFast W x := by
  simp only [ahAcoshIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerIR W.L).evalP _ _ = _ from ahKerIR_eval W.L _ _ _,
    show (ahAcSIR W.rc).evalP _ _ = _ from ahAcSIR_eval W.rc _ _]
  rfl

/-- The fast path of `atanhf`. -/
def ahAtanhIR (W : AhWords) : Exp [.f32] .f32 :=
  -- ax: [x]
  .let_ (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  -- a: [ax, x]
  (.let_ (.ofBits (v# 0))
  -- sm: [a, ax, x]
  (.let_ (.ult (v# 1) (.word 0x3e800000#32))
  -- ys: [sm, a, ax, x]
  (.let_ (.let_ (v# 1) (ahOddIR W.qt))
  -- v: [ys, sm, a, ax, x]
  (.let_ (.div (.add (.f32 Log2.wOne32) (v# 2)) (.sub (.f32 Log2.wOne32) (v# 2)))
  -- aw: [v, ys, sm, a, ax, x]
  (.let_ (.word (adjW 0))
  -- yl: [aw, v, ys, sm, a, ax, x]
  (.let_ (ahKerIR W.L)
  -- y: [yl, aw, v, ys, sm, a, ax, x]
  (.let_ (.ite (v# 4) (v# 3) (.mul (v# 0) (.f32 ahHalf)))
  -- [y, yl, aw, v, ys, sm, a, ax, x]
  (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 8)) (.word 0x80000000#32)))))))))))

private theorem ahAtanhIR_eval (W : AhWords) (x : Binary32) :
    (ahAtanhIR W).eval (.cons x .nil) = ahAtanhFast W x := by
  simp only [ahAtanhIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerIR W.L).evalP _ _ = _ from ahKerIR_eval W.L _ _ _,
    show (ahOddIR W.qt).evalP _ _ = _ from ahOddIR_eval W.qt _ _]
  rfl

/-- The whole programs, around the program `slow` of the other inputs. -/
def ahAsinhFn (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x46000000#32)) (ahAsinhIR W) slow⟩
def ahAcoshFn (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.bits (v# 0)) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
    (ahAcoshIR W) slow⟩
def ahAtanhFn (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x06000000#32)) (ahAtanhIR W) slow⟩

theorem ahAsinhFn_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (ahAsinhFn W slow name).run x = ahAsinhF W slowF x := by
  have h0 := hs x
  have h1 := ahAsinhIR_eval W x
  unfold Exp.eval at h0 h1
  unfold ahAsinhFn Fn1.run Exp.eval ahAsinhF ahAsinhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem ahAcoshFn_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (ahAcoshFn W slow name).run x = ahAcoshF W slowF x := by
  have h0 := hs x
  have h1 := ahAcoshIR_eval W x
  unfold Exp.eval at h0 h1
  unfold ahAcoshFn Fn1.run Exp.eval ahAcoshF ahAcoshCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem ahAtanhFn_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (ahAtanhFn W slow name).run x = ahAtanhF W slowF x := by
  have h0 := hs x
  have h1 := ahAtanhIR_eval W x
  unfold Exp.eval at h0 h1
  unfold ahAtanhFn Fn1.run Exp.eval ahAtanhF ahAtanhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

/-! ### The aggressive tier -/

/-- The fast path of `asinhf`, aggressive. -/
def agAsinhIR (W : AhWords) : Exp [.f32] .f32 :=
  -- ax: [x]
  .let_ (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  -- a: [ax, x]
  (.let_ (.ofBits (v# 0))
  -- sm: [a, ax, x]
  (.let_ (.expect (.ult (v# 1) (.word 0x3c800000#32)) false)
  -- lg: [sm, a, ax, x]
  (.let_ (.expect (.ult (v# 2) (.word 0x45800000#32)) true)
  -- al: [lg, sm, a, ax, x]
  (.let_ (.ite (v# 0) (v# 2) (.f32 ahZero))
  -- v0: [al, lg, sm, a, ax, x]
  (.let_ (.add (v# 0) (.sqrt (.fma (v# 0) (v# 0) (.f32 Log2.wOne32))))
  -- v: [v0, al, lg, sm, a, ax, x]
  (.let_ (.ite (v# 2) (v# 0) (v# 4))
  -- aw: [v, v0, al, lg, sm, a, ax, x]
  (.let_ (.ite (v# 3) (.word (adjW 0)) (.word (adjW 1)))
  -- yl: [aw, v, v0, al, lg, sm, a, ax, x]
  (.let_ (ahKerIR W.L)
  -- y: [yl, aw, v, v0, al, lg, sm, a, ax, x]
  (.let_ (.ite (v# 6) (v# 7) (v# 0))
  -- [y, yl, aw, v, v0, al, lg, sm, a, ax, x]
  (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 10)) (.word 0x80000000#32)))))))))))))

private theorem agAsinhIR_eval (W : AhWords) (x : Binary32) :
    (agAsinhIR W).eval (.cons x .nil) = agAsinhFast W x := by
  simp only [agAsinhIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerIR W.L).evalP _ _ = _ from ahKerIR_eval W.L _ _ _]
  rfl

/-- The fast path of `acoshf`, aggressive. -/
def agAcoshIR (W : AhWords) : Exp [.f32] .f32 :=
  -- ix: [x]
  .let_ (.bits (v# 0))
  -- sm: [ix, x]
  (.let_ (.expect (.ult (v# 0) (.word 0x3f820000#32)) false)
  -- lg: [sm, ix, x]
  (.let_ (.expect (.ult (v# 1) (.word 0x45800000#32)) true)
  -- xs: [lg, sm, ix, x]
  (.let_ (.ite (v# 1) (v# 3) (.f32 Log2.wOne32))
  -- ys: [xs, lg, sm, ix, x]
  (.let_ (.let_ (.sub (v# 0) (.f32 Log2.wOne32)) (.sqrt (.add (v# 0) (v# 0))))
  -- xl: [ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 2) (v# 5) (.f32 Log2.wOne32))
  -- v0: [xl, ys, xs, lg, sm, ix, x]
  (.let_ (.add (v# 0) (.sqrt (.fma (v# 0) (v# 0) (.f32 ahMOne))))
  -- v: [v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 4) (v# 0) (v# 7))
  -- aw: [v, v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 5) (.word (adjW 0)) (.word (adjW 1)))
  -- yl: [aw, v, v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (ahKerIR W.L)
  -- [yl, aw, v, v0, xl, ys, xs, lg, sm, ix, x]
  (.ite (v# 8) (v# 5) (v# 0)))))))))))

private theorem agAcoshIR_eval (W : AhWords) (x : Binary32) :
    (agAcoshIR W).eval (.cons x .nil) = agAcoshFast W x := by
  simp only [agAcoshIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerIR W.L).evalP _ _ = _ from ahKerIR_eval W.L _ _ _]
  rfl

/-- The fast path of `atanhf`, aggressive. -/
def agAtanhIR (W : AhWords) : Exp [.f32] .f32 :=
  -- ax: [x]
  .let_ (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  -- a: [ax, x]
  (.let_ (.ofBits (v# 0))
  -- sm: [a, ax, x]
  (.let_ (.expect (.ult (v# 1) (.word 0x3c800000#32)) false)
  -- v: [sm, a, ax, x]
  (.let_ (.div (.add (.f32 Log2.wOne32) (v# 1)) (.sub (.f32 Log2.wOne32) (v# 1)))
  -- aw: [v, sm, a, ax, x]
  (.let_ (.word (adjW 0))
  -- yl: [aw, v, sm, a, ax, x]
  (.let_ (ahKerIR W.L)
  -- y: [yl, aw, v, sm, a, ax, x]
  (.let_ (.ite (v# 3) (v# 4) (.mul (v# 0) (.f32 ahHalf)))
  -- [y, yl, aw, v, sm, a, ax, x]
  (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 7)) (.word 0x80000000#32))))))))))

private theorem agAtanhIR_eval (W : AhWords) (x : Binary32) :
    (agAtanhIR W).eval (.cons x .nil) = agAtanhFast W x := by
  simp only [agAtanhIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerIR W.L).evalP _ _ = _ from ahKerIR_eval W.L _ _ _]
  rfl

def agAsinhFn (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x46000000#32)) (agAsinhIR W) slow⟩
def agAcoshFn (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.bits (v# 0)) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
    (agAcoshIR W) slow⟩
def agAtanhFn (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x06000000#32)) (agAtanhIR W) slow⟩

theorem agAsinhFn_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (agAsinhFn W slow name).run x = agAsinhF W slowF x := by
  have h0 := hs x
  have h1 := agAsinhIR_eval W x
  unfold Exp.eval at h0 h1
  unfold agAsinhFn Fn1.run Exp.eval agAsinhF ahAsinhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem agAcoshFn_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (agAcoshFn W slow name).run x = agAcoshF W slowF x := by
  have h0 := hs x
  have h1 := agAcoshIR_eval W x
  unfold Exp.eval at h0 h1
  unfold agAcoshFn Fn1.run Exp.eval agAcoshF ahAcoshCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem agAtanhFn_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (agAtanhFn W slow name).run x = agAtanhF W slowF x := by
  have h0 := hs x
  have h1 := agAtanhIR_eval W x
  unfold Exp.eval at h0 h1
  unfold agAtanhFn Fn1.run Exp.eval agAtanhF ahAtanhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Asinh
