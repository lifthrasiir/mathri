/-
The FMA-free binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN` (`Mathri.Asinh.F32.Pn.NoFma.Fn`) as
MathriIR programs, with their evaluation: `ahAsinhFnN` and the like (moderate tier), `agAsinhFnN`
and the like (aggressive tier), each the model on the fast path and `slow` on the other inputs.
-/
module

public import Mathri.Asinh.F32.Pn.NoFma.Fn
public import Mathri.IR
public import Mathri.Log2.F32.NoFma.PnFn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F32 Mathri.Log2 FloatLib.Floats

/-! ## The programs -/

private theorem ahHornNIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lpn32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lpn32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := ahHornNIR_eval f ρ (c' :: cs)
    simp only [lpn32HornIR, lpn32Horn, Exp.evalP, Env.get, ih]

/-- The kernel, on `aw` and `v` on top of the context. -/
def ahKerNIR (P : LP32Words) {Γ : List Ty} : Exp (.u32 :: .f32 :: Γ) .f32 :=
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
  (.add (.mul (v# 0) (lpn32HornIR P.cs)) (v# 1)))))))

private theorem ahKerNIR_eval (P : LP32Words) {Γ : List Ty} (aw : BitVec 32) (v : Binary32)
    (ρ : Env Γ) : (ahKerNIR P).eval (.cons aw (.cons v ρ)) = ahKerN P v aw := by
  simp only [ahKerNIR, Exp.eval, Exp.evalP, Env.get, ahHornNIR_eval]
  rfl

/-- The odd arm, on `a` on top of the context. -/
def ahOddNIR (Q : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- t: [a]
  .let_ (.mul (v# 0) (v# 0))
  -- [t, a]
  (.add (.mul (.mul (v# 1) (v# 0)) (lpn32HornIR Q)) (v# 1))

private theorem ahOddNIR_eval (Q : List Nat) {Γ : List Ty} (a : Binary32) (ρ : Env Γ) :
    (ahOddNIR Q).eval (.cons a ρ) = ahOddN Q a := by
  simp only [ahOddNIR, Exp.eval, Exp.evalP, Env.get, ahHornNIR_eval]
  rfl

/-- The small arm of `acoshf`, on `x` on top of the context. -/
def ahAcSNIR (R : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  -- t: [x]
  .let_ (.sub (v# 0) (.f32 Log2.wOne32))
  -- s: [t, x]
  (.let_ (.sqrt (.add (v# 0) (v# 0)))
  -- [s, t, x]
  (.add (.mul (.mul (v# 0) (v# 1)) (.let_ (v# 1) (lpn32HornIR R))) (v# 0)))

private theorem ahAcSNIR_eval (R : List Nat) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (ahAcSNIR R).eval (.cons x ρ) = ahAcSN R x := by
  simp only [ahAcSNIR, Exp.eval, Exp.evalP, Env.get, ahHornNIR_eval]
  rfl

/-- The fast path of `asinhf`, on `x` on top of the context. -/
def ahAsinhNIR (W : AhWords) : Exp [.f32] .f32 :=
  -- ax: [x]
  .let_ (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  -- a: [ax, x]
  (.let_ (.ofBits (v# 0))
  -- sm: [a, ax, x]
  (.let_ (.expect (.ult (v# 1) (.word 0x3e800000#32)) false)
  -- lg: [sm, a, ax, x]
  (.let_ (.expect (.ult (v# 2) (.word 0x45800000#32)) true)
  -- as: [lg, sm, a, ax, x]
  (.let_ (.ite (v# 1) (v# 2) (.f32 ahZero))
  -- ys: [as, lg, sm, a, ax, x]
  (.let_ (ahOddNIR W.qs)
  -- al: [ys, as, lg, sm, a, ax, x]
  (.let_ (.ite (v# 2) (v# 4) (.f32 ahZero))
  -- v0: [al, ys, as, lg, sm, a, ax, x]
  (.let_ (.add (v# 0) (.sqrt (.add (.mul (v# 0) (v# 0)) (.f32 Log2.wOne32))))
  -- v: [v0, al, ys, as, lg, sm, a, ax, x]
  (.let_ (.ite (v# 4) (v# 0) (v# 6))
  -- aw: [v, v0, al, ys, as, lg, sm, a, ax, x]
  (.let_ (.ite (v# 5) (.word (adjW 0)) (.word (adjW 1)))
  -- yl: [aw, v, v0, al, ys, as, lg, sm, a, ax, x]
  (.let_ (ahKerNIR W.L)
  -- y: [yl, aw, v, v0, al, ys, as, lg, sm, a, ax, x]
  (.let_ (.ite (v# 8) (v# 5) (v# 0))
  -- [y, yl, aw, v, v0, al, ys, as, lg, sm, a, ax, x]
  (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 12)) (.word 0x80000000#32)))))))))))))))

private theorem ahAsinhNIR_eval (W : AhWords) (x : Binary32) :
    (ahAsinhNIR W).eval (.cons x .nil) = ahAsinhFastN W x := by
  simp only [ahAsinhNIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerNIR W.L).evalP _ _ = _ from ahKerNIR_eval W.L _ _ _,
    show (ahOddNIR W.qs).evalP _ _ = _ from ahOddNIR_eval W.qs _ _]
  rfl

/-- The fast path of `acoshf`. -/
def ahAcoshNIR (W : AhWords) : Exp [.f32] .f32 :=
  -- ix: [x]
  .let_ (.bits (v# 0))
  -- sm: [ix, x]
  (.let_ (.expect (.ult (v# 0) (.word 0x3fa00000#32)) false)
  -- lg: [sm, ix, x]
  (.let_ (.expect (.ult (v# 1) (.word 0x45800000#32)) true)
  -- xs: [lg, sm, ix, x]
  (.let_ (.ite (v# 1) (v# 3) (.f32 Log2.wOne32))
  -- ys: [xs, lg, sm, ix, x]
  (.let_ (ahAcSNIR W.rc)
  -- xl: [ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 2) (v# 5) (.f32 Log2.wOne32))
  -- v0: [xl, ys, xs, lg, sm, ix, x]
  (.let_ (.add (v# 0) (.sqrt (.mul (.sub (v# 0) (.f32 Log2.wOne32)) (.add (v# 0) (.f32 Log2.wOne32)))))
  -- v: [v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 4) (v# 0) (v# 7))
  -- aw: [v, v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 5) (.word (adjW 0)) (.word (adjW 1)))
  -- yl: [aw, v, v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (ahKerNIR W.L)
  -- [yl, aw, v, v0, xl, ys, xs, lg, sm, ix, x]
  (.ite (v# 8) (v# 5) (v# 0)))))))))))

private theorem ahAcoshNIR_eval (W : AhWords) (x : Binary32) :
    (ahAcoshNIR W).eval (.cons x .nil) = ahAcoshFastN W x := by
  simp only [ahAcoshNIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerNIR W.L).evalP _ _ = _ from ahKerNIR_eval W.L _ _ _,
    show (ahAcSNIR W.rc).evalP _ _ = _ from ahAcSNIR_eval W.rc _ _]
  rfl

/-- The fast path of `atanhf`. -/
def ahAtanhNIR (W : AhWords) : Exp [.f32] .f32 :=
  -- ax: [x]
  .let_ (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  -- a: [ax, x]
  (.let_ (.ofBits (v# 0))
  -- sm: [a, ax, x]
  (.let_ (.ult (v# 1) (.word 0x3e800000#32))
  -- ys: [sm, a, ax, x]
  (.let_ (.let_ (v# 1) (ahOddNIR W.qt))
  -- v: [ys, sm, a, ax, x]
  (.let_ (.div (.add (.f32 Log2.wOne32) (v# 2)) (.sub (.f32 Log2.wOne32) (v# 2)))
  -- aw: [v, ys, sm, a, ax, x]
  (.let_ (.word (adjW 0))
  -- yl: [aw, v, ys, sm, a, ax, x]
  (.let_ (ahKerNIR W.L)
  -- y: [yl, aw, v, ys, sm, a, ax, x]
  (.let_ (.ite (v# 4) (v# 3) (.mul (v# 0) (.f32 ahHalf)))
  -- [y, yl, aw, v, ys, sm, a, ax, x]
  (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 8)) (.word 0x80000000#32)))))))))))

private theorem ahAtanhNIR_eval (W : AhWords) (x : Binary32) :
    (ahAtanhNIR W).eval (.cons x .nil) = ahAtanhFastN W x := by
  simp only [ahAtanhNIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerNIR W.L).evalP _ _ = _ from ahKerNIR_eval W.L _ _ _,
    show (ahOddNIR W.qt).evalP _ _ = _ from ahOddNIR_eval W.qt _ _]
  rfl

/-- The whole programs, around the program `slow` of the other inputs. -/
def ahAsinhFnN (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x46000000#32)) (ahAsinhNIR W) slow⟩
def ahAcoshFnN (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.bits (v# 0)) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
    (ahAcoshNIR W) slow⟩
def ahAtanhFnN (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x06000000#32)) (ahAtanhNIR W) slow⟩

theorem ahAsinhFnN_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (ahAsinhFnN W slow name).run x = ahAsinhFN W slowF x := by
  have h0 := hs x
  have h1 := ahAsinhNIR_eval W x
  unfold Exp.eval at h0 h1
  unfold ahAsinhFnN Fn1.run Exp.eval ahAsinhFN ahAsinhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem ahAcoshFnN_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (ahAcoshFnN W slow name).run x = ahAcoshFN W slowF x := by
  have h0 := hs x
  have h1 := ahAcoshNIR_eval W x
  unfold Exp.eval at h0 h1
  unfold ahAcoshFnN Fn1.run Exp.eval ahAcoshFN ahAcoshCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem ahAtanhFnN_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (ahAtanhFnN W slow name).run x = ahAtanhFN W slowF x := by
  have h0 := hs x
  have h1 := ahAtanhNIR_eval W x
  unfold Exp.eval at h0 h1
  unfold ahAtanhFnN Fn1.run Exp.eval ahAtanhFN ahAtanhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

/-! ### The aggressive tier -/

/-- The fast path of `asinhf`, aggressive. -/
def agAsinhNIR (W : AhWords) : Exp [.f32] .f32 :=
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
  (.let_ (.add (v# 0) (.sqrt (.add (.mul (v# 0) (v# 0)) (.f32 Log2.wOne32))))
  -- v: [v0, al, lg, sm, a, ax, x]
  (.let_ (.ite (v# 2) (v# 0) (v# 4))
  -- aw: [v, v0, al, lg, sm, a, ax, x]
  (.let_ (.ite (v# 3) (.word (adjW 0)) (.word (adjW 1)))
  -- yl: [aw, v, v0, al, lg, sm, a, ax, x]
  (.let_ (ahKerNIR W.L)
  -- y: [yl, aw, v, v0, al, lg, sm, a, ax, x]
  (.let_ (.ite (v# 6) (v# 7) (v# 0))
  -- [y, yl, aw, v, v0, al, lg, sm, a, ax, x]
  (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 10)) (.word 0x80000000#32)))))))))))))

private theorem agAsinhNIR_eval (W : AhWords) (x : Binary32) :
    (agAsinhNIR W).eval (.cons x .nil) = agAsinhFastN W x := by
  simp only [agAsinhNIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerNIR W.L).evalP _ _ = _ from ahKerNIR_eval W.L _ _ _]
  rfl

/-- The fast path of `acoshf`, aggressive. -/
def agAcoshNIR (W : AhWords) : Exp [.f32] .f32 :=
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
  (.let_ (.add (v# 0) (.sqrt (.mul (.sub (v# 0) (.f32 Log2.wOne32)) (.add (v# 0) (.f32 Log2.wOne32)))))
  -- v: [v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 4) (v# 0) (v# 7))
  -- aw: [v, v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (.ite (v# 5) (.word (adjW 0)) (.word (adjW 1)))
  -- yl: [aw, v, v0, xl, ys, xs, lg, sm, ix, x]
  (.let_ (ahKerNIR W.L)
  -- [yl, aw, v, v0, xl, ys, xs, lg, sm, ix, x]
  (.ite (v# 8) (v# 5) (v# 0)))))))))))

private theorem agAcoshNIR_eval (W : AhWords) (x : Binary32) :
    (agAcoshNIR W).eval (.cons x .nil) = agAcoshFastN W x := by
  simp only [agAcoshNIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerNIR W.L).evalP _ _ = _ from ahKerNIR_eval W.L _ _ _]
  rfl

/-- The fast path of `atanhf`, aggressive. -/
def agAtanhNIR (W : AhWords) : Exp [.f32] .f32 :=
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
  (.let_ (ahKerNIR W.L)
  -- y: [yl, aw, v, sm, a, ax, x]
  (.let_ (.ite (v# 3) (v# 4) (.mul (v# 0) (.f32 ahHalf)))
  -- [y, yl, aw, v, sm, a, ax, x]
  (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 7)) (.word 0x80000000#32))))))))))

private theorem agAtanhNIR_eval (W : AhWords) (x : Binary32) :
    (agAtanhNIR W).eval (.cons x .nil) = agAtanhFastN W x := by
  simp only [agAtanhNIR, Exp.eval, Exp.evalP, Env.get]
  rw [show (ahKerNIR W.L).evalP _ _ = _ from ahKerNIR_eval W.L _ _ _]
  rfl

def agAsinhFnN (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x46000000#32)) (agAsinhNIR W) slow⟩
def agAcoshFnN (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.bits (v# 0)) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
    (agAcoshNIR W) slow⟩
def agAtanhFnN (W : AhWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x06000000#32)) (agAtanhNIR W) slow⟩

theorem agAsinhFnN_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (agAsinhFnN W slow name).run x = agAsinhFN W slowF x := by
  have h0 := hs x
  have h1 := agAsinhNIR_eval W x
  unfold Exp.eval at h0 h1
  unfold agAsinhFnN Fn1.run Exp.eval agAsinhFN ahAsinhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem agAcoshFnN_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (agAcoshFnN W slow name).run x = agAcoshFN W slowF x := by
  have h0 := hs x
  have h1 := agAcoshNIR_eval W x
  unfold Exp.eval at h0 h1
  unfold agAcoshFnN Fn1.run Exp.eval agAcoshFN ahAcoshCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem agAtanhFnN_run (W : AhWords) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (agAtanhFnN W slow name).run x = agAtanhFN W slowF x := by
  have h0 := hs x
  have h1 := agAtanhNIR_eval W x
  unfold Exp.eval at h0 h1
  unfold agAtanhFnN Fn1.run Exp.eval agAtanhFN ahAtanhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Asinh
