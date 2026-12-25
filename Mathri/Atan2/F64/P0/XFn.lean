/-
The tail of the binary64 `atan2_p0` with FMA on the extended `atan` table
(`Mathri.Atan.F64.XData`), as a Lean model and as a MathriIR program (`a2TailX_ok`). On `A`, `B`
(`B ∈ [1/2, 1)`, `A ≤ B`), with `q0 = RN(A/B)`:

    q0 < 2^-8·(1 + 2^-7):  the old core on the double-double A/B, K = a64Ker(a64DivS(A, B))
    otherwise:             t = q0 rounded to 7 significant bits, j its index from 2^-8
                           z = fma(-B, t, A)/fma(A, t, B)        (= (q - t)/(1 + q·t), q = A/B)
                           K = (Th[j], RN(Tl[j] + (z + z·(S·(C3 + S·(C5 + S·C7)))))),  S = z·z

then `K`, `π/2 - K`, `π/2 + K` or `π - K` by `x > 0` and `inv`, rounded once, as the old tail
(`Mathri.Atan2.a2TailP0`). The four combinations are computed and chosen by selects: `x > 0` and
`inv` are unpredictable, and a branch on them mispredicts. Two divisions in a row replace three.
-/
module

public import Mathri.Atan2.F64.Fn
public import Mathri.Atan.F64.CR.Fast
public import Mathri.Atan.F64.XTab
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (A64Words a64DivS a64Ker a64Sum a64CombSub a64CombAdd wPI2h wPI2l wPIh wPIl
  a64DivSIR a64KerIR a64SumIR a64CombSubIR a64CombAddIR a64PairIR a64TW a64Tab wTay2 wT02)

/-! ## The model -/

/-- The core on `A/B`, on the tables `Th`, `Tl`. -/
def a2KX (W : A64Words) (Th Tl : List (BitVec 64)) (a b : Binary64) : Binary64 × Binary64 :=
  let q0 := a / b
  if (bits64 q0).toNat < wTay2 then
    let q := a64DivS true a (d64 wZero64) b
    a64Ker W q.1 q.2
  else
    let tw := a64TW q0
    let t := d64 tw.toNat
    let j := (tw - BitVec.ofNat 64 wT02) >>> 46
    let z := ExecFloat.Binary.fma (-b) t a / ExecFloat.Binary.fma a t b
    let S := z * z
    (a64Tab Th j, a64Tab Tl j + (z + z * (S * (d64 W.wC3 + S * (d64 W.wC5 + S * d64 W.wC7)))))

/-- The tail: the core and its four combinations, one chosen by `x > 0` and `inv`. -/
def a2TailX (W : A64Words) (a b : Binary64) (xpos inv : Bool) : Binary64 :=
  let k := a2KX W Mathri.Atan.F64.XData.Th Mathri.Atan.F64.XData.Tl a b
  let c1 := a64CombSub (d64 wPI2h) (d64 wPI2l) k
  let c0 := a64Sum k
  let c2 := a64CombAdd (d64 wPI2h) (d64 wPI2l) k
  let c3 := a64CombSub (d64 wPIh) (d64 wPIl) k
  if xpos then (if inv then c1 else c0) else (if inv then c2 else c3)

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The core, on `[A, B, …]`. -/
def a2KXIR (W : A64Words) (Th Tl : List (BitVec 64)) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [q0, A, B, …]
  .let_ "q0" (.note (.rem "atan(A/B) as a double-double, from q0 = RN(A/B).")
      (.div64 (v# 0) (v# 1)))
  (.ite (.ult (.bits64 (v# 0)) (.word 0x3f70200000000000#64))
    -- [ql, qh, q0, A, B, …]
    (.note (.rem "Below 2^-8*(1 + 2^-7): the core on the double-double A/B.") <|
      .unpack (names := ["qh", "ql"]) (a64DivSIR true (v# 1) (.f64 wZero64) (v# 2))
        (a64KerIR W (v# 1) (v# 0)))
    -- [tw, q0, A, B, …]
    (.note
      (.rem "\nElse t = q0 rounded to 7 significant bits, atan(t) = Th[j] + Tl[j] from a table,") <|
    .note (.rem "and z = (q - t)/(1 + q*t) for q = A/B.") <|
    .let_ "tw" (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64))
        (.word 0xffffc00000000000#64))
    -- [t, tw, q0, A, B, …]
    (.let_ "t" (.ofBits64 (v# 0))
    -- [j, t, tw, q0, A, B, …]
    (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
    -- [z, j, t, tw, q0, A, B, …]
    (.let_ "z" (.div64 (.fma64 (.neg64 (v# 5)) (v# 1) (v# 4)) (.fma64 (v# 4) (v# 1) (v# 5)))
    -- [S, z, j, …]
    (.let_ "S" (.note (.rem "atan(z) ~ z + z^3*P(z^2)") (.mul64 (v# 0) (v# 0)))
    (.tcons (.ofBits64 (.table "" Th (v# 2)))
      (.tcons (.add64 (.ofBits64 (.table "" Tl (v# 2))) (.add64 (v# 1) (.mul64 (v# 1)
        (.mul64 (v# 0) (.add64 (.f64 W.wC3) (.mul64 (v# 0)
          (.add64 (.f64 W.wC5) (.mul64 (v# 0) (.f64 W.wC7))))))))) .tnil))))))))

end

/-- The tail, on `[A, B, xpos, inv, …]`: the four combinations as variables, then selects. -/
def a2TailXIR (W : A64Words) {Γ : List Ty} : Exp (Tail64Ctx Γ) .f64 :=
  -- [L, H, A, B, xpos, inv, …]
  .unpack (names := ["H", "L"]) (a2KXIR W Mathri.Atan.F64.XData.Th Mathri.Atan.F64.XData.Tl)
  -- [c1, L, H, …]
  (.let_ "c1" (.note (.rem "All of atan, pi/2 - it, pi/2 + it, pi - it; then select (no branch).")
    (a64CombSubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0))))
  -- [c0, c1, L, H, …]
  (.let_ "c0" (a64SumIR (a64PairIR (v# 2) (v# 1)))
  -- [c2, c0, c1, L, H, …]
  (.let_ "c2" (a64CombAddIR wPI2h wPI2l (a64PairIR (v# 3) (v# 2)))
  -- [c3, c2, c0, c1, L, H, A, B, xpos, inv, …]
  (.let_ "c3" (a64CombSubIR wPIh wPIl (a64PairIR (v# 4) (v# 3)))
  -- [r23, c3, c2, c0, c1, L, H, A, B, xpos, inv, …]
  (.let_ "r23" (.ite (v# 9) (v# 1) (v# 0))
  -- [r10, r23, c3, c2, c0, c1, L, H, A, B, xpos, inv, …]
  (.let_ "r10" (.ite (v# 10) (v# 4) (v# 3))
  (.ite (v# 10) (v# 0) (v# 1))))))))

/-! ## The program computes the model -/

section
variable (pool : Nat → Binary32)

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (Mathri.Atan.a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (Mathri.Atan.a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

/-- On tables given as variables, so that `rfl` never unfolds them. -/
private theorem a2KXIR_eval {Γ : List Ty} (W : A64Words) (Th Tl : List (BitVec 64))
    (a b : Binary64) (ρ : Env Γ) :
    (a2KXIR W Th Tl).evalP pool (.cons a (.cons b ρ)) =
      ((a2KX W Th Tl a b).1, (a2KX W Th Tl a b).2, ()) := by
  unfold a2KXIR a2KX
  rw [Mathri.Atan.a64let_eval]
  by_cases h : (bits64 (a / b)).toNat < wTay2
  · iteT h; rw [ite_eq_left h]
    change (a64KerIR W _ _).evalP pool
      (Env.pushT ((a64DivSIR true _ _ _).evalP pool _) _) = _
    rw [Mathri.Atan.a64DivSIR_eval (fm := true)]
    exact Mathri.Atan.a64KerIR_eval pool W _ _ _
  · iteF h; rw [ite_eq_right h]; rfl

theorem a2TailX_ok (W : A64Words) : Tail64OK pool (a2TailXIR W) (a2TailX W) := by
  intro Γ' a b xp iv yv xv ρ
  unfold a2TailXIR a2TailX
  rw [Mathri.Atan.a64unpack_eval, a2KXIR_eval]
  generalize a2KX W Mathri.Atan.F64.XData.Th Mathri.Atan.F64.XData.Tl a b = k
  obtain ⟨H, L⟩ := k
  cases xp <;> cases iv <;> rfl

end

end Mathri.Atan2
