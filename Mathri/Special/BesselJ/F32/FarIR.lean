/-
`Mathri.Special.BesselJ.F32.farV` as a MathriIR term.
-/
module

public import Mathri.Special.BesselJ.F32.Far

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 FloatLib.Floats

/-- `redG`, on `[ux, …]`. -/
def redGIR (HI MID : List (BitVec 64)) (D : BitVec 64) {Γ : List Ty} : Exp (.u32 :: Γ) .u64 :=
  .let_ "m" (.zext (.iadd (.and (v# 0) (.word 0x7fffff#32)) (.word 0x800000#32))) <|
  .let_ "e" (.and (.shr (v# 1) 23) (.word 0xff#32)) <|
  .iadd (.iadd (.imul (v# 1) (.table "" HI (v# 0))) (.shr (.imul (v# 1) (.table "" MID (v# 0))) 32)) (.word D)

theorem redGIR_eval (m : Mode) (HI MID : List (BitVec 64)) (D : BitVec 64) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (redGIR HI MID D).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) = redG HI MID D ux := by
  simp only [redGIR, Exp.evalM, Env.get]; rfl

/-- The three powers of `est`, by their variables. -/
def pwX {Γ : List Ty} (a b c : Exp Γ .f64) : ℕ → Exp Γ .f64
  | 0 => a
  | 1 => b
  | _ => c

private theorem pwX_eval {m : Mode} {Γ : List Ty} {a b c : Exp Γ .f64} {t : Binary64} {ρ : Env Γ} {rd : ℕ → Binary32}
    (ha : a.evalM m rd ρ = t) (hb : b.evalM m rd ρ = mul64M m t t) (hc : c.evalM m rd ρ = mul64M m (mul64M m t t) (mul64M m t t)) :
    (fun j => (pwX a b c j).evalM m rd ρ) = pw3M m t := by
  funext j; rcases j with _ | _ | j
  · exact ha
  · exact hb
  · exact hc

private theorem es_eval {m : Mode} {Γ : List Ty} (fma : Bool) {a b c : Exp Γ .f64} {t : Binary64} {ρ : Env Γ} (n : ℕ) (W : List ℕ)
    (ha : a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = t)
    (hb : b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = mul64M m t t)
    (hc : c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = mul64M m (mul64M m t t) (mul64M m t t)) :
    (estIR fma (pwX a b c) n (W.map fun w => .f64 w)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      est m fma (pw3M m t) n (fls W) := by
  rw [estIR_evalM, pwX_eval ha hb hc, List.map_map]; rfl

/-- `snV`, on `[r, …]`. -/
def snIR (fma : Bool) (s : List ℕ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "h" (.mul64 (v# 0) (v# 0)) <| .let_ "h2" (.mul64 (v# 0) (v# 0)) <| .let_ "h4" (.mul64 (v# 0) (v# 0)) <|
  .mul64 (v# 3) (estIR fma (pwX (v# 2) (v# 1) (v# 0)) 3 (s.map fun w => .f64 w))

theorem snIR_eval (m : Mode) (fma : Bool) (s : List ℕ) {Γ : List Ty} (r : Binary64) (ρ : Env Γ) :
    (snIR fma s).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = snV m fma s r := by
  simp only [snIR, Exp.evalM, Env.get]
  rw [es_eval (t := mul64M m r r) fma 3 s rfl rfl rfl]; rfl

/-- The value with its sign, on `[y, G, …]`. -/
def farGIR (fma : Bool) (W : FarW) {Γ : List Ty} : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .let_ "y2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "y4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "y8" (.mul64 (v# 0) (v# 0)) <|
  .note (.rem "rho: half the angle, with the phase in y = 16/x") <|
  .let_ "rho" (maIR fma (.cvt64 (.isub (.shl (v# 4) 1) (.word 0x7fffffffffffffff#64))) (.f64 wPi)
    (.mul64 (v# 3) (estIR fma (pwX (v# 2) (v# 1) (v# 0)) 3 (W.p.map fun w => .f64 w)))) <|
  .note (.rem "the amplitude times sin(2*rho)") <|
  .let_ "w" (.mul64 (.mul64 (.sqrt64 (v# 4)) (estIR fma (pwX (v# 3) (v# 2) (v# 1)) 2 (W.b.map fun w => .f64 w)))
    (snIR fma W.s)) <|
  .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 6) (.word 0x8000000000000000#64)))

theorem farGIR_eval (m : Mode) (fma : Bool) (W : FarW) {Γ : List Ty} (G : BitVec 64) (y : Binary64) (ρ : Env Γ) :
    (farGIR fma W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons G ρ)) =
      ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (farW m fma W G y))) ^^^
        (G &&& 0x8000000000000000#64)).toNat := by
  simp only [farGIR, Exp.evalM, Env.get, maIR_evalM, snIR_eval]
  rw [es_eval (t := _) fma 3 W.p rfl rfl rfl, es_eval (t := _) fma 2 W.b rfl rfl rfl]
  rfl

/-- `farV`, on `[a, ux, …]`. -/
def farIR (fma : Bool) (HI MID : List (BitVec 64)) (W : FarW) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "G = 2^63*(x/pi + D) mod 2^64: its top bit is the sign, the others the distance from the zeros") <|
  .let_ "G" (.let_ "ur" (v# 1) (redGIR HI MID W.D)) <|
  .let_ "y" (.div64 (.f64 0x4030000000000000) (v# 1)) (farGIR fma W)

theorem farIR_eval (m : Mode) (fma : Bool) (HI MID : List (BitVec 64)) (W : FarW) {Γ : List Ty} (ux : BitVec 32) (a : Binary64) (ρ : Env Γ) :
    (farIR fma HI MID W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = farV m fma HI MID W ux a := by
  simp only [farIR, Exp.evalM, Env.get, redGIR_eval, farGIR_eval]
  rfl

end Mathri.Special.BesselJ.F32
