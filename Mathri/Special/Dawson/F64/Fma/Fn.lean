/-
The binary64 `dawson` with FMA (docs/dawson.md): the shell, branches and tables of `Mathri.Special.Dawson.daFn`, whose
polynomials Estrin's scheme evaluates, in the mode `m`, and one division for `a ≥ 10.0625`: `32/a² = 128·t²`,
`t = (1/2)/a`.
-/
module

public import Mathri.Special.Dawson.F64.Fn

@[expose] public section

namespace Mathri.Special.Dawson.F64.Fma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (erfIdx erfTab erfIdxIR)
open Mathri.Erfc (ErfcWords)

/-- The word of `128`. -/
def w128 : Nat := 0x4060000000000000

/-! ## The polynomials -/

/-- `c₁ + c₂·t + … + c₈·t⁷`, `t2 = t²`, `t4 = t⁴`. -/
def p8 (m : Mode) (t c1 c2 c3 c4 c5 c6 c7 c8 : Binary64) : Binary64 :=
  let t2 := mul64M m t t
  let t4 := mul64M m t2 t2
  fma64M m t4 (fma64M m t2 (fma64M m t c8 c7) (fma64M m t c6 c5)) (fma64M m t2 (fma64M m t c4 c3) (fma64M m t c2 c1))

/-- `c₁ + c₂·t + … + c₁₂·t¹¹`. -/
def p12 (m : Mode) (t c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Binary64) : Binary64 :=
  let t2 := mul64M m t t
  let t4 := mul64M m t2 t2
  let t8 := mul64M m t4 t4
  fma64M m t8 (fma64M m t2 (fma64M m t c12 c11) (fma64M m t c10 c9))
    (fma64M m t4 (fma64M m t2 (fma64M m t c8 c7) (fma64M m t c6 c5))
      (fma64M m t2 (fma64M m t c4 c3) (fma64M m t c2 c1)))

/-- `c₀ + t·(c₁ + …)` from the words `P` of 13 coefficients. -/
def poly13 (m : Mode) (P : List Nat) (t : Binary64) : Binary64 :=
  let c := fun k => f64w (P.getD k 0)
  fma64M m t (p12 m t (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) (c 12)) (c 0)

/-- The polynomial of the cell `i` at `a` less its centre. -/
def cellF (m : Mode) (W : ErfcWords) (a : Binary64) (i : BitVec 32) : Binary64 :=
  let t := sub64M m a (f64w (erfTab W.C i))
  let c := fun k => f64w (erfTab (W.T.getD k []) i)
  fma64M m t (p8 m t (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)) (c 0)

/-- `t·A(128·t²)`, `t = (1/2)/a`. -/
def farF (m : Mode) (a : Binary64) : Binary64 :=
  let t := div64M m (f64w wHalf) a
  mul64M m t (poly13 m asymP (mul64M m (mul64M m t t) (f64w w128)))

/-- The kernel, on `a` of word `ax`. -/
def kerF (m : Mode) (Q : List Nat) (W : ErfcWords) (a : Binary64) (ax : BitVec 64) : Binary64 :=
  if ax.toNat < w716 then mul64M m a (poly13 m Q (mul64M m a a))
  else if ax.toNat < wCells then cellF m W a (erfIdx (idxW ax))
  else if ax.toNat < w230 then farF m a
  else div64M m (f64w wHalf) a

/-- The model. -/
def daFM (m : Mode) (Q : List Nat) (W : ErfcWords) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax.toNat < w27 then x
    else if ux.toNat < 0x8000000000000000 then kerF m Q W x ax else -(kerF m Q W (-x) ax)
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w 0 else f64w 0x8000000000000000)
  else f64w 0x7ff8000000000000

/-! ## The program -/

variable {Γ : List Ty}

/-- `poly13`, on `[t, …]`. -/
def poly13IR (P : List Nat) : Exp (.f64 :: Γ) .f64 :=
  let c := fun k => (Exp.f64 (P.getD k 0) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64)
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <| .let_ "t4" (.mul64 (v# 0) (v# 0)) <| .let_ "t8" (.mul64 (v# 0) (v# 0)) <|
  -- [t8, t4, t2, t, …]
  .fma64 (v# 3) (.fma64 (v# 0) (.fma64 (v# 2) (.fma64 (v# 3) (c 12) (c 11)) (.fma64 (v# 3) (c 10) (c 9)))
    (.fma64 (v# 1) (.fma64 (v# 2) (.fma64 (v# 3) (c 8) (c 7)) (.fma64 (v# 3) (c 6) (c 5)))
      (.fma64 (v# 2) (.fma64 (v# 3) (c 4) (c 3)) (.fma64 (v# 3) (c 2) (c 1))))) (c 0)

/-- `cellF`, on `[a, w, …]`, `w` the word of the index. -/
def cellFIR (W : ErfcWords) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .let_ "i" (.let_ "" (v# 1) erfIdxIR) <|
  .let_ "t" (.sub64 (v# 1) (.ofBits64 (.table "" W.C (v# 0)))) <|
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <| .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  -- [t4, t2, t, i, a, w, …]
  let c := fun k => (Exp.ofBits64 (.table "" (W.T.getD k []) (v# 3)) :
    Exp (.f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .u32 :: Γ) .f64)
  .fma64 (v# 2) (.fma64 (v# 0) (.fma64 (v# 1) (.fma64 (v# 2) (c 8) (c 7)) (.fma64 (v# 2) (c 6) (c 5)))
    (.fma64 (v# 1) (.fma64 (v# 2) (c 4) (c 3)) (.fma64 (v# 2) (c 2) (c 1)))) (c 0)

/-- `farF`, on `[a, …]`. -/
def farFIR : Exp (.f64 :: Γ) .f64 :=
  .let_ "t" (.div64 (.f64 wHalf) (v# 0)) <|
  .mul64 (v# 0) (.let_ "v" (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 w128)) (poly13IR asymP))

/-- `kerF`, on `[a, ax, …]`. -/
def kerFIR (Q : List Nat) (W : ErfcWords) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word (BitVec.ofNat 64 w716)))
    (.note (.rem "a < 7/16: a*Q(a^2).") <| .mul64 (v# 0) (.let_ "w" (.mul64 (v# 0) (v# 0)) (poly13IR Q)))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 wCells)))
      (.note (.rem "a < 10.0625: the polynomial of the cell i = floor(16*a) - 7, at a less its centre.") <|
        .let_ "w" (.trunc (.isub (.shr (v# 1) 29) (.word 0x1c0000000#64))) (.let_ "a" (v# 1) (cellFIR W)))
      (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 w230)))
        (.note (.rem "a < 2^30: t*A(32/a^2), t = (1/2)/a, 32/a^2 = 128*t^2.") farFIR) (.div64 (.f64 wHalf) (v# 0))))

/-- The program. -/
def daFIR (Q : List Nat) (W : ErfcWords) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w27))) (v# 2)
      (.let_ "" (.let_ "a" (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (v# 2) (.neg64 (v# 2)))
          (kerFIR Q W))
        (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (v# 0) (.neg64 (v# 0)))))
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0)
        (.ofBits64 (.word 0x8000000000000000#64)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

def daFFn (Q : List Nat) (W : ErfcWords) (name : String) : Fn1D := ⟨name, daFIR Q W⟩

theorem poly13IR_evalM (m : Mode) (P : List Nat) (t : Binary64) (ρ : Env Γ) :
    (poly13IR (Γ := Γ) P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons t ρ) = poly13 m P t := by
  simp only [poly13IR, poly13, p12, Exp.evalM, Env.get]

theorem cellFIR_evalM (m : Mode) (W : ErfcWords) (a : Binary64) (w : BitVec 32) (ρ : Env Γ) :
    (cellFIR (Γ := Γ) W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons w ρ)) =
      cellF m W a (erfIdx w) := by
  simp only [cellFIR, cellF, p8, Exp.evalM, Env.get, erfIdxIR, erfIdx, erfTab, f64w]

theorem farFIR_evalM (m : Mode) (a : Binary64) (ρ : Env Γ) :
    (farFIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = farF m a := by
  simp only [farFIR, farF, Exp.evalM, Env.get, poly13IR_evalM]

theorem kerFIR_evalM (m : Mode) (Q : List Nat) (W : ErfcWords) (a : Binary64) (ax : BitVec 64) (ρ : Env Γ) :
    (kerFIR (Γ := Γ) Q W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ax ρ)) =
      kerF m Q W a ax := by
  unfold kerFIR kerF idxW
  simp only [Exp.evalM, Env.get, cellFIR_evalM, farFIR_evalM, poly13IR_evalM, decide_eq_true_eq,
    show (BitVec.ofNat 64 w716).toNat = w716 from rfl,
    show (BitVec.ofNat 64 wCells).toNat = wCells from rfl,
    show (BitVec.ofNat 64 w230).toNat = w230 from rfl]

/-- **The program is the model**, in every mode. -/
theorem daFFn_runM (m : Mode) (Q : List Nat) (W : ErfcWords) (name : String) (x : Binary64) :
    (daFFn Q W name).runM m x = daFM m Q W x := by
  unfold daFFn Fn1D.runM daFIR daFM
  simp only [Exp.evalM, Env.get, kerFIR_evalM, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, show (BitVec.ofNat 64 w27).toNat = w27 from rfl]
  split_ifs <;> rfl

end Mathri.Special.Dawson.F64.Fma
