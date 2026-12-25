/-
The binary32 `tgamma` as a MathriIR program (`tgCRFn`, `tgP0Fn`), and its evaluation as the Lean
model of `Mathri/Tgamma/F32/Model.lean` in every rounding mode (`tgCRFn_runM`).
-/
module

public import Mathri.Tgamma.F32.Model

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM hornerFM hornerFIR
  hornerFIR_evalM)
open Mathri.Pow (yIntW yIntIR yShift)

/-! ## The program -/

/-- The masked factors, with `z` in `v# 0` and `ko` in `v# 1`. -/
def facIR {Γ : List Ty} (j : Nat) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 (64 + j)))) (.f64 wOne) (.sub64 (v# 0) (.f64 (wInt j)))

def denIR {Γ : List Ty} (j : Nat) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 (64 - j))))
    (if j = 0 then v# 0 else .add64 (v# 0) (.f64 (wInt j))) (.f64 wOne)

def numIR {Γ : List Ty} (nN dN : Nat) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  treeIR dN ((List.range nN).map fun j => facIR (j + 1))

def denPIR {Γ : List Ty} (nD dD : Nat) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  treeIR dD ((List.range nD).map fun j => denIR j)

theorem numIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (z : Binary64) (ko : BitVec 32)
    (ρ : Env Γ) (nN dN : Nat) :
    (numIR nN dN).evalM m pool (.cons z (.cons ko ρ)) = numM m z ko nN dN := by
  simp only [numIR, numM, treeIR_evalM, List.map_map]
  congr 2
  funext j
  simp only [Function.comp, facIR, facM, Exp.evalM, Env.get, decide_eq_true_eq]

/-- The long path's product, in the context `[u, z, ko, …]`. -/
def prodBIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  -- [c, u, z, ko]
  .note (.rem "Product of the |k| factors b + j for large |k|, where b = u = x - k if k >= 0") <|
  .note (.rem "(numerator)") <|
  .note (.rem "and b = x if k < 0 (denominator): c = |k| = 8q + r, q blocks of 8 and r more") <|
  .note (.rem "factors.") <|
  .let_ "c" (.ite (.ult (.word 63#32) (v# 2)) (.isub (v# 2) (.word 64#32))
    (.isub (.word 64#32) (v# 2))) <|
  -- [r, c, u, z, ko]
  .let_ "r" (.and (v# 0) (.word 7#32)) <|
  -- [b, r, c, u, z, ko]
  .let_ "b" (.ite (.ult (.word 63#32) (v# 4)) (v# 2) (v# 3)) <|
  -- [ρ, b, r, c, u, z, ko]
  .let_ "rho" (.ite (.ult (.word 63#32) (v# 5)) (v# 4) (v# 3)) <|
  .note (.rem "Balanced product: r factors rho - (i + 1), then the blocks of 8; unused ones are") <|
  .note (.rem "1.") <|
  treeIR 4 ((List.range 7).map (fun i => .ite (.ult (.word (BitVec.ofNat 32 i)) (v# 2))
      (.sub64 (v# 0) (.f64 (wInt (i + 1)))) (.f64 wOne)) ++
    (List.range 5).map fun s => .ite (.ult (.word (BitVec.ofNat 32 (8 * s + 7))) (v# 3))
      (treeIR 3 ((List.range 8).map fun l => .add64 (v# 1) (.f64 (wInt (8 * s + l))))) (.f64 wOne))

theorem prodBIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (u z : Binary64)
    (ko : BitVec 32) (ρ : Env Γ) :
    (prodBIR (Γ := Γ)).evalM m pool (.cons u (.cons z (.cons ko ρ))) = prodBM m z u ko := by
  simp only [prodBIR, prodBM, absK, Exp.evalM, Env.get, treeIR_evalM, List.map_append, List.map_map,
    decide_eq_true_eq]
  congr 3
  · funext i
    simp only [Function.comp, remM, Exp.evalM, Env.get, decide_eq_true_eq]
  · funext s
    simp only [Function.comp, blkM, Exp.evalM, Env.get, decide_eq_true_eq, treeIR_evalM, List.map_map]
    rfl

theorem denPIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (z : Binary64) (ko : BitVec 32)
    (ρ : Env Γ) (nD dD : Nat) :
    (denPIR nD dD).evalM m pool (.cons z (.cons ko ρ)) = denPM m z ko nD dD := by
  simp only [denPIR, denPM, treeIR_evalM, List.map_map]
  congr 2
  funext j
  simp only [Function.comp, denIR, denM, Exp.evalM, Env.get, decide_eq_true_eq]
  by_cases hj : j = 0 <;> simp only [hj, ite_true, ite_false, Exp.evalM, Env.get]

/-- The general path, with `z` in `v# 0`. Contexts in the comments. -/
def genIR {Γ : List Ty} (W : TgWords) : Exp (.f64 :: Γ) .f64 :=
  -- [y0, z]
  .note (.rem "\nGeneral path: write z = k + 3 + t with an integer k and |t| <= 1/2, so that") <|
  .note (.rem "Gamma(z) = Gamma(3 + t) * N/D, with N and D the products of the recurrence") <|
  .note (.rem "factors.") <|
  .let_ "y0" (.sub64 (v# 0) (.f64 w25)) <|
  -- [s, y0, z]
  .let_ "s" (.add64 (v# 0) (.f64 wSH)) <|
  -- [d, s, y0, z]
  .let_ "d" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH))) <|
  -- [kw, d, s, y0, z]
  .let_ "kw" (.trunc (.bits64 (v# 1))) <|
  -- [t, kw, d, s, y0, z]
  .note (.rem "d = y0 minus an integer (exact); t = d -+ 1/2, and ko = k + 64.") <|
  .let_ "t" (.ite (.lt64 (v# 1) (.f64 wZero)) (.add64 (v# 1) (.f64 wHalf))
    (.sub64 (v# 1) (.f64 wHalf))) <|
  -- [ko, t, kw, d, s, y0, z]
  .let_ "ko" (.ite (.lt64 (v# 2) (.f64 wZero)) (.iadd (v# 1) (.word 63#32))
    (.iadd (v# 1) (.word 64#32))) <|
  -- [p, ko, t, kw, d, s, y0, z]
  .note (.rem "p = P(t), a degree-16 polynomial for Gamma(3 + t).") <|
  .let_ "p" (if W.fma then hornerFIR (v# 1) W.P else hornerIR (v# 1) W.P) <|
  -- [z', ko', p, ko, …]: the products' context
  .note (.rem "For -5 <= k <= 3 balanced products of masked factors: at most 3 in N, 5 in D.") <|
  .note (.rem "Else one product of |k| factors, in N or in D by the sign of k.") <|
  .let_ "y" (.let_ "ko" (v# 1) (.let_ "zp" (v# 8)
      (.ite (.ult (.isub (v# 1) (.word 59#32)) (.word 9#32))
      (.div64 (.mul64 (v# 2 : Exp (.f64 :: .u32 :: .f64 :: _) .f64) (numIR 3 2)) (denPIR 5 3))
      (.let_ "u" (.add64 (v# 4) (.f64 (wInt 3))) <| .let_ "prod" prodBIR <|
        .div64 (.mul64 (v# 4) (.ite (.ult (.word 63#32) (v# 3)) (v# 0) (.f64 wOne)))
          (.ite (.ult (.word 63#32) (v# 3)) (.f64 wOne) (v# 0)))))) (v# 0)

theorem genIR_evalM (m : Mode) (W : TgWords) {Γ : List Ty} (z : Binary64) (ρ : Env Γ) :
    (genIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons z ρ) = genM m W z := by
  have hP : ∀ {Γ' : List Ty} (x : Exp Γ' .f64) (ρ' : Env Γ'),
      (if W.fma then hornerFIR x W.P else hornerIR x W.P).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) ρ' =
      hornerW m W (x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ') := fun x ρ' => by
    unfold hornerW
    split_ifs
    · exact hornerFIR_evalM ..
    · exact hornerIR_evalM ..
  simp only [genIR, hP, Exp.evalM, Env.get, numIR_evalM, denPIR_evalM, prodBIR_evalM, genM, redKO, redT,
    redKW, redD, redS, redY0, decide_eq_true_eq]
  rfl

/-- The tiny path, with `z` in `v# 0`. -/
def tinyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Tiny |x|: Gamma(x) = 1/x - G + A*x + O(x^2), G close to Euler's constant.") <|
  .add64 (.div64 (.f64 wOne) (v# 0)) (.sub64 (.mul64 (.f64 wA) (v# 0)) (.f64 wG))

/-- The kernel, in the context `[ax, ux, …]`. -/
def kerIR {Γ : List Ty} (W : TgWords) : Exp (.u32 :: .u32 :: Γ) .f64 :=
  .let_ "z" (.ext (.ofBits (v# 1))) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 wSmall))) tinyIR (genIR W)

/-- The path of `x = ±2^-e`, in the context `[z, ax, ux, …]`. -/
def pow2IR {Γ : List Ty} : Exp (.f64 :: .u32 :: .u32 :: Γ) .f64 :=
  .note (.rem "x = +-2^-e, very small: 1/x nudged toward zero by the factor 1 -+ 2^-30.") <|
  .mul64 (.div64 (.f64 wOne) (v# 0))
    (.ite (.ult (v# 2) (.word 0x80000000#32)) (.f64 wDn) (.f64 wUp))

/-- `false` and `true`. -/
def fIR {Γ : List Ty} : Exp Γ .bool := .bconst false
def tIR {Γ : List Ty} : Exp Γ .bool := .bconst true

/-- `onKer`, in the context `[ax, ux, …]`. -/
def onKerIR {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .bool :=
  .ite (.ite (.ult (v# 1) (.word 0x80000000#32)) (.ult (v# 0) (.word (BitVec.ofNat 32 wXHI)))
      (.ult (v# 0) (.word (BitVec.ofNat 32 (wNeg + 1)))))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wPow2)))
      (.ite (.ult (v# 0) (.word 0x00200001#32)) fIR
        (.ite (.eq (.and (v# 0) (.word 0x7fffff#32)) (.word 0#32)) fIR
          (.ite (.eq (v# 0) (.word 0x00400000#32)) fIR tIR)))
      tIR)
    fIR

/-- `otherM`, in the context `[ax, ux, …]`. -/
def otherIR {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .f64 :=
  .note (.rem "Outside the kernel: overflow (2^200), underflow (2^-160 below -42.5), tiny") <|
  .note (.rem "powers of 2.") <|
  .ite (.ult (v# 1) (.word 0x80000000#32))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wXHI)))
      (.ite (.ult (v# 0) (.word 0x00200000#32)) (.f64 wHuge) 
        (.let_ "z" (.ext (.ofBits (v# 1))) pow2IR))
      (.f64 wHuge))
    (.ite (.ult (.word (BitVec.ofNat 32 wNeg)) (v# 0))
      (.ite (.eq (.and (.shrv (v# 0) (.and (.isub (.word 150#32) (.shr (v# 0) 23)) (.word 31#32)))
          (.word 1#32)) (.word 1#32)) (.f64 wTiny) (.f64 wMTiny))
      (.ite (.ult (v# 0) (.word 0x00200000#32)) (.f64 wNHuge)
        (.let_ "z" (.ext (.ofBits (v# 1))) pow2IR)))

/-- The binary64 to round, in the context `[ax, ux, …]`. -/
def coreIR {Γ : List Ty} (W : TgWords) : Exp (.u32 :: .u32 :: Γ) .f64 :=
  .ite onKerIR (kerIR W) otherIR

/-- `mathri_tgammaf_p0`'s rounded result, in the context `[ax, ux, …]`. -/
def coreP0IR {Γ : List Ty} (W : TgWords) : Exp (.u32 :: .u32 :: Γ) .f32 :=
  .ite onKerIR (F32.rndBIR (kerIR W)) (.rnd otherIR)

/-- `endsF` around `body`, in the context `[ux, …]`, with Annex F's flags: divide-by-zero at
`±0`, invalid at the negative integers and `-∞`. The test for a negative integer precedes `body`,
which would divide by zero there. -/
def endsIR {Γ : List Ty} (body : Exp (.u32 :: Γ) .f32) : Exp (.u32 :: Γ) .f32 :=
  .note (.rem "\nSpecial values: +-0 gives +-inf (divide-by-zero); a negative integer or -inf") <|
  .note (.rem "gives NaN") <|
  .note (.rem "(invalid); +inf gives +inf; NaN gives NaN.") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.flag .divByZero (.ofBits (.word 0#32))
        (.ite (.eq (v# 0) (.word 0#32)) (.ofBits (.word 0x7f800000#32))
          (.ofBits (.word 0xff800000#32))))
      (.ite (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (yIntIR (.and (v# 0) (.word 0x7fffffff#32)))
          fIR)
        (.flag .invalid (.ofBits (.word 0#32)) (.ofBits (.word 0x7fc00000#32)))
        body))
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32))
        (.flag .invalid (.ofBits (.word 0#32)) (.ofBits (.word 0x7fc00000#32)))
        (.ofBits (.word 0x7fc00000#32))))

/-- The MathriIR of `mathri_tgammaf_cr`. -/
def tgCRIR (W : TgWords) (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "tgammaf: ux = bits of x. Listed hard inputs first, then special values; else the") <|
  .note (.rem "binary64 kernel on z = x, rounded once to binary32.") <|
  .let_ "ux" (.bits (v# 0))
    (cpExcIR H X (endsIR (.rnd (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (coreIR W)))))

/-- The MathriIR of `mathri_tgammaf_p0`. -/
def tgP0IR (W : TgWords) : Exp [.f32] .f32 :=
  .note (.rem "tgammaf: ux = bits of x, ax = bits of |x|. Special values, then the binary64") <|
  .note (.rem "kernel.") <|
  .let_ "ux" (.bits (v# 0)) (endsIR (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (coreP0IR W)))

def tgCRFn (W : TgWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, tgCRIR W X H⟩

def tgP0Fn (W : TgWords) (name : String) : Fn1 := ⟨name, tgP0IR W⟩

/-! ## The program is the model -/

private theorem yIntIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ay : Exp Γ .u32)
    (ρ : Env Γ) : (yIntIR ay).evalM m pool ρ = yIntW (ay.evalM m pool ρ) := by
  simp only [yIntIR, yIntW, Mathri.Pow.yFracZeroIR, Mathri.Pow.yFracZero, yShift, Exp.evalM,
    Env.get]
  rfl

theorem onKerIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ux : BitVec 32)
    (ρ : Env Γ) :
    (onKerIR (Γ := Γ)).evalM m pool (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) = onKer ux := by
  have hf : ∀ {Δ : List Ty} (σ : Env Δ), (fIR (Γ := Δ)).evalM m pool σ = false := fun _ => by
    simp [fIR, Exp.evalM]
  have ht : ∀ {Δ : List Ty} (σ : Env Δ), (tIR (Γ := Δ)).evalM m pool σ = true := fun _ => by
    simp [tIR, Exp.evalM]
  simp only [onKerIR, onKer, hf, ht, Exp.evalM, Env.get, decide_eq_true_eq]

theorem kerIR_evalM (m : Mode) (W : TgWords) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (kerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) =
      kerM m W (ux &&& 0x7fffffff#32) (extM m (ofW ux)) := by
  simp only [kerIR, tinyIR, Exp.evalM, Env.get, genIR_evalM, kerM, tinyM, decide_eq_true_eq]
  rfl

theorem otherIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ux : BitVec 32)
    (ρ : Env Γ) :
    (otherIR (Γ := Γ)).evalM m pool (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) = otherM m ux := by
  simp only [otherIR, pow2IR, Exp.evalM, Env.get, otherM, pow2M, negTinyM, yShift,
    decide_eq_true_eq]
  rfl

theorem coreIR_evalM (m : Mode) (W : TgWords) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (coreIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) =
      coreM m W ux := by
  simp only [coreIR, Exp.evalM, onKerIR_evalM, kerIR_evalM, otherIR_evalM, coreM]

theorem endsIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (body : Exp (.u32 :: Γ) .f32)
    (ux : BitVec 32) (ρ : Env Γ) :
    (endsIR body).evalM m pool (.cons ux ρ) = endsF ux (body.evalM m pool (.cons ux ρ)) := by
  have hf : ∀ {Δ : List Ty} (σ : Env Δ), (fIR (Γ := Δ)).evalM m pool σ = false := fun _ => by
    simp [fIR, Exp.evalM]
  simp only [endsIR, Exp.evalM, Env.get, yIntIR_evalM, endsF, negInt, hf, decide_eq_true_eq,
    ite_self]
  rfl

/-- **`mathri_tgammaf_cr` in the mode `m` is the model.** -/
theorem tgCRFn_runM (m : Mode) (W : TgWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (tgCRFn W X H name).runM m x = tgCRF m W X x := by
  change (tgCRIR W X H).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = _
  unfold tgCRIR tgCRF
  simp only [Exp.evalM, Env.get, cpExcIR_evalM m hok, endsIR_evalM, coreIR_evalM]
  rfl

/-- **`mathri_tgammaf_p0` in the mode `m` is the model.** -/
theorem tgP0Fn_runM (m : Mode) (W : TgWords) (name : String) (x : Binary32) :
    (tgP0Fn W name).runM m x = tgP0F m W x := by
  change (tgP0IR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = _
  unfold tgP0IR tgP0F coreP0IR
  simp only [Exp.evalM, Env.get, endsIR_evalM, onKerIR_evalM, kerIR_evalM, otherIR_evalM,
    F32.rndBIR_evalM]
  rfl

end Mathri.Tgamma
