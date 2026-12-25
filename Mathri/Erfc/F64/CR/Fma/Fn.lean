/-
The binary64 `erfc_cr` with FMA as a MathriIR program (`ecfcFIR`), the FMA variant of
`Mathri.Erfc.ecfcIR`: the paths for `|x| < 7/16`-ish (`ctIR`) and the accurate path are those of
`ecfcIR`; the small path `csIRF` (`2^-30 ≤ |x|`, on the FMA kernel of `erf`) and the fast path
`cfIRF` (`7/16 ≤ x < 26.5`) computes `cfBigFM` (`Mathri.Erfc.cfBigFM`):

    Xh = x·x, Xl = fma(x, x, -Xh)           (no split of `x`)
    sh = fma(Xh, INV, SH)
    t1 = fma(kf, L1, -Xh), a = fma(kf, L2, -Xl), wl = fma(zh², P(zh), a)
    the cell: `hddF` and the tail `fma(z, Q(z), c1l)`
    S = th·Q1, E = fma(th, Q1, -S), L = E + (th·Q2 + tl·(Q1 + Q2))
    p = S·t1, pe = fma(S, t1, -p), H = S + p, Lo = d + ((e + L) + (pe + f))
-/
module

public import Mathri.Erfc.F64.CR.Fn
public import Mathri.Erfc.F64.CR.Fma.FastOut
public import Mathri.Erf.F64.Fma.IR
public import Mathri.Erf.F64.CR.Fma.Fn
public import Mathri.Erfc.F64.CR.Fma.SmallZiv
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (e64KerMF e64KerIRF e64KerIRF_evalM e64IdxIR erfTab zivLb zivUb ecrE wTiny64
  wSmall64 wBig64
  hornerFTIR hornerFTIR_evalM hddFIR hddFIR_evalM)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erfc.F64.CR.SmallData (zEc Kc)
open Mathri.Exp10m1 (hornerFIR hornerFIR_evalM hornerFM)

section
variable {Γ : List Ty}

/-- The cell with FMA, in the context `[ax, …]`. -/
def c64CellIRF (W : C64Words) : Exp (.u64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "erfcx(a) = Ph + Pl on the cell of a = |x|: i = (ax >> 48) - 0x3fdc (16 cells a binade\nfrom 7/16), z = a - center, a pair c0 + c1*z + z^2*Q_i(z), with FMA.") <|
  .let_ "i" (.trunc (.isub (.shr (v# 0) 48) (.word 0x3fdc#64))) <|
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.ofBits64 (.table "" W.C (v# 0)))) <|
  .let_ "c0h" (.ofBits64 (.table "" (W.T.getD 0 []) (v# 1))) <|
  .let_ "c0l" (.ofBits64 (.table "" (W.T.getD 1 []) (v# 2))) <|
  .let_ "c1h" (.ofBits64 (.table "" (W.T.getD 2 []) (v# 3))) <|
  .let_ "z" (v# 3) <|
  .let_ "r" (.fma64 (v# 0) (hornerFTIR (v# 0) (v# 5) (W.T.drop 4))
    (.ofBits64 (.table "" (W.T.getD 3 []) (v# 5)))) <|
  hddFIR

theorem c64CellIRF_evalM (m : Mode) (pool : Nat → Binary32) (W : C64Words) (ax : BitVec 64)
    (ρ : Env Γ) :
    (c64CellIRF W).evalM m pool (.cons ax ρ) =
      ((c64CellMF m W ax).1, (c64CellMF m W ax).2, ()) := by
  simp only [c64CellIRF, Exp.evalM, Env.get, hornerFTIR_evalM, hddFIR_evalM]
  rfl

/-- `2^-30 ≤ |x|`, `x < 7/16` or `-95/16 < x < 0`, in the context `[ax, ux, x]`, with FMA. -/
def csIRF (B : Exp [.f64] .f64) : Exp [.u64, .u64, .f64] .f64 :=
  csPre (e64KerIRF Erf.F64.Data.words) (csZiv B)

/-- The context of the big path with FMA after its prefix `cfPreF`: `[Lo, f, d, e, H, p, L, E, S,
Q2, Q1, Pl, Ph, tl, th, j, wl, zh, a, t1, n, kf, sh, Xl, Xh, ax, ux, x]`. -/
abbrev cfCtxF : List Ty := List.replicate 15 .f64 ++ [.u32] ++ List.replicate 4 .f64 ++ [.u64] ++
  List.replicate 4 .f64 ++ [.u64, .u64, .f64]

/-- The big path's prefix with FMA on the cells `W`, in the context `[ax, ux, x]` (`cfBigFM`),
then the tail `T`. `erfc_cr` and `erfc_in` (`Mathri.Erfc.cfInIRF`) share it. -/
def cfPreF {τ : Ty} (W : C64Words) (T : Exp cfCtxF τ) : Exp [.u64, .u64, .f64] τ :=
  -- Xh: [Xh, ax, ux, x]; Xl: [Xl, Xh, …]; sh: [sh, Xl, Xh, …]; kf: [kf, sh, …]
  .note (.rem "erfc(x) = exp(-x^2)*erfcx(x) for 7/16 <= x < 26.5.\nx^2 = Xh + Xl, exactly with an FMA.") <|
  .let_ "Xh" (.mul64 (v# 2) (v# 2)) <|
  .let_ "Xl" (.fma64 (v# 3) (v# 3) (.neg64 (v# 0))) <|
  .note (.rem "\nReduction: n ~ 256*x^2/ln 2 is in the low bits of sh, kf = n/512,\nt1 + a = n*ln 2/256 - x^2 with ln 2 in two parts, and wl with zh = t1 + a:\nexp(zh) - 1 = t1 + wl.") <|
  .let_ "sh" (.fma64 (v# 1) (.f64 wInv) (.f64 wSH)) <|
  .let_ "kf" (.sub64 (v# 0) (.f64 wSH)) <|
  -- n: [n, kf, sh, Xl, Xh, …]; t1: [t1, n, …]; a: [a, t1, n, …]
  .let_ "n" (.and (.bits64 (v# 1)) (.word 0x7ffffffffffff#64)) <|
  .let_ "t1" (.fma64 (v# 1) (.f64 wL1) (.neg64 (v# 4))) <|
  .let_ "a" (.fma64 (v# 2) (.f64 wL2) (.neg64 (v# 4))) <|
  -- zh: [zh, a, …]; wl: [wl, zh, a, t1, n, …]
  .let_ "zh" (.add64 (v# 1) (v# 0)) <|
  .let_ "wl" (.fma64 (.mul64 (v# 0) (v# 0)) (hornerFIR (v# 0) expCs6) (v# 1)) <|
  -- j: [j, wl, …]; th: [th, j, …]; tl: [tl, th, j, wl, zh, a, t1, n, kf, sh, Xl, Xh, ax, ux, x]
  .note (.rem "\nTable: th + tl = 2^(-j/256), j = n mod 256.") <|
  .let_ "j" (.trunc (.and (v# 4) (.word 255#64))) <|
  .let_ "th" (.ofBits64 (.table "" W.H (v# 0))) <|
  .let_ "tl" (.ofBits64 (.table "" W.L (v# 1))) <|
  -- [Pl, Ph, tl, th, …]
  .unpack (names := ["Ph", "Pl"]) (.let_ "ax" (v# 12) (c64CellIRF W)) <|
  -- Q1: [Q1, Pl, Ph, …]; Q2: [Q2, Q1, Pl, Ph, tl, th, …]
  .note (.rem "\nQ1 + Q2 = Ph + Pl (renormalized), then (th + tl)*(Q1 + Q2) as S + L.") <|
  .let_ "Q1" (.add64 (v# 1) (v# 0)) <|
  .let_ "Q2" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- S: [S, Q2, Q1, Pl, Ph, tl, th, …]; E: [E, S, …]
  .let_ "S" (.mul64 (v# 5) (v# 1)) <|
  .let_ "E" (.fma64 (v# 6) (v# 2) (.neg64 (v# 0))) <|
  -- L: [L, E, S, Q2, Q1, Pl, Ph, tl, th, j, wl, zh, a, t1, n, kf, sh, Xl, Xh, ax, ux, x]
  .let_ "L" (.add64 (v# 0) (.add64 (.mul64 (v# 7) (v# 2)) (.mul64 (v# 6) (.add64 (v# 3)
    (v# 2))))) <|
  -- p: [p, L, E, S, …]; H: [H, p, …]; e: [e, H, p, …]; d: [d, e, …]; f: [f, d, …];
  -- Lo: [Lo, f, …]
  .note (.rem "\nMultiply by 1 + t1 + wl: H = S + S*t1 (p = S*t1 rounded), Lo collects the errors\nand the small terms, so exp(-x^2)*erfcx(x) = 2^-K*(H + Lo), K = n >> 8.") <|
  .let_ "p" (.mul64 (v# 2) (v# 13)) <|
  .let_ "H" (.add64 (v# 3) (v# 0)) <|
  .let_ "e" (.add64 (.sub64 (v# 4) (v# 0)) (v# 1)) <|
  .let_ "d" (.mul64 (v# 5) (v# 13)) <|
  .let_ "f" (.mul64 (v# 4) (.add64 (v# 17) (v# 14))) <|
  .let_ "Lo" (.add64 (v# 1) (.add64 (.add64 (v# 2) (v# 5))
    (.add64 (.fma64 (v# 7) (v# 18) (.neg64 (v# 4))) (v# 0)))) <|
  T

/-- Ziv's test of `erfc_cr` on the big path with FMA, after `cfPreF`, with the bounds `zE`. -/
def cfZivF (B : Exp [.f64] .f64) (zE : List (BitVec 64)) : Exp cfCtxF .f64 :=
  -- eb: [eb, Lo, f, d, e, H, p, L, E, S, Q2, Q1, Pl, Ph, tl, th, j, wl, zh, a, t1, n (21), …, ax
  -- (25)]
  .note (.rem "\nZiv's test: eb = H * (bound of the cell). If H + (Lo - eb) and H + (Lo + eb) round\nto the same number, scale it by 2^-K (as 2^(600-K), then 2^-600); else accurate path.") <|
  .let_ "eb" (.mul64 (v# 4) (.ofBits64 (.table "" zE (.trunc (.isub (.shr (v# 25) 48) (.word 0x3fdc#64))))))
    <|
  -- lb: [lb, eb, Lo, …]; ub: [ub, lb, eb, Lo, f, d, e, H, …, n (23), …, x (30)]
  .let_ "lb" (.add64 (v# 5) (.sub64 (v# 1) (v# 0))) <|
  .let_ "ub" (.add64 (v# 6) (.add64 (v# 2) (v# 1))) <|
  .ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1)))
    (.mul64 (.mul64 (v# 1) (.ofBits64 (.shl (.isub (.word 1623#64) (.shr (v# 23) 8)) 52))) (.f64
      wM600))
    (eacCallG B (v# 30))

/-- `7/16 ≤ x < 26.5`, in the context `[ax, ux, x]`, with FMA. -/
def cfIRF (B : Exp [.f64] .f64) (W : C64Words) (zE : List (BitVec 64)) :
    Exp [.u64, .u64, .f64] .f64 :=
  cfPreF W (cfZivF B zE)

end

/-- The program, on the accurate path `B`. -/
def ecfcFG (B : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  ecfcGG B (ctIR B) (csIRF B) (cfIRF B F64.CR.FastData.words F64.CR.FastData.zE)

/-- The program. -/
def ecfcFIR : Exp [.f64] .f64 := ecfcFG eacBody

/-- `mathri_erfc_cr` with FMA. -/
def ecfcFFn : Fn1D := ⟨"mathri_erfc_cr", ecfcFIR⟩

/-! ## The models -/

/-- `2^-30 ≤ |x|`, `x < 7/16` or `-95/16 < x < 0`, with FMA. -/
noncomputable def csZF (acc : Binary64 → Binary64) (m : Mode) (x : Binary64) : Binary64 :=
  let T := c64SmallMF m Erf.F64.Data.words x
  if bits64 (zivUb m T.1 T.2 (csE m x)) = bits64 (zivLb m T.1 T.2 (csE m x)) then
    zivLb m T.1 T.2 (csE m x)
  else acc x

/-- `7/16 ≤ x < 26.5`, with FMA. -/
noncomputable def cfZF (acc : Binary64 → Binary64) (m : Mode) (x : Binary64) : Binary64 :=
  let B := cfBigFM m F64.CR.FastData.words x (axw x)
  let e := cfEb m B.2.1 (axw x)
  if bits64 (zivUb m B.2.1 B.2.2 e) = bits64 (zivLb m B.2.1 B.2.2 e) then
    c64Scale m (B.1 >>> 8) (zivLb m B.2.1 B.2.2 e)
  else acc x

/-- The program in the mode `m`, on the accurate path `acc`. -/
noncomputable def ecfcFMG (acc : Binary64 → Binary64) (m : Mode) (x : Binary64) : Binary64 :=
  ecfcMGG csZF cfZF acc m x

/-- The program in the mode `m`. -/
noncomputable def ecfcFM (m : Mode) : Binary64 → Binary64 := ecfcFMG (eacAccR m) m

/-! ## The program computes the model -/

section
variable (m : Mode) (pool : Nat → Binary32)

theorem csIRF_evalM (B : Exp [.f64] .f64) (x : Binary64) :
    (csIRF B).evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      csZF (fun y => B.evalM m pool (.cons y .nil)) m x := by
  unfold csIRF
  rw [csPre_evalM m pool _ _ _ x (e64KerIRF_evalM m pool _ x)]
  unfold csZiv csZF c64SmallMF csE ecrE csEnv c64SmallP eacCallG zivLb zivUb
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- The environment of the big path's tail after `cfPreF`, on the cells `W`. -/
noncomputable def cfEnvF (m : Mode) (W : C64Words) (x : Binary64) : Env cfCtxF :=
  let Xh := mul64M m x x
  let Xl := fma64M m x x (-Xh)
  let sh := fma64M m Xh (f64w wInv) (f64w wSH)
  let kf := sub64M m sh (f64w wSH)
  let n := bits64 sh &&& 0x7ffffffffffff#64
  let t1 := fma64M m kf (f64w wL1) (-Xh)
  let a := fma64M m kf (f64w wL2) (-Xl)
  let zh := add64M m t1 a
  let wl := fma64M m (mul64M m zh zh) (hornerFM m zh expCs6) a
  let j := (n &&& 255#64).setWidth 32
  let th := f64w (erfTab W.H j)
  let tl := f64w (erfTab W.L j)
  let P := c64CellMF m W (axw x)
  let Q1 := add64M m P.1 P.2
  let Q2 := add64M m (sub64M m P.1 Q1) P.2
  let S := mul64M m th Q1
  let E := fma64M m th Q1 (-S)
  let L := add64M m E (add64M m (mul64M m th Q2) (mul64M m tl (add64M m Q1 Q2)))
  let p := mul64M m S t1
  let H := add64M m S p
  let e := add64M m (sub64M m S H) p
  let d := mul64M m S wl
  let f := mul64M m L (add64M m t1 wl)
  let Lo := add64M m d (add64M m (add64M m e L) (add64M m (fma64M m S t1 (-p)) f))
  .cons Lo <| .cons f <| .cons d <| .cons e <| .cons H <| .cons p <| .cons L <| .cons E <|
  .cons S <| .cons Q2 <| .cons Q1 <| .cons P.2 <| .cons P.1 <| .cons tl <| .cons th <| .cons j <|
  .cons wl <| .cons zh <| .cons a <| .cons t1 <| .cons n <| .cons kf <| .cons sh <| .cons Xl <|
  .cons Xh <| .cons (axw x) <| .cons (bits64 x) <| .cons x .nil

/-- The prefix of the big path with FMA. -/
theorem cfPreF_evalM {τ : Ty} (W : C64Words) (T : Exp cfCtxF τ) (x : Binary64) :
    (cfPreF W T).evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      T.evalM m pool (cfEnvF m W x) := by
  unfold cfPreF cfEnvF
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, c64CellIRF_evalM, hornerFIR_evalM]
  rfl

theorem cfIRF_evalM (B : Exp [.f64] .f64) (x : Binary64) :
    (cfIRF B F64.CR.FastData.words F64.CR.FastData.zE).evalM m pool
        (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      cfZF (fun y => B.evalM m pool (.cons y .nil)) m x := by
  unfold cfIRF
  rw [cfPreF_evalM]
  unfold cfZivF cfZF cfBigFM cfMulF cfNorm cfCombF cfWlF cfAF cfT1F cfKfF cfShF cfSqF c64J cfEb
    c64Scale c64Idx cfEnvF eacCallG zivLb zivUb
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem ecfcFG_evalM (B : Exp [.f64] .f64) (x : Binary64) :
    (ecfcFG B).evalM m pool (.cons x .nil) = ecfcFMG (fun y => B.evalM m pool (.cons y .nil)) m x :=
  ecfcGG_evalM m pool B (csIRF_evalM m pool B) (cfIRF_evalM m pool B) x

theorem ecfcFFn_runM (x : Binary64) : ecfcFFn.runM m x = ecfcFM m x := by
  unfold Fn1D.runM ecfcFFn ecfcFIR
  rw [ecfcFG_evalM]
  rfl

/-! ## Where a run can fail -/

private theorem kerF_nf : (e64KerIRF (Γ := []) Erf.F64.Data.words).hasFail = false := by rfl

private theorem cellF_nf {Γ : List Ty} : (c64CellIRF (Γ := Γ) F64.CR.FastData.words).hasFail =
    false
  := by
  rfl

private theorem hornerF_nf {Γ : List Ty} :
    (hornerFIR (v# 0 : Exp (.f64 :: Γ) .f64) expCs6).hasFail = false := by
  simp only [hornerFIR, expCs6, Exp.hasFail, Bool.or_false]

theorem csIRF_fails (B : Exp [.f64] .f64) (x : Binary64)
    (h : (csIRF B).failsP pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = true) :
    B.failsP pool (.cons x .nil) = true := by
  unfold csIRF csPre csZiv eacCallG at h
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, Bool.false_or,
    Exp.failsP_of_hasFail pool _ kerF_nf, Exp.failsP_of_hasFail pool _ idx_nf] at h
  split_ifs at h <;> first | exact h | simp at h

theorem cfIRF_fails (B : Exp [.f64] .f64) (x : Binary64)
    (h : (cfIRF B F64.CR.FastData.words F64.CR.FastData.zE).failsP pool
      (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = true) :
    B.failsP pool (.cons x .nil) = true := by
  unfold cfIRF cfPreF cfZivF eacCallG at h
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, Bool.false_or,
    Bool.or_false, Exp.failsP_of_hasFail pool _ cellF_nf,
    Exp.failsP_of_hasFail pool _ hornerF_nf] at h
  split_ifs at h
  exact h


/-- Where the program can fail: on the domain of the accurate path, when the accurate path fails. -/
theorem ecfcFG_fails (B : Exp [.f64] .f64) (x : Binary64)
    (h : (ecfcFG B).failsP pool (.cons x .nil) = true) :
    (axw x).toNat < 0x7ff0000000000000 ∧ ¬ (axw x).toNat < crW55 ∧
      EacDom (ExecFloat.Binary.toNatBits x) ∧ B.failsP pool (.cons x .nil) = true :=
  ecfcGG_fails pool B x (csIRF_fails pool B x) (cfIRF_fails pool B x) h

end

end Mathri.Erfc
