/-
The binary64 `erf_cr` as a MathriIR program, and what it computes in the rounding mode `m`
(`ecrIR_evalM`). On `x`, `ax` the word of `|x|`:

    x = ±0:              x
    0 < |x| < 2^-30:     the accurate path, raising underflow when its result is subnormal
    2^-30 ≤ |x| < 95/16: the kernel of `erf_p0` gives `(s, l)`, then Ziv's test: `s + (l - e)` and
                         `s + (l + e)` rounded in `m`, `e` from a table on the cells (`zE`) or
                         `|x|·Ks` on the small path; their common value, or the accurate path
    95/16 ≤ |x|:         `±1 ∓ 2^-60` rounded in `m` (`erf` is within `2^-54` of `±1`)
    ±∞ → ±1, NaN → NaN

The accurate path is the cold C function `erf_accurate`: the cell `n` of the 54-bit grid holding
`|erf x|` from the straight-line word programs `gSmall` and `gCell` (`Mathri.Erf.eaN`), `fail` when
they cannot decide (`n = 0`), else the word of `erf x` rounded in `m` (`Mathri.Erf.eaOutW`: the
mode read from two probes).
-/
module

public import Mathri.Erf.F64.CR.FastData
public import Mathri.Erf.F64.CR.AccData
public import Mathri.Erf.F64.CR.LinCell
public import Mathri.Erf.F64.CR.LinSmall
public import Mathri.Erf.F64.CR.Out
public import Mathri.Erf.F64.CR.Ziv
public import Mathri.Erf.F64.Fn
public import Mathri.IR.LinMode
public import Mathri.IR.Mode64
public import Mathri.Erf.F64.P0.Spec
import Mathri.Erf.F64.CR.AccCert
import Mathri.Erf.F64.CR.FastCert
import Mathri.IR.LinLimb
import Mathri.IR.LinNoFail
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
open Mathri.Erf.F64.CR (FastData.zE FastData.Ks AccData.C AccData.D)

/-! ## The accurate path -/

/-- The small path on the input word `inp 0`. -/
def gSmallX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gSmall AccData.C x

/-- The cells on the input word `inp 0`. -/
def gCellX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gCell (eaTab AccData.D) x

/-- The small path as MathriIR, on the word on top of the context. -/
def eaSmallIR (Γ : List Ty) : Exp Γ .u64 := Lin.compile (fun _ e => e) Γ (gSmallX 0).1 (gSmallX 0).2

/-- The cells as MathriIR, on the word on top of the context. -/
def eaCellIR (Γ : List Ty) : Exp Γ .u64 := Lin.compile (fun _ e => e) Γ (gCellX 0).1 (gCellX 0).2

/-- The output, in the context `[n, ux, …]`. -/
def eaOutIR {Γ : List Ty} : Exp (.u64 :: .u64 :: Γ) .f64 :=
  -- sg: [sg, n, ux, …]
  .note (.rem
      "\nOutput: n is the cell of |erf x| on the grid of 54-bit numbers, its low bit the \
          half.\nThe rounding mode is read from two probes, y + t and y - t with y = +-1, |t| = \
          2^-60.") <|
  .let_ "sg" (.and (v# 1) (.word 0x8000000000000000#64)) <|
  -- y = ±1: [y, sg, n, …]; t = ±2^-60: [t, y, sg, n, …]
  .let_ "y" (.ofBits64 (.or (v# 0) (.word 0x3ff0000000000000#64))) <|
  .let_ "t" (.ofBits64 (.or (v# 1) (.word 0x3c30000000000000#64))) <|
  -- up: [up, t, y, sg, n, …]; dn: [dn, up, t, y, sg, n, …]
  .let_ "up" (.isub (.bits64 (.add64 (v# 1) (v# 0))) (.bits64 (v# 1))) <|
  .let_ "dn" (.isub (.bits64 (v# 2)) (.bits64 (.sub64 (v# 2) (v# 1)))) <|
  .note (.rem
      "n >> 1 is the truncated result; add 1 if the mode rounds away from zero, or the half \
          bit\nto nearest") <|
  .ofBits64 (.iadd (.iadd (.shr (v# 5) 1)
    (.iadd (v# 1) (.and (.isub (.isub (.word 1#64) (v# 1)) (v# 0)) (v# 5)))) (v# 4))

/-- The body of `erf_accurate`, on `x`. -/
def eaAccBody : Exp [.f64] .f64 :=
  -- [ux, x], then [n, ux, x]
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "n" (.ite
        (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word (BitVec.ofNat 64 wSmall64)))
    (eaSmallIR _) (eaCellIR _)) <|
  .ite (.eq (v# 0) (.word 0#64)) (.fail (.tcons (v# 2) .tnil)) eaOutIR

set_option compiler.extract_closed false in
/-- The accurate path, of body `B`, as the cold C function `erf_accurate`. -/
def accCallG {Γ : List Ty} (B : Exp [.f64] .f64) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) "erf_accurate" .cold B (.tcons x .tnil)

/-! ## The program -/

/-- The program, on the kernel `K` (in the context `[ax, ux, x]`), the accurate path `B` and the
bounds `zE`, `Ks` of Ziv's test. -/
def ecrG (K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (B : Exp [.f64] .f64)
    (zE : List (BitVec 64)) (Ks : ℕ) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "Correctly rounded erf(x). ux: the word of x; ax: the word of |x|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wBig64)))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
        -- [r, ax, ux, x]: underflow on a subnormal r (`erf x` is never exact there)
        (.note (.rem
            "\nTiny |x|: +-0 as they are, else the accurate path, which raises underflow \
                when\nits result is subnormal") <|
         .ite (.eq (v# 0) (.word 0#64)) (v# 2)
          (.let_ "r" (accCallG B (v# 2)) (.flag .underflow (v# 0) (v# 0))))
        -- Ziv's test: [l, s, ax, ux, x]; ek: [ek, l, s, …]; ec: [ec, ek, l, s, …];
        -- e: [e, ec, ek, l, s, ax, ux, x]
        (.note (.rem "\nThe fast kernel gives erf x as s + l") <|
         .unpack (names := ["s", "l"]) K <|
          .note (.rem
              "\nZiv's test: e bounds the error of s + l; |x|*Ks on the small path, else from a \
                  table\non the cell of x") <|
          .let_ "ek" (.mul64 (.ofBits64 (v# 2)) (.f64 Ks)) <|
          .let_ "ec" (.let_ "ax" (v# 3) (.ofBits64 (.table "" zE e64IdxIR))) <|
          .let_ "e" (.ite (.ult (v# 4) (.word (BitVec.ofNat 64 wSmall64))) (v# 1) (v# 0)) <|
          -- lb: [lb, e, …]; ub: [ub, lb, e, ec, ek, l, s, ax, ux, x]
          .note (.rem
              "The result is certain if s + (l - e) and s + (l + e) round to the same \
                  number;\nelse the accurate path") <|
          .let_ "lb" (.add64 (v# 4) (.sub64 (v# 3) (v# 0))) <|
          .let_ "ub" (.add64 (v# 5) (.add64 (v# 4) (v# 1))) <|
          .ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1))) (v# 1) (accCallG B (v# 9))))
      -- ±1 ∓ 2^-60: [sg, ax, ux, x]
      (.note (.rem
          "\n|x| >= 95/16: erf x = +-1 up to less than half an ulp, so +-(1 - 2^-60) rounds \
              right") <|
       .let_ "sg" (.and (v# 1) (.word 0x8000000000000000#64))
        (.sub64 (.ofBits64 (.or (v# 0) (.word 0x3ff0000000000000#64)))
          (.ofBits64 (.or (v# 0) (.word 0x3c30000000000000#64))))))
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 eOne64) (.f64 eMOne64))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- The program. -/
def ecrIR : Exp [.f64] .f64 := ecrG (e64KerIR F64.Data.words) eaAccBody FastData.zE FastData.Ks

/-- `mathri_erf_cr`. -/
def ecrFn : Fn1D := ⟨"mathri_erf_cr", ecrIR⟩

/-! ## The models -/

/-- The accurate path in the mode `m`: the default value of `fail` when the cell is undecided. -/
noncomputable def eaAccM (m : Mode) (x : Binary64) : Binary64 :=
  if ow (eaN AccData.D (bits64 x).toNat) = 0#64 then Ty.dflt (t := .f64)
  else ExecFloat.Binary.ofNatBits
    (eaOutW m (bits64 x &&& 0x8000000000000000#64) (ow (eaN AccData.D (bits64 x).toNat))).toNat

/-- What the accurate path computes. -/
noncomputable def eaAccR (m : Mode) (x : Binary64) : Binary64 :=
  eaAccBody.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- The bound `e` of Ziv's test. -/
noncomputable def ecrE (zE : List (BitVec 64)) (Ks : ℕ) (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall64 then
    mul64M m (ExecFloat.Binary.ofNatBits (bits64 x &&& 0x7fffffffffffffff#64).toNat) (f64w Ks)
  else ExecFloat.Binary.ofNatBits (zE.getD
    ((e64Idx (bits64 x &&& 0x7fffffffffffffff#64)).toNat % zE.length) 0).toNat

/-- The program in the mode `m`, on the kernel `kp`, the accurate path `acc` and the bounds. -/
noncomputable def ecrMG (kp : Binary64 → Binary64 × Binary64) (acc : Binary64 → Binary64)
    (zE : List (BitVec 64)) (Ks : ℕ) (m : Mode) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax.toNat < wBig64 then
      if ax.toNat < wTiny64 then (if ax = 0#64 then x else acc x)
      else if bits64 (zivUb m (kp x).1 (kp x).2 (ecrE zE Ks m x)) =
          bits64 (zivLb m (kp x).1 (kp x).2 (ecrE zE Ks m x)) then
        zivLb m (kp x).1 (kp x).2 (ecrE zE Ks m x)
      else acc x
    else sub64M m (ExecFloat.Binary.ofNatBits ((ux &&& 0x8000000000000000#64) |||
        0x3ff0000000000000#64).toNat)
      (ExecFloat.Binary.ofNatBits ((ux &&& 0x8000000000000000#64) ||| 0x3c30000000000000#64).toNat)
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w eOne64 else f64w eMOne64)
  else f64w eNaN64

/-- The program in the mode `m`. -/
noncomputable def ecrM (m : Mode) : Binary64 → Binary64 :=
  ecrMG (e64KerM m F64.Data.words) (eaAccR m) FastData.zE FastData.Ks m

/-! ## The programs compute the models -/

section
variable (m : Mode) (pool : Nat → Binary32)

private theorem hor_ok : Log2.l64HorOK AccData.C = true := by
  have h := F64.CR.AccCert.small_ok
  unfold EASmallOK at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2

private theorem cells_len : ∀ i, 1 ≤ i → i ≤ 94 → (AccData.D.A.getD i []).length = 19 := by
  intro i h1 h2
  have h := F64.CR.AccCert.layout
  rw [List.all_eq_true] at h
  have hi := h.2 i (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hi
  have hl : i < F64.CR.AccData.cells.length := by rw [h.1]; omega
  have e : AccData.D.A.getD i [] = (F64.CR.AccData.cells.getD i ⟨0, [], 1, 1, 1⟩).A := by
    simp only [AccData.D, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
    rfl
  rw [e]
  rcases hi.2 with h0 | h19
  · omega
  · exact h19

/-- The small path's word program computes `eaSmall`. -/
theorem eaSmallIR_evalM {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W)
    (hs : W.toNat % 2 ^ 63 < 0x3fb0000000000000) :
    (eaSmallIR Γ).evalM m pool ρ = ow (eaSmall AccData.C W.toNat) := by
  have hS : Spec ρ gSmallX (fun vs => vs = [])
      (fun o vs => Has vs o (ow (eaSmall AccData.C W.toNat))) := by
    unfold gSmallX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 _ hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq (by
      rw [ow_toNat W.isLt]))⟩
    exact Spec.last (gSmall_spec ρ hor_ok F64.CR.FastCert.small_lin W.isLt hs)
      (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold eaSmallIR
  rw [Exp.evalM_of_noRnd _ _ _ (compile_noRnd _ (fun _ _ h => h) _ _ _)]
  generalize hG : gSmallX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = ow (eaSmall AccData.C W.toNat))
    fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

/-- The cells' word program computes `eaCell`. -/
theorem eaCellIR_evalM {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W)
    (h1 : 0x3fb0000000000000 ≤ W.toNat % 2 ^ 63) (h2 : W.toNat % 2 ^ 63 < 0x4017c00000000000) :
    (eaCellIR Γ).evalM m pool ρ = ow (eaCell AccData.D W.toNat) := by
  have hS : Spec ρ gCellX (fun vs => vs = [])
      (fun o vs => Has vs o (ow (eaCell AccData.D W.toNat))) := by
    unfold gCellX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 _ hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq (by
      rw [ow_toNat W.isLt]))⟩
    exact Spec.last (gCell_spec ρ cells_len W.isLt h1 h2)
      (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  unfold eaCellIR
  rw [Exp.evalM_of_noRnd _ _ _ (compile_noRnd _ (fun _ _ h => h) _ _ _)]
  generalize hG : gCellX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = ow (eaCell AccData.D W.toNat))
    fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

theorem eaOutIR_evalM {Γ : List Ty} (n ux : BitVec 64) (ρ : Env Γ) :
    (eaOutIR (Γ := Γ)).evalM m pool (.cons n (.cons ux ρ)) =
      ExecFloat.Binary.ofNatBits (eaOutW m (ux &&& 0x8000000000000000#64) n).toNat := by
  simp only [eaOutIR, Exp.evalM, Env.get]
  rfl

private theorem accBody_shape (S Cc : Exp [.u64, .f64] .u64) (O : Exp [.u64, .u64, .f64] .f64)
    (x : Binary64) :
    (Exp.let_ "ux" (.bits64 (v# 0)) <|
      .let_ "n" (.ite
        (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word (BitVec.ofNat 64 wSmall64)))
        S Cc) <|
      .ite (.eq (v# 0) (.word 0#64)) (.fail (.tcons (v# 2) .tnil)) O).evalM m pool (.cons x .nil) =
    (let n := if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall64 then
        S.evalM m pool (.cons (bits64 x) (.cons x .nil))
      else Cc.evalM m pool (.cons (bits64 x) (.cons x .nil))
    if n = 0#64 then Ty.dflt (t := .f64) else O.evalM m pool (.cons n (.cons (bits64 x) (.cons x .nil)))) := by
  simp only [Exp.evalM, Env.get, decide_eq_true_eq,
    show (BitVec.ofNat 64 wSmall64).toNat = wSmall64 from rfl]

/-- The cell word, below `95/16`. -/
theorem n_evalM (x : Binary64) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    (if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall64 then
        (eaSmallIR [.u64, .f64]).evalM m pool (.cons (bits64 x) (.cons x .nil))
      else (eaCellIR [.u64, .f64]).evalM m pool (.cons (bits64 x) (.cons x .nil))) =
      ow (eaN AccData.D (bits64 x).toNat) := by
  have hW : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  unfold eaN
  rw [hax]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wSmall64
  · rw [ite_eq_left hs, eaSmallIR_evalM m pool _ (word_cons_zero _ _) (by rw [hW]; exact hs),
      ite_eq_left (show eaIsSmall (bits64 x).toNat by rw [hW]; exact hs)]
    rfl
  · rw [ite_eq_right hs, eaCellIR_evalM m pool _ (word_cons_zero _ _)
      (by rw [hW]; unfold wSmall64 at hs; omega) (by rw [hW]; exact h),
      ite_eq_right (show ¬ eaIsSmall (bits64 x).toNat by rw [hW]; exact hs)]

/-- The accurate path computes `eaAccM`, below `95/16`. -/
theorem eaAccBody_evalM (x : Binary64) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    eaAccBody.evalM m pool (.cons x .nil) = eaAccM m x := by
  unfold eaAccBody
  rw [accBody_shape]
  dsimp only
  rw [n_evalM m pool x h, eaOutIR_evalM]
  rfl

private theorem accBody_fails (S Cc : Exp [.u64, .f64] .u64) (O : Exp [.u64, .u64, .f64] .f64)
    (hS : S.hasFail = false) (hC : Cc.hasFail = false) (hO : O.hasFail = false) (x : Binary64) :
    (Exp.let_ "ux" (.bits64 (v# 0)) <|
      .let_ "n" (.ite
        (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word (BitVec.ofNat 64 wSmall64)))
        S Cc) <|
      .ite (.eq (v# 0) (.word 0#64)) (.fail (.tcons (v# 2) .tnil)) O).failsP pool (.cons x .nil) =
    decide ((if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wSmall64 then
        S.evalP pool (.cons (bits64 x) (.cons x .nil))
      else Cc.evalP pool (.cons (bits64 x) (.cons x .nil))) = 0#64) := by
  simp only [Exp.failsP, Exp.evalP, Env.get, decide_eq_true_eq, Exp.failsP_of_hasFail pool _ hS,
    Exp.failsP_of_hasFail pool _ hC, Exp.failsP_of_hasFail pool _ hO, Bool.false_or, Bool.or_false,
    show (BitVec.ofNat 64 wSmall64).toNat = wSmall64 from rfl, ite_self]
  split_ifs <;> simp_all

private theorem small_nf (Γ : List Ty) : (eaSmallIR Γ).hasFail = false :=
  compile_nf _ (fun _ _ h => h) _ _ _

private theorem cell_nf (Γ : List Ty) : (eaCellIR Γ).hasFail = false :=
  compile_nf _ (fun _ _ h => h) _ _ _

/-- The accurate path fails exactly when the cell word is `0`, below `95/16`. -/
theorem eaAccBody_fails (x : Binary64) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    eaAccBody.failsP pool (.cons x .nil) = decide (ow (eaN AccData.D (bits64 x).toNat) = 0#64) := by
  unfold eaAccBody
  have e1 : (eaSmallIR [.u64, .f64]).evalP pool (.cons (bits64 x) (.cons x .nil)) =
      (eaSmallIR [.u64, .f64]).evalM .nearest pool (.cons (bits64 x) (.cons x .nil)) :=
    (Exp.evalM_of_noRnd _ _ _ (compile_noRnd _ (fun _ _ h => h) _ _ _) _).symm
  have e2 : (eaCellIR [.u64, .f64]).evalP pool (.cons (bits64 x) (.cons x .nil)) =
      (eaCellIR [.u64, .f64]).evalM .nearest pool (.cons (bits64 x) (.cons x .nil)) :=
    (Exp.evalM_of_noRnd _ _ _ (compile_noRnd _ (fun _ _ h => h) _ _ _) _).symm
  rw [accBody_fails pool _ _ _ (small_nf _) (cell_nf _) rfl, e1, e2, n_evalM .nearest pool x h]

theorem ecrG_evalM (K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (B : Exp [.f64] .f64)
    (zE : List (BitVec 64)) (Ks : ℕ) (x : Binary64) :
    (ecrG K B zE Ks).evalM m pool (.cons x .nil) =
      ecrMG (fun x => ((K.evalM m pool (.cons (bits64 x &&& 0x7fffffffffffffff#64)
          (.cons (bits64 x) (.cons x .nil)))).1, (K.evalM m pool (.cons (bits64 x &&& 0x7fffffffffffffff#64)
          (.cons (bits64 x) (.cons x .nil)))).2.1))
        (fun x => B.evalM m pool (.cons x .nil)) zE Ks m x := by
  unfold ecrG accCallG ecrMG ecrE zivLb zivUb e64IdxIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq,
    BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (BitVec.ofNat 64 wBig64).toNat = wBig64 from rfl,
    show (BitVec.ofNat 64 wSmall64).toNat = wSmall64 from rfl,
    show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl, eNaN64]
  rfl

/-- The program on the kernel `K` computes `ecrMG` on the kernels `kp`. -/
theorem ecrG_runM {K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {kp : Mode → Binary64 → Binary64 × Binary64}
    (hK : ∀ (m : Mode) (pool : Nat → Binary32) (x : Binary64), K.evalM m pool
      (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((kp m x).1, (kp m x).2, ()))
    (name : String) (x : Binary64) :
    (⟨name, ecrG K eaAccBody FastData.zE FastData.Ks⟩ : Fn1D).runM m x =
      ecrMG (kp m) (eaAccR m) FastData.zE FastData.Ks m x := by
  unfold Fn1D.runM
  rw [ecrG_evalM]
  simp only [hK]
  rfl

theorem ecrFn_runM (x : Binary64) : ecrFn.runM m x = ecrM m x :=
  ecrG_runM m (fun m pool x => e64KerIR_evalM m pool F64.Data.words x) _ x

theorem idx_nf {Γ : List Ty} : (e64IdxIR (Γ := Γ)).hasFail = false := rfl

theorem ecrG_fails (K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (B : Exp [.f64] .f64)
    (hK : K.hasFail = false) (zE : List (BitVec 64)) (Ks : ℕ) (x : Binary64)
    (h : (ecrG K B zE Ks).failsP pool (.cons x .nil) = true) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat < wBig64 ∧ bits64 x &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧
      B.failsP pool (.cons x .nil) = true := by
  unfold ecrG accCallG at h
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq,
    Exp.failsP_of_hasFail pool _ hK, Exp.failsP_of_hasFail pool _ idx_nf, Bool.false_or,
    Bool.or_false, show (BitVec.ofNat 64 wBig64).toNat = wBig64 from rfl,
    show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl] at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact ⟨h2, h4, h⟩
  all_goals refine ⟨h2, fun e => h3 (by rw [e]; unfold wTiny64; decide), ?_⟩
  all_goals simp only [Bool.false_or, Bool.or_false, Bool.false_eq_true] at h
  all_goals exact h

/-- **No run fails** of a program whose accurate path fails only on the cell word `0`. -/
theorem ecrFn_fails (x : Binary64) (h : ecrFn.fails x = true) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat < wBig64 ∧ bits64 x &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧
      ow (eaN AccData.D (bits64 x).toNat) = 0#64 := by
  obtain ⟨h1, h2, h3⟩ := ecrG_fails _ _ _ (by rfl) _ _ x h
  refine ⟨h1, h2, ?_⟩
  rw [eaAccBody_fails _ x (by rw [← word64_abs_toNat]; exact h1)] at h3
  exact of_decide_eq_true h3

end

end Mathri.Erf
