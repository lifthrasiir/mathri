/-
The programs of `Mathri.Sin.F64.AnyMode.Full` for the directed modes of the vector `sin_cr` and `cos_cr`: the
same function `ahCR`, with one test on the common path. Lanes in `[2^-27, 2^29)` are reduced by Cody–Waite; any
other lane is either tiny or reduced by Payne–Hanek, and has its own kernel and rounding test.
-/
module

public import Mathri.Sin.F64.AnyMode.Full

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- `(h, l)` from the reduction `red`, on `[ax, ux, x]`. -/
def ahHLofIR (rname : String) (red : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]))
    (ws : List (BitVec 64)) (off : BitVec 32) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
    (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) rname .hot red
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "trig64_any_head" .hot
      (ahKerIR ws) (.tcons (.iadd (v# 2) (.word off)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

private theorem ahHLofIR_evalM {rname : String} {red : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64])}
    (ws : List (BitVec 64)) (off : BitVec 32) {m : Mode} {x : Binary64} {i : BitVec 32} {rh rl : Binary64}
    (h : red.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = (i, rh, rl, ())) :
    (ahHLofIR rname red ws off).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((ahKer ws m (i + off) rh rl).1, (ahKer ws m (i + off) rh rl).2, ()) := by
  unfold env3 at h
  simp only [ahHLofIR, env3, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  simp only [ahKerIR_evalM]

/-- The body around `cw` and `ph`, the programs of `(h, l)` below and from `2^29`. -/
def ahCRVBody (cos : Bool) (cw ph : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
  (.note (.rem "E: the relative error of h + l, with that of the rounding test.") <|
   .let_ "E" (.f64 wAhE)
    (.ite (.expect (.ult (.isub (v# 1) (.word wAnLo)) (.word (wAnHi - wAnLo))) true)
      (.unpack (ts := [.f64, .f64]) (names := ["h", "l"])
        (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"])
          (if cos then "cos_any_cw_hl" else "sin_any_cw_hl") .hot cw
          (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
        zivDDVIR)
      (.ite (.expect (.ult (v# 1) (.word wAnLo)) false)
        (.note (.rem (if cos then "cos x is just below 1." else "sin x is just below x in magnitude."))
          (if cos then oneStepIR false (v# 1) else .fma64 (v# 3) (.f64 0xbc30000000000000) (v# 3)))
        (.unpack (ts := [.f64, .f64]) (names := ["h", "l"])
          (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"])
            (if cos then "cos_any_ph_hl" else "sin_any_ph_hl") .hot ph
            (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
          zivDDVIR)))))

private theorem window (a : BitVec 64) :
    (a - wAnLo).toNat < (wAnHi - wAnLo).toNat ↔ ¬ a.toNat < wAnLo.toNat ∧ a.toNat < wAnHi.toNat := by
  have h1 : wAnLo.toNat = 0x3e40000000000000 := by decide
  have h2 : wAnHi.toNat = 0x41c0000000000000 := by decide
  have h3 : (wAnHi - wAnLo).toNat = 0x0380000000000000 := by decide
  rw [BitVec.toNat_sub, h1, h2, h3]
  have := a.isLt
  omega

private theorem ahCRVBody_evalM (ws : List (BitVec 64)) (cos : Bool)
    (cw ph : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (m : Mode) (x : Binary64)
    (e1 : alt64Cond wAnHi x → cw.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((ahHL ws m (if cos then 64#32 else 0#32) x).1, (ahHL ws m (if cos then 64#32 else 0#32) x).2, ()))
    (e2 : ¬ alt64Cond wAnHi x → ph.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((ahHL ws m (if cos then 64#32 else 0#32) x).1, (ahHL ws m (if cos then 64#32 else 0#32) x).2, ())) :
    (ahCRVBody cos cw ph).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ahCR ws cos m x := by
  unfold env3 at e1 e2
  unfold ahCRVBody ahCR
  have hw := window (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
  have a1 : alt64Cond wAnLo x ↔ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64).toNat < wAnLo.toNat := Iff.rfl
  have a2 : alt64Cond wAnHi x ↔ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64).toNat < wAnHi.toNat := Iff.rfl
  rw [← a1, ← a2] at hw
  by_cases ht : alt64Cond wAnLo x
  · rw [ite_eq_left ht]
    have hn := mt hw.1 (fun h => h.1 ht)
    have hd := a1.1 ht
    cases cos <;> simp only [Exp.evalM, Env.get, decide_eq_false hn, decide_eq_true hd, ite_true, ite_false,
      Bool.false_eq_true]
    · rfl
    · refine oneStepIR_evalM m _ false _ _ ?_
      simp only [Exp.evalM, Env.get]
      exact lt_trans hd (by decide)
  · rw [ite_eq_right ht]
    have hd := mt a1.2 ht
    by_cases hh : alt64Cond wAnHi x
    · have hy := hw.2 ⟨ht, hh⟩
      simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true hy, ite_true]
      erw [e1 hh]
      simp only [zivDDVIR, Exp.evalM, Env.get, List.reverseAux, zivDD, decide_eq_true_eq]
    · have hn := mt hw.1 (fun h => hh h.2)
      simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_false hn, decide_eq_false hd, ite_false,
        Bool.false_eq_true]
      erw [e2 hh]
      simp only [zivDDVIR, Exp.evalM, Env.get, List.reverseAux, zivDD, decide_eq_true_eq]

/-- The program of the vector `_cr`. -/
def ahCRVFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1D :=
  ⟨name, ahCRVBody cos (ahHLofIR "trig64_any_cw" ahCWIR ws (if cos then 64#32 else 0#32))
    (ahHLofIR "trig64_any_phred" phRedIR ws (if cos then 64#32 else 0#32))⟩

theorem ahCRVFn_runM (ws : List (BitVec 64)) (cos : Bool) (name : String) (m : Mode) (x : Binary64) :
    (ahCRVFn ws cos name).runM m x = ahCR ws cos m x := by
  refine ahCRVBody_evalM ws cos _ _ m x (fun hc => ?_) (fun hc => ?_)
  · rw [ahHLofIR_evalM (i := (ahRed m x).1) (rh := (ahRed m x).2.1) (rl := (ahRed m x).2.2)]
    · rfl
    rw [← ahRedIR_evalM m x]
    have hd : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wAnHi.toNat := hc
    simp only [ahRedIR, ahLowIR, env3, Exp.evalM, Env.get, decide_eq_true_eq, ite_eq_left hd]
  · rw [ahHLofIR_evalM (i := (ahRed m x).1) (rh := (ahRed m x).2.1) (rl := (ahRed m x).2.2)]
    · rfl
    rw [← ahRedIR_evalM m x]
    have hd : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wAnHi.toNat := hc
    simp only [ahRedIR, ahLowIR, env3, Exp.evalM, Env.get, decide_eq_true_eq, ite_eq_right hd]

end Mathri.Sin
