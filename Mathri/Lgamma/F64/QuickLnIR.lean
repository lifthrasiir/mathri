/-
The light logarithm of the quick kernel of the binary64 `lgamma` (`Mathri.Lgamma.qLn`) as a MathriIR
program: `qLnIR`, an inline C function.
-/
module

public import Mathri.Lgamma.F64.CR.FastIRKer
public import Mathri.Lgamma.F64.QuickLn
import all Mathri.Lgamma.F64.CR.FastIRKer
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Tgamma FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-- `qLn`: `v# 0` is `b`, `v# 1` is `a`. -/
def qLnB (nf : Bool) : Exp [.f64, .f64] ddT :=
  -- [w]; [i, w]; [m, i, w]; [ml, m, i, w]; [R, ml, m, i, w]; [p, R, ml, m, i, w]
  .note (.rem "log(a + b), a normal, |b| far below a: a = 2^ef * m, R ~ 1/m from the table;") <|
  .note (.rem "p + ml*R = 1 + W + Wl") <|
  .let_ "w" (.bits64 (v# 1)) <|
  .let_ "i" (.trunc (.and (.shr (v# 0) 44) (.word 255#64))) <|
  .let_ "m" (.ofBits64 (.iadd (.and (v# 1) (.word 0x000fffffffffffff#64)) (.word
      0x3ff0000000000000#64))) <|
  .let_ "ml" (.mul64 (v# 3) (.ofBits64 (.isub (.word 0x7fe0000000000000#64)
    (.and (v# 2) (.word 0x7ff0000000000000#64))))) <|
  .let_ "R" (tabIR (words lnR) (v# 2)) <|
  .let_ "p" (.mul64 (v# 2) (v# 0)) <|
  -- [W, p, R, ml, m, i, w]; [Wl, W, p, R, ml, m, i, w]
  .let_ "W" (.sub64 (v# 0) (.f64 0x3ff0000000000000)) <|
  .let_ "Wl" (pdMAIR nf (v# 3) (v# 2) (pdTPIR nf (v# 4) (v# 2) (v# 1))) <|
  -- [u2, Wl, W, …]; [u4, u2, Wl, W, …]
  .note (.rem "log(1 + W + Wl) by its series") <|
  .let_ "u2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
  -- [q, u4, u2, Wl, W, p, R, ml, m, i, w]
  .let_ "q" (pdMAIR nf (pdMAIR nf (.f64 (fc.getD 33 0)) (v# 0)
        (pdMAIR nf (pdMAIR nf (.f64 (fc.getD 32 0)) (v# 3) (.f64 (fc.getD 31 0))) (v# 1)
          (pdMAIR nf (.f64 (fc.getD 30 0)) (v# 3) (.f64 (fc.getD 29 0))))) (v# 0)
      (pdMAIR nf (pdMAIR nf (.f64 (fc.getD 28 0)) (v# 3) (.f64 (fc.getD 27 0))) (v# 1)
        (pdMAIR nf (.f64 (fc.getD 26 0)) (v# 3) (.f64 0xbfe0000000000000)))) <|
  -- [ef, q, u4, u2, Wl, W, p, R, ml, m, i, w]
  .note (.rem "ef*log 2 - log R, then W and the small terms") <|
  .let_ "ef" (.sub64 (.sub64 (.ofBits64 (.iadd (.word 0x4330000000000000#64) (.and (.shr (v# 10) 52)
      (.word 2047#64)))) (.f64 0x4330000000000000)) (.f64 0x408ff80000000000)) <|
  -- [t0.2, t0.1, ef, …]; [t1.2, t1.1, t0.2, t0.1, ef, q, u4, u2, Wl, W, p, R, ml, m, i, w]
  .unpack (names := ["h0", "l0"]) (t2sIR (.mul64 (v# 0) (.f64 (fc.getD 0 0))) (tabIR (words lnTh) (v# 10))) <|
  .unpack (names := ["h", "l1"]) (t2sIR (v# 1) (v# 7)) <|
  .tcons (v# 1) (.tcons (.add64
    (pdMAIR nf (v# 9) (pdMAIR nf (v# 9) (v# 5) (.neg64 (v# 8))) (v# 8))
    (.add64 (.add64 (v# 2) (v# 0))
      (pdMAIR nf (v# 4) (.f64 (fc.getD 1 0)) (tabIR (words lnTl) (v# 14))))) .tnil)

def qLnIR (nf : Bool) {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) (nm nf "gam64_qln") .hot (qLnB nf) (.tcons a (.tcons b .tnil))

theorem qLnIR_nofail (nf : Bool) {Γ : List Ty} (a b : Exp Γ .f64) :
    (qLnIR nf a b).hasFail = (a.hasFail || b.hasFail) := by
  have b' : (qLnB nf).hasFail = false := by
    unfold qLnB
    simp only [Exp.hasFail, tabIR_nofail, pdMAIR_nofail, pdTPIR_nofail, t2sIR_nofail, Bool.or_false]
  simp [qLnIR, Exp.hasFail, b']

private theorem scale_word' (w : ℕ) (h : w < 2 ^ 64) :
    (0x7fe0000000000000#64 - (BitVec.ofNat 64 w &&& 0x7ff0000000000000#64)).toNat =
      (2 ^ 64 - w / 2 ^ 52 % 2048 * 2 ^ 52 + 0x7fe0000000000000) % 2 ^ 64 := by
  have h1 := scale_word w h
  have h2 : (BitVec.ofNat 64 w &&& 0x7ff0000000000000#64).toNat ≤ 0x7ff0000000000000 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have h3 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := by decide
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h3]; exact h2), h3] at h1
  rw [BitVec.toNat_sub, show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 by decide]
  omega

theorem qLnIR_eval (nf : Bool) {Γ : List Ty} (a b : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (qLnIR nf a b).evalP pool ρ = pr (qLn nf (a.evalP pool ρ) (b.evalP pool ρ)) := by
  unfold qLnIR
  rw [ev_call2]
  generalize a.evalP pool ρ = va
  generalize b.evalP pool ρ = vb
  have hw := toNatBits_lt64 va
  have hC : qLnC.map fw = [fw 0xbfe0000000000000, fw (fc.getD 26 0), fw (fc.getD 27 0),
      fw (fc.getD 28 0), fw (fc.getD 29 0), fw (fc.getD 30 0), fw (fc.getD 31 0),
      fw (fc.getD 32 0), fw (fc.getD 33 0)] := rfl
  unfold qLnB qLn tabIR fcw
  rw [hC]
  dsimp only [List.reverseAux]
  simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_bits,
    ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_note, ev_let, ev_un2, ev_tcons,
    ev_tnil, t2sIR_eval, ev_isub, pdMAIR_eval, pdTPIR_eval, pr, tailD, idx_word _ hw, mant_word _ hw,
    expo_word _ hw, scale_word' _ hw, ln_get _ ln_small.1 ln_len.1, ln_get _ ln_small.2.1 ln_len.2.1,
    ln_get _ ln_small.2.2 ln_len.2.2]

end Mathri.Lgamma
