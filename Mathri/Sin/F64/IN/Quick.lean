/-
The binary64 `sin_in` and `cos_in` with a fast path: the kernel of the first stage of `mathri_sin_cr`
(`Mathri.Sin.qkKer`) and the neighbour test of either sign (`Mathri.F64.NbrS`).

    if lo ≤ |x| < 2^30
      h, l                                  h + l within 168·2^-69 of the result, relatively
      y = h + l
      if |x| < 2^37·|y|, about (`qk_gate`):  the reduction is precise enough
        w = a little less than half a unit of y
        lo = h + (l - w);  hi = h + (l + w)
        [lo, hi] if they are adjacent in one binade, else slow(x)
      else slow(x)
    else slow(x)

`slow` is a whole interval program, called cold on the 1% of the inputs in range that fail a test, and
not cold outside the range. The fast path needs no axiom.
-/
module

public import Mathri.Sin.F64.CR.QuickFn
public import Mathri.F64.NbrIR
public import Mathri.F64.NbrS
public import Mathri.Sin.F64.SlowCall
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `53·2^52 + D`, `D = 187·2^38`. -/
def wqNbr : BitVec 64 := 0x03502ec000000000#64

/-- The ends where the gate and the neighbour test pass, `z` otherwise. -/
def qkInSel (ax : BitVec 64) (h l : Binary64) (z : Binary64 × Binary64) : Binary64 × Binary64 :=
  if ax.toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + l)) &&&
      0x7fffffffffffffff#64) + 0x0250000000000000#64).toNat then
    nbrSelS (nbrAB wqNbr (h + l) h l) z
  else z

/-- The Lean model. -/
def qkInF (lo : BitVec 64) (off : BitVec 32) (ws : List (BitVec 64))
    (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
      (0x41d0000000000000#64 - lo).toNat then
    qkInSel (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
      (qkHL ws off x).1 (qkHL ws off x).2 (slow x)
  else slow x

/-- `qkInSel`, in the context `[l, h, r, rl, rh, kf, kf0, ax, x]`. -/
def qkInSelIR (sname : String) (slow : Fn1DI) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The doubles on both sides of h + l, if the error leaves only one pair, for |x| below about") <|
  .note (.rem "2^37*|s|; else the slower program.") <|
  .let_ "s" (.add64 (v# 1) (v# 0))
    (.ite (.expect (.ult (v# 8) (.iadd (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
        (.word (0x0250000000000000#64)))) true)
      (nbrABIR wqNbr .zero (.succ (.succ .zero)) (.succ .zero) (retryDI slow sname (v# 12)))
      (retryDI slow sname (v# 9)))

private theorem run_of_eval (f : Fn1DI) (x : Binary64) (p : Binary64 × Binary64)
    (h : f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (p.1, p.2, ())) :
    f.run x = p := by
  have e : f.run x = ((f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
    (f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) := (rfl)
  rw [e, h]

private theorem ite_ends {c : Prop} [Decidable c] (p q : Binary64 × Binary64) :
    (if c then (p.1, p.2, ()) else (q.1, q.2, ()) : Binary64 × Binary64 × Unit) =
      ((if c then p else q).1, (if c then p else q).2, ()) := by split_ifs <;> rfl

theorem qkInSelIR_eval (sname : String) (slow : Fn1DI) (l h r rl rh kf kf0 : Binary64)
    (ax : BitVec 64) (x : Binary64) :
    (qkInSelIR sname slow).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons l (.cons h (.cons r (.cons rl (.cons rh (.cons kf (.cons kf0 (.cons ax
        (.cons x .nil))))))))) =
      ((qkInSel ax h l (slow.run x)).1, (qkInSel ax h l (slow.run x)).2, ()) := by
  unfold qkInSelIR qkInSel
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [nbrABIR_eval (z := slow.run x) wqNbr _ _ _ _ (fun a b c => by rw [retryDI_eval]; rfl)]
    rfl
  · rw [retryDI_eval]; rfl

/-- The program. -/
def qkInIR (lo : BitVec 64) (off : BitVec 32) (ws : List (BitVec 64)) (sname : String) (slow : Fn1DI) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Strict enclosure on the first stage of the correctly rounded program.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word (0x41d0000000000000#64 - lo))) true)
    (.note (.rem "Cody-Waite: kf = round(x*128/pi), its low bits in kf0; rh + rl = x - kf*pi/128.") <|
     .let_ "kf0" (.fma64 (v# 1) (.f64 wMK) (.f64 wC))
    (.let_ "kf" (.sub64 (v# 0) (.f64 wC))
    (.let_ "rh" (.fma64 (v# 0) (.f64 wNP1) (v# 3))
    (.let_ "rl" (.mul64 (v# 1) (.f64 wqNP2))
    (.let_ "r" (.add64 (v# 1) (v# 0))
    (unpack2 (qkCall ws (qkIdx off (.trunc (.bits64 (v# 4)))) (v# 2) (v# 1) (v# 0))
      (qkInSelIR sname slow)))))))
    (warmDI slow sname (v# 1)))

/-- The function. -/
def qkInFn (name : String) (lo : BitVec 64) (off : BitVec 32) (ws : List (BitVec 64)) (sname : String)
    (slow : Fn1DI) : Fn1DI := ⟨name, qkInIR lo off ws sname slow⟩

private theorem qkInIR_eval (lo : BitVec 64) (off : BitVec 32) (ws : List (BitVec 64)) (sname : String)
    (slow : Fn1DI) (x : Binary64) :
    (qkInIR lo off ws sname slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
          (0x41d0000000000000#64 - lo).toNat then
        ((qkInSel (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
          (qkHL ws off x).1 (qkHL ws off x).2 (slow.run x)).1,
         (qkInSel (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
          (qkHL ws off x).1 (qkHL ws off x).2 (slow.run x)).2, ())
      else ((slow.run x).1, (slow.run x).2, ()) := by
  have hK : qkHL ws off x = qkKer ws
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkRed x).1)).setWidth 32 + off)
      (qkRed x).2.1 (qkRed x).2.2.1 (qkRed x).2.2.2 := (rfl)
  rw [qkInIR]
  simp only [Exp.evalP, Env.get, unpack2_eval, qkCall_eval, qkIdx_eval, qkInSelIR_eval, warmDI_eval,
    decide_eq_true_eq]
  rw [hK]
  simp only [qkRed]

theorem qkInFn_run (name : String) (lo : BitVec 64) (off : BitVec 32) (ws : List (BitVec 64))
    (sname : String) (slow : Fn1DI) (x : Binary64) :
    (qkInFn name lo off ws sname slow).run x = qkInF lo off ws slow.run x := by
  refine run_of_eval _ _ _ ?_
  change (qkInIR lo off ws sname slow).evalP _ _ = _
  rw [qkInIR_eval, qkInF, ite_ends]

/-! ## The enclosure -/

/-- **The ends are strict** where the gate and the neighbour test pass. -/
private theorem qk_nbr {h l : Binary64} {Y : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fy : Fin64 (h + l))
    (r1 : |val h + val l - Y| ≤ 168 / 2 ^ 69 * |Y|) (r2 : |val l| ≤ 1 / 4000 * |Y|)
    (r3 : 1 / 2 ^ 70 ≤ |Y|) (r4 : |Y| ≤ 1)
    (ht : nbrOKS (nbrAB wqNbr (h + l) h l).1 (nbrAB wqNbr (h + l) h l).2) :
    EnclX (nbrAB wqNbr (h + l) h l).1 (nbrAB wqNbr (h + l) h l).2 Y := by
  have h0 := abs_nonneg Y
  have hy := weaken_η (roundAt_err (val h + val l))
  rw [← add_val fy] at hy
  have b1 := abs_le_of_sub r1
  have b2 := abs_sub_abs_le_abs_sub Y (val h + val l)
  rw [abs_sub_comm] at b2
  have b3 := abs_sub_abs_le_abs_sub (val h + val l) (val (h + l))
  rw [abs_sub_comm] at b3
  have b4 := abs_sub (val h + val l) (val l)
  rw [add_sub_cancel_right] at b4
  have b5 := abs_add_le (val h) (val l)
  have b6 := abs_le_of_sub hy
  refine nbr_ab (D := 187 * 2 ^ 38) (ε := 16805 / 100 / 2 ^ 69) (κ := 1 / 3998) (by decide) (by norm_num)
    (by norm_num) fy fh fl ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ ht
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-900 : ℤ) ≤ -72 by norm_num)) ?_
    norm_num; linarith only [b2, b3, r1, r3, hy, b1]
  · linarith only [b2, b5, b6, r1, r2, r3, h0]
  · refine le_trans (show |val h| ≤ 2 ^ (1 : ℤ) by norm_num; linarith only [b4, b1, r2, r4]) ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · linarith only [b2, b5, r1, r2, h0]
  · linarith only [b2, b5, r1, r2, h0]
  · push_cast
    linarith only [b2, b3, b4, b1, r1, r2, r3, hy, h0]

/-- **The two-stage interval function**: at every input the slow path's ends, or strict ends of
`sin(x + off·π/128)`. -/
theorem qkInF_cases {lo : BitVec 64} {T0 : ℕ} (hT : lo.toNat = T0 * 2 ^ 52)
    (hT1 : 996 ≤ T0) (hT2 : T0 ≤ 1000) {off : BitVec 32} {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (slow : Binary64 → Binary64 × Binary64) (x : Binary64) :
    qkInF lo off T.ws slow x = slow x ∨ (Fin64 x ∧ 1 / 2 ^ 27 ≤ |val x| ∧
      EnclX (qkInF lo off T.ws slow x).1 (qkInF lo off T.ws slow x).2
        (Real.sin (val x + off.toNat * Real.pi / 128))) := by
  unfold qkInF qkInSel nbrSelS
  split_ifs with h1 h3 h2
  · right
    have hw := toNatBits_lt64 x
    have c30 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
    have cg : (0x0250000000000000#64).toNat = 37 * 2 ^ 52 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_sub, F64.word64_abs_toNat, hT, c30] at h1
    have hb : T0 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52 := by omega
    have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 by norm_num] at hlo
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 by norm_num] at hhi
    rw [BitVec.toNat_add, F64.word64_abs_toNat, F64.word64_abs_toNat, cg] at h3
    have hg : ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        ExecFloat.Binary.toNatBits ((qkHL T.ws off x).1 + (qkHL T.ws off x).2) % 2 ^ 63 +
          37 * 2 ^ 52 := by omega
    obtain ⟨fh, fl, fy, r1, r2, r3⟩ := qk_near hok hcr hx hlo hhi hg
    exact ⟨hx, hlo, qk_nbr fh fl fy r1 r2 r3 (Real.abs_sin_le_one _) h2⟩
  all_goals left; rfl

/-- **`sin`**: strict over a strict slow path. -/
theorem qkInSin_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {slow : Fn1DI}
    (hs : SinSpec64In slow.run) (name sname : String) :
    SinSpec64In (qkInFn name 0x3e50000000000000#64 0#32 T.ws sname slow).run := by
  rw [show (qkInFn name _ _ T.ws sname slow).run = _ from funext (qkInFn_run name _ _ T.ws sname slow)]
  have key := qkInF_cases (lo := 0x3e50000000000000#64) (T0 := 997) rfl (by norm_num) (by norm_num)
    (off := 0#32) hok hcr slow.run
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨-, -, h⟩
    · rw [h]; exact hs.1 x hx
    · simpa using h
  · rcases key x with h | ⟨h, -⟩
    · rw [h]; exact hs.2.1 x hx
    · exact absurd h hx
  · rcases key x with h | ⟨-, h, -⟩
    · rw [h]; exact hs.2.2 x hx h0
    · rw [h0, abs_zero] at h; norm_num at h

end Mathri.Sin
