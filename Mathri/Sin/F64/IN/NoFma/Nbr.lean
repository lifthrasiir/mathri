/-
The first stage of the binary64 `sin_in`, `cos_in` and `tan_in` without FMA, for a kernel that gives
the result as a pair `(h, l)`:

    if lo ≤ |x| < ∞
      i, rh, rl = the reduction (`nfRed`: Cody–Waite below 64, Payne–Hanek above)
      h, l = kernel(i + off, rh, rl)
      y = h + l;  w = a little less than half a unit of y
      lo = h + (l - w);  hi = h + (l + w)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else out(x)

`slow` is a whole interval program, called cold for the few inputs that fail the test. `out` is a program
for the tiny inputs, NaN and the infinities, not cold: `slow` again, or a short one. The first stage needs
no axiom.
-/
module

public import Mathri.F64.NbrIR
public import Mathri.F64.NbrS
public import Mathri.Sin.F64.CR.QuickFn
public import Mathri.Sin.F64.NoFma.Red
public import Mathri.Sin.F64.SlowCall
import Mathri.F64.Word

@[expose] public section

namespace Mathri.NoFma

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- A kernel that gives the result as a pair. -/
abbrev PairKer := BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64

/-- The pair of the kernel on the reduction of `x`, at the row `i + off`. -/
def nfInHL (kp : PairKer) (off : BitVec 32) (x : Binary64) : Binary64 × Binary64 :=
  kp ((nfRed x).1 + off) (nfRed x).2.1 (nfRed x).2.2

/-- The Lean model. -/
def nfInF (lo : BitVec 64) (off : BitVec 32) (kp : PairKer) (K : BitVec 64)
    (out slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
      (0x7ff0000000000000#64 - lo).toNat then
    nbrSelS (nbrAB K ((nfInHL kp off x).1 + (nfInHL kp off x).2) (nfInHL kp off x).1
      (nfInHL kp off x).2) (slow x)
  else out x

/-- A program of a pair kernel, in the context `[rl, rh, i]`. -/
def PairKerIR (kpIR : Exp [.f64, .f64, .u32] (.tup [.f64, .f64])) (kp : PairKer) : Prop :=
  ∀ (i : BitVec 32) (rh rl : Binary64), kpIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons rl (.cons rh (.cons i .nil))) = ((kp i rh rl).1, (kp i rh rl).2, ())

/-- The program (`oh`: the hint of the call of `out`). -/
def nfInIR (lo : BitVec 64) (off : BitVec 32) (kname : String)
    (kpIR : Exp [.f64, .f64, .u32] (.tup [.f64, .f64])) (K : BitVec 64) (oname : String)
    (oh : Inline) (out : Fn1DI) (sname : String) (slow : Fn1DI) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Strict enclosure without FMA: h + l near the value, then the doubles on both sides if the") <|
  .note (.rem "error leaves only one pair.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word (0x7ff0000000000000#64 - lo))) true)
    (.unpack (names := ["i", "rh", "rl"]) (ts := [.u32, .f64, .f64]) nfRedIR
    -- [rl, rh, i, ax, ux, x]
    (unpack2 (.call (ps := [.u32, .f64, .f64]) kname .hot kpIR
        (.tcons (qkIdx off (v# 2)) (.tcons (v# 1) (.tcons (v# 0) .tnil))) (params := ["i", "rh", "rl"]))
      -- [l, h, rl, rh, i, ax, ux, x]
      (.note (.rem "The neighbor test in the binade of s = RN(h + l), else the second kernel.") <|
       .let_ "s" (.add64 (v# 1) (v# 0))
        (nbrABIR K .zero (.succ (.succ .zero)) (.succ .zero) (retryDI slow sname (v# 11))))))
    (.call (ps := [.f64]) oname oh out.body (.tcons (v# 2) .tnil) (params := ["x"]))))

/-- The function. -/
def nfInFn (name : String) (lo : BitVec 64) (off : BitVec 32) (kname : String)
    (kpIR : Exp [.f64, .f64, .u32] (.tup [.f64, .f64])) (K : BitVec 64) (oname : String)
    (oh : Inline) (out : Fn1DI) (sname : String) (slow : Fn1DI) : Fn1DI :=
  ⟨name, nfInIR lo off kname kpIR K oname oh out sname slow⟩

private theorem run_of_eval (f : Fn1DI) (x : Binary64) (p : Binary64 × Binary64)
    (h : f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (p.1, p.2, ())) :
    f.run x = p := by
  have e : f.run x = ((f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
    (f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) := (rfl)
  rw [e, h]

private theorem ite_ends {c : Prop} [Decidable c] (p q : Binary64 × Binary64) :
    (if c then (p.1, p.2, ()) else (q.1, q.2, ()) : Binary64 × Binary64 × Unit) =
      ((if c then p else q).1, (if c then p else q).2, ()) := by split_ifs <;> rfl

private theorem nfInIR_eval {kpIR : Exp [.f64, .f64, .u32] (.tup [.f64, .f64])} {kp : PairKer}
    (hk : PairKerIR kpIR kp) (lo : BitVec 64) (off : BitVec 32) (kname : String) (K : BitVec 64)
    (oname : String) (oh : Inline) (out : Fn1DI) (sname : String) (slow : Fn1DI) (x : Binary64) :
    (nfInIR lo off kname kpIR K oname oh out sname slow).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((nfInF lo off kp K out.run slow.run x).1, (nfInF lo off kp K out.run slow.run x).2, ()) := by
  rw [nfInF, ← ite_ends, nfInIR]
  simp only [Exp.evalP, Env.get, nfRedIR_eval, unpack2_eval, qkIdx_eval,
    decide_eq_true_eq, Env.pushT, List.reverseAux]
  rw [hk]
  dsimp only
  rw [nbrABIR_eval (z := slow.run x) K _ _ _ _ (fun a b c => by rw [retryDI_eval]; rfl)]
  rfl

theorem nfInFn_run {kpIR : Exp [.f64, .f64, .u32] (.tup [.f64, .f64])} {kp : PairKer}
    (hk : PairKerIR kpIR kp) (name : String) (lo : BitVec 64) (off : BitVec 32) (kname : String)
    (K : BitVec 64)
    (oname : String) (oh : Inline) (out : Fn1DI) (sname : String) (slow : Fn1DI) (x : Binary64) :
    (nfInFn name lo off kname kpIR K oname oh out sname slow).run x =
      nfInF lo off kp K out.run slow.run x := by
  exact run_of_eval _ _ _ (nfInIR_eval hk lo off kname K oname oh out sname slow x)

/-! ## The enclosure -/

/-- What the test asks of its width `D`, for a pair within `e` of the result, relatively, whose low
part is at most `q` of it. -/
structure NbrWidth (K : BitVec 64) (D : ℕ) (e q : ℝ) : Prop where
  hK : K.toNat = 53 * 2 ^ 52 + D
  hD0 : 0 < D
  hD : D ≤ 2 ^ 51
  he0 : 0 ≤ e
  he : e ≤ 1 / 2 ^ 58
  hq0 : 0 ≤ q
  hq : q ≤ 1 / 2 ^ 10
  hw : (e + q / 2 ^ 53) * (1 + 1 / 2 ^ 7) + 1 / 2 ^ 80 ≤ D / 2 ^ 107

/-- **The ends are strict** where the neighbour test passes. -/
theorem nfIn_nbr {K : BitVec 64} {D : ℕ} {e q : ℝ} (hW : NbrWidth K D e q) {h l : Binary64} {Y : ℝ}
    (fh : Fin64 h) (fl : Fin64 l) (r1 : |val h + val l - Y| ≤ e * |Y|) (r2 : |val l| ≤ q * |Y|)
    (r3 : 1 / 2 ^ 61 ≤ |Y|) (r4 : |Y| ≤ 2 ^ 62)
    (ht : nbrOKS (nbrAB K (h + l) h l).1 (nbrAB K (h + l) h l).2) :
    EnclX (nbrAB K (h + l) h l).1 (nbrAB K (h + l) h l).2 Y := by
  obtain ⟨hK, hD0, hD, he0, he, hq0, hq, hw⟩ := hW
  have h0 := abs_nonneg Y
  have e1 := mul_le_mul_of_nonneg_right he h0
  have q1 := mul_le_mul_of_nonneg_right hq h0
  have b1 := abs_le_of_sub (r1.trans e1)
  have b2 := abs_sub_abs_le_abs_sub Y (val h + val l)
  rw [abs_sub_comm] at b2
  have b4 := abs_sub (val h + val l) (val l)
  rw [add_sub_cancel_right] at b4
  have b5 := abs_add_le (val h) (val l)
  have fy : Fin64 (h + l) := add_fin fh fl (fin_le (by linarith only [b1, r4, h0]))
  have hy := weaken_η (roundAt_err (val h + val l))
  rw [← add_val fy] at hy
  have b3 := abs_sub_abs_le_abs_sub (val h + val l) (val (h + l))
  rw [abs_sub_comm] at b3
  have b6 := abs_le_of_sub hy
  have hYh : |Y| ≤ (1 + 1 / 2 ^ 9) * |val h| := by linarith only [b2, b5, r1, r2, r3, h0, e1, q1]
  have hhs : |val h| ≤ (1 + 1 / 2 ^ 9) * |val (h + l)| := by
    linarith only [b2, b3, b4, b1, r1, r2, r3, hy, h0, e1, q1]
  refine nbr_ab (D := D) (ε := e * (1 + 1 / 2 ^ 9)) (κ := q * (1 + 1 / 2 ^ 9)) hK hD0 hD fy fh fl
    ?_ ?_ ?_ (by linarith only [hq]) ?_ ?_ ?_ ht
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-900 : ℤ) ≤ -63 by norm_num)) ?_
    norm_num; linarith only [b2, b3, r1, r3, hy, b1, e1]
  · linarith only [b2, b5, b6, r1, r2, r3, h0, e1, q1]
  · refine le_trans (show |val h| ≤ 2 ^ (64 : ℤ) by norm_num; linarith only [b4, b1, r2, r4, q1]) ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · have := mul_le_mul_of_nonneg_left hYh hq0
    linarith only [this, r2]
  · have := mul_le_mul_of_nonneg_left hYh he0
    linarith only [this, r1]
  · have hs0 := abs_nonneg (val (h + l))
    have c0 : 0 ≤ e * (1 + 1 / 2 ^ 9) + (q * (1 + 1 / 2 ^ 9) / 2 ^ 53 + 1 / 2 ^ 100) := by positivity
    refine (mul_le_mul_of_nonneg_left hhs c0).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hw) hs0
    linarith only [he0, hq0]

/-- What a pair kernel gives from `2^(T0 - 1023)` up: `h + l` near `Y x`. -/
def NfInOK (T0 : ℕ) (off : BitVec 32) (kp : PairKer) (e q : ℝ) (Y : ℝ → ℝ) : Prop :=
  ∀ {x : Binary64}, Fin64 x → (2 : ℝ) ^ ((T0 : ℤ) - 1023) ≤ |val x| →
    Fin64 (nfInHL kp off x).1 ∧ Fin64 (nfInHL kp off x).2 ∧
      |val (nfInHL kp off x).1 + val (nfInHL kp off x).2 - Y (val x)| ≤ e * |Y (val x)| ∧
      |val (nfInHL kp off x).2| ≤ q * |Y (val x)| ∧ 1 / 2 ^ 61 ≤ |Y (val x)| ∧ |Y (val x)| ≤ 2 ^ 62

/-- **The two-stage interval function without FMA**: at every input the ends of the whole program, or
strict ends of `Y x`. -/
theorem nfInF_cases {lo : BitVec 64} {T0 : ℕ} (hT : lo.toNat = T0 * 2 ^ 52) (hT1 : 1 ≤ T0)
    (hT2 : T0 ≤ 1000) {off : BitVec 32} {kp : PairKer} {K : BitVec 64} {D : ℕ} {e q : ℝ} {Y : ℝ → ℝ}
    (hW : NbrWidth K D e q) (hk : NfInOK T0 off kp e q Y)
    (out slow : Binary64 → Binary64 × Binary64) (x : Binary64) :
    (nfInF lo off kp K out slow x = out x ∧ (ExecFloat.Binary.toNatBits x % 2 ^ 63 < T0 * 2 ^ 52 ∨
      2047 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)) ∨
    nfInF lo off kp K out slow x = slow x ∨ (Fin64 x ∧ val x ≠ 0 ∧
      EnclX (nfInF lo off kp K out slow x).1 (nfInF lo off kp K out slow x).2 (Y (val x))) := by
  have hw := toNatBits_lt64 x
  have c6 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  unfold nfInF nbrSelS
  rw [BitVec.toNat_sub, BitVec.toNat_sub, F64.word64_abs_toNat, hT, c6]
  split_ifs with h1 h2
  · right; right
    have hb : T0 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have hlo := (le_abs_of_word hx (T := T0) (by omega) (by omega)).1
    obtain ⟨fh, fl, r1, r2, r3, r4⟩ := hk hx hlo
    exact ⟨hx, abs_pos.1 ((two_zpow_pos _).trans_le hlo), nfIn_nbr hW fh fl r1 r2 r3 r4 h2⟩
  · right; left; rfl
  · left; exact ⟨rfl, by omega⟩

end Mathri.NoFma
