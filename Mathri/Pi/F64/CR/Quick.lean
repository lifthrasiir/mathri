/-
The two-stage correctly rounded binary64 `sinpi` and `cospi`: the fast shell (`fastPiIR`: the exact
reduction and the table of exact results on `2^-60 ≤ |x| < 2^43`) with the kernel of `sin`'s first
stage (`qkKer`) on `rh + rl = t·π`, its polynomials taken at `rh` alone, and the same rounding test.
The reduction is relatively accurate, so there is no gate. The second stage is a whole program of its
own, called cold.
-/
module

public import Mathri.Pi.F64.Fast
public import Mathri.Sin.F64.CR.QuickFn

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `(h, l)` of the first stage at the row `i` (`sinpi`) or `i + 64` (`cospi`). -/
def qpHL (ws : List (BitVec 64)) (cos : Bool) (i : BitVec 32) (t : Binary64) : Binary64 × Binary64 :=
  qkKer ws (if cos then i + 64#32 else i) (ppRH128 t) (ppRL128 t) (ppRH128 t)

/-- The low part of `t·π` is below `1.4·2^-53` of the high part. -/
theorem qp_rl {t : Binary64} (ht : Fin64 t) (hb : |val t| ≤ 1 / 256)
    (frh : Fin64 (ppRH128 t)) :
    |val (ppRL128 t)| ≤ 14 / 10 * (1 / 9007199254740992) * |val (ppRH128 t)| + 1 / 2 ^ 195 := by
  obtain ⟨-, -, -, -, -, ⟨fPI, vPI⟩⟩ := ppConsts
  obtain ⟨-, ⟨fPI2, vPI2⟩⟩ := ppFastConsts
  push_cast at vPI vPI2
  have bt : |val t| ≤ 1 := hb.trans (by norm_num)
  have bP : |val (ExecFloat.Binary.ofNatBits wPI : Binary64)| ≤ 4 := by rw [vPI]; norm_num [abs_le]
  have bP2 : |val (ExecFloat.Binary.ofNatBits wPI2 : Binary64)| ≤ 1 := by rw [vPI2]; norm_num [abs_le]
  obtain ⟨-, eh, bh⟩ := rn_mul ht fPI bt bP (by norm_num)
  have fn : Fin64 (-ppRH128 t) := neg_fin frh
  have bn : |val (-ppRH128 t)| ≤ 2 * (1 * 4) + 1 := by rw [val_neg frh, abs_neg]; exact bh
  obtain ⟨fe, ee, be⟩ := rn_fma ht fPI fn bt bP bn (by norm_num)
  obtain ⟨-, el, -⟩ := rn_fma ht fPI2 fe bt bP2 be (by norm_num)
  replace eh := weaken_η eh; replace ee := weaken_η ee; replace el := weaken_η el
  rw [val_neg frh] at ee
  change |val (ppRH128 t) - _| ≤ _ at eh
  change |val (ppRL128 t) - _| ≤ _ at el
  have h2 : |val t * val (ExecFloat.Binary.ofNatBits wPI2 : Binary64)| ≤
      36 / 100 * (1 / 9007199254740992) * |val t * val (ExecFloat.Binary.ofNatBits wPI : Binary64)| := by
    rw [abs_mul, abs_mul, vPI, vPI2]
    have h0 := abs_nonneg (val t)
    have c1 : |(4967757600021511 / 2 ^ 105 : ℝ)| ≤ 36 / 100 * (1 / 9007199254740992) * (3141 / 1000) := by
      norm_num [abs_le]
    have c2 : (3141 / 1000 : ℝ) ≤ |(7074237752028440 / 2 ^ 51 : ℝ)| := by
      rw [abs_of_pos (by norm_num)]; norm_num
    have := mul_le_mul_of_nonneg_left (c1.trans (mul_le_mul_of_nonneg_left c2 (by norm_num))) h0
    linarith only [this]
  generalize val t * val (ExecFloat.Binary.ofNatBits wPI : Binary64) = P at *
  generalize val t * val (ExecFloat.Binary.ofNatBits wPI2 : Binary64) = Q at *
  generalize val (ppRH128 t) = H at *
  generalize val (ExecFloat.Binary.fma t (ExecFloat.Binary.ofNatBits wPI) (-ppRH128 t)) = e at *
  have hP : |P| ≤ |H| + (1 / 9007199254740992 * |P| + 1 / 2 ^ 200) := by
    have := abs_sub_abs_le_abs_sub P H; rw [abs_sub_comm] at this; linarith only [this, eh]
  have he0 : |P + -H| ≤ 1 / 9007199254740992 * |P| + 1 / 2 ^ 200 := by
    rw [← sub_eq_add_neg, abs_sub_comm]; exact eh
  have he : |e| ≤ (1 + 1 / 2 ^ 50) * (1 / 9007199254740992) * |P| + 1 / 2 ^ 198 := by
    have := abs_le_of_sub ee; linarith only [this, he0, abs_nonneg P]
  have hs := abs_add_le Q e
  have := abs_le_of_sub el
  linarith only [this, hs, he, h2, hP, abs_nonneg P, abs_nonneg H]

/-- **The first stage is correct where its test passes.** -/
theorem qp_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {i : BitVec 32} {K : ℤ}
    {t : Binary64} {X : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (ft : Fin64 t)
    (htb : |val t| ≤ 1 / 256) (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ))
    (hX : Real.sin X = Real.sin (K * Real.pi / 128 + val t * Real.pi))
    (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|)
    (htest : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wqE)
        (qkKer T.ws i (ppRH128 t) (ppRL128 t) (ppRH128 t)).1
        (qkKer T.ws i (ppRH128 t) (ppRL128 t) (ppRH128 t)).2)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wqE)
        (qkKer T.ws i (ppRH128 t) (ppRL128 t) (ppRH128 t)).1
        (qkKer T.ws i (ppRH128 t) (ppRL128 t) (ppRH128 t)).2))) :
    Fin64 ((qkKer T.ws i (ppRH128 t) (ppRL128 t) (ppRH128 t)).1 +
        (qkKer T.ws i (ppRH128 t) (ppRL128 t) (ppRH128 t)).2) ∧
      val ((qkKer T.ws i (ppRH128 t) (ppRL128 t) (ppRH128 t)).1 +
        (qkKer T.ws i (ppRH128 t) (ppRL128 t) (ppRH128 t)).2) = Model.roundAt fmt (Real.sin X) := by
  obtain ⟨frh, frl, hh, -, hrh0, hred⟩ := ppDD128_spec ft htb hz
  have hrl := qp_rl ft htb frh
  change Fin64 (ppRH128 t) at frh
  change Fin64 (ppRL128 t) at frl
  change |val (ppRH128 t)| ≤ _ at hh
  change |val (ppRH128 t) + val (ppRL128 t) - _| ≤ _ at hred
  change val (ppRH128 t) = 0 ∨ _ at hrh0
  have hrb : |val t * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right htb Real.pi_pos.le
    linarith only [this, Real.pi_pos]
  have hpi := Real.pi_lt_d4
  have hr1 : |val t * Real.pi| ≤ 12273 / 1000000 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul htb hpi.le Real.pi_pos.le (by norm_num)
    linarith only [this]
  have hge := qk_sin_ge K hrb
  rw [← hX] at hge
  set H := val (ppRH128 t)
  set L := val (ppRL128 t)
  have hs0 := abs_nonneg (Real.sin X)
  have hr0 := abs_nonneg (val t * Real.pi)
  have hρ := abs_le_of_sub hred
  have hρ1 : |H + L| ≤ 1 / 81 := by linarith only [hρ, hr1]
  have hH : |H| ≤ |H + L| + |L| := by have := abs_sub (H + L) L; rwa [add_sub_cancel_right] at this
  have hL1 : |L| ≤ 1 / 2 := by linarith only [hrl, hh]
  have hrr : |H - (H + L)| ≤ 3 / 2 * (1 / 9007199254740992) * |H + L| + 1 / 2 ^ 190 := by
    rw [show H - (H + L) = -L by ring, abs_neg]
    linarith only [hrl, hH, abs_nonneg (H + L), abs_nonneg L]
  obtain ⟨fh, fl, hv, hlb⟩ := qkKer_spec hok hcr hi frh frl frh hh hrh0 hρ1 hL1 hrr
  have g1 : |H + L - val t * Real.pi| ≤ 8 / 2 ^ 69 * |Real.sin X| := by
    linarith only [hred, hge, hlow, hs0]
  have g2 : |L| ≤ 1 / 2 ^ 15 * |Real.sin X| := by
    linarith only [hrl, hH, hρ, hge, hlow, hs0, abs_nonneg L]
  have g3 : 1 / 2 ^ 70 ≤ |Real.sin X| := le_trans (by norm_num) hlow
  obtain ⟨r1, r2⟩ := qk_rel hv hlb hX hrb hρ1 g1 g2 g3
  obtain ⟨fE, vE⟩ := wqE_val
  exact qk_test fh fl fE vE (by norm_num) (by norm_num) (by norm_num) r1 r2 g3
    ((Real.abs_sin_le_one X).trans (by norm_num)) (by rw [qk_eq_of_bits htest])

/-! ## The program -/

/-- The result `h + l` where the test passes, else `s`. -/
def qpSel (h l s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wqE) h l)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wqE) h l)) then h + l
  else s

/-- The rest of the main path: the first stage's value where its test passes, else the second
stage's. -/
def qpRest (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1D) (ux : BitVec 64) (i : BitVec 32)
    (t : Binary64) : Binary64 :=
  qpSel (qpHL ws cos i t).1 (qpHL ws cos i t).2 (slow.run (ExecFloat.Binary.ofNatBits ux.toNat))

/-- `qpSel`, in the context `[l, h, rl, rh, i, t, kf, ax, ux, x]`. -/
def qpSelIR (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.f64, .f64, .f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "Rounding test on the first stage's h + l: lo and hi are h + l with the error bound") <|
  .note (.rem "taken off and added. If they agree, h + l is correctly rounded.") <|
  .let_ "v" (.add64 (v# 1) (v# 0))
  (.let_ "lo" (.add64 (v# 2) (.fma64 (v# 2) (.neg64 (.f64 wqE)) (v# 1)))
  (.let_ "hi" (.add64 (v# 3) (.fma64 (v# 3) (.f64 wqE) (v# 2)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      (v# 2) (qkSlow sname slow (.ofBits64 (v# 11))))))

private theorem qpSelIR_eval (sname : String) (slow : Exp [.f64] .f64) (l h rl rh : Binary64)
    (i : BitVec 32) (t kf : Binary64) (ax ux : BitVec 64) (x : Binary64) :
    (qpSelIR sname slow).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons l (.cons h (.cons rl (.cons rh (.cons i (.cons t (.cons kf (.cons ax (.cons ux
        (.cons x .nil)))))))))) =
      qpSel h l (slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (ExecFloat.Binary.ofNatBits ux.toNat) .nil)) := by
  simp only [qpSelIR, Exp.evalP, Env.get, qkSlow_eval, decide_eq_true_eq]
  rfl

/-- `qpRest`, in the context `[i, t, kf, ax, ux, x]`. -/
def qpRestIR (ws : List (BitVec 64)) (cos : Bool) (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "First stage: t*pi as rh + rl, then the sin kernel at i (cospi: i + 64).") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wPI))
  (.let_ "rl" (.fma64 (v# 2) (.f64 wPI2) (.fma64 (v# 2) (.f64 wPI) (.neg64 (v# 0))))
  (unpack2 (qkCall ws (if cos then .iadd (v# 2) (.word 64#32) else v# 2) (v# 1) (v# 0) (v# 1))
    (qpSelIR sname slow)))

private theorem qpRestIR_ok (ws : List (BitVec 64)) (cos : Bool) (sname : String) (slow : Fn1D) :
    FastRestOK (qpRestIR ws cos sname slow.body) (qpRest ws cos slow) := by
  intro i t kf ax ux x
  cases cos <;>
    simp only [qpRestIR, Exp.evalP, Env.get, unpack2_eval, qkCall_eval, qpSelIR_eval,
      Bool.false_eq_true, ↓reduceIte, qpRest, qpHL, ppRL128, ppRH128, Fn1D.run, Exp.eval]

/-- The function: `slow` is the second stage, and the program outside `2^-60 ≤ |x| < 2^43`. -/
def qpFn (ws : List (BitVec 64)) (cos : Bool) (slow : Fn1D) (name sname : String) : Fn1D :=
  ⟨name, fastPiIR cos (qpRestIR ws cos sname slow.body) sname slow.body⟩

/-- **The two-stage `sinpi` and `cospi`**, over a correctly rounded second stage, are correctly
rounded. -/
theorem qpFn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (cos : Bool) (slow : Fn1D)
    (hslow : PiSpec64 (ppFnOf cos) slow.run none) (name sname : String) :
    PiSpec64 (ppFnOf cos) (qpFn T.ws cos slow name sname).run none := by
  refine fastPiRest_spec cos (qpRestIR_ok T.ws cos sname slow) ?_ slow hslow name sname
  intro x t128 i K hx hlo hhi hn2 hidx ft vt htb hz
  have hux : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat : Binary64) = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]
  unfold qpRest qpSel qpHL
  rw [hux]
  cases cos
  · have hni : ∀ n : ℤ, val x ≠ n := fun n h => hn2 (2 * n) (by push_cast; linarith only [h])
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · exact qp_ok hok hcr hidx ft htb hz (X := Real.pi * val x) (by congr 1; rw [vt]; ring)
        (sin_pi_lower64_signed (onGrid_val hx) hlo hni) h
    · exact hslow.1 x hx hni
  · have hnh : ∀ n : ℤ, val x ≠ n + 1 / 2 := fun n h =>
      hn2 (2 * n + 1) (by push_cast; linarith only [h])
    simp only [↓reduceIte]
    split_ifs with h
    · have := qp_ok hok hcr (Mathri.Cos.idx_add64 hidx) ft htb hz
        (X := Real.pi * val x + Real.pi / 2) (by congr 1; rw [vt]; push_cast; ring)
        (by rw [Real.sin_add_pi_div_two]; exact cos_pi_lower64_signed (onGrid_val hx) hnh) h
      rwa [Real.sin_add_pi_div_two] at this
    · exact hslow.1 x hx hnh

end Mathri.Pi
