/-
The far quotients of the binary64 `atan2` and `atan2pi` with FMA, for the frame `Mathri.Atan2.flatIR`
(`farIR`): with `|y/x|` outside about `2^±55` and the larger operand from `2^-967` on, both finite and
nonzero, the constant of the quadrant, or the tiny branch `tn` of an `Mathri.Atan2.atan2Fn`; and that
program itself, inlined, elsewhere. It computes what the program computes (`farIR_atan2`).
-/
module

public import Mathri.Atan2.F64.Flat
public import Mathri.Atan2.F64.Fn
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (wPI2h wPIh)

/-- The sign is clear when `1 ≤ lo`, `2^-967 ≤ hi < ∞` and `hi - lo ≥ 55·2^52`. -/
def farT (lo hi : BitVec 64) : BitVec 64 :=
  ((lo - 1#64) ||| (hi - 0x0380000000000000#64)) |||
    ((0x7fefffffffffffff#64 - hi) ||| (hi - lo - 0x0370000000000000#64))

/-- The constants `c2` (`|y| > |x|`) and `c1` (`x < 0`), or `tn`, with the sign of `y`. -/
def farValIR (c2 c1 : Nat) (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64) : Exp Flat .f64 :=
  .ofBits64 (.or (.and (.bits64
      (.ite (.ult (v# 5) (.word 0x8000000000000000#64))
        (.ite (v# 2) (.f64 c2)
          -- [a, hi, lo, …], [b, a, hi, lo, …], [aw, b, a, hi, lo, …], [bw, aw, b, a, …]
          (.let_ (.ofBits64 (v# 1)) (.let_ (.ofBits64 (v# 1)) (.let_ (v# 3) (.let_ (v# 3) tn)))))
        (.ite (v# 2) (.f64 c2) (.f64 c1)))) (.word 0x7fffffffffffffff#64))
    (.and (v# 6) (.word 0x8000000000000000#64)))

/-- The far quotients, and the program `S` for the rest. -/
def farIR (c2 c1 : Nat) (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64) (S : Exp [.f64, .f64] .f64)
    (name : String) : Exp Flat .f64 :=
  .ite (.expect (.ult (.or (.or (.isub (v# 1) (.word 1#64)) (.isub (v# 0) (.word 0x0380000000000000#64)))
      (.or (.isub (.word 0x7fefffffffffffff#64) (v# 0))
        (.isub (.isub (v# 0) (v# 1)) (.word 0x0370000000000000#64)))) (.word 0x8000000000000000#64)) true)
    (farValIR c2 c1 tn) (restIR S name)

/-- The magnitude on the words. -/
def farMag (v2 v1 : Binary64) (tnF : Binary64 → Binary64 → Binary64) (y x : Binary64) : Binary64 :=
  if (bits64 x).toNat < (0x8000000000000000#64).toNat then
    (if (absW x).toNat < (absW y).toNat then v2 else tnF (d64 (absW y).toNat) (d64 (absW x).toNat))
  else (if (absW x).toNat < (absW y).toNat then v2 else v1)

/-- The value on the words. -/
def farVal (c2 c1 : Nat) (tnF : Binary64 → Binary64 → Binary64) (y x : Binary64) : Binary64 :=
  d64 (((bits64 (farMag (d64 c2) (d64 c1) tnF y x) &&& 0x7fffffffffffffff#64) |||
    (bits64 y &&& 0x8000000000000000#64)).toNat)

theorem bits_d64 (w : BitVec 64) : bits64 (d64 w.toNat) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [sp64_bits, toNatBits_ofNatBits_lt _ w.isLt]

theorem farIR_eval {c2 c1 : Nat} {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnF : Binary64 → Binary64 → Binary64}
    (htn : Tiny64OK (fun w => ExecFloat.Binary.ofNatBits w) tn tnF) (S : Exp [.f64, .f64] .f64)
    (name : String) (y x : Binary64) :
    (farIR c2 c1 tn S name).eval (flatEnv y x) =
      if (farT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat then farVal c2 c1 tnF y x
      else S.eval (.cons x (.cons y .nil)) := by
  have h : (farValIR c2 c1 tn).eval (flatEnv y x) = farVal c2 c1 tnF y x := by
    have ht : ∀ (a b : BitVec 64) (ρ : Env Flat), tn.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons b (.cons a (.cons (d64 b.toNat) (.cons (d64 a.toNat) ρ)))) =
        tnF (d64 a.toNat) (d64 b.toNat) := fun a b ρ => by
      have := htn (d64 a.toNat) (d64 b.toNat) ρ
      rwa [bits_d64, bits_d64] at this
    unfold farVal farMag flatEnv flatLo flatHi Exp.eval
    simp only [farValIR, Exp.evalP, Env.get, ht, decide_eq_true_eq]
    split_ifs <;> rfl
  rw [← h, ← restIR_eval S name]
  unfold flatEnv farT Exp.eval
  simp only [farIR, Exp.evalP, Env.get, decide_eq_true_eq]

/-- What the test says. -/
theorem farT_spec {y x : Binary64}
    (h : (farT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat) :
    1 ≤ (flatLo y x).toNat ∧ 0x0380000000000000 ≤ (flatHi y x).toNat ∧
      (flatHi y x).toNat < 0x7ff0000000000000 ∧
      ¬ (flatHi y x - flatLo y x).toNat < 0x0370000000000000 := by
  have h1 : (flatHi y x).toNat < 2 ^ 63 := by unfold flatHi; split_ifs <;> exact absW_lt _
  have h2 := flatLo_le y x
  obtain ⟨h3, h4⟩ := clear_or h
  obtain ⟨k1, k2⟩ := clear_or h3
  obtain ⟨k3, k4⟩ := clear_or h4
  clear h h3 h4
  generalize flatLo y x = lo at *
  generalize flatHi y x = hi at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · clear k2 k3 k4; bv_omega
  · clear k1 k3 k4; bv_omega
  · clear k1 k2 k4; bv_omega
  · clear k1 k2 k3; bv_omega

/-- The general case of `atan2` (`k` its clamps) on a far quotient. -/
theorem a2GenK_far {α : Type} (k : Binary64 → α) (tnF : Binary64 → Binary64 → α)
    (tF : Binary64 → Binary64 → Bool → Bool → α) {y x : Binary64}
    (h : (farT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat) :
    a2GenK k tnF tF (bits64 x) (absW x) (absW y) =
      if (bits64 x).toNat < (0x8000000000000000#64).toNat then
        (if (absW x).toNat < (absW y).toNat then k (d64 wPI2h)
          else tnF (d64 (absW y).toNat) (d64 (absW x).toNat))
      else (if (absW x).toNat < (absW y).toNat then k (d64 wPI2h) else k (d64 wPIh)) := by
  obtain ⟨-, h2, -, h4⟩ := farT_spec h
  clear h
  unfold flatLo flatHi at *
  unfold a2GenK
  have hs : (BitVec.ofNat 64 wScT).toNat = 0x0380000000000000 := rfl
  have ht : (BitVec.ofNat 64 wTiny).toNat = 0x0370000000000000 := rfl
  by_cases hc : (absW x).toNat < (absW y).toNat
  · simp only [hc, ite_true] at h2 h4
    simp only [hc, decide_true, ite_true, hs, ht, not_lt.2 h2, decide_false, Bool.false_eq_true, ite_false,
      bits_d64, h4, decide_eq_true_eq]
  · simp only [hc, ite_false] at h2 h4
    simp only [hc, decide_true, ite_true, hs, ht, not_lt.2 h2, decide_false, Bool.false_eq_true, ite_false,
      bits_d64, h4, decide_eq_true_eq]

/-- Both operands of a far quotient are finite and nonzero, as the shells test them. -/
theorem far_words {y x : Binary64}
    (h : (farT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat) :
    (absW y).toNat < (0x7ff0000000000001#64).toNat ∧ (absW x).toNat < (0x7ff0000000000001#64).toNat ∧
      (absW y).toNat < (0x7ff0000000000000#64).toNat ∧ (absW x).toNat < (0x7ff0000000000000#64).toNat ∧
      ¬ (absW y).toNat < (1#64).toNat ∧ ¬ (absW x).toNat < (1#64).toNat := by
  obtain ⟨h1, -, h3, -⟩ := farT_spec h
  clear h
  have t0 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  have t1 : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
  have t2 : (1#64).toNat = 1 := rfl
  rw [t0, t1, t2]
  unfold flatLo flatHi at *
  split_ifs at h1 h3 with hc <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The far quotients of an `atan2`** are the program's own. -/
theorem farIR_atan2 {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnF : Binary64 → Binary64 → Binary64}
    (htn : Tiny64OK (fun w => ExecFloat.Binary.ofNatBits w) tn tnF)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64}
    {tF : Binary64 → Binary64 → Bool → Bool → Binary64}
    (htl : Tail64OK (fun w => ExecFloat.Binary.ofNatBits w) tl tF) (name nm : String) (y x : Binary64) :
    (farIR wPI2h wPIh tn (atan2Fn tn tl nm).body name).eval (flatEnv y x) =
      (atan2Fn tn tl nm).run y x := by
  rw [farIR_eval htn]
  split_ifs with h
  swap
  · rfl
  rw [atan2Fn_run htn htl]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := far_words h
  have e : a2Mag (a2Gen tnF tF) (bits64 x) (absW x) (absW y) =
      farMag (d64 wPI2h) (d64 wPIh) tnF y x := by
    unfold a2Mag a2Gen
    rw [ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6]
    exact a2GenK_far id tnF tF h
  unfold atan2G
  dsimp only
  rw [ite_eq_left h1, ite_eq_left h2, e]
  rfl

end Mathri.Atan2
