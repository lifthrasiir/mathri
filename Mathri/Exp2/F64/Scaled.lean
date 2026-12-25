/-
The neighbour test and the rounding test of the binary64 `exp2`, `exp` and `exp10` on `t` scaled to
`[1, 2)`: `t = h·2^k`, and from the same `q`

    h = (bits(t) & (2^52 - 1)) + bits(1);  e = bits(t) - bits(h)       e = k·2^52
    the ends lo, hi or the result y of h + h·q, and its test
    lo·2^k, hi·2^k or y·2^k                                            e added to the word

so that no value but the result depends on `k`: the tests hold up to the ends of the normal range
(`w`, half a unit of `t`, and the errors stay normal), and a lane of a vector outside the range
of the fast path makes no subnormal number, whose handling costs an x86 core over 100 cycles.

* `sclInIR`, the ends (`sclIn_spec`), with FMA or without. `w` is
  `Mathri.F64.nbrHalfR`, of the binade below for `h = 1` and `r < 0`: every `x < 0` near `0` has `h = 1`.
* `sclCRIR`, the rounding (`sclCR_spec`), without FMA.
-/
module

public import Mathri.F64.Nbr
public import Mathri.IR
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickTest
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.EndsX
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- `h`: `t` with the exponent of `1`. -/
def sclT (t : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0xfffffffffffff#64) + 0x3ff0000000000000#64).toNat

/-- `k·2^52`. -/
def sclE (t : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) - BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sclT t))

/-- `y·2^k`. -/
def sclA (y : Binary64) (e : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + e).toNat

/-- `h·q - w`. -/
def sclLo (f : Bool) (h q w : Binary64) : Binary64 :=
  match f with
  | true => ExecFloat.Binary.fma h q (-w)
  | false => h * q - w

/-- `h·q + w`. -/
def sclHi (f : Bool) (h q w : Binary64) : Binary64 :=
  match f with
  | true => ExecFloat.Binary.fma h q w
  | false => h * q + w

/-- The ends `lo` and `hi`, times `2^k`, when they pass the neighbour test, `z` otherwise. -/
def sclSel (t h lo hi : Binary64) (z : Binary64 × Binary64) : Binary64 × Binary64 :=
  let e := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) - BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h)
  if nbrOK lo hi then (sclA lo e, sclA hi e) else z

/-- The ends of `t + t·q` when they pass the neighbour test, `z` otherwise. -/
def sclIn (f : Bool) (K : BitVec 64) (t r q : Binary64) (z : Binary64 × Binary64) : Binary64 × Binary64 :=
  sclSel t (sclT t) (sclT t + sclLo f (sclT t) q (nbrHalfR K (sclT t) r))
    (sclT t + sclHi f (sclT t) q (nbrHalfR K (sclT t) r)) z

/-- `y = RN(h + p)` times `2^k` when it passes the rounding test with the factor `C`, `z` otherwise. -/
def sclCREnd (C : Nat) (t h p z : Binary64) : Binary64 :=
  let y := h + p
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y + ((h - y) + p) * d64 C)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) then
    sclA y (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) - BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h))
  else z

theorem sclIn_eq (f : Bool) (K : BitVec 64) (t r q : Binary64) (z : Binary64 × Binary64) :
    sclIn f K t r q z = if nbrOK (sclT t + sclLo f (sclT t) q (nbrHalfR K (sclT t) r))
        (sclT t + sclHi f (sclT t) q (nbrHalfR K (sclT t) r)) then
      (sclA (sclT t + sclLo f (sclT t) q (nbrHalfR K (sclT t) r)) (sclE t),
        sclA (sclT t + sclHi f (sclT t) q (nbrHalfR K (sclT t) r)) (sclE t)) else z := by
  simp only [sclIn, sclSel, sclE]

/-- `RN(t + t·q)` when it passes the rounding test with the factor `C`, `z` otherwise. -/
def sclCR (C : Nat) (t q z : Binary64) : Binary64 := sclCREnd C t (sclT t) (sclT t * q) z

/-! ## The programs -/

/-- `h`. -/
def sclTIR {Γ : List Ty} (t : Var Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.iadd (.and (.bits64 (.var t)) (.word 0xfffffffffffff#64)) (.word 0x3ff0000000000000#64))

/-- `sclSel` on `hi` (variable 0), `lo` (variable 1), `t` and `h`, `slow` on `[e, hi, lo, …]`. -/
def sclSelIR {Γ : List Ty} (t h : Var (.f64 :: .f64 :: Γ) .f64)
    (slow : Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ (.isub (.bits64 (.var t)) (.bits64 (.var h)))
    (.ite (.eq (.or (.isub (.isub (.bits64 (v# 1)) (.bits64 (v# 2))) (.word 1#64))
        (.shr (.xor (.bits64 (v# 2)) (.bits64 (v# 1))) 52)) (.word 0#64))
      (.tcons (.ofBits64 (.iadd (.bits64 (v# 2)) (v# 0)))
        (.tcons (.ofBits64 (.iadd (.bits64 (v# 1)) (v# 0))) .tnil)) slow)

theorem sclSelIR_eval {Γ : List Ty} (t h : Var (.f64 :: .f64 :: Γ) .f64)
    {slow : Exp (.u64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (lo hi : Binary64) (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons hi (.cons lo ρ))) = (z.1, z.2, ())) :
    (sclSelIR t h slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons hi (.cons lo ρ)) =
      ((sclSel ((Env.cons hi (.cons lo ρ)).get t) ((Env.cons hi (.cons lo ρ)).get h) lo hi z).1,
        (sclSel ((Env.cons hi (.cons lo ρ)).get t) ((Env.cons hi (.cons lo ρ)).get h) lo hi z).2, ()) := by
  simp only [sclSelIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold sclSel nbrOK sclA
  dsimp only
  split_ifs <;> rfl

/-- The factor or the product of the ends: `q` with FMA, `h·q` without. -/
def sclPIR (f : Bool) {Γ : List Ty} (h q : Var Γ .f64) : Exp Γ .f64 :=
  match f with
  | true => .var q
  | false => .mul64 (.var h) (.var q)

/-- `h + (h·q - w)` on `[p, w, h, …]`. -/
def sclLoIR (f : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  match f with
  | true => .add64 (v# 2) (.fma64 (v# 2) (v# 0) (.neg64 (v# 1)))
  | false => .add64 (v# 2) (.sub64 (v# 0) (v# 1))

/-- `h + (h·q + w)` on `[lo, p, w, h, …]`. -/
def sclHiIR (f : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  match f with
  | true => .add64 (v# 3) (.fma64 (v# 3) (v# 1) (v# 2))
  | false => .add64 (v# 3) (.add64 (v# 1) (v# 2))

/-- `w` on `[h, …]`. -/
def sclWIR {Γ : List Ty} (K : BitVec 64) (r : Var Γ .f64) : Exp (.f64 :: Γ) .f64 :=
  .ofBits64 (.isub (.and (.isub (.bits64 (v# 0)) (.shr (.bits64 (.var r.succ)) 63))
    (.word 0x7ff0000000000000#64)) (.word K))

/-- `sclIn`, `slow` on `[e, hi, lo, p, w, h, …]`. -/
def sclInIR (f : Bool) {Γ : List Ty} (K : BitVec 64) (t r q : Var Γ .f64)
    (slow : Exp (.u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp Γ (.tup [.f64, .f64]) :=
  .let_ (sclTIR t) (.let_ (sclWIR K r) (.let_ (sclPIR f (.succ .zero) q.succ.succ)
    (.let_ (sclLoIR f) (.let_ (sclHiIR f)
      (sclSelIR t.succ.succ.succ.succ.succ (.succ (.succ (.succ (.succ .zero)))) slow)))))

theorem sclInIR_eval (f : Bool) {Γ : List Ty} (K : BitVec 64) (t r q : Var Γ .f64)
    {slow : Exp (.u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c d g h, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d (.cons g (.cons h ρ)))))) = (z.1, z.2, ())) :
    (sclInIR f K t r q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((sclIn f K (ρ.get t) (ρ.get r) (ρ.get q) z).1, (sclIn f K (ρ.get t) (ρ.get r) (ρ.get q) z).2, ()) := by
  unfold sclInIR
  simp only [Exp.evalP]
  rw [sclSelIR_eval (z := z) _ _ _ _ _ (fun a => hz a _ _ _ _ _)]
  cases f <;> simp only [sclIn, sclTIR, sclWIR, sclPIR, sclLoIR, sclHiIR, Exp.evalP, Env.get, sclLo, sclHi,
    sclT, nbrHalfR]

/-- `sclCREnd` on `p` (variable 0) and `h` (variable 1), `slow` on `[d, y, p, h, …]`. -/
def sclCREndIR (C : Nat) {Γ : List Ty} (t : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- y: [y, p, h, …]
  .let_ (.add64 (v# 1) (v# 0))
  -- d: [d, y, p, h, …]
  (.let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.ite (.eq (.bits64 (.add64 (v# 1) (.mul64 (v# 0) (.f64 C)))) (.bits64 (v# 1)))
      (.ofBits64 (.iadd (.bits64 (v# 1)) (.isub (.bits64 (.var t.succ.succ.succ.succ)) (.bits64 (v# 3)))))
      slow))

theorem sclCREndIR_eval (C : Nat) {Γ : List Ty} (t : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64} (p h : Binary64) (ρ : Env Γ) {z : Binary64}
    (hz : ∀ a b, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons p (.cons h ρ)))) = z) :
    (sclCREndIR C t slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons p (.cons h ρ)) =
      sclCREnd C (ρ.get t) h p z := by
  simp only [sclCREndIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  rfl

/-- `sclCR`, `slow` on `[d, y, p, h, …]`. -/
def sclCRIR (C : Nat) {Γ : List Ty} (t q : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) : Exp Γ .f64 :=
  .let_ (sclTIR t) (.let_ (.mul64 (v# 0) (.var q.succ)) (sclCREndIR C t slow))

theorem sclCRIR_eval (C : Nat) {Γ : List Ty} (t q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64} (ρ : Env Γ) {z : Binary64}
    (hz : ∀ a b c d, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d ρ)))) = z) :
    (sclCRIR C t q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      sclCR C (ρ.get t) (ρ.get q) z := by
  unfold sclCRIR
  simp only [Exp.evalP]
  rw [sclCREndIR_eval (z := z) C _ _ _ _ (fun a b => hz a b _ _)]
  simp only [sclCR, sclTIR, Exp.evalP, Env.get, sclT]

/-- A pair of ends out of a program's value, for a pair the kernel need not look into. -/
theorem pair_run {e : Binary64 × Binary64 × Unit} {s : Binary64 × Binary64} (h : e = (s.1, s.2, ())) :
    (e.1, e.2.1) = s := by rw [h]

/-- `sclInIR_eval` for arguments with other names: the kernel compares them one by one. -/
theorem sclInIR_eval' (f : Bool) {Γ : List Ty} (K : BitVec 64) (t r q : Var Γ .f64)
    {slow : Exp (.u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c d g h, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d (.cons g (.cons h ρ)))))) = (z.1, z.2, ()))
    {t' r' q' : Binary64} (ht : ρ.get t = t') (hr : ρ.get r = r') (hq : ρ.get q = q') :
    (sclInIR f K t r q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((sclIn f K t' r' q' z).1, (sclIn f K t' r' q' z).2, ()) := by
  subst ht hr hq; exact sclInIR_eval f K t r q ρ hz

theorem sclCRIR_eval' (C : Nat) {Γ : List Ty} (t q : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64} (ρ : Env Γ) {z : Binary64}
    (hz : ∀ a b c d, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons d ρ)))) = z)
    {t' q' : Binary64} (ht : ρ.get t = t') (hq : ρ.get q = q') :
    (sclCRIR C t q slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = sclCR C t' q' z := by
  subst ht hq; exact sclCRIR_eval C t q ρ hz

/-! ## The scaling -/

/-- `t = h·2^k`. -/
theorem sclT_spec {t : Binary64} (ft : Fin64 t) (h1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ val t)
    (h2 : val t ≤ 2 ^ (1021 : ℤ)) :
    ∃ k : ℤ, -1021 ≤ k ∧ k ≤ 1021 ∧ sclE t = BitVec.ofInt 64 (k * 2 ^ 52) ∧ Fin64 (sclT t) ∧
      (∃ m < 2 ^ 52, ExecFloat.Binary.toNatBits (sclT t) = 1023 * 2 ^ 52 + m ∧
        val (sclT t) = 1 + (m : ℝ) / 2 ^ 52) ∧ val t = val (sclT t) * 2 ^ k := by
  have h0 : 0 < val t := (two_zpow_pos _).trans_le h1
  obtain ⟨-, w1⟩ := word_pos ft h0
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t := by
    by_contra hc
    have h3 := abs_val_lt_of_word (x := t) (by omega)
    rw [abs_of_pos h0] at h3
    have h4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h3, h4]
  have vt := val_word ft (by omega)
  rw [ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at vt
  unfold sclE
  have hb : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0xfffffffffffff#64) +
      0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 + ExecFloat.Binary.toNatBits t % 2 ^ 52 := by
    rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits t) (by norm_num : 0 < 2 ^ 52)
    rw [Nat.mod_eq_of_lt (a := ExecFloat.Binary.toNatBits t) (by omega)]
    rw [Nat.add_comm]
    exact Nat.mod_eq_of_lt (by omega)
  have hs : sclT t = ExecFloat.Binary.ofNatBits (1023 * 2 ^ 52 + ExecFloat.Binary.toNatBits t % 2 ^ 52) := by
    unfold sclT; rw [hb]
  set n := ExecFloat.Binary.toNatBits t
  have bh : ExecFloat.Binary.toNatBits (sclT t) = 1023 * 2 ^ 52 + n % 2 ^ 52 := by
    rw [hs]; exact toNatBits_ofNatBits_lt _ (by omega)
  have fh : Fin64 (sclT t) := (fin_iff_word64 _).2 (by rw [bh]; omega)
  have vh := val_word fh (by rw [bh]; omega)
  rw [bh, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at vh
  unfold wordAbs at vh vt
  rw [show (1023 * 2 ^ 52 + n % 2 ^ 52) / 2 ^ 52 = 1023 by omega,
    show (1023 * 2 ^ 52 + n % 2 ^ 52) % 2 ^ 52 = n % 2 ^ 52 by omega] at vh
  have vh' : val (sclT t) = 1 + ((n % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 52 := by
    rw [vh, Nat.cast_add]; norm_num; ring
  obtain ⟨m1, m2⟩ : (0 : ℝ) ≤ ((n % 2 ^ 52 : ℕ) : ℝ) ∧ ((n % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 :=
    ⟨Nat.cast_nonneg _, by
      have := (Nat.cast_lt (α := ℝ)).2 (Nat.mod_lt n (Nat.two_pow_pos 52))
      rwa [Nat.cast_pow, Nat.cast_ofNat] at this⟩
  have e : val t = val (sclT t) * 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) := by
    rw [vt, vh, mul_assoc, ← zpow_add₀ (by norm_num), show ((1023 : ℕ) : ℤ) - 1075 +
      (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) = ((n / 2 ^ 52 : ℕ) : ℤ) - 1075 by omega]
  have hk := two_zpow_pos (((n / 2 ^ 52 : ℕ) : ℤ) - 1023)
  refine ⟨((n / 2 ^ 52 : ℕ) : ℤ) - 1023, ?_, ?_, ?_, fh, ⟨n % 2 ^ 52, Nat.mod_lt _ (by norm_num), bh, vh'⟩, e⟩
  · by_contra hc
    have h4 : (2 : ℝ) ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023 + 1) ≤ 2 ^ (-1021 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num), zpow_one] at h4
    have h5 : val t < 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) * 2 := by
      rw [e, mul_comm]
      refine mul_lt_mul_of_pos_left ?_ hk
      rw [vh']
      have := (div_lt_one (by norm_num : (0 : ℝ) < 2 ^ 52)).2 m2
      linarith only [this]
    exact lt_irrefl _ (h1.trans_lt (h5.trans_le h4))
  · by_contra hc
    have h4 : (2 : ℝ) ^ (1021 : ℤ) < 2 ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have h5 : (2 : ℝ) ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ val t := by
      rw [e]; refine le_mul_of_one_le_left hk.le ?_
      rw [vh']; linarith only [div_nonneg m1 (by norm_num : (0 : ℝ) ≤ 2 ^ 52)]
    exact lt_irrefl _ (h2.trans_lt (h4.trans_le h5))
  · rw [bh]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    push_cast; omega

/-- `y·2^k` is a binary64 number. -/
theorem sclA_spec {y : Binary64} (fy : Fin64 y) {k : ℤ} (hk1 : -1021 ≤ k) (hk2 : k ≤ 1021)
    (h1 : 1 / 2 ≤ val y) (h2 : val y < 4) :
    Fin64 (sclA y (BitVec.ofInt 64 (k * 2 ^ 52))) ∧
      val (sclA y (BitVec.ofInt 64 (k * 2 ^ 52))) = val y * 2 ^ k := by
  have hk := two_zpow_pos k
  refine scale_word fy k ?_ ?_ ?_
  · refine le_trans ?_ h1
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (k - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 * 2 ^ k := by rw [zpow_sub₀ (by norm_num)]; ring
      _ ≤ val y * 2 ^ k := mul_le_mul_of_nonneg_right h1 hk.le
  · calc val y * 2 ^ k < 4 * 2 ^ k := mul_lt_mul_of_pos_right h2 hk
      _ = 2 ^ (k + 2) := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
      _ ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The value over `2^k`. -/
private theorem scl_err {T Q Y H ε : ℝ} {k : ℤ} (hT : T = H * 2 ^ k)
    (hV : |T * Q + T - Y| ≤ ε * T) : |H * Q + H - Y * 2 ^ (-k)| ≤ ε * H := by
  have hk := two_zpow_pos k
  have e : T * Q + T - Y = (H * Q + H - Y * 2 ^ (-k)) * 2 ^ k := by
    rw [sub_mul, mul_assoc Y, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, hT]; ring
  rw [e, hT, abs_mul, abs_of_pos hk, ← mul_assoc] at hV
  exact le_of_mul_le_mul_right hV hk

/-! ## The neighbour test -/

/-- Two positive neighbours enclose strictly what is between them. -/
theorem enclX_next {lo hi : Binary64} {Y : ℝ} (fl : Fin64 lo) (fh : Fin64 hi)
    (hb : ExecFloat.Binary.toNatBits hi = ExecFloat.Binary.toNatBits lo + 1) (h0 : 0 < val lo)
    (h1 : val lo < Y) (h2 : Y < val hi) : EnclX lo hi Y := by
  have hgap : ∀ z : Binary64, Fin64 z → val lo < val z → val hi ≤ val z := by
    intro z fz hz
    obtain ⟨-, h3⟩ := (next_spec fl h0).2 z fz hz
    rwa [← hb, ExecFloat.Binary.ofNatBits_toNatBits] at h3
  refine enclX_of ⟨.inr ⟨fl, h1.le⟩, .inr ⟨fh, h2.le⟩, fun z fz k1 k2 => ?_⟩ (fun z fz h => ?_)
    (fun _ _ h => absurd h h0.ne') (fun h => absurd h (by linarith only [h0, h1]))
  · rcases k1 with k1 | ⟨-, k1⟩
    · exact absurd (k1 ▸ fl) ninf_not_fin
    rcases k2 with k2 | ⟨-, k2⟩
    · exact absurd (k2 ▸ fh) pinf_not_fin
    exact absurd (hgap z fz k1) (not_le.2 k2)
  · have := hgap z fz (by rw [h]; exact h1)
    rw [h] at this
    exact absurd this (not_le.2 h2)

/-- The rounding of a small value, against `2^-63`. -/
private theorem rnd_small {z : ℝ} (H : ℝ) (hH : 1 ≤ H)
    (hz' : |z| ≤ 1002 / 1000000 * H) : |Model.roundAt fmt z - z| ≤ 103 / 100 / 2 ^ 63 * H := by
  have e := roundAt_err z
  rw [u_val] at e
  have hη : η ≤ 1 / 2 ^ 100 := η_le.trans (by norm_num)
  have h1 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 100 * H := le_mul_of_one_le_right (by norm_num) hH
  refine e.trans ?_
  linarith only [hz', hη, h1]

/-- `h·q ∓ w`, by an FMA or two roundings. -/
private theorem sclB_spec (f : Bool) {h q w : Binary64} (fh : Fin64 h) (fq : Fin64 q) (fw : Fin64 w)
    (h1 : 1 ≤ val h) (h2 : val h < 2) (hq : |val q| ≤ 1001 / 1000000) (hw : |val w| ≤ 1 / 2 ^ 52) :
    (Fin64 (sclLo f h q w) ∧ |val (sclLo f h q w) - (val h * val q - val w)| ≤
        (if f then 103 / 100 else 206 / 100) / 2 ^ 63 * val h) ∧
      (Fin64 (sclHi f h q w) ∧ |val (sclHi f h q w) - (val h * val q + val w)| ≤
        (if f then 103 / 100 else 206 / 100) / 2 ^ 63 * val h) := by
  have ha : |val h| = val h := abs_of_nonneg (by linarith only [h1])
  have hm : |val h * val q| ≤ 1001 / 1000000 * val h := by
    rw [abs_mul, ha, mul_comm]; exact mul_le_mul_of_nonneg_right hq (by linarith only [h1])
  have h52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 10 ^ 12 * val h :=
    le_trans (by norm_num) (le_mul_of_one_le_right (by norm_num) h1)
  have big : ∀ z : ℝ, |z| ≤ 1 → |z| ≤ 2 ^ (1023 : ℤ) := fun z hz =>
    hz.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  have key : ∀ (p : ℝ) (c : Binary64), |p| ≤ 10011 / 10000000 * val h → |val c| ≤ 1 / 2 ^ 52 →
      |p + val c| ≤ 1002 / 1000000 * val h := fun p c hp hc =>
    (abs_add_le _ _).trans (by linarith only [hp, hc, h52, h1])
  have small : ∀ z : ℝ, |z| ≤ 1002 / 1000000 * val h → |z| ≤ 1 ∧ |z| ≤ 1002 / 1000000 * 2 := fun z hz =>
    ⟨by linarith only [hz, h2], by linarith only [hz, h2]⟩
  cases f
  · have m1 := small _ (hm.trans (by linarith only [h1]))
    have fp : Fin64 (h * q) := mul_fin fh fq (big _ m1.1)
    have ep := rnd_small _ h1 (hm.trans (by linarith only [h1]))
    rw [← mul_val fp] at ep
    have hp : |val (h * q)| ≤ 10011 / 10000000 * val h := by
      have := abs_le_of_sub ep; linarith only [this, hm, h1]
    have k1 := key _ (-w) hp (by rw [val_neg fw, abs_neg]; exact hw)
    rw [val_neg fw, ← sub_eq_add_neg] at k1
    have k2 := key _ w hp hw
    have f1 : Fin64 (h * q - w) := sub_fin fp fw (big _ (small _ k1).1)
    have f2 : Fin64 (h * q + w) := add_fin fp fw (big _ (small _ k2).1)
    have e1 := rnd_small _ h1 k1
    have e2 := rnd_small _ h1 k2
    rw [← sub_val f1] at e1
    rw [← add_val f2] at e2
    simp only [sclLo, sclHi, Bool.false_eq_true, ite_false]
    refine ⟨⟨f1, ?_⟩, f2, ?_⟩
    · have := abs_add_le (val (h * q - w) - (val (h * q) - val w)) (val (h * q) - val h * val q)
      rw [show val (h * q - w) - (val (h * q) - val w) + (val (h * q) - val h * val q) =
        val (h * q - w) - (val h * val q - val w) by ring] at this
      linarith only [this, e1, ep]
    · have := abs_add_le (val (h * q + w) - (val (h * q) + val w)) (val (h * q) - val h * val q)
      rw [show val (h * q + w) - (val (h * q) + val w) + (val (h * q) - val h * val q) =
        val (h * q + w) - (val h * val q + val w) by ring] at this
      linarith only [this, e2, ep]
  · have hm' : |val h * val q| ≤ 10011 / 10000000 * val h := hm.trans (by linarith only [h1])
    have k1 := key _ (-w) hm' (by rw [val_neg fw, abs_neg]; exact hw)
    have k2 := key _ w hm' hw
    have f1 : Fin64 (ExecFloat.Binary.fma h q (-w)) := fma_fin fh fq (neg_fin fw) (big _ (small _ k1).1)
    have f2 : Fin64 (ExecFloat.Binary.fma h q w) := fma_fin fh fq fw (big _ (small _ k2).1)
    have e1 := rnd_small _ h1 k1
    have e2 := rnd_small _ h1 k2
    rw [← fma_val f1, val_neg fw, ← sub_eq_add_neg] at e1
    rw [← fma_val f2] at e2
    simp only [sclLo, sclHi, ite_true]
    exact ⟨⟨f1, e1⟩, f2, e2⟩

/-- **The ends enclose strictly**, if those of the slow path `z` do, for `t + t·q` within `ε·t` of `Y`. -/
theorem sclIn_spec (f : Bool) {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {t q : Binary64} (r : Binary64) {z : Binary64 × Binary64} {Y ε : ℝ} (ft : Fin64 t)
    (fq : Fin64 q) (ht1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1021 : ℤ))
    (hq : |val q| ≤ 1001 / 1000000) (hV : |val t * val q + val t - Y| ≤ ε * val t)
    (hε : ε + (if f then 103 / 100 else 206 / 100) / 2 ^ 63 < (D : ℝ) / 2 ^ 107)
    (hz : EnclX z.1 z.2 Y) : EnclX (sclIn f K t r q z).1 (sclIn f K t r q z).2 Y := by
  obtain ⟨k, hk1, hk2, he, fh, ⟨m, hm, bh, vh⟩, vt⟩ := sclT_spec ft ht1 ht2
  rw [sclIn_eq, he]
  set h := sclT t
  have hm1 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ 52 := by positivity
  have hm2 : (m : ℝ) / 2 ^ 52 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hm
  have h1 : 1 ≤ val h := by linarith only [vh, hm1]
  have h2 : val h < 2 := by linarith only [vh, hm2]
  obtain ⟨fw, i, vw, i1, i2⟩ := nbrHalfR_spec hK hD0 hD r fh (le_trans (by
    rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1)
  replace i1 : 2 ^ i ≤ (1 : ℝ) / 2 ^ 52 := by linarith only [i1, h2]
  set w := nbrHalfR K h r
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDr' : (D : ℝ) ≤ 2 ^ 51 := by exact_mod_cast hD
  have hi := two_zpow_pos i
  have hwa : |val w| ≤ 1 / 2 ^ 52 := by
    have h3 : 0 ≤ 1 - (D : ℝ) / 2 ^ 53 := by linarith only [hDr']
    rw [vw, abs_of_nonneg (mul_nonneg hi.le h3)]
    have := mul_le_mul_of_nonneg_left (by linarith only [hDr] : 1 - (D : ℝ) / 2 ^ 53 ≤ 1) hi.le
    linarith only [this, i1]
  obtain ⟨⟨f1, e1⟩, f2, e2⟩ := sclB_spec f fh fq fw h1 h2 hq hwa
  set a := sclLo f h q w
  set b := sclHi f h q w
  set c := (if f then (103 : ℝ) / 100 else 206 / 100) / 2 ^ 63
  have hc : c ≤ 1 / 2 ^ 60 := by simp only [c]; split_ifs <;> norm_num
  have hch : c * val h ≤ 1 / 2 ^ 59 := by
    have := mul_le_mul hc h2.le (by linarith only [h1]) (by norm_num); linarith only [this]
  split_ifs with ho
  swap
  · exact hz
  have hhq : |val h * val q| ≤ 2 * (1001 / 1000000) :=
    pm (by rw [abs_of_nonneg (by linarith only [h1])]; exact h2.le) hq
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_le_of_sub e1)
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_le_of_sub e2)
  have n1 := abs_sub (val h * val q) (val w)
  have n2 := abs_add_le (val h * val q) (val w)
  have big : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fl : Fin64 (h + a) := add_fin fh f1 (by
    refine le_trans ?_ big
    rw [abs_le]; constructor <;> linarith only [a1, a2, n1, hhq, hwa, hch, h1, h2])
  have fg : Fin64 (h + b) := add_fin fh f2 (by
    refine le_trans ?_ big
    rw [abs_le]; constructor <;> linarith only [b1, b2, n2, hhq, hwa, hch, h1, h2])
  have vl := add_val fl
  have vg := add_val fg
  have near : ∀ v : ℝ, |v| ≤ 1 / 100 →
      9 / 10 ≤ Model.roundAt fmt (val h + v) ∧ Model.roundAt fmt (val h + v) < 3 := fun v hv => by
    have e := roundAt_err (val h + v)
    rw [u_val] at e
    have hη : η ≤ 1 / 2 ^ 100 := η_le.trans (by norm_num)
    have h3 : |val h + v| ≤ 3 := (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (by linarith only [h1])]; linarith only [hv, h2])
    obtain ⟨g1, g2⟩ := abs_le.1 e
    obtain ⟨g3, g4⟩ := abs_le.1 hv
    constructor <;> linarith only [g1, g2, g3, g4, h3, hη, h1, h2]
  obtain ⟨l1, l2⟩ := near (val a) (by rw [abs_le]; constructor <;> linarith only [a1, a2, n1, hhq, hwa, hch])
  obtain ⟨g1, g2⟩ := near (val b) (by rw [abs_le]; constructor <;> linarith only [b1, b2, n2, hhq, hwa, hch])
  rw [← vl] at l1 l2
  rw [← vg] at g1 g2
  have hl0 : 0 < val (h + a) := by linarith only [l1]
  obtain ⟨-, w1⟩ := word_pos fl hl0
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (h + a) := by
    by_contra hc
    have h3 := abs_val_lt_of_word (x := h + a) (by omega)
    rw [abs_of_pos hl0] at h3
    have h4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at h3 h4
    linarith only [h3, h4, l1]
  obtain ⟨-, y1, y2⟩ := nbr_core (δ := (D : ℝ) / 2 ^ 53) (V := val h * val q + val h) (w := val w)
    (e := ε * val h) (ε := c * val h) (Y := Y * 2 ^ (-k)) fl fg hn (by omega) ho vl vg
    (by rw [show val h + val a - (val h * val q + val h - val w) = val a - (val h * val q - val w) by ring]
        exact e1)
    (by rw [show val h + val b - (val h * val q + val h + val w) = val b - (val h * val q + val w) by ring]
        exact e2)
    vw (by linarith only [hDr']) (scl_err vt hV) (by
      have h3 := mul_lt_mul_of_pos_right hε (by linarith only [h1] : 0 < val h)
      have h4 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ (D : ℝ) / 2 ^ 107)
      linarith only [h3, h4])
  obtain ⟨fl', vl'⟩ := sclA_spec fl hk1 hk2 (by linarith only [l1]) (by linarith only [l2])
  obtain ⟨fg', vg'⟩ := sclA_spec fg hk1 hk2 (by linarith only [g1]) (by linarith only [g2])
  have hk := two_zpow_pos k
  have eY : Y * 2 ^ (-k) * 2 ^ k = Y := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have hl0' : 0 < val (sclA (h + a) (BitVec.ofInt 64 (k * 2 ^ 52))) := by rw [vl']; exact mul_pos hl0 hk
  refine enclX_next fl' fg' ?_ hl0' ?_ ?_
  · obtain ⟨hb, -⟩ := nbrOK_words ho (by omega)
    obtain ⟨-, w2⟩ := word_pos fl' hl0'
    unfold sclA at w2 ⊢
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _)] at w2 ⊢
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _), hb]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at w2 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [vl', ← eY]; exact mul_lt_mul_of_pos_right y1 hk
  · rw [vg', ← eY]; exact mul_lt_mul_of_pos_right y2 hk

/-! ## The rounding test, without FMA -/

theorem sclCR_eq (C : Nat) (t q z : Binary64) :
    sclCR C t q z = if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sclT t + sclT t * q +
        ((sclT t - (sclT t + sclT t * q)) + sclT t * q) * d64 C)) =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sclT t + sclT t * q)) then
      sclA (sclT t + sclT t * q) (sclE t) else z := by
  simp only [sclCR, sclCREnd, sclE]

/-- **`RN(Y)`**, if the slow path's result `z` is, for `t + t·q` within `(δ + 7/10)·2^-63·t` of `Y`. -/
theorem sclCR_spec {C : ℕ} {c δ : ℚ} (hC : decodes C (1 + c) = true) (hc1 : 1 / 2 ^ 8 ≤ c)
    (hc2 : c ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : (δ + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54))
    {t q z : Binary64} {Y : ℝ} (ft : Fin64 t) (fq : Fin64 q) (ht1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ val t)
    (ht2 : val t ≤ 2 ^ (1021 : ℤ)) (hq : |val q| ≤ 1001 / 1000000)
    (hV : |val t * val q + val t - Y| ≤ (δ + 7 / 10) / 2 ^ 63 * val t)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (sclCR C t q z) ∧ val (sclCR C t q z) = Model.roundAt fmt Y := by
  obtain ⟨k, hk1, hk2, he, fh, ⟨m, hm, -, vh⟩, vt⟩ := sclT_spec ft ht1 ht2
  replace hV := scl_err vt hV
  rw [sclCR_eq, he]
  set h := sclT t
  have hm1 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ 52 := by positivity
  have hm2 : (m : ℝ) / 2 ^ 52 < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hm
  have h1 : 1 ≤ val h := by linarith only [vh, hm1]
  have h2 : val h < 2 := by linarith only [vh, hm2]
  have big : ∀ x : ℝ, |x| ≤ 4 → |x| ≤ 2 ^ (1023 : ℤ) := fun x hx => hx.trans (by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fC, vC⟩ := of_decodes hC
  push_cast at vC
  have hc1' : (1 : ℝ) / 2 ^ 8 ≤ c := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have hc2' : (c : ℝ) ≤ 1 := by exact_mod_cast hc2
  have hδ0' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ0
  have hδ' : ((δ : ℝ) + 2) / 2 ^ 63 * (1002 / 1000) * (1 + c) ≤ c * ((1 - 1 / 1000) / 2 ^ 54) := by
    have := (Rat.cast_le (K := ℝ)).2 hδ; push_cast at this; exact this
  have hη : η ≤ 1 / 2 ^ 100 := η_le.trans (by norm_num)
  -- the product
  have hm : |val h * val q| ≤ 1001 / 1000000 * val h := by
    rw [abs_mul, abs_of_nonneg (by linarith only [h1]), mul_comm]
    exact mul_le_mul_of_nonneg_right hq (by linarith only [h1])
  have fp : Fin64 (h * q) := mul_fin fh fq (big _ (hm.trans (by linarith only [h2])))
  have ep := rnd_small _ h1 (hm.trans (by linarith only [h1]))
  rw [← mul_val fp] at ep
  have hp : |val (h * q)| ≤ 11 / 10000 * val h := by
    have := abs_le_of_sub ep; linarith only [this, hm, h1]
  have hVp : |val h + val (h * q) - Y * 2 ^ (-k)| ≤ ((δ : ℝ) + 2) / 2 ^ 63 * val h := by
    have := abs_add_le (val (h * q) - val h * val q) (val h * val q + val h - Y * 2 ^ (-k))
    rw [show val (h * q) - val h * val q + (val h * val q + val h - Y * 2 ^ (-k)) =
      val h + val (h * q) - Y * 2 ^ (-k) by ring] at this
    linarith only [this, ep, hV, h1]
  set p := h * q
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  -- y
  have fy : Fin64 (h + p) := add_fin fh fp (big _ (by
    rw [abs_le]; constructor <;> linarith only [p1, p2, h1, h2]))
  have vy := add_val fy
  have ey := roundAt_err (val h + val p)
  have hpos : |val h + val p| = val h + val p := abs_of_pos (by linarith only [p1, h1])
  rw [← vy, u_val, hpos] at ey
  set y := h + p
  obtain ⟨y1, y2⟩ := abs_le.1 ey
  have hy1 : val h * (1 - 12 / 10000) ≤ val y := by linarith only [y1, p1, p2, hη, h1]
  have hy2 : val y ≤ val h * (1 + 12 / 10000) := by linarith only [y2, p1, p2, hη, h1]
  -- h - y, exactly
  have fs : Fin64 (h - y) := sub_fin fh fy (big _ (by
    rw [abs_le]; constructor <;> linarith only [hy1, hy2, h1, h2]))
  have vs : val (h - y) = val h - val y := by
    rw [sub_val fs]
    exact sterbenz (onGrid_val fh) (onGrid_val fy) (by linarith only [hy1, h1])
      (by linarith only [hy2, h1])
  -- d = h + p - y, exactly
  have gd : OnGrid (val h + val p - val y) := by
    rw [vy]; exact add_err_onGrid (onGrid_val fh) (onGrid_val fp)
  have ed : val (h - y) + val p = val h + val p - val y := by rw [vs]; ring
  have hda : |val h + val p - val y| ≤ val h / 100 := by
    rw [abs_le]; constructor <;> linarith only [p1, p2, hy1, hy2, h1]
  have fd : Fin64 (h - y + p) := add_fin fs fp (big _ (by
    rw [ed]; exact hda.trans (by linarith only [h2])))
  have vd : val (h - y + p) = val h + val p - val y := by
    rw [add_exact fd (by rw [ed]; exact gd), ed]
  set d := h - y + p
  set V := val h + val p with hVd
  -- d·C
  have hC1 : (1 : ℝ) ≤ 1 + c := by linarith only [hc1', (by positivity : (0 : ℝ) < 1 / 2 ^ 8)]
  have hC2 : (1 : ℝ) + c ≤ 2 := by linarith only [hc2']
  have hdC : |val d * val (d64 C)| ≤ val h / 50 := by
    rw [vC, abs_mul, abs_of_nonneg (by linarith only [hC1] : (0 : ℝ) ≤ 1 + c), vd]
    have := mul_le_mul hda hC2 (by linarith only [hC1]) (by linarith only [h1])
    linarith only [this]
  have fm : Fin64 (d * d64 C) := mul_fin fd fC (big _ (hdC.trans (by linarith only [h2])))
  have em := roundAt_err (val d * val (d64 C))
  rw [← mul_val fm, vC] at em
  split_ifs with hb
  swap
  · exact hz
  obtain ⟨fw, vw⟩ := val_of_word_eq fy hb
  rw [add_val fw] at vw
  have hy900 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val y := by
    have h3 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine h3.trans ?_
    rw [zpow_neg_one]; linarith only [hy1, h1]
  have hCp : (0 : ℝ) < 1 + c := by linarith only [hC1]
  have hr : Model.roundAt fmt (Y * 2 ^ (-k)) = val y := by
    refine resTest (V := V) (d := val (d * d64 C) / (1 + c)) (c := c)
      (ε := (δ + 2) / 2 ^ 63 * (1002 / 1000)) (onGrid_val fy) hy900 hc1' hc2' (by positivity) hδ'
      (hVp.trans ?_) ?_ ?_
    · have : val h ≤ 1002 / 1000 * val y := by linarith only [hy1, h1]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ((δ : ℝ) + 2) / 2 ^ 63)
      linarith only [this]
    · rw [vd] at em
      rw [show val (d * d64 C) / (1 + c) - (V - val y) =
        (val (d * d64 C) - (V - val y) * (1 + c)) / (1 + c) by field_simp, abs_div,
        abs_of_pos hCp, div_le_iff₀ hCp]
      refine em.trans ?_
      rw [abs_mul, abs_of_pos hCp]
      have : η ≤ η * (1 + c) := le_mul_of_one_le_right (by positivity) hC1
      linarith only [this]
    · rw [mul_div_cancel₀ _ hCp.ne']; exact vw
  obtain ⟨fA, vA⟩ := sclA_spec fy hk1 hk2 (by linarith only [hy1, h1]) (by linarith only [hy2, h2])
  refine ⟨fA, ?_⟩
  have hk := two_zpow_pos k
  have eY : Y * 2 ^ (-k) * 2 ^ k = Y := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have hδ1 : ((δ : ℝ) + 2) / 2 ^ 63 ≤ 1 / 1000 := by
    have h3 := mul_le_mul_of_nonneg_left hC1 (by positivity : 0 ≤ ((δ : ℝ) + 2) / 2 ^ 63 * (1002 / 1000))
    have h4 := mul_le_mul_of_nonneg_right hc2' (by norm_num : (0 : ℝ) ≤ (1 - 1 / 1000) / 2 ^ 54)
    have h5 : (1 : ℝ) * ((1 - 1 / 1000) / 2 ^ 54) ≤ 1 / 1000 := by norm_num
    linarith only [h3, hδ', h4, h5, (by positivity : 0 ≤ ((δ : ℝ) + 2) / 2 ^ 63)]
  have hY0 : 1 / 2 ≤ Y * 2 ^ (-k) := by
    have h3 := mul_le_mul_of_nonneg_right hδ1 (by linarith only [h1] : 0 ≤ val h)
    linarith only [(abs_le.1 hVp).2, h3, p1, h1]
  rw [vA, ← hr]
  conv_rhs => rw [← eY]
  refine (roundAt_mul_two_zpow k ?_ ?_).symm
  · rw [abs_of_pos (by linarith only [hY0])]
    refine le_trans ?_ hY0
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [abs_of_pos (mul_pos (by linarith only [hY0]) hk)]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (k - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 * 2 ^ k := by rw [zpow_sub₀ (by norm_num)]; ring
      _ ≤ Y * 2 ^ (-k) * 2 ^ k := mul_le_mul_of_nonneg_right hY0 hk.le

end Mathri.Exp2
