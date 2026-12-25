/-
The binary64 `asinh` and `acosh` on the half-angle kernel (`asHalfFn`, `acHalfFn`), and their errors:
`hrKer` of `Mathri.Asinh.F64.HalfRoot` on the arguments of `HalfRootRed`,

    asinh:  2^-26 ≤ |x| < 2^28:  a = |x|,    r = √fma(a, a, 1),   hrKer(a, 1 + r, r + a), the sign of x
    acosh:  1 < x < 2^12:        M = x + 1,  r = √((x - 1)·M),    hrKer(r, M, r + x)

and elsewhere a program of at least the same accuracy, in line. No table, one division and
one square root; FMA.
-/
module

public import Mathri.Asinh.F64.HalfRootRed
public import Mathri.Asinh.F64.HalfAtanh
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `hrKer` on `[X, M, N, …]`. -/
def hrKerIR (H : HalfPoly) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- kk: [X, M, N, …]
  .note (.rem "log X = k*log 2 + 2*artanh(s) for X = 2^k*(1 + s)/(1 - s): s = N/M for k = 0, where") <|
  .note (.rem "X - 1 would cancel, else (X - P)/(X + P), P = 2^k") <|
  .let_ "kk" (.shr (.iadd (.bits64 (v# 0)) (.word wHrSel)) 52)
  -- P: [kk, X, M, N, …]
  (.let_ "P" (.ofBits64 (.shl (v# 0) 52))
  -- n1: [P, kk, X, M, N, …]
  (.let_ "n1" (.sub64 (v# 2) (v# 0))
  -- d1: [n1, P, kk, X, M, N, …]
  (.let_ "d1" (.add64 (v# 3) (v# 1))
  -- n: [d1, n1, P, kk, X, M, N, …]
  (.let_ "n" (.ite (.ult (.word 0) (.isub (v# 3) (.word 1023#64))) (v# 1) (v# 6))
  -- d: [n, d1, n1, P, kk, X, M, N, …]
  (.let_ "d" (.ite (.ult (.word 0) (.isub (v# 4) (.word 1023#64))) (v# 1) (v# 6))
  -- s: [d, n, d1, n1, P, kk, X, M, N, …]
  (.let_ "s" (.div64 (v# 1) (v# 0))
  -- t: [s, d, n, d1, n1, P, kk, X, M, N, …]
  (.let_ "t" (.mul64 (v# 0) (v# 0))
  -- sL: [t, s, d, n, d1, n1, P, kk, X, M, N, …]
  (.note (.rem "artanh(s) ~= s + s*t*Q(t), t = s^2") <|
  .let_ "sL" (.add64 (v# 1) (v# 1))
  -- t: [sL, t, s, d, n, d1, n1, P, kk, X, M, N, …]
  (.let_ "t" (v# 1)
  -- q: [t, sL, t, s, d, n, d1, n1, P, kk, X, M, N, …]
  (.let_ "q" (H.ir _)
  -- [q, t, sL, t, s, d, n, d1, n1, P, kk, X, M, N, …]
  (.fma64 (.sub64 (.ofBits64 (.iadd (v# 10) (.word 0x4330000000000000#64))) (.f64 wMag)) (.f64 wLn2h)
    (.fma64 (.mul64 (v# 2) (v# 1)) (v# 0) (v# 2)))))))))))))

/-- `2^-26 ≤ |x| < 2^28`, by the word. -/
def asHDomIR : Exp [.f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e50000000000000#64))
    (.word 0x0360000000000000#64)

/-- `1 < x < 2^12`, by the word. -/
def acHDomIR : Exp [.f64] .bool :=
  .ult (.isub (.bits64 (v# 0)) (.word 0x3ff0000000000001#64)) (.word 0x00bfffffffffffff#64)

/-- `asinh` of `|x|`, with the sign of `x`; on `0` off the domain, as in `atHalfIR`. -/
def asHalfIR (H : HalfPoly) : Exp [.f64] .f64 :=
  -- a: [x]
  .note (.rem "asinh on 2^-26 <= |x| < 2^28 by the half-angle kernel: a = |x|, r = sqrt(1 + a^2),") <|
  .note (.rem "X = a + r, tanh(asinh(a)/2) = a/(1 + r) = N/M") <|
  .let_ "a" (.ite (.expect asHDomIR true) (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (.f64 0))
  -- r: [a, x]
  (.let_ "r" (.sqrt64 (.fma64 (v# 0) (v# 0) (.f64 wOne64)))
  -- N: [r, a, x]
  (.let_ "N" (v# 1)
  -- M: [N, r, a, x]
  (.let_ "M" (.add64 (.f64 wOne64) (v# 1))
  -- X: [M, N, r, a, x]
  (.let_ "X" (.add64 (v# 2) (v# 3))
  -- y: [X, M, N, r, a, x]
  (.let_ "y" (hrKerIR H)
  -- [y, X, M, N, r, a, x]
  (knSgnIR (v# 0) (v# 6)))))))

/-- `acosh`. -/
def acHalfIR (H : HalfPoly) : Exp [.f64] .f64 :=
  -- r: [x]
  .note (.rem "acosh on 1 < x < 2^12 by the half-angle kernel: r = sqrt(x^2 - 1), X = x + r,") <|
  .note (.rem "tanh(acosh(x)/2) = r/(x + 1) = N/M") <|
  .let_ "r" (.sqrt64 (.mul64 (.sub64 (v# 0) (.f64 wOne64)) (.add64 (v# 0) (.f64 wOne64))))
  -- M: [r, x]
  (.let_ "M" (.add64 (v# 1) (.f64 wOne64))
  -- X: [M, r, x]
  (.let_ "X" (.add64 (v# 1) (v# 2))
  -- [X, M, r, x]
  (hrKerIR H)))

/-- The programs, `g` elsewhere. -/
def asHalfFn (H : HalfPoly) (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.expect asHDomIR true) (asHalfIR H) g.body⟩

@[inherit_doc asHalfFn]
def acHalfFn (H : HalfPoly) (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.expect acHDomIR true) (acHalfIR H) g.body⟩

/-! ## Their meaning -/

theorem hrKerIR_eval (H : HalfPoly) {Γ : List Ty} (X M N : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    (hrKerIR H).evalP pool (.cons X (.cons M (.cons N ρ))) = hrKer H.Q N M X := by
  unfold hrKerIR
  simp only [Exp.evalP, Env.get, H.eval, decide_eq_true_eq]
  rfl

/-- The tests on the word of `x`. -/
def asHDom (x : Binary64) : Bool :=
  decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
    0x3e50000000000000#64).toNat < (0x0360000000000000#64).toNat)

@[inherit_doc asHDom]
def acHDom (x : Binary64) : Bool :=
  decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 0x3ff0000000000001#64).toNat <
    (0x00bfffffffffffff#64).toNat)

theorem asHalfFn_run (H : HalfPoly) (g : Fn1D) (name : String) (x : Binary64) :
    (asHalfFn H g name).run x = if asHDom x = true then
      a64Sgn (hrKer H.Q (asAbs x) (d64 wOne64 + asHR (asAbs x)) (asHR (asAbs x) + asAbs x)) x
      else g.run x := by
  have hd : asHDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asHDom x := by
    simp only [asHDomIR, Exp.evalP, Env.get]; rfl
  unfold asHalfFn Fn1D.run Exp.eval
  refine (expect_evalP hd).trans ?_
  rw [body_eval]
  by_cases h : asHDom x = true
  · rw [ite_eq_left h, ite_eq_left h]
    have ha : (Exp.ite (.expect asHDomIR true) (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (.f64 0)
        : Exp [.f64] .f64).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asAbs x := by
      rw [expect_evalP hd, ite_eq_left h]; rfl
    unfold asHalfIR
    rw [Exp.evalP, Exp.evalP, Exp.evalP, ha]
    simp only [knSgnIR, Exp.evalP, Env.get, hrKerIR_eval]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem acHalfFn_run (H : HalfPoly) (g : Fn1D) (name : String) (x : Binary64) :
    (acHalfFn H g name).run x = if acHDom x = true then
      hrKer H.Q (acHR x) (x + d64 wOne64) (acHR x + x) else g.run x := by
  have hd : acHDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = acHDom x := by
    simp only [acHDomIR, Exp.evalP, Env.get]; rfl
  have hk : (acHalfIR H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      hrKer H.Q (acHR x) (x + d64 wOne64) (acHR x + x) := by
    unfold acHalfIR
    simp only [Exp.evalP, Env.get, hrKerIR_eval]
    rfl
  unfold acHalfFn Fn1D.run Exp.eval
  rw [Exp.evalP, Exp.evalP, hd, body_eval, hk]

private theorem wa_28 : wordAbs 0x41b0000000000000 = 2 ^ (28 : ℤ) := by unfold wordAbs; norm_num
private theorem wa_12 : wordAbs 0x40b0000000000000 = 2 ^ (12 : ℤ) := by unfold wordAbs; norm_num
private theorem wa_m26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wa_1 : wordAbs 0x3ff0000000000001 = 1 + 1 / 2 ^ 52 := by unfold wordAbs; norm_num

/-- What the test of `asinh` says. -/
theorem asHDom_spec {x : Binary64} (h : asHDom x = true) :
    Fin64 x ∧ 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ 1 / 2 ^ 26 ≤ |val x| ∧
      |val x| ≤ 2 ^ (28 : ℤ) := by
  have h1 := of_decide_eq_true h
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, ha, show (0x3e50000000000000#64).toNat = 0x3e50000000000000 from rfl,
    show (0x0360000000000000#64).toNat = 0x0360000000000000 from rfl] at h1
  have h3 : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x41b0000000000000 := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have c26 := word_cmp hf (c := 0x3e50000000000000) (by norm_num)
  have c1 := word_cmp hf (c := 0x41b0000000000000) (by norm_num)
  rw [wa_m26] at c26; rw [wa_28] at c1
  refine ⟨hf, by omega, ?_, (c1.1 h3.2).le⟩
  rcases Nat.lt_or_eq_of_le h3.1 with h | h
  · exact (c26.2.2 h).le
  · exact (c26.2.1 h.symm).ge

/-- What the test of `acosh` says. -/
theorem acHDom_spec {x : Binary64} (h : acHDom x = true) :
    Fin64 x ∧ 1 + 1 / 2 ^ 52 ≤ val x ∧ val x ≤ 2 ^ (12 : ℤ) := by
  have h1 := of_decide_eq_true h
  have hw := toNatBits_lt64 x
  have hb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  rw [BitVec.toNat_sub, hb,
    show (0x3ff0000000000001#64).toNat = 0x3ff0000000000001 from rfl,
    show (0x00bfffffffffffff#64).toNat = 0x00bfffffffffffff from rfl] at h1
  have h3 : 0x3ff0000000000001 ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 0x40b0000000000000 := by omega
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hp := (sign_word hf (by omega)).1 (by omega)
  have c0 := word_cmp hf (c := 0x3ff0000000000001) (by norm_num)
  have c1 := word_cmp hf (c := 0x40b0000000000000) (by norm_num)
  rw [wa_1, abs_of_pos hp, hm] at c0
  rw [wa_12, abs_of_pos hp, hm] at c1
  refine ⟨hf, ?_, (c1.1 h3.2).le⟩
  rcases Nat.lt_or_eq_of_le h3.1 with h | h
  · exact (c0.2.2 h).le
  · exact (c0.2.1 h.symm).ge

/-! ## The functions -/

/-- A more accurate program is within `2^q` ulp. -/
theorem asinh_mono {f : Binary64 → Binary64} {p q : ℤ} (hpq : p ≤ q)
    (h : AsinhSpec64 f p) : AsinhSpec64 f q :=
  ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) hpq) (ulp_nonneg _))⟩, h.2⟩

@[inherit_doc asinh_mono]
theorem acosh_mono {f : Binary64 → Binary64} {p q : ℤ} (hpq : p ≤ q)
    (h : AcoshSpec64 f p) : AcoshSpec64 f q :=
  ⟨fun x hx h1 => ⟨(h.1 x hx h1).1, (h.1 x hx h1).2.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) hpq) (ulp_nonneg _))⟩, h.2⟩

/-- **`asinh` on the half-angle kernel** is within `2^p` ulp, for a polynomial good enough, around a program
that is. -/
theorem asHalfFn_spec {H : HalfPoly} {ε : ℝ} {p : ℤ} (hQ : HalfQ H.Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    (hp : 101 / 100 * ε + 785 / 100 * hU ≤ 2 ^ p * 2 ^ (-53 : ℤ)) {g : Fn1D} (hg : AsinhSpec64 g.run p)
    (name : String) : AsinhSpec64 (asHalfFn H g name).run p := by
  have hr := asHalfFn_run H g name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ asHDom x = true → (asHalfFn H g name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : asHDom x = true
    · rw [hr, ite_eq_left hd]
      obtain ⟨-, hn, h26, hbig⟩ := asHDom_spec hd
      obtain ⟨fa, va⟩ := Mathri.Log.lfAbs_spec hx
      replace va : val (asAbs x) = |val x| := va
      replace fa : Fin64 (asAbs x) := fa
      rw [← va] at h26 hbig
      obtain ⟨f, h⟩ := asHalf_spec hQ hε0 hε fa h26 (hbig.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      have h2 := rel_ulp (Real.arsinh_nonneg_iff.2 (le_trans (by norm_num) h26)) h hp
      rw [va, (sp64_abs hx hn).2.2.2] at h2
      exact sp64_oddP Real.arsinh_neg hx hn f h2
    · rw [off x hd]; exact hs x hx
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => not_fin_nan hx (asHDom_spec h).1)]; exact e3 x hx
  · rw [off x (fun h => by
      have := (asHDom_spec h).2.2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

/-- **`acosh` on the half-angle kernel**, likewise. -/
theorem acHalfFn_spec {H : HalfPoly} {ε : ℝ} {p : ℤ} (hQ : HalfQ H.Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    (hp : 101 / 100 * ε + 785 / 100 * hU ≤ 2 ^ p * 2 ^ (-53 : ℤ)) {g : Fn1D} (hg : AcoshSpec64 g.run p)
    (name : String) : AcoshSpec64 (acHalfFn H g name).run p := by
  have hr := acHalfFn_run H g name
  obtain ⟨hs, e1, e2⟩ := hg
  have off : ∀ x, ¬ acHDom x = true → (acHalfFn H g name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hd : acHDom x = true
    · rw [hr, ite_eq_left hd]
      obtain ⟨-, h2, h3⟩ := acHDom_spec hd
      obtain ⟨f, h⟩ := acHalf_spec hQ hε0 hε hx h2
        (h3.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      exact ⟨f, rel_ulp (Real.arcosh_nonneg h1) h hp⟩
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off x (fun h => hx ⟨(acHDom_spec h).1, le_trans (by norm_num) (acHDom_spec h).2.1⟩)]
    exact e2 x hx hi

end Mathri.Asinh
