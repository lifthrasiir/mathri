/-
The binary64 `atanh` on the half-angle kernel (`atHalfFn`), and its error (`atHalfFn_spec`): `atHalf` of
`Mathri.Asinh.F64.HalfAtanhKer` at `|x|`, with the sign of `x`, for `lo ≤ |x| ≤ 1 - 3·2^-53`,
`lo ≥ 2^-26`; elsewhere a program of at least the same accuracy, in line. No table, one division; FMA.
-/
module

public import Mathri.Asinh.F64.HalfAtanhKer
public import Mathri.Asinh.F64.HalfPoly
public import Mathri.Asinh.F64.Near
public import Mathri.Asinh.F64.Shell
public import Mathri.Asinh.F64.Tiny
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The program -/

/-- `lo ≤ |x| ≤ 1 - 3·2^-53`, by the word, `wd` the width of the domain. -/
def ahDomIR (lo wd : BitVec 64) : Exp [.f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.word wd)

/-- `atHalf` of `|x|`, with the sign of `x`. Off the domain, in the other lanes of a vector, it runs on `0`:
the square of a tiny number would underflow, which is slow. -/
def atHalfIR (H : HalfPoly) (lo wd : BitVec 64) : Exp [.f64] .f64 :=
  -- a: [x]
  .let_ (.ite (ahDomIR lo wd) (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (.f64 0))
  -- kk: [a, x]
  (.let_ (.shr (.iadd (.isub (.bits64 (.add64 (.f64 wOne64) (v# 0))) (.bits64 (.sub64 (.f64 wOne64) (v# 0))))
    (.word wAtSel)) 52)
  -- P: [kk, a, x]
  (.let_ (.ofBits64 (.shl (v# 0) 52))
  -- A: [P, kk, a, x]
  (.let_ (.add64 (.f64 wOne64) (v# 0))
  -- B: [A, P, kk, a, x]
  (.let_ (.sub64 (.f64 wOne64) (v# 1))
  -- s: [B, A, P, kk, a, x]
  (.let_ (.div64 (.fma64 (v# 4) (v# 1) (v# 0)) (.fma64 (v# 4) (v# 0) (v# 1)))
  -- t: [s, B, A, P, kk, a, x]
  (.let_ (.mul64 (v# 0) (v# 0))
  -- q: [t, s, B, A, P, kk, a, x]
  (.let_ (H.ir _)
  -- [q, t, s, B, A, P, kk, a, x]
  (knSgnIR (.fma64 (.cvt64 (.isub (v# 6) (.word 1023#64))) (.f64 wHalfLn2)
    (.fma64 (.mul64 (v# 2) (v# 1)) (v# 0) (v# 2))) (v# 8)))))))))

/-- The program, `g` elsewhere. -/
def atHalfFn (H : HalfPoly) (lo wd : BitVec 64) (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (ahDomIR lo wd) true) (atHalfIR H lo wd) g.body⟩

/-! ## Its meaning -/

/-- The test on the word of `x`. -/
def ahDom (lo wd : BitVec 64) (x : Binary64) : Bool :=
  decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
    wd.toNat)

theorem atHalfFn_run (H : HalfPoly) (lo wd : BitVec 64) (g : Fn1D) (name : String) (x : Binary64) :
    (atHalfFn H lo wd g name).run x =
      if ahDom lo wd x = true then a64Sgn (atHalf wHalfLn2 H.Q (asAbs x)) x else g.run x := by
  have hd : (ahDomIR lo wd).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ahDom lo wd x := by
    simp only [ahDomIR, Exp.evalP, Env.get]; rfl
  unfold atHalfFn Fn1D.run Exp.eval
  refine (expect_evalP hd).trans ?_
  rw [body_eval]
  by_cases h : ahDom lo wd x = true
  · rw [ite_eq_left h, ite_eq_left h]
    have ha : (Exp.ite (ahDomIR lo wd) (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (.f64 0)
        : Exp [.f64] .f64).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asAbs x := by
      rw [ite_evalP hd, ite_eq_left h]; rfl
    unfold atHalfIR
    rw [Exp.evalP, ha]
    simp only [knSgnIR, Exp.evalP, Env.get, H.eval]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

private theorem wa_lt1 : wordAbs 0x3feffffffffffffd = 1 - 3 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem wa_m26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num

/-- The lower end of the domain and its width, in words. -/
def AhLo (lo wd : BitVec 64) : Prop := 0x3e50000000000000 ≤ lo.toNat ∧ lo.toNat + wd.toNat = 0x3feffffffffffffe

/-- What the test says. -/
theorem ahDom_spec {lo wd : BitVec 64} (hl : AhLo lo wd) {x : Binary64} (h : ahDom lo wd x = true) :
    Fin64 x ∧ 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ 1 / 2 ^ 26 ≤ |val x| ∧
      |val x| ≤ 1 - 3 / 2 ^ 53 := by
  have h1 := of_decide_eq_true h
  obtain ⟨l1, l2⟩ := hl
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, ha] at h1
  have h3 : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3feffffffffffffd := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have c26 := word_cmp hf (c := 0x3e50000000000000) (by norm_num)
  have c1 := word_cmp hf (c := 0x3feffffffffffffd) (by norm_num)
  rw [wa_m26] at c26; rw [wa_lt1] at c1
  refine ⟨hf, by omega, ?_, h3.2.lt_or_eq.elim (fun h => (c1.1 h).le) fun h => (c1.2.1 h).le⟩
  rcases Nat.lt_or_eq_of_le h3.1 with h | h
  · exact (c26.2.2 h).le
  · exact (c26.2.1 h.symm).ge

/-- A relative error in ulp. -/
theorem rel_ulp {r F c : ℝ} {p : ℤ} (hF : 0 ≤ F) (h : |r - F| ≤ c * F) (hc : c ≤ 2 ^ p * 2 ^ (-53 : ℤ)) :
    |r - F| ≤ 2 ^ p * ulp F := by
  have h1 := ulp_ge F
  rw [abs_of_nonneg hF] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (two_zpow_pos p).le
  have h3 := mul_le_mul_of_nonneg_right hc hF
  linarith only [h, h2, h3]

theorem ulp_nonneg (v : ℝ) : 0 ≤ ulp v :=
  (mul_nonneg (two_zpow_pos _).le (abs_nonneg v)).trans (ulp_ge v)

/-- A faithful program is within `2^p` ulp. -/
theorem atanh_mono {f : Binary64 → Binary64} {p q : ℤ} (hpq : p ≤ q)
    (h : AtanhSpec64 f p) : AtanhSpec64 f q :=
  ⟨fun x hx h1 => ⟨(h.1 x hx h1).1, (h.1 x hx h1).2.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) hpq) (ulp_nonneg _))⟩, h.2⟩

/-- **`atanh` on the half-angle kernel** is within `2^p` ulp, for a polynomial good enough, around a program
that is. -/
theorem atHalfFn_spec {H : HalfPoly} {ε : ℝ} {p : ℤ} (hQ : HalfQ H.Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    (hp : 101 / 100 * ε + 39 / 10 * hU ≤ 2 ^ p * 2 ^ (-53 : ℤ)) {lo wd : BitVec 64} (hl : AhLo lo wd) {g : Fn1D} (hg : AtanhSpec64 g.run p)
    (name : String) : AtanhSpec64 (atHalfFn H lo wd g name).run p := by
  have hr := atHalfFn_run H lo wd g name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ ahDom lo wd x = true → (atHalfFn H lo wd g name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : ahDom lo wd x = true
    · rw [hr, ite_eq_left hd]
      obtain ⟨-, hn, h26, hlt⟩ := ahDom_spec hl hd
      obtain ⟨fa, va⟩ := Mathri.Log.lfAbs_spec hx
      replace va : val (asAbs x) = |val x| := va
      replace fa : Fin64 (asAbs x) := fa
      rw [← va] at h26 hlt
      obtain ⟨f, h⟩ := atHalf_spec hQ hε0 hε fa h26 hlt
      have hF : 0 ≤ Real.artanh (val (asAbs x)) := by
        have h0 : 0 ≤ val (asAbs x) := le_trans (by norm_num) h26
        exact h0.trans (le_artanh h0 (by linarith only [hlt]))
      have h2 := rel_ulp hF h hp
      rw [va, (sp64_abs hx hn).2.2.2] at h2
      exact sp64_oddP artanh_odd hx hn f h2
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (fun h => by
      have h2 := (ahDom_spec hl h).2.2.2
      have h3 := (word_cmp (ahDom_spec hl h).1 (c := 0x3ff0000000000000) (by norm_num)).2.1 (by decide +kernel)
      rw [h3, show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num] at h2; norm_num at h2)]
    exact e1
  · rw [off _ (fun h => by
      have h2 := (ahDom_spec hl h).2.2.2
      have h3 := (word_cmp (ahDom_spec hl h).1 (c := 0x3ff0000000000000) (by norm_num)).2.1 (by decide +kernel)
      rw [h3, show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num] at h2; norm_num at h2)]
    exact e2
  · rw [off x (fun h => hx ⟨(ahDom_spec hl h).1, (ahDom_spec hl h).2.2.2.trans (by norm_num)⟩)]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (ahDom_spec hl h).2.2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Asinh
