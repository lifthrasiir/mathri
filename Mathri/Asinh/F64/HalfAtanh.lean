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

/-- `1 - 2^-52`, the first number past the domain. -/
def wAtHi : BitVec 64 := 0x3feffffffffffffe#64

/-- `atHalf` of `|x|`, with the sign of `x`. In the lanes below `lo`, among others in a vector, it runs on `0`:
the square of a tiny number would underflow, which is slow. -/
def atHalfIR (H : HalfPoly) (lo : BitVec 64) : Exp [.f64] .f64 :=
  -- a: [x]
  .note (.rem "atanh by the half-angle kernel: a = |x|, (1 + a)/(1 - a) = P*(1 + s)/(1 - s) with") <|
  .note (.rem "P = 2^k, so s = (a*A + B)/(a*B + A), A = 1 + P, B = 1 - P") <|
  .let_ "a" (.ite (.expect (tinyIR lo) false) (.f64 0) (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
  -- kk: [a, x]
  (.let_ "kk" (.shr (.iadd (.isub (.bits64 (.add64 (.f64 wOne64) (v# 0))) (.bits64 (.sub64 (.f64 wOne64) (v# 0))))
    (.word wAtSel)) 52)
  -- P: [kk, a, x]
  (.let_ "P" (.ofBits64 (.shl (v# 0) 52))
  -- A: [P, kk, a, x]
  (.let_ "A" (.add64 (.f64 wOne64) (v# 0))
  -- B: [A, P, kk, a, x]
  (.let_ "B" (.sub64 (.f64 wOne64) (v# 1))
  -- s: [B, A, P, kk, a, x]
  (.let_ "s" (.div64 (.fma64 (v# 4) (v# 1) (v# 0)) (.fma64 (v# 4) (v# 0) (v# 1)))
  -- t: [s, B, A, P, kk, a, x]
  (.note (.rem "k/2*log 2 + artanh(s), artanh(s) ~= s + s*t*Q(t), t = s^2") <|
  .let_ "t" (.mul64 (v# 0) (v# 0))
  -- q: [t, s, B, A, P, kk, a, x]
  (.let_ "q" (H.ir _)
  -- [q, t, s, B, A, P, kk, a, x]
  (knSgnIR (.fma64 (.sub64 (.ofBits64 (.iadd (v# 6) (.word 0x4330000000000000#64))) (.f64 wMag)) (.f64 wHalfLn2)
    (.fma64 (.mul64 (v# 2) (v# 1)) (v# 0) (v# 2))) (v# 8)))))))))

/-- The program: `x` itself below `lo`, `g` past the domain. The two tests and the choice in the kernel
compare one word, with one difference between them. -/
def atHalfFn (H : HalfPoly) (lo : BitVec 64) (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (tinyIR lo) false) (v# 0) (.ite (.expect (tinyIR wAtHi) true) (atHalfIR H lo) g.body)⟩

/-! ## Its meaning -/

/-- `lo ≤ |x| ≤ 1 - 3·2^-53`, by the word. -/
def AhDom (lo : BitVec 64) (x : Binary64) : Prop :=
  lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAtHi.toNat

theorem atHalfFn_run (H : HalfPoly) (lo : BitVec 64) (g : Fn1D) (name : String) (x : Binary64) :
    (AhDom lo x → (atHalfFn H lo g name).run x = a64Sgn (atHalf wHalfLn2 H.Q (asAbs x)) x) ∧
      (¬ AhDom lo x → (atHalfFn H lo g name).run x = (tinyFn lo g "").run x) := by
  have e : (atHalfFn H lo g name).run x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat then x
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < wAtHi.toNat then
        (atHalfIR H lo).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) else g.run x := by
    unfold atHalfFn Fn1D.run Exp.eval
    refine (expect_evalP (tinyIR_eval lo x)).trans ?_
    rw [expect_evalP (tinyIR_eval wAtHi x), body_eval]
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [e]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right (Nat.not_lt.2 h.1), ite_eq_left h.2]
    have ha : (Exp.ite (.expect (tinyIR lo) false) (.f64 0)
        (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) : Exp [.f64] .f64).evalP
          (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asAbs x := by
      rw [expect_evalP (tinyIR_eval lo x), ite_eq_right (by rw [decide_eq_true_eq]; exact Nat.not_lt.2 h.1)]; rfl
    unfold atHalfIR
    rw [Exp.evalP, Exp.evalP, Exp.evalP, ha]
    simp only [knSgnIR, Exp.evalP, Env.get, H.eval]
    rfl
  · rw [tinyFn_run]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (fun h2 => h ⟨Nat.not_lt.1 h1, h2⟩)]

private theorem wa_lt1 : wordAbs 0x3feffffffffffffd = 1 - 3 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem wa_m26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num

/-- What the test says. -/
theorem AhDom.spec {lo : BitVec 64} (hl : 0x3e50000000000000 ≤ lo.toNat) {x : Binary64} (h : AhDom lo x) :
    Fin64 x ∧ 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ 1 / 2 ^ 26 ≤ |val x| ∧
      |val x| ≤ 1 - 3 / 2 ^ 53 := by
  have h3 : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3feffffffffffffd :=
    ⟨hl.trans h.1, Nat.le_of_lt_succ h.2⟩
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
that is, with `x` itself below `lo`. -/
theorem atHalfFn_spec {H : HalfPoly} {ε : ℝ} {p : ℤ} (hQ : HalfQ H.Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    (hp : 101 / 100 * ε + 39 / 10 * hU ≤ 2 ^ p * 2 ^ (-53 : ℤ)) {lo : BitVec 64}
    (hl : 0x3e50000000000000 ≤ lo.toNat) {g : Fn1D} (hg : AtanhSpec64 (tinyFn lo g "").run p)
    (name : String) : AtanhSpec64 (atHalfFn H lo g name).run p := by
  have hr := atHalfFn_run H lo g name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off := fun x => (hr x).2
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : AhDom lo x
    · rw [(hr x).1 hd]
      obtain ⟨-, hn, h26, hlt⟩ := hd.spec hl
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
      have h2 := (h.spec hl).2.2.2
      have h3 := (word_cmp (h.spec hl).1 (c := 0x3ff0000000000000) (by norm_num)).2.1 (by decide +kernel)
      rw [h3, show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num] at h2; norm_num at h2)]
    exact e1
  · rw [off _ (fun h => by
      have h2 := (h.spec hl).2.2.2
      have h3 := (word_cmp (h.spec hl).1 (c := 0x3ff0000000000000) (by norm_num)).2.1 (by decide +kernel)
      rw [h3, show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num] at h2; norm_num at h2)]
    exact e2
  · rw [off x (fun h => hx ⟨(h.spec hl).1, (h.spec hl).2.2.2.trans (by norm_num)⟩)]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (h.spec hl).2.2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Asinh
