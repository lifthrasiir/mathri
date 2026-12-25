/-
The binary64 `atanh` on the half-angle kernel (`atHalfFn`), and its error (`atHalfFn_spec`): `atHalf` of
`Mathri.Asinh.F64.HalfAtanhKer` at `|x|`, with the sign of `x`, for `2^-26 ≤ |x| < 1 - 2^-17`; elsewhere a program
of at least the same accuracy, called as a cold function. No table, one division; FMA.
-/
module

public import Mathri.Asinh.F64.HalfAtanhKer
public import Mathri.Asinh.F64.HalfPoly
public import Mathri.Asinh.F64.Near
public import Mathri.Asinh.F64.Shell
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The program -/

/-- `2^-26 ≤ |x| < 1 - 2^-17`, by the word. -/
def ahDomIR : Exp [.f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e50000000000000#64))
    (.word 0x019ffff000000000#64)

/-- `atHalf` of `|x|`, with the sign of `x`. -/
def atHalfIR (H : HalfPoly) : Exp [.f64] .f64 :=
  -- a: [x]
  .let_ (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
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

/-- The program, `g` elsewhere, printed as the cold function `cold`. -/
def atHalfFn (H : HalfPoly) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .ite (.expect ahDomIR true) (atHalfIR H) (g.cold cold (v# 0))⟩

/-! ## Its meaning -/

/-- The test on the word of `x`. -/
def ahDom (x : Binary64) : Bool :=
  decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
    0x3e50000000000000#64).toNat < (0x019ffff000000000#64).toNat)

theorem atHalfFn_run (H : HalfPoly) (g : Fn1D) (cold name : String) (x : Binary64) :
    (atHalfFn H g cold name).run x =
      if ahDom x = true then a64Sgn (atHalf wHalfLn2 H.Q (asAbs x)) x else g.run x := by
  have hd : ahDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ahDom x := by
    simp only [ahDomIR, Exp.evalP, Env.get]; rfl
  have hc := Fn1D.cold_eval g cold (v# 0) (.cons x .nil)
  have hk : (atHalfIR H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      a64Sgn (atHalf wHalfLn2 H.Q (asAbs x)) x := by
    unfold atHalfIR
    simp only [knSgnIR, Exp.evalP, Env.get, H.eval]
    rfl
  unfold atHalfFn Fn1D.run Exp.eval
  rw [Exp.evalP, Exp.evalP, hd, hc, hk]
  simp only [Exp.evalP, Env.get]
  rfl

private theorem wa_lt1 : wordAbs 0x3feffff000000000 = 1 - 1 / 2 ^ 17 := by unfold wordAbs; norm_num
private theorem wa_m26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num

/-- What the test says. -/
theorem ahDom_spec {x : Binary64} (h : ahDom x = true) :
    Fin64 x ∧ 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ 1 / 2 ^ 26 ≤ |val x| ∧
      |val x| ≤ 1 - 1 / 2 ^ 17 := by
  have h1 := of_decide_eq_true h
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, ha, show (0x3e50000000000000#64).toNat = 0x3e50000000000000 from rfl,
    show (0x019ffff000000000#64).toNat = 0x019ffff000000000 from rfl] at h1
  have h3 : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3feffff000000000 := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have c26 := word_cmp hf (c := 0x3e50000000000000) (by norm_num)
  have c1 := word_cmp hf (c := 0x3feffff000000000) (by norm_num)
  rw [wa_m26] at c26; rw [wa_lt1] at c1
  refine ⟨hf, by omega, ?_, (c1.1 h3.2).le⟩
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
    (hp : 101 / 100 * ε + 39 / 10 * hU ≤ 2 ^ p * 2 ^ (-53 : ℤ)) {g : Fn1D} (hg : AtanhSpec64 g.run p)
    (cold name : String) : AtanhSpec64 (atHalfFn H g cold name).run p := by
  have hr := atHalfFn_run H g cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ ahDom x = true → (atHalfFn H g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : ahDom x = true
    · rw [hr, ite_eq_left hd]
      obtain ⟨-, hn, h26, hlt⟩ := ahDom_spec hd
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
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => hx ⟨(ahDom_spec h).1, (ahDom_spec h).2.2.2.trans (by norm_num)⟩)]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (ahDom_spec h).2.2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Asinh
