/-
`cpown` and `ccompoundn` in binary64: the program of `Mathri.Complex.Pow.F64.Core` at the exponent
`n` rounded to binary64, which costs `2^-53` relatively, as an operation does (`pown_spec`).
-/
module

public import Mathri.Complex.Pow.F64.Core
import Mathri.Complex.Pow.F64.Main
import Mathri.Complex.Pow.F64.Ends
import Mathri.F64.Cvt
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Complex.Pown.F64

open FloatLib.Floats Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val cvt64F d64)
open Mathri.Complex.Log (off CLogSpec64 isNegZero64)
open Mathri.Complex.Pow
open Mathri.Complex.Pow.F64

/-- `u^n` by a program of `u^w`, in the context `[n, y, x]`. -/
def viaE (g : Fn4DI) : Exp [.u64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "the power with exponent n + i0, n rounded to binary64") <|
  .call (ps := [.f64, .f64, .f64, .f64]) (g.name ++ "_parts") .dontCare g.body
    (.tcons (v# 2) (.tcons (v# 1) (.tcons (.cvt64 (v# 0)) (.tcons (.f64 0) .tnil))))
    (params := ["x", "y", "u", "v"])

/-- `cpown` (`one = false`, where `n = 1` gives `z`) or `ccompoundn`, by a program of `u^w`. -/
def pownFn (name : String) (one : Bool) (g : Fn4DI) : Fn3NDI where
  name := name
  body := if one then viaE g
    else .note (.rem "n = 1: z itself, a NaN too") <|
      .ite (.expect (.eq (v# 0) (.word 1#64)) false) (pairE (v# 2) (v# 1)) (viaE g)

private theorem run_via {name : String} {one : Bool} {g : Fn4DI} (x y : Binary64) {n : BitVec 64}
    (h : one = false → n ≠ 1) : (pownFn name one g).run x y n = g.run x y (cvt64F n) (d64 0) := by
  cases one
  · have hc : ¬ (Exp.expect (.eq (v# 0) (.word 1#64)) false : Exp [.u64, .f64, .f64] .bool).eval
        (.cons n (.cons y (.cons x .nil))) = true := fun k => h rfl (decide_eq_true_iff.1 k)
    exact congrArg (fun r : (Ty.tup [.f64, .f64]).denote => (r.1, r.2.1))
      (ite_f (p := pairE (v# 2) (v# 1)) (q := viaE g) hc)
  · rfl

private theorem run_one {name : String} {g : Fn4DI} (x y : Binary64) :
    (pownFn name false g).run x y 1 = (x, y) := rfl

/-- `n` in binary64. -/
private theorem cvt_near (n : BitVec 64) :
    Fin64 (cvt64F n) ∧ |val (cvt64F n) - n.toInt| ≤ 1 / 2 ^ 53 * |(n.toInt : ℝ)| := by
  obtain ⟨f, v⟩ := F64.cvt64_spec n
  refine ⟨f, ?_⟩
  by_cases h0 : (n.toInt : ℝ) = 0
  · rw [v, h0, F64.roundAt_of_onGrid ⟨0, 0, by simp, by norm_num, by norm_num⟩]; simp
  have h1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
  obtain ⟨E, e1, e2⟩ := exists_mem_Ico_zpow (abs_pos.2 h0) (by norm_num : (1 : ℝ) < 2)
  have hE : 0 ≤ E := by
    by_contra hE
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_zero] at this
    linarith only [this, e2, h1]
  have hu := F64.ulp_le_of_lt h0 (E := E + 1) (by omega) e2
  have hr := Model.abs_roundAt_sub_le F64.fmt (n.toInt : ℝ)
  have h5 : Model.halfUlpAt F64.fmt (n.toInt : ℝ) = F64.ulp n.toInt / 2 := by
    unfold Model.halfUlpAt F64.ulp; ring
  have h6 : (2 : ℝ) ^ (E + 1 - 53) = 2 ^ E * (1 / 2 ^ 52) := by
    rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]; norm_num
  rw [v]
  rw [h5] at hr
  rw [h6] at hu
  norm_num at hu hr ⊢
  linarith only [hu, hr, e1]

private theorem cvt_ne {n : BitVec 64}
    (h : |val (cvt64F n) - n.toInt| ≤ 1 / 2 ^ 53 * |(n.toInt : ℝ)|) (h0 : (n.toInt : ℝ) ≠ 0) :
    val (cvt64F n) ≠ 0 := by
  intro k
  have := abs_pos.2 h0
  rw [k, zero_sub, abs_neg] at h
  linarith only [h, this]

private theorem toInt_le (n : BitVec 64) : |(n.toInt : ℝ)| ≤ 2 ^ 64 := by
  have : |n.toInt| ≤ 2 ^ 64 := by
    have h1 := BitVec.toInt_lt (x := n)
    have h2 := BitVec.le_toInt (x := n)
    norm_num at h1 h2
    exact abs_le.2 ⟨by omega, by omega⟩
  exact_mod_cast this

private theorem negz {y : Binary64} (hb : isNegZero64 y = true) : val y = 0 := by
  have h : ExecFloat.Binary.toNatBits y = 0x8000000000000000 := of_decide_eq_true hb
  exact (F64.zero_of_magword (by rw [h]; norm_num)).2

private theorem lim_congr {r : Binary64 × Binary64} {s t : ℝ} (h : Lim64 r s) (h1 : 0 < t → 0 < s)
    (h2 : t < 0 → s < 0) (h3 : t = 0 → s = 0) : Lim64 r t :=
  ⟨fun k => h.1 (h1 k), fun k => h.2.1 (h2 k), fun k => h.2.2 (h3 k)⟩

theorem pown_spec (name nc sp : String) {one : Bool} {lg ex : Fn2DI}
    (hl : CLogSpec64 one 1 lg.run 3) (he : Exp.CexpSpec64 ex.run 3) :
    CpownSpec64 one (pownFn name one (coreFn nc one false sp lg ex)).run 5 := by
  have z : Fin64 (d64 0) ∧ val (d64 0) = 0 := F64.zero_of_magword (by decide)
  have h00 : ∀ x y, (pownFn name one (coreFn nc one false sp lg ex)).run x y 0 =
      (ExecFloat.Binary.ofNatBits 0x3ff0000000000000, F64.zero64) := by
    intro x y
    obtain ⟨f, h⟩ := cvt_near 0
    have h : val (cvt64F 0) = 0 := by simpa using h
    rw [run_via x y (fun _ => by decide)]
    have := core_zero (powr := false) (name := nc) (sp := sp) (lg := lg) (ex := ex) (one := one)
      x y (cvt64F 0) (d64 0) f z.1 h z.2
    rwa [ite_eq_right (fun h => Bool.noConfusion h.1)] at this
  refine ⟨fun x y n hx hy hz hκ => ?_, h00, ?_, fun n h0 h1 => ?_⟩
  · have hk0 := powK_nonneg one (val x) (val y) (isNegZero64 y) n.toInt
    have hk1 : 0 ≤ (2 : ℝ) ^ (5 : ℤ) * (1 + powK one (val x) (val y) (isNegZero64 y) n.toInt) := by
      positivity
    by_cases h1 : one = false ∧ n = 1
    · obtain ⟨rfl, rfl⟩ := h1
      rw [run_one, show ((BitVec.toInt 1 : ℤ) : ℂ) = 1 by simp,
        powV_one (by simpa [off] using hz) negz]
      rw [show ((BitVec.toInt 1 : ℤ) : ℂ) = 1 by simp] at hk1
      exact nclose_exact hk1 hx hy rfl
    · have hr := run_via (name := name) (g := coreFn nc one false sp lg ex) x y (n := n)
        (fun a b => h1 ⟨a, b⟩)
      obtain ⟨f, h⟩ := cvt_near n
      by_cases h0 : (n.toInt : ℝ) = 0
      · obtain rfl : n = 0 := BitVec.eq_of_toInt_eq (by exact_mod_cast h0)
        rw [h00, show powV one (val x) (val y) (isNegZero64 y) ((BitVec.toInt 0 : ℤ) : ℂ) = 1 by
          unfold powV; simp]
        exact nclose_one hk1
      · rw [hr]
        refine core_near hl he ⟨hx, hy, hz⟩ ⟨f, z.1⟩ (.inl (cvt_ne h h0)) ?_ ?_ (fun _ => ?_) hκ
        · rw [Complex.intCast_re]; exact h
        · rw [Complex.intCast_im, z.2]; simp
        · rw [Complex.norm_intCast]; exact toInt_le n
  · rintro rfl x y; exact run_one x y
  · obtain ⟨f, h⟩ := cvt_near n
    have hn : (n.toInt : ℝ) ≠ 0 := by
      intro h; apply h0
      have : n.toInt = 0 := by exact_mod_cast h
      exact BitVec.eq_of_toInt_eq (by rw [this]; rfl)
    obtain ⟨a1, a2⟩ := abs_le.1 h
    have p1 : (0 : ℝ) < n.toInt → 0 < val (cvt64F n) := fun k => by
      rw [abs_of_pos k] at a1; linarith only [a1, k]
    have p2 : (n.toInt : ℝ) < 0 → val (cvt64F n) < 0 := fun k => by
      rw [abs_of_neg k] at a2; linarith only [a2, k]
    have hv := cvt_ne h hn
    obtain ⟨b1, b2, -, b4⟩ := core_ends (one := one) (powr := false) (name := nc) (sp := sp) (lg := lg)
      (ex := ex)
    refine ⟨fun x y hx hy hu hy0 => ?_, fun x y hi => ?_, fun x y hN i1 i2 => ?_⟩
    · rw [run_via x y h1]
      exact lim_congr (b1 x y _ _ hx hy hu hy0 f z.1 (.inl hv)) p1 p2 (fun k => absurd k hn)
    · rw [run_via x y h1]
      exact lim_congr (b2 x y _ _ hi f z.1 (.inl hv)) (fun k => neg_pos.2 (p2 (neg_pos.1 k)))
        (fun k => neg_lt_zero.2 (p1 (neg_lt_zero.1 k))) (fun k => absurd (neg_eq_zero.1 k) hn)
    · rw [run_via x y h1]
      exact b4 x y _ _ hN i1 i2 f z.1 (.inl hv)

end Mathri.Complex.Pown.F64
