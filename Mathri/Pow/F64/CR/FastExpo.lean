/-
The exponential of the bracket `Mathri.Pow.F64.Fs.fsq`: the polynomial `fsQe` with `re²`, with FMA and without
(`poly`), and `re²·fE re` against `2^ρ - 1 - ρ·log 2` (`expo`).
-/
module

public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.FastPoly
import Mathri.Pow.F64.CR.DdSL
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^δ` for a small `δ`. -/
private theorem pow_near {δ : ℝ} (h : |δ| ≤ 1 / 2 ^ 40) :
    |(2 : ℝ) ^ δ - 1 - δ * Real.log 2| ≤ 1 / 2 ^ 40 * |δ| ∧ |(2 : ℝ) ^ δ - 1| ≤ 6933 / 10000 * |δ| := by
  have g := Mathri.Real.log2_lt
  have g0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 := abs_nonneg δ
  have a : |δ * Real.log 2| ≤ |δ| * (6932 / 10000) := by
    rw [abs_mul, abs_of_pos g0]; exact mul_le_mul_of_nonneg_left g.le h0
  have b := Real.abs_exp_sub_one_sub_id_le (x := δ * Real.log 2) (a.trans (by linarith only [h]))
  rw [← Mathri.Real.two_rpow_eq, ← sq_abs, sq] at b
  have c := mul_le_mul (a.trans (by linarith only [h, h0] : _ ≤ (1 / 2 ^ 40 : ℝ))) a (abs_nonneg _)
    (by positivity)
  have d := abs_add_le ((2 : ℝ) ^ δ - 1 - δ * Real.log 2) (δ * Real.log 2)
  rw [sub_add_cancel] at d
  exact ⟨by linarith only [b, c, h0], by linarith only [a, b, c, d, h0]⟩

/-! ## The polynomial -/

/-- `re²` and the polynomial. -/
def fsOpsE : List SL.Op := sl% [r] {
  e2 := r * r;
  a := fma(r, 0x3f55d87ff82e30c3, 0x3f83b2ab84bbaf15);
  b := fma(r, 0x3fac6b08d704a0bb, 0x3fcebfbdff82c584);
  q := fma(e2, a, b);
}

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

/-- Without FMA. -/
def fsOpsEN : List SL.Op := sl% [r] {
  e2 := r * r;
  m1 := r * 0x3f55d87ff82e30c3;
  a := m1 + 0x3f83b2ab84bbaf15;
  m2 := r * 0x3fac6b08d704a0bb;
  b := m2 + 0x3fcebfbdff82c584;
  m3 := e2 * a;
  q := m3 + b;
}

private theorem ideal (xs : List Binary64) (r : ℝ) : (SL.irun fsOpsE xs [r]).getD 0 0 = fE r ∧
    (SL.irun fsOpsE xs [r]).getD 3 0 = r * r := by
  obtain ⟨ps, h⟩ := SL.irun_eq fsOpsE xs [r]
  rw [h]
  simp only [fsOpsE, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3f55d87ff82e30c3 (6149018647146691 / 4611686018427387904) (by decide +kernel),
    cw 0x3f83b2ab84bbaf15 (5544474293546773 / 576460752303423488) (by decide +kernel),
    cw 0x3fac6b08d704a0bb (7998985059213499 / 144115188075855872) (by decide +kernel),
    cw 0x3fcebfbdff82c584 (2163768014451041 / 9007199254740992) (by decide +kernel)]
  unfold fE
  push_cast
  exact ⟨by ring, trivial⟩

private theorem idealN (xs : List Binary64) (r : ℝ) : (SL.irun fsOpsEN xs [r]).getD 0 0 = fE r ∧
    (SL.irun fsOpsEN xs [r]).getD 6 0 = r * r := by
  obtain ⟨ps, h⟩ := SL.irun_eq fsOpsEN xs [r]
  rw [h]
  simp only [fsOpsEN, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3f55d87ff82e30c3 (6149018647146691 / 4611686018427387904) (by decide +kernel),
    cw 0x3f83b2ab84bbaf15 (5544474293546773 / 576460752303423488) (by decide +kernel),
    cw 0x3fac6b08d704a0bb (7998985059213499 / 144115188075855872) (by decide +kernel),
    cw 0x3fcebfbdff82c584 (2163768014451041 / 9007199254740992) (by decide +kernel)]
  unfold fE
  push_cast
  exact ⟨by ring, trivial⟩

private def aR : SL.AV := ⟨2 ^ 256 / 500, 0, 0, 0, 1074⟩
private def cfg : SL.Cfg := ⟨2 ^ 256, 0⟩
private theorem k0 : SL.chk cfg fsOpsE [aR] 0 0 (2404 * 2 ^ 256 / 10000) 0 (2 ^ 203) = true := by decide +kernel
private theorem k3 : SL.chk cfg fsOpsE [aR] 3 0 (2 ^ 256 / 249999) 0 (2 ^ 186) = true := by decide +kernel
private theorem n0 : SL.chk cfg fsOpsEN [aR] 0 0 (2404 * 2 ^ 256 / 10000) 0 (2 ^ 203) = true := by decide +kernel
private theorem n6 : SL.chk cfg fsOpsEN [aR] 6 0 (2 ^ 256 / 249999) 0 (2 ^ 186) = true := by decide +kernel

private theorem poly_of {os : List SL.Op} {i : ℕ} {r : Binary64} {Q : Binary64} (fr : Fin64 r)
    (hr : |val r| ≤ 1 / 500 - 1 / 2 ^ 200) (hQ : (SL.run os [r]).getD 0 (SL.word 0) = Q)
    (h2 : (SL.run os [r]).getD i (SL.word 0) = r * r)
    (id : (SL.irun os [r] [val r]).getD 0 0 = fE (val r) ∧ (SL.irun os [r] [val r]).getD i 0 = val r * val r)
    (k1 : SL.chk cfg os [aR] 0 0 (2404 * 2 ^ 256 / 10000) 0 (2 ^ 203) = true)
    (k4 : SL.chk cfg os [aR] i 0 (2 ^ 256 / 249999) 0 (2 ^ 186) = true) :
    Fin64 (r * r) ∧ Fin64 Q ∧ |val (r * r)| ≤ 1 / 200000 ∧ |val Q| ≤ 1 / 4 ∧
      |fE (val r)| ≤ 241 / 1000 ∧ |val (r * r) * val Q - val r ^ 2 * fE (val r)| ≤ 1 / 2 ^ 70 := by
  have ok : cfg.Ok 1 := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold cfg; push_cast; norm_num,
    .inr (by unfold cfg; norm_num)⟩
  have G : SL.Goods 1 [aR] [r] [val r] :=
    ⟨SL.good_exact fr (by push_cast; exact hr.trans (by norm_num)) (by simp) zero_le_one (by norm_num),
      trivial⟩
  obtain ⟨f1, a1, -, e1⟩ := SL.chk_spec ok G k1
  obtain ⟨f4, a4, -, e4⟩ := SL.chk_spec ok G k4
  rw [id.1] at a1 e1; rw [id.2] at a4 e4
  rw [hQ] at f1 e1; rw [h2] at f4 e4
  have a1' : |fE (val r)| ≤ 241 / 1000 := a1.trans (by norm_num)
  have a4' : |val r * val r| ≤ 1 / 249000 := a4.trans (by norm_num)
  have e1' : |val Q - fE (val r)| ≤ 1 / 2 ^ 53 := e1.trans (by norm_num)
  have e4' : |val (r * r) - val r * val r| ≤ 1 / 2 ^ 70 := e4.trans (by norm_num)
  have b1 := abs_le_of_sub e1'
  have b4 := abs_le_of_sub e4'
  refine ⟨f4, f1, by linarith only [b4, a4'], by linarith only [b1, a1'], a1', ?_⟩
  rw [sq]
  refine (err_mul e4' e1' a4' (by linarith only [b1, a1'] : _ ≤ (1 / 4 : ℝ))).trans ?_
  norm_num

theorem poly (nf : Bool) {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 500 - 1 / 2 ^ 200) :
    Fin64 (r * r) ∧ Fin64 (fsQe nf r (r * r)) ∧ |val (r * r)| ≤ 1 / 200000 ∧ |val (fsQe nf r (r * r))| ≤ 1 / 4 ∧
      |fE (val r)| ≤ 241 / 1000 ∧
      |val (r * r) * val (fsQe nf r (r * r)) - val r ^ 2 * fE (val r)| ≤ 1 / 2 ^ 70 := by
  cases nf
  · exact poly_of fr hr rfl rfl (ideal _ _) k0 k3
  · exact poly_of fr hr rfl rfl (idealN _ _) n0 n6

/-- `re²·fE re` against `2^ρ - 1 - ρ·log 2`, and `2^ts` against `2^ρ`, for `re` next to `ρ`. -/
theorem expo {re ρ ts t D : ℝ} (ht : t ≤ 1 / 64) (hρ : |ρ| ≤ 1 / 501)
    (δ1 : |re - ρ| ≤ 1 / 2 ^ 58) (re1 : |re| ≤ 1 / 500) (hfE : |fE re| ≤ 241 / 1000)
    (hts : |ts - ρ| ≤ D) (hD : D ≤ 811 / 100 / 2 ^ 53 * t + 1 / 2 ^ 68) :
    |re ^ 2 * fE re - ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2)| ≤ 32 / 1000 / 2 ^ 62 ∧
      |re ^ 2 * fE re| ≤ 1 / 1000000 ∧ |(2 : ℝ) ^ ts - (2 : ℝ) ^ ρ| ≤ 6944 / 10000 * D := by
  have hLl : |Real.log 2| ≤ 6932 / 10000 := by
    rw [abs_of_pos (by linarith only [Mathri.Real.log2_gt])]; exact Mathri.Real.log2_lt.le
  have hE := fE_spec re1
  -- `G = 2^ρ - 1 - ρ·log 2`
  have eR : |(2 : ℝ) ^ re - 1| ≤ 14 / 10000 := by
    have a1 : |re ^ 2 * fE re| ≤ (1 / 500) ^ 2 * (241 / 1000) :=
      pm (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) re1 2) hfE
    have a2 := pm re1 hLl
    have a3 := abs_sub (re * Real.log 2 + re ^ 2 * fE re)
      (re * Real.log 2 + re ^ 2 * fE re - ((2 : ℝ) ^ re - 1))
    rw [sub_sub_cancel] at a3
    have a4 := abs_add_le (re * Real.log 2) (re ^ 2 * fE re)
    linarith only [a1, a2, a3, a4, hE]
  obtain ⟨n1, n2⟩ := pow_near (δ := ρ - re) (by rw [abs_sub_comm]; exact δ1.trans (by norm_num))
  rw [abs_sub_comm ρ re] at n1 n2
  have hG : |re ^ 2 * fE re - ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2)| ≤ 32 / 1000 / 2 ^ 62 := by
    have e1 : (2 : ℝ) ^ ρ = (2 : ℝ) ^ re * (2 : ℝ) ^ (ρ - re) := by
      rw [← Mathri.Real.two_rpow_add, add_sub_cancel]
    have p := pm eR n2
    have e2 : re ^ 2 * fE re - ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2) =
        (re * Real.log 2 + re ^ 2 * fE re - ((2 : ℝ) ^ re - 1)) - ((2 : ℝ) ^ re - 1) * ((2 : ℝ) ^ (ρ - re) - 1) -
          ((2 : ℝ) ^ (ρ - re) - 1 - (ρ - re) * Real.log 2) := by rw [e1]; ring
    rw [e2]
    have a1 := abs_sub ((re * Real.log 2 + re ^ 2 * fE re - ((2 : ℝ) ^ re - 1)) -
      ((2 : ℝ) ^ re - 1) * ((2 : ℝ) ^ (ρ - re) - 1)) ((2 : ℝ) ^ (ρ - re) - 1 - (ρ - re) * Real.log 2)
    have a2 := abs_sub (re * Real.log 2 + re ^ 2 * fE re - ((2 : ℝ) ^ re - 1))
      (((2 : ℝ) ^ re - 1) * ((2 : ℝ) ^ (ρ - re) - 1))
    linarith only [a1, a2, p, n1, hE, δ1]
  have P1 : |re ^ 2 * fE re| ≤ 1 / 1000000 := by
    refine (pm (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) re1 2 : |re ^ 2| ≤ (1 / 500) ^ 2) hfE).trans ?_
    norm_num
  -- `2^ts` against `2^ρ`
  have hR : |(2 : ℝ) ^ ρ| ≤ 10015 / 10000 := by
    have a1 := pm hρ hLl
    have a2 := abs_sub (re ^ 2 * fE re + ρ * Real.log 2) (re ^ 2 * fE re - ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2))
    rw [show re ^ 2 * fE re + ρ * Real.log 2 - (re ^ 2 * fE re - ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2)) =
      (2 : ℝ) ^ ρ - 1 by ring] at a2
    have a3 := abs_add_le (re ^ 2 * fE re) (ρ * Real.log 2)
    have a4 := abs_add_le ((2 : ℝ) ^ ρ - 1) 1
    rw [sub_add_cancel, abs_one] at a4
    linarith only [a1, a2, a3, a4, hG, P1]
  obtain ⟨-, n3⟩ := pow_near (δ := ts - ρ) (hts.trans (by linarith only [ht, hD]))
  have hS : |(2 : ℝ) ^ ts - (2 : ℝ) ^ ρ| ≤ 6944 / 10000 * D := by
    rw [show (2 : ℝ) ^ ts - (2 : ℝ) ^ ρ = (2 : ℝ) ^ ρ * ((2 : ℝ) ^ (ts - ρ) - 1) by
      rw [mul_sub, ← Mathri.Real.two_rpow_add, add_sub_cancel, mul_one]]
    have := pm hR n3
    linarith only [this, hts, (abs_nonneg _).trans hts]
  exact ⟨hG, P1, hS⟩

end Mathri.Pow.F64.Fs
