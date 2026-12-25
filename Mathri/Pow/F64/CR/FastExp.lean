/-
The bracket of the fast path of `pow_cr`: `Mathri.Pow.F64.Fs.fsq` is within
`7.8·2^-53·|tl| + 1.49·2^-62` of `(1 + Tt)·2^ts - 1`, for `ts` near `d + tl` and `rr` the rounding of `d`
(`fsq_spec`).
-/
module

public import Mathri.Pow.F64.CR.FastFn
import Mathri.Pow.F64.CR.FastPoly
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The absolute error below `2^-9`. -/
theorem rn_small {z : ℝ} (h : |z| ≤ 1 / 2 ^ 9) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 63 := by
  set n := round (z * 2 ^ 62) with hn
  have e := abs_sub_round (z * 2 ^ 62)
  rw [← hn] at e
  have p : (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 := by norm_num
  have a : |(n : ℝ)| ≤ 2 ^ 53 + 1 / 2 := by
    have := abs_sub (z * 2 ^ 62) (z * 2 ^ 62 - n)
    rw [sub_sub_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 62)] at this
    have h' : |z| * 2 ^ 62 ≤ 2 ^ 53 :=
      (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq (by norm_num))
    exact this.trans (add_le_add h' e)
  have b : |n| ≤ 2 ^ 53 := by
    have : |(n : ℝ)| < 2 ^ 53 + 1 := by linarith only [a]
    rw [← Int.cast_abs] at this
    have : |n| < 2 ^ 53 + 1 := by exact_mod_cast this
    omega
  have g := onGrid_of_int_le n (-62) b (by norm_num)
  refine (round_nearest g z).trans ?_
  rw [p, show (n : ℝ) * (1 / 2 ^ 62) - z = -((z * 2 ^ 62 - n) * (1 / 2 ^ 62)) by ring, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 62)]
  linarith only [e]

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
  p := e2 * q;
}

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

private theorem ideal (xs : List Binary64) (r : ℝ) : (SL.irun fsOpsE xs [r]).getD 1 0 = fE r ∧
    (SL.irun fsOpsE xs [r]).getD 4 0 = r * r := by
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

private def aR : SL.AV := ⟨2 ^ 256 / 500, 0, 0, 0, 1074⟩
private def cfg : SL.Cfg := ⟨2 ^ 256, 0⟩
private theorem k1 : SL.chk cfg fsOpsE [aR] 1 0 (2404 * 2 ^ 256 / 10000) 0 (2 ^ 203) = true := by decide +kernel
private theorem k4 : SL.chk cfg fsOpsE [aR] 4 0 (2 ^ 256 / 249999) 0 (2 ^ 186) = true := by decide +kernel

private theorem poly {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 500 - 1 / 2 ^ 200) :
    Fin64 (r * r) ∧ Fin64 (fsQe r (r * r)) ∧ |val (r * r)| ≤ 1 / 200000 ∧ |val (fsQe r (r * r))| ≤ 1 / 4 ∧
      |fE (val r)| ≤ 241 / 1000 ∧
      |val (r * r) * val (fsQe r (r * r)) - val r ^ 2 * fE (val r)| ≤ 1 / 2 ^ 70 := by
  have ok : cfg.Ok 1 := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold cfg; push_cast; norm_num,
    .inr (by unfold cfg; norm_num)⟩
  have G : SL.Goods 1 [aR] [r] [val r] :=
    ⟨SL.good_exact fr (by push_cast; exact hr.trans (by norm_num)) (by simp) zero_le_one (by norm_num),
      trivial⟩
  obtain ⟨f1, a1, -, e1⟩ := SL.chk_spec ok G k1
  obtain ⟨f4, a4, -, e4⟩ := SL.chk_spec ok G k4
  obtain ⟨i1, i4⟩ := ideal [r] (val r)
  rw [i1] at a1 e1; rw [i4] at a4 e4
  have f1' : Fin64 (fsQe r (r * r)) := f1
  have f4' : Fin64 (r * r) := f4
  have a1' : |fE (val r)| ≤ 241 / 1000 := a1.trans (by norm_num)
  have a4' : |val r * val r| ≤ 1 / 249000 := a4.trans (by norm_num)
  have e1' : |val (fsQe r (r * r)) - fE (val r)| ≤ 1 / 2 ^ 53 := e1.trans (by norm_num)
  have e4' : |val (r * r) - val r * val r| ≤ 1 / 2 ^ 70 := e4.trans (by norm_num)
  have b1 := abs_le_of_sub e1'
  have b4 := abs_le_of_sub e4'
  refine ⟨f4', f1', by linarith only [b4, a4'], by linarith only [b1, a1'], a1', ?_⟩
  rw [sq]
  refine (err_mul e4' e1' a4' (by linarith only [b1, a1'] : _ ≤ (1 / 4 : ℝ))).trans ?_
  norm_num

/-! ## The bracket -/

/-- `re²·fE re` against `2^ρ - 1 - ρ·log 2`, and `2^ts` against `2^ρ`, for `re` next to `ρ`. -/
private theorem expo {re ρ ts t : ℝ} (t0 : 0 ≤ t) (ht : t ≤ 1 / 64) (hρ : |ρ| ≤ 1 / 501)
    (δ1 : |re - ρ| ≤ 1 / 2 ^ 58) (re1 : |re| ≤ 1 / 500) (hfE : |fE re| ≤ 241 / 1000)
    (hts : |ts - ρ| ≤ 605 / 100 / 2 ^ 53 * t + 1 / 2 ^ 68) :
    |re ^ 2 * fE re - ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2)| ≤ 32 / 1000 / 2 ^ 62 ∧
      |re ^ 2 * fE re| ≤ 1 / 1000000 ∧ |(2 : ℝ) ^ ts - (2 : ℝ) ^ ρ| ≤ 421 / 100 / 2 ^ 53 * t + 1 / 2 ^ 68 := by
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
  obtain ⟨-, n3⟩ := pow_near (δ := ts - ρ) (hts.trans (by linarith only [ht]))
  have hS : |(2 : ℝ) ^ ts - (2 : ℝ) ^ ρ| ≤ 421 / 100 / 2 ^ 53 * t + 1 / 2 ^ 68 := by
    rw [show (2 : ℝ) ^ ts - (2 : ℝ) ^ ρ = (2 : ℝ) ^ ρ * ((2 : ℝ) ^ (ts - ρ) - 1) by
      rw [mul_sub, ← Mathri.Real.two_rpow_add, add_sub_cancel, mul_one]]
    have := pm hR n3
    linarith only [this, hts, t0]
  exact ⟨hG, P1, hS⟩

/-- The real-number part: roundings and the exponential. -/
private theorem real {d tl rr re Tt ts LN g o X M q P ω : ℝ} (hd : |rr - d| ≤ 1 / 9007199254740992 * |d| + 1 / 2 ^ 200)
    (hρ : |d + tl| ≤ 1 / 501) (ht : |tl| ≤ 1 / 64) (hT : |Tt| ≤ 1 / 2 ^ 53)
    (hts : |ts - (d + tl)| ≤ 605 / 100 / 2 ^ 53 * |tl| + 1 / 2 ^ 68)
    (hLN : |LN - Real.log 2| ≤ 84 / 100 / 2 ^ 55) (hre : |re - (rr + tl)| ≤ 1 / 9007199254740992 * |rr + tl| + 1 / 2 ^ 200)
    (hP : |P - re ^ 2 * fE re| ≤ 1 / 2 ^ 70) (hfE : |fE re| ≤ 241 / 1000)
    (hg : |g - tl * LN| ≤ 1 / 9007199254740992 * |tl * LN| + 1 / 2 ^ 200)
    (ho : |o - (rr * LN + 1)| ≤ ω) (hω : ω ≤ 13 / 1000)
    (hX : |X - (Tt * o + g)| ≤ 1 / 9007199254740992 * |Tt * o + g| + 1 / 2 ^ 200)
    (hM : |M - (P + X)| ≤ 1 / 9007199254740992 * |P + X| + 1 / 2 ^ 200)
    (hq : |rr * LN + M| ≤ 1 / 2 ^ 9 → |q - (rr * LN + M)| ≤ 1 / 2 ^ 63) :
    |q| ≤ 15 / 10000 ∧
      |q - ((1 + Tt) * (2 : ℝ) ^ ts - 1)| ≤
        78 / 10 / 2 ^ 53 * |tl| + 1489 / 1000 / 2 ^ 62 + 1 / 2 ^ 53 * ω := by
  have t0 := abs_nonneg tl
  have l1 := Mathri.Real.log2_lt
  have l0 := Mathri.Real.log2_gt
  have hLl : |Real.log 2| ≤ 6932 / 10000 := by
    rw [abs_of_pos (by linarith only [l0])]; exact l1.le
  have hLN' : |LN| ≤ 69321 / 100000 := by have := abs_le_of_sub hLN; linarith only [this, hLl]
  set ρ := d + tl with hρd
  have d1 : |d| ≤ 1 / 501 + |tl| := by
    have := abs_sub ρ tl; rw [hρd, add_sub_cancel_right] at this; linarith only [this, hρ]
  -- `re` against `ρ`
  have rt : |rr + tl| ≤ 1 / 500 := by
    have := abs_add_le (rr - d) ρ
    rw [show rr - d + ρ = rr + tl by rw [hρd]; ring] at this
    linarith only [this, hd, d1, hρ, ht]
  have δ1 : |re - ρ| ≤ 1 / 2 ^ 58 := by
    have := abs_add_le (re - (rr + tl)) (rr - d)
    rw [show re - (rr + tl) + (rr - d) = re - ρ by rw [hρd]; ring] at this
    linarith only [this, hre, rt, hd, d1, ht]
  have re1 : |re| ≤ 1 / 500 := by have := abs_le_of_sub δ1; linarith only [this, hρ]
  obtain ⟨hG, P1, hS⟩ := expo t0 ht hρ δ1 re1 hfE hts
  -- the products
  have c1 := pm (le_refl |tl|) hLN'
  have c2 := pm (abs_le_of_sub hd) hLN'
  have r1 : |rr * LN| ≤ 13 / 1000 := by linarith only [c2, d1, ht]
  have o1 : |rr * LN + 1| ≤ 102 / 100 := by
    have := abs_add_le (rr * LN) 1; rw [abs_one] at this; linarith only [this, r1]
  have o2 : |o| ≤ 104 / 100 := by have := abs_le_of_sub ho; linarith only [this, hω, o1]
  have c3 := pm hT o2
  have c4 := pm hT ho
  have g1 : |g| ≤ 6933 / 10000 * |tl| + 1 / 2 ^ 199 := by have := abs_le_of_sub hg; linarith only [this, c1, t0]
  have X1 := abs_add_le (Tt * o) g
  have X2 : |X| ≤ 6934 / 10000 * |tl| + 105 / 100 / 2 ^ 53 := by
    have := abs_le_of_sub hX; linarith only [this, X1, c3, g1, t0]
  have P2 : |P| ≤ 11 / 10000000 := by have := abs_le_of_sub hP; linarith only [this, P1]
  have M1 := abs_add_le P X
  -- the exact sum
  set I := rr * LN + re ^ 2 * fE re + Tt * (rr * LN + 1) + tl * LN with hI
  have eM : |rr * LN + M - I| ≤ 2082 / 1000 / 2 ^ 53 * |tl| + 1 / 1000 / 2 ^ 62 + 1 / 2 ^ 70 +
      1 / 2 ^ 53 * ω := by
    have a1 := abs_add_le (M - (P + X)) ((P - re ^ 2 * fE re) + ((X - (Tt * o + g)) +
      (Tt * (o - (rr * LN + 1)) + (g - tl * LN))))
    rw [show M - (P + X) + ((P - re ^ 2 * fE re) + ((X - (Tt * o + g)) +
      (Tt * (o - (rr * LN + 1)) + (g - tl * LN)))) = rr * LN + M - I by rw [hI]; ring] at a1
    have a2 := abs_add_le (P - re ^ 2 * fE re) ((X - (Tt * o + g)) +
      (Tt * (o - (rr * LN + 1)) + (g - tl * LN)))
    have a3 := abs_add_le (X - (Tt * o + g)) (Tt * (o - (rr * LN + 1)) + (g - tl * LN))
    have a4 := abs_add_le (Tt * (o - (rr * LN + 1))) (g - tl * LN)
    linarith only [a1, a2, a3, a4, hM, M1, P2, X2, hP, hX, X1, c3, c4, g1, hg, c1, t0]
  have eI : |I - ((1 + Tt) * (2 : ℝ) ^ ts - 1)| ≤ 5610 / 1000 / 2 ^ 53 * |tl| + 976 / 1000 / 2 ^ 62 := by
    have b1 : |(rr - d) * LN| ≤ (1 / 9007199254740992 * |d| + 1 / 2 ^ 200) * (69321 / 100000) := pm hd hLN'
    have b2 := pm hρ hLN
    have b5 : |rr * LN + 1 - (2 : ℝ) ^ ts| ≤ 6934 / 10000 * |tl| + 2 / 1000000 := by
      have a1 := abs_sub (((rr - d) * LN + ρ * (LN - Real.log 2)) - tl * LN + (re ^ 2 * fE re -
        ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2)) - re ^ 2 * fE re) ((2 : ℝ) ^ ts - (2 : ℝ) ^ ρ)
      rw [show ((rr - d) * LN + ρ * (LN - Real.log 2)) - tl * LN + (re ^ 2 * fE re -
        ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2)) - re ^ 2 * fE re - ((2 : ℝ) ^ ts - (2 : ℝ) ^ ρ) =
          rr * LN + 1 - (2 : ℝ) ^ ts by rw [hρd]; ring] at a1
      have a2 := abs_sub (((rr - d) * LN + ρ * (LN - Real.log 2)) - tl * LN + (re ^ 2 * fE re -
        ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2))) (re ^ 2 * fE re)
      have a3 := abs_add_le (((rr - d) * LN + ρ * (LN - Real.log 2)) - tl * LN) (re ^ 2 * fE re -
        ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2))
      have a4 := abs_sub ((rr - d) * LN + ρ * (LN - Real.log 2)) (tl * LN)
      have a5 := abs_add_le ((rr - d) * LN) (ρ * (LN - Real.log 2))
      linarith only [a1, a2, a3, a4, a5, b1, b2, c1, hG, P1, hS, d1, ht, t0]
    have b6 := pm hT b5
    have a1 := abs_add_le ((rr - d) * LN + ρ * (LN - Real.log 2)) ((re ^ 2 * fE re -
        ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2)) + (Tt * (rr * LN + 1 - (2 : ℝ) ^ ts) -
          ((2 : ℝ) ^ ts - (2 : ℝ) ^ ρ)))
    rw [show (rr - d) * LN + ρ * (LN - Real.log 2) + ((re ^ 2 * fE re -
        ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2)) + (Tt * (rr * LN + 1 - (2 : ℝ) ^ ts) -
          ((2 : ℝ) ^ ts - (2 : ℝ) ^ ρ))) = I - ((1 + Tt) * (2 : ℝ) ^ ts - 1) by rw [hI, hρd]; ring] at a1
    have a2 := abs_add_le ((rr - d) * LN) (ρ * (LN - Real.log 2))
    have a3 := abs_add_le (re ^ 2 * fE re - ((2 : ℝ) ^ ρ - 1 - ρ * Real.log 2))
      (Tt * (rr * LN + 1 - (2 : ℝ) ^ ts) - ((2 : ℝ) ^ ts - (2 : ℝ) ^ ρ))
    have a4 := abs_sub (Tt * (rr * LN + 1 - (2 : ℝ) ^ ts)) ((2 : ℝ) ^ ts - (2 : ℝ) ^ ρ)
    linarith only [a1, a2, a3, a4, b1, b2, b6, hG, hS, d1, t0]
  -- the size
  have sz : |rr * LN + M| ≤ 14 / 10000 := by
    have a0 := pm rt hLN'
    have a1 := abs_add_le (rr * LN + M - I) (((rr + tl) * LN + re ^ 2 * fE re) + Tt * (rr * LN + 1))
    rw [show rr * LN + M - I + (((rr + tl) * LN + re ^ 2 * fE re) + Tt * (rr * LN + 1)) = rr * LN + M by
      rw [hI]; ring] at a1
    have a2 := abs_add_le ((rr + tl) * LN + re ^ 2 * fE re) (Tt * (rr * LN + 1))
    have a3 := abs_add_le ((rr + tl) * LN) (re ^ 2 * fE re)
    have a4 := pm hT o1
    linarith only [a0, a1, a2, a3, a4, eM, P1, ht, hω]
  have hq' := hq (sz.trans (by norm_num))
  refine ⟨by have := abs_le_of_sub hq'; linarith only [this, sz], ?_⟩
  have a1 := abs_add_le (q - (rr * LN + M)) ((rr * LN + M - I) + (I - ((1 + Tt) * (2 : ℝ) ^ ts - 1)))
  rw [show q - (rr * LN + M) + ((rr * LN + M - I) + (I - ((1 + Tt) * (2 : ℝ) ^ ts - 1))) =
    q - ((1 + Tt) * (2 : ℝ) ^ ts - 1) by ring] at a1
  have a2 := abs_add_le (rr * LN + M - I) (I - ((1 + Tt) * (2 : ℝ) ^ ts - 1))
  linarith only [a1, a2, hq', eM, eI, t0]

/-- **The bracket.** -/
theorem fsq_spec {rr tl Tt : Binary64} {d ts : ℝ} (fr : Fin64 rr) (ft : Fin64 tl) (fT : Fin64 Tt)
    (hd : |val rr - d| ≤ 1 / 9007199254740992 * |d| + 1 / 2 ^ 200) (hρ : |d + val tl| ≤ 1 / 501)
    (ht : |val tl| ≤ 1 / 64) (hT : |val Tt| ≤ 1 / 2 ^ 53)
    (hts : |ts - (d + val tl)| ≤ 605 / 100 / 2 ^ 53 * |val tl| + 1 / 2 ^ 68) :
    Fin64 (fsq rr tl Tt) ∧ |val (fsq rr tl Tt)| ≤ 15 / 10000 ∧
      |val (fsq rr tl Tt) - ((1 + val Tt) * (2 : ℝ) ^ ts - 1)| ≤
        78 / 10 / 2 ^ 53 * |val tl| + 149 / 100 / 2 ^ 62 := by
  have hLN : Fin64 (d64 wLN) ∧ val (d64 wLN) = 6243314768165359 / 9007199254740992 := by
    have := of_decodes (w := wLN) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h1 : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
    have := of_decodes (w := w1) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have lb : |val (d64 wLN)| ≤ 7 / 10 := by rw [hLN.2, abs_of_pos (by norm_num)]; norm_num
  have d1 : |d| ≤ 1 / 50 := by
    have := abs_sub (d + val tl) (val tl); rw [add_sub_cancel_right] at this; linarith only [this, hρ, ht]
  have rb : |val rr| ≤ 1 / 40 := by have := abs_le_of_sub hd; linarith only [this, d1]
  obtain ⟨fre, ere, -⟩ := rn_add fr ft rb ht (by norm_num)
  have ere := weaken_η ere
  have hre : |val (rr + tl)| ≤ 1 / 500 - 1 / 2 ^ 200 := by
    have a := abs_le_of_sub ere
    have b := abs_add_le (val rr - d) (d + val tl)
    rw [show val rr - d + (d + val tl) = val rr + val tl by ring] at b
    linarith only [a, b, hd, d1, hρ]
  obtain ⟨f2, fQ, b2, bQ, bE, eP⟩ := poly fre hre
  obtain ⟨fg, eg, bg⟩ := rn_mul ft hLN.1 ht lb (by norm_num)
  obtain ⟨fo, eo, bo⟩ := rn_fma fr hLN.1 h1.1 rb lb (C := 1) (by rw [h1.2, abs_one]) (by norm_num)
  have eo := weaken_η eo
  rw [h1.2] at eo
  obtain ⟨fX, eX, bX⟩ := rn_fma fT fo fg hT bo bg (by norm_num)
  obtain ⟨fM, eM, bM⟩ := rn_fma f2 fQ fX b2 bQ bX (by norm_num)
  obtain ⟨fq, -, -⟩ := rn_fma fr hLN.1 fM rb lb bM (by norm_num)
  refine ⟨fq, ?_⟩
  have o1 : |val rr * val (d64 wLN) + 1| ≤ 3 / 2 := by
    have a := abs_add_le (val rr * val (d64 wLN)) 1
    have b := pm rb lb
    rw [abs_one] at a; linarith only [a, b]
  have R := real (LN := val (d64 wLN)) (re := val (rr + tl)) hd hρ ht hT hts (by rw [hLN.2]; exact LN_spec)
    ere eP bE (weaken_η eg) (eo.trans (by linarith only [o1] : _ ≤ (1 / 2 ^ 52 : ℝ))) (by norm_num)
    (weaken_η eX) (weaken_η eM) (q := val (fsq rr tl Tt)) fun h => by
      unfold fsq fsX
      rw [fma_val fq]
      exact rn_small h
  exact ⟨R.1, R.2.trans (by linarith only [])⟩

/-- **The bracket**, without `Tt·rr·log 2`. -/
theorem fsq0_spec {rr tl Tt : Binary64} {d ts : ℝ} (fr : Fin64 rr) (ft : Fin64 tl) (fT : Fin64 Tt)
    (hd : |val rr - d| ≤ 1 / 9007199254740992 * |d| + 1 / 2 ^ 200) (hρ : |d + val tl| ≤ 1 / 501)
    (ht : |val tl| ≤ 1 / 64) (hT : |val Tt| ≤ 1 / 2 ^ 53)
    (hts : |ts - (d + val tl)| ≤ 605 / 100 / 2 ^ 53 * |val tl| + 1 / 2 ^ 68) :
    Fin64 (fsq0 rr tl Tt) ∧ |val (fsq0 rr tl Tt)| ≤ 15 / 10000 ∧
      |val (fsq0 rr tl Tt) - ((1 + val Tt) * (2 : ℝ) ^ ts - 1)| ≤
        78 / 10 / 2 ^ 53 * |val tl| + 8 / 2 ^ 62 := by
  have hLN : Fin64 (d64 wLN) ∧ val (d64 wLN) = 6243314768165359 / 9007199254740992 := by
    have := of_decodes (w := wLN) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h1 : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
    have := of_decodes (w := w1) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have lb : |val (d64 wLN)| ≤ 7 / 10 := by rw [hLN.2, abs_of_pos (by norm_num)]; norm_num
  have d1 : |d| ≤ 1 / 50 := by
    have := abs_sub (d + val tl) (val tl); rw [add_sub_cancel_right] at this; linarith only [this, hρ, ht]
  have rb : |val rr| ≤ 1 / 40 := by have := abs_le_of_sub hd; linarith only [this, d1]
  obtain ⟨fre, ere, -⟩ := rn_add fr ft rb ht (by norm_num)
  have ere := weaken_η ere
  have hre : |val (rr + tl)| ≤ 1 / 500 - 1 / 2 ^ 200 := by
    have a := abs_le_of_sub ere
    have b := abs_add_le (val rr - d) (d + val tl)
    rw [show val rr - d + (d + val tl) = val rr + val tl by ring] at b
    linarith only [a, b, hd, d1, hρ]
  obtain ⟨f2, fQ, b2, bQ, bE, eP⟩ := poly fre hre
  obtain ⟨fX, eX, bX⟩ := rn_fma ft hLN.1 fT ht lb hT (by norm_num)
  obtain ⟨fM, eM, bM⟩ := rn_fma f2 fQ fX b2 bQ bX (by norm_num)
  obtain ⟨fq, -, -⟩ := rn_fma fr hLN.1 fM rb lb bM (by norm_num)
  refine ⟨fq, ?_⟩
  have o1 : |1 - (val rr * val (d64 wLN) + 1)| ≤ 1249 / 100000 := by
    rw [show 1 - (val rr * val (d64 wLN) + 1) = -(val rr * val (d64 wLN)) by ring, abs_neg]
    have rb' : |val rr| ≤ 178 / 10000 := by
      have a := abs_le_of_sub hd
      have b := abs_sub (d + val tl) (val tl)
      rw [add_sub_cancel_right] at b
      linarith only [a, b, hρ, ht]
    exact (pm rb' lb).trans (by norm_num)
  have R := real (LN := val (d64 wLN)) (re := val (rr + tl)) (g := val tl * val (d64 wLN)) (o := 1)
    hd hρ ht hT hts (by rw [hLN.2]; exact LN_spec) ere eP bE
    (by rw [sub_self, abs_zero]; positivity) o1 (by norm_num)
    (by rw [mul_one, add_comm (val Tt)]; exact weaken_η eX) (weaken_η eM)
    (q := val (fsq0 rr tl Tt)) fun h => by
      unfold fsq0
      rw [fma_val fq]
      exact rn_small h
  exact ⟨R.1, R.2.trans (by linarith only [])⟩

end Mathri.Pow.F64.Fs
