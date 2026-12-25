/-
`sinpif`, `cospif` and `tanpif` of low accuracy in round-to-nearest, in few operations: the reduction and
the tables of the `cr` row programs (`Mathri.Pi.F32.CR.Row`, `TanRow`) with the first columns of a row,

    p0, sinpi and cospi:    fma(fma(c3, r, c2), r·r, fma(c1, r, c0))
    p11, sinpi and cospi:   fma(fma(c2, r, c1), r, c0)
    p10, tanpi:             fma(c1, r, c0)/fma(d1, r, d0)
    p0, tanpi:              the same at ρ = fma(r·π²/3, r·r, r) for r

in binary64, rounded once. The cubic is within `2^-25` of the value, relatively, but in the rows next to
a zero, where half an ulp is more than that (`k3_acc`); the quotient at `ρ`, `πρ ≈ tan(πr)`, is within
`2^-26` (`k0T_acc`). Outside the fast range another program `g` runs,
cold; so it does at `r = 0` for `sinpi` and `tanpi`, where a zero has a sign to keep.
-/
module

public import Mathri.Pi.F32.CR.Row
public import Mathri.Pi.F32.CR.TanRow
public import Mathri.Pi.F32.RowReal
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F64.Err
import Mathri.Pi.F32.Red
import Mathri.Pi.F32.Wide
import Mathri.Sin.F32.CR.Table
import Mathri.Tan.F64.CR.QuickReal

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin.Row (cf cfIR)
open Mathri.Tan.Row (ct ctIR)

/-! ## The programs -/

/-- The kernels, at the row that starts at `i`. -/
def k3 (i : BitVec 32) (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.fma (cf i 3#32) r (cf i 2#32)) (r * r)
    (ExecFloat.Binary.fma (cf i 1#32) r (cf i 0#32))
def k2 (i : BitVec 32) (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.fma (cf i 2#32) r (cf i 1#32)) r (cf i 0#32)
def k1T (i : BitVec 32) (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ct i 1#32) r (ct i 0#32) / ExecFloat.Binary.fma (ct i 257#32) r (ct i 256#32)

/-- `r + r³·π²/3`, `tan(πr)/π` nearly. -/
def rhoT (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (r * ExecFloat.Binary.ofNatBits 0x400a51a6625307d3) (r * r) r
def k0T (i : BitVec 32) (r : Binary64) : Binary64 := k1T i (rhoT r)

/-- As terms, with the row's first entry at variable 0 and `r` at variable 1. -/
def k3IR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "A cubic in r from the row: (c3*r + c2)*r^2 + (c1*r + c0).") <|
  .fma64 (.fma64 (cfIR (v# 0) 3#32) (v# 1) (cfIR (v# 0) 2#32)) (.mul64 (v# 1) (v# 1))
    (.fma64 (cfIR (v# 0) 1#32) (v# 1) (cfIR (v# 0) 0#32))
def k2IR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "A quadratic in r from the row: (c2*r + c1)*r + c0.") <|
  .fma64 (.fma64 (cfIR (v# 0) 2#32) (v# 1) (cfIR (v# 0) 1#32)) (v# 1) (cfIR (v# 0) 0#32)
def k1TIR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "A quotient of two lines in r, from the rows of the numerator and the denominator.") <|
  .div64 (.fma64 (ctIR (v# 0) 1#32) (v# 1) (ctIR (v# 0) 0#32))
    (.fma64 (ctIR (v# 0) 257#32) (v# 1) (ctIR (v# 0) 256#32))

def k0TIR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "A quotient of two lines in rho = r + r^3*pi^2/3, from the rows of the numerator") <|
  .note (.rem "and the denominator.") <|
  .let_ "rho" (.fma64 (.mul64 (v# 1) (.f64 0x400a51a6625307d3)) (.mul64 (v# 1) (v# 1)) (v# 1))
    (.div64 (.fma64 (ctIR (v# 1) 1#32) (v# 0) (ctIR (v# 1) 0#32))
      (.fma64 (ctIR (v# 1) 257#32) (v# 0) (ctIR (v# 1) 256#32)))

/-- The program of the kernel `k`: `C`, `E` and `sh` are the shifter, the end of the range and the
shift of the row's index. -/
def lowIR (C E : Nat) (sh : Nat) (zero : Bool) (k : Exp [.u32, .f64, .f32, .f32, .f32] .f64) (g : Fn1) (cold : String) :
    Exp [.f32] .f32 :=
  .ite (.expect (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 E))) true)
    (.note (.rem "Reduction: x = K/N + r, exactly, with N rows to a unit; K is in the low bits of kf,") <|
    .note (.rem "and the row is K mod 128.") <|
    .let_ "kf" (.add (v# 0) (.f32 C))
    (.let_ "rf" (.sub (v# 1) (.sub (v# 0) (.f32 C)))
      (let main := .let_ "r" (.ext (v# 0)) (.let_ "j" (.shl (.and (.bits (v# 2)) (.word 127#32)) sh) (.rnd k))
       if zero then main
       else .ite (.expect (.lt (.f32 0) (.abs (v# 0))) true) main (g.cold cold (v# 2)))))
    (g.cold cold (v# 0))

/-- `sinpi` and `cospi`. -/
def lowFn (fn : PiFn) (k : Exp [.u32, .f64, .f32, .f32, .f32] .f64) (g : Fn1) (cold name : String) : Fn1 :=
  ⟨name, lowIR (rowC fn) (rowEnd fn) 3 (fn = .cos) k g cold⟩

/-- `tanpi`. -/
def lowTFn (k : Exp [.u32, .f64, .f32, .f32, .f32] .f64) (g : Fn1) (cold name : String) : Fn1 :=
  ⟨name, lowIR 0x47c00000 0x47000000 2 false k g cold⟩

/-- The term `e` of the kernel `k`. -/
def LowKer (e : Exp [.u32, .f64, .f32, .f32, .f32] .f64) (k : BitVec 32 → Binary64 → Binary64) : Prop :=
  ∀ (i : BitVec 32) (r : Binary64) (ρ : Env [.f32, .f32, .f32]),
    e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons r ρ)) = k i r

theorem k3IR_ok : LowKer k3IR k3 := fun _ _ _ => rfl
theorem k2IR_ok : LowKer k2IR k2 := fun _ _ _ => rfl
theorem k1TIR_ok : LowKer k1TIR k1T := fun _ _ _ => rfl
theorem k0TIR_ok : LowKer k0TIR k0T := fun _ _ _ => rfl

theorem lowFn_run {fn : PiFn} (hfn : fn ≠ .tan) {e : Exp [.u32, .f64, .f32, .f32, .f32] .f64}
    {k : BitVec 32 → Binary64 → Binary64} (he : LowKer e k) (g : Fn1) (cold name : String) (x : Binary32) :
    (lowFn fn e g cold name).run x = if rowIn (rowEnd fn) x then
      if fn = .cos ∨ (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (rowR fn x) then
        rndF (k (rowI fn x) (extF (rowR fn x)))
      else g.run x
    else g.run x := by
  cases fn
  · unfold Fn1.run Exp.eval lowFn lowIR rowIn
    simp only [Exp.evalP, Env.get, BitVec.ult, decide_eq_true_eq, reduceCtorEq, decide_false, Bool.false_eq_true,
      ↓reduceIte, false_or, he _ _ _]
    rfl
  · unfold Fn1.run Exp.eval lowFn lowIR rowIn
    simp only [Exp.evalP, Env.get, BitVec.ult, decide_eq_true_eq, decide_true, ↓reduceIte, true_or, he _ _ _]
    rfl
  · exact absurd rfl hfn

theorem lowTFn_run {e : Exp [.u32, .f64, .f32, .f32, .f32] .f64} {k : BitVec 32 → Binary64 → Binary64}
    (he : LowKer e k) (g : Fn1) (cold name : String) (x : Binary32) :
    (lowTFn e g cold name).run x = if rowIn 0x47000000 x then
      if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (trR x) then
        rndF (k (trI x) (extF (trR x)))
      else g.run x
    else g.run x := by
  unfold Fn1.run Exp.eval lowTFn lowIR rowIn
  simp only [Exp.evalP, Env.get, BitVec.ult, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, he _ _ _]
  rfl

/-! ## The kernels -/

/-- `|sin(πj/64)|` is 0, that of the first row, or at least twice as much. -/
private theorem row_cases {j : ℕ} (hj : j < 128) : Real.sin (Real.pi * (j / 64)) = 0 ∨
    (0.04906 ≤ |Real.sin (Real.pi * (j / 64))| ∧ |Real.sin (Real.pi * (j / 64))| ≤ 0.04908) ∨
      0.098 ≤ |Real.sin (Real.pi * (j / 64))| := by
  obtain ⟨hk, hS, -⟩ := Mathri.Sin.crRefl_spec (i := 2 * j) (by omega)
  have hkk : (Mathri.Sin.crRefl (2 * j)).1 = 0 ∨ (Mathri.Sin.crRefl (2 * j)).1 = 2 ∨
      4 ≤ (Mathri.Sin.crRefl (2 * j)).1 := by
    unfold Mathri.Sin.crRefl; split_ifs <;> simp only <;> omega
  have hσ : (Mathri.Sin.crRefl (2 * j)).2.1 = 1 ∨ (Mathri.Sin.crRefl (2 * j)).2.1 = -1 := by
    unfold Mathri.Sin.crRefl; split_ifs <;> simp
  have hσa : |((Mathri.Sin.crRefl (2 * j)).2.1 : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  rw [show ((2 * j : ℕ) : ℝ) * Real.pi / 128 = Real.pi * (j / 64) by push_cast; ring] at hS
  rw [hS, abs_mul, hσa, one_mul]
  have cvt : ∀ {a b : ℕ} {q : ℝ}, a ≤ b → (a : ℝ) = q → q ≤ b := fun h e => e ▸ (by exact_mod_cast h)
  rcases hkk with h | h | h
  · left; rw [h]; simp
  · right; left
    rw [h]
    obtain ⟨l, u⟩ := Mathri.Sin.Row.sin_bounds (k := 2) (by norm_num)
    have b1 : 4906 * 2 ^ 80 ≤ Mathri.Sin.Row.sinLo.getD 2 0 * 100000 := by decide +kernel
    have b2 : Mathri.Sin.Row.sinHi.getD 2 0 * 100000 ≤ 4908 * 2 ^ 80 := by decide +kernel
    have b1' := (Nat.cast_le (α := ℝ)).2 b1
    have b2' := (Nat.cast_le (α := ℝ)).2 b2
    push_cast at b1' b2'
    rw [div_le_iff₀ (by positivity)] at l
    rw [le_div_iff₀ (by positivity)] at u
    have h0 : 0 ≤ Real.sin ((2 : ℕ) * Real.pi / 128) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      push_cast; linarith only [Real.pi_pos]
    rw [abs_of_nonneg h0]
    constructor <;> linarith only [l, u, b1', b2']
  · right; right
    have b : ∀ k < 65, 4 ≤ k → 98 * 2 ^ 80 ≤ Mathri.Sin.Row.sinLo.getD k 0 * 1000 := by decide +kernel
    have b' := (Nat.cast_le (α := ℝ)).2 (b _ (by omega) h)
    push_cast at b'
    refine le_trans ?_ ((Mathri.Sin.Row.sin_bounds (by omega)).1.trans (le_abs_self _))
    rw [le_div_iff₀ (by positivity)]
    linarith only [b']

private theorem ec_le {a : ℝ} : ((Mathri.Sin.Row.εc : ℚ) : ℝ) * |a| ≤ 1 / 2 ^ 52 * |a| :=
  mul_le_mul_of_nonneg_right (by norm_num [Mathri.Sin.Row.εc]) (abs_nonneg a)

/-- The columns of a row of the `sinpi` table. -/
private theorem col {i : BitVec 32} {j : ℕ} (hi : i.toNat = 8 * j) (hj : j < 128) :
    ∀ (b : BitVec 32) (n : ℕ), b.toNat = n → n < 8 → Fin64 (cf i b) ∧ |val (cf i b)| ≤ 2 ^ 10 ∧
      |val (cf i b) - Mathri.Sin.Row.coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) n| ≤
        1 / 2 ^ 52 * |Mathri.Sin.Row.coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) n| := by
  intro b n hb hn
  obtain ⟨f, e⟩ := (Mathri.Sin.Row.row_spec hj).2 n hn
  rw [Mathri.Sin.Row.cf_eq hi hb hj hn]
  replace e := e.trans ec_le
  refine ⟨f, ?_, e⟩
  have m := Mathri.Sin.Row.coef_le (Real.pi * (j / 64)) hn
  have := abs_le_of_sub e
  linarith only [this, m, abs_nonneg (Mathri.Sin.Row.coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) n)]

private theorem phi_le' {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 7) : |Real.pi * r| ≤ 0.0245437 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact (mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem pow24 {φ : ℝ} (h : |φ| ≤ 0.0245437) : |φ| ^ 2 ≤ 6.0240e-4 ∧ |φ| ^ 4 ≤ 3.6289e-7 := by
  have h0 := abs_nonneg φ
  exact ⟨(pow_le_pow_left₀ h0 h 2).trans (by norm_num), (pow_le_pow_left₀ h0 h 4).trans (by norm_num)⟩

/-- The cubic, with its error against `v = sin(π(j/64 + r))`. -/
private theorem k3_err {i : BitVec 32} {j : ℕ} (hi : i.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (fr : Fin64 r) (hr : |val r| ≤ 1 / 2 ^ 7) {S C v : ℝ} (hS : S = Real.sin (Real.pi * (j / 64)))
    (hC : C = Real.cos (Real.pi * (j / 64))) (hv : v = Real.sin (Real.pi * (j / 64 + val r))) :
    Fin64 (k3 i r) ∧ |val (k3 i r) - v| ≤ 1.51215e-8 * |S| + 3.025e-9 * |C * (Real.pi * val r)| + 1 / 2 ^ 190 ∧
      |S| ≤ 2.02 * |v| ∧ |C * (Real.pi * val r)| ≤ 1.02 * |v| := by
  obtain ⟨f0, m0, e0⟩ := col hi hj 0#32 0 rfl (by norm_num)
  obtain ⟨f1, m1, e1⟩ := col hi hj 1#32 1 rfl (by norm_num)
  obtain ⟨f2, m2, e2⟩ := col hi hj 2#32 2 rfl (by norm_num)
  obtain ⟨f3, m3, e3⟩ := col hi hj 3#32 3 rfl (by norm_num)
  simp only [Mathri.Sin.Row.coef] at e0 e1 e2 e3
  rw [← hS] at e0 e2; rw [← hC] at e1 e3
  have hr1 : |val r| ≤ 1 := hr.trans (by norm_num)
  obtain ⟨g2, er, b2⟩ := rn_mul fr fr hr1 hr1 (by norm_num)
  obtain ⟨g01, e01, b01⟩ := rn_fma f1 fr f0 m1 hr1 m0 (by norm_num)
  obtain ⟨g23, e23, b23⟩ := rn_fma f3 fr f2 m3 hr1 m2 (by norm_num)
  obtain ⟨gy, ey, -⟩ := rn_fma g23 g2 g01 b23 b2 b01 (by norm_num)
  have h1 : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact Real.sin_sq_add_cos_sq _
  have hφ := phi_le' hr
  have hS1 : |S| ≤ 1 := hS ▸ Real.abs_sin_le_one _
  have hC1 : |C| ≤ 1 := hC ▸ Real.abs_cos_le_one _
  have hB1 : |C * (Real.pi * val r)| ≤ 1 := by
    have := pm hC1 hφ; exact this.trans (by norm_num)
  have h := RowLow.round3 (C := C) hr e0 e1 e2 e3 (weaken_η er) (weaken_η e01) (weaken_η e23) (weaken_η ey) hS1 hB1
  have ht := RowLow.trunc3 S C (Real.pi * val r)
  have ev : S * Real.cos (Real.pi * val r) + C * Real.sin (Real.pi * val r) = v := by
    rw [hv, mul_add, Real.sin_add, hS, hC]
  obtain ⟨p1, p2⟩ := Mathri.Sin.Row.parts_le h1 (hS ▸ (Mathri.Sin.Row.row_spec hj).1) (hφ.trans (by norm_num))
  rw [ev] at ht p1 p2
  refine ⟨gy, ?_, p1, p2⟩
  obtain ⟨-, q4⟩ := pow24 hφ
  have t1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q4 (by norm_num : (0 : ℝ) ≤ 24)) (abs_nonneg S)
  have t2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q4 (by norm_num : (0 : ℝ) ≤ 120))
    (abs_nonneg (C * (Real.pi * val r)))
  have t3 := abs_sub_le (val (k3 i r)) (S + C * (Real.pi * val r) + (-(S * (Real.pi * val r) ^ 2 / 2) -
    C * (Real.pi * val r) * (Real.pi * val r) ^ 2 / 6)) v
  change |val (k3 i r) - _| ≤ _ at h
  linarith only [h, ht, t1, t2, t3, abs_nonneg S, abs_nonneg (C * (Real.pi * val r))]

/-- **The cubic is within half an ulp of binary32.** -/
theorem k3_acc {i : BitVec 32} {j : ℕ} (hi : i.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (fr : Fin64 r) (hr : |val r| ≤ 1 / 2 ^ 7) {v : ℝ} (hv : v = Real.sin (Real.pi * (j / 64 + val r)))
    (hlo : 1 / 2 ^ 149 ≤ |v|) : Fin64 (k3 i r) ∧ |val (k3 i r) - v| ≤ F32.ulp v / 2 := by
  obtain ⟨gy, he, p1, p2⟩ := k3_err hi hj fr hr rfl rfl hv
  refine ⟨gy, he.trans ?_⟩
  have hf := abs_nonneg v
  have hu := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * ((j : ℝ) / 64))
  have hφ := phi_le' hr
  -- `|S| ≤ (|v| + |φ|)/cos φ`
  have hback : 0.9996 * |Real.sin (Real.pi * ((j : ℝ) / 64))| ≤ |v| + 0.0245437 := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi * val r)
    have q := (pow24 hφ).1
    rw [sq_abs] at q
    have e : Real.sin (Real.pi * (j / 64)) * Real.cos (Real.pi * val r) =
        v - Real.cos (Real.pi * (j / 64)) * Real.sin (Real.pi * val r) := by
      rw [hv, mul_add, Real.sin_add]; ring
    have b := pm (Real.abs_cos_le_one (Real.pi * ((j : ℝ) / 64))) ((Real.abs_sin_le_abs (x := Real.pi * val r)).trans hφ)
    have a := abs_sub v (Real.cos (Real.pi * (j / 64)) * Real.sin (Real.pi * val r))
    rw [← e, abs_mul, abs_of_nonneg (by linarith only [hc, q] : 0 ≤ Real.cos (Real.pi * val r))] at a
    have := mul_le_mul_of_nonneg_left (by linarith only [hc, q] : 0.9996 ≤ Real.cos (Real.pi * val r))
      (abs_nonneg (Real.sin (Real.pi * ((j : ℝ) / 64))))
    linarith only [a, b, this]
  rcases row_cases hj with h0 | ⟨h0, h0'⟩ | h0
  · rw [h0, abs_zero, mul_zero, zero_add]
    linarith only [p2, hu, hlo, hf]
  · -- the rows next to a zero: `|v| > 2^-6`
    have hv6 : (2 : ℝ) ^ (-6 : ℤ) ≤ |v| := by
      rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; linarith only [hback, h0]
    have hu6 := F32.ulp_ge_pow hv6
    rw [show (2 : ℝ) ^ ((-6 : ℤ) - 23) = 1 / 2 ^ 29 by norm_num] at hu6
    have b := pm (Real.abs_cos_le_one (Real.pi * ((j : ℝ) / 64))) hφ
    linarith only [b, hu6, h0']
  · linarith only [p2, hu, hlo, hback, h0, hf]

/-- **The quadratic is within `2^10.75` ulps of binary32**, relatively. -/
theorem k2_acc {i : BitVec 32} {j : ℕ} (hi : i.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (fr : Fin64 r) (hr : |val r| ≤ 1 / 2 ^ 7) {v : ℝ} (hv : v = Real.sin (Real.pi * (j / 64 + val r)))
    (hlo : 1 / 2 ^ 149 ≤ |v|) : Fin64 (k2 i r) ∧ |val (k2 i r) - v| ≤ 1.0255e-4 * |v| := by
  obtain ⟨f0, m0, e0⟩ := col hi hj 0#32 0 rfl (by norm_num)
  obtain ⟨f1, m1, e1⟩ := col hi hj 1#32 1 rfl (by norm_num)
  obtain ⟨f2, m2, e2⟩ := col hi hj 2#32 2 rfl (by norm_num)
  simp only [Mathri.Sin.Row.coef] at e0 e1 e2
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sin (Real.pi * ((j : ℝ) / 64)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos (Real.pi * ((j : ℝ) / 64)) := ⟨_, rfl⟩
  rw [← hS] at e0 e2; rw [← hC] at e1
  have hr1 : |val r| ≤ 1 := hr.trans (by norm_num)
  obtain ⟨g12, e12, b12⟩ := rn_fma f2 fr f1 m2 hr1 m1 (by norm_num)
  obtain ⟨gy, ey, -⟩ := rn_fma g12 fr f0 b12 hr1 m0 (by norm_num)
  have h1 : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact Real.sin_sq_add_cos_sq _
  have hφ := phi_le' hr
  have h := RowLow.round2 (C := C) hr e0 e1 e2 (weaken_η e12) (weaken_η ey)
  have ht := RowLow.trunc2 S C (Real.pi * val r)
  have ev : S * Real.cos (Real.pi * val r) + C * Real.sin (Real.pi * val r) = v := by
    rw [hv, mul_add, Real.sin_add, hS, hC]
  obtain ⟨p1, p2⟩ := Mathri.Sin.Row.parts_le h1 (hS ▸ (Mathri.Sin.Row.row_spec hj).1) (hφ.trans (by norm_num))
  rw [ev] at ht p1 p2
  refine ⟨gy, ?_⟩
  obtain ⟨q2, q4⟩ := pow24 hφ
  have t1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q4 (by norm_num : (0 : ℝ) ≤ 24)) (abs_nonneg S)
  have t2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q2 (by norm_num : (0 : ℝ) ≤ 6))
    (abs_nonneg (C * (Real.pi * val r)))
  have t3 := abs_sub_le (val (k2 i r)) (S + C * (Real.pi * val r) - S * (Real.pi * val r) ^ 2 / 2) v
  change |val (k2 i r) - _| ≤ _ at h
  linarith only [h, ht, t1, t2, t3, p1, p2, hlo, abs_nonneg S, abs_nonneg (C * (Real.pi * val r)), abs_nonneg v]

/-- A value within `ε`, relatively, rounded to binary32: within `2^p` ulps for `ε` a little below
`2^(p - 24)`. -/
theorem low_acc {y : Binary64} {v ε : ℝ} {p : ℕ} (fy : Fin64 y) (h : |val y - v| ≤ ε * |v|)
    (hε : ε ≤ 7 / 8 * 2 ^ p / 2 ^ 24) (hp : 5 ≤ p) (hp2 : p ≤ 20) (hhi : |v| ≤ 2 ^ 25) :
    Acc32 (some (p : ℤ)) (rndF y) v := by
  have hv0 := abs_nonneg v
  have hP : (32 : ℝ) ≤ 2 ^ p := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have hP2 : (2 : ℝ) ^ p ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hp2
  have hε1 : ε ≤ 1 / 16 := hε.trans (by linarith only [hP2])
  have hy : |val y| ≤ 17 / 16 * |v| := by
    have a := abs_le_of_sub h
    have := mul_le_mul_of_nonneg_right hε1 hv0; linarith only [a, this]
  obtain ⟨fr, vr⟩ := rnd_spec fy (hy.trans (by norm_num at hhi ⊢; linarith only [hhi]))
  refine ⟨fr, ?_⟩
  change |F32.val (rndF y) - v| ≤ (2 : ℝ) ^ (p : ℤ) * F32.ulp v
  rw [vr, zpow_natCast]
  have e := (Model.abs_roundAt_sub_le F32.fmt (val y)).trans (F32.halfUlp_le (val y))
  have hu := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  obtain ⟨c, hc, hcu, -, -⟩ := F32.ulp_spec v
  have hη : F32.η ≤ F32.ulp v := by
    rw [hcu]
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) hc)
    rw [F32.η_eq]; norm_num
  have hu0 : 0 ≤ F32.ulp v := by rw [hcu]; positivity
  rw [F32.u_eq] at e
  have a1 := mul_le_mul_of_nonneg_right hε hv0
  have a2 := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 7 / 8 * 2 ^ p)
  have a3 := mul_le_mul_of_nonneg_right hP hu0
  have a4 := abs_sub_le (Model.roundAt F32.fmt (val y)) (val y) v
  generalize (2 : ℝ) ^ p = P at *
  norm_num at e hu a1 a2 a3 ⊢
  norm_num [F32.η] at hη
  linarith only [a1, a2, a3, a4, e, h, hy, hη, hu, hu0]

private theorem colT {i : BitVec 32} {j : ℕ} (hi : i.toNat = 4 * j) (hj : j < 128) :
    ∀ (b : BitVec 32) (a n : ℕ), b.toNat = 4 * a + n → a ≤ 64 → n < 2 → Fin64 (ct i b) ∧ |val (ct i b)| ≤ 5 ∧
      |val (ct i b) - Mathri.Tan.Row.coef (Real.sin (Real.pi * ((j + a : ℕ) / 128))) (Real.cos (Real.pi * ((j + a : ℕ) / 128))) n| ≤
        1 / 2 ^ 52 * |Mathri.Tan.Row.coef (Real.sin (Real.pi * ((j + a : ℕ) / 128))) (Real.cos (Real.pi * ((j + a : ℕ) / 128))) n| := by
  intro b a n hb ha hn
  obtain ⟨f, e⟩ := (Mathri.Tan.Row.row_spec (j := j + a) (by omega)).2 n (by omega)
  rw [Mathri.Tan.Row.ct_eq hi hb (k := 4 * (j + a) + n) (by ring) (by omega)]
  replace e := e.trans ec_le
  refine ⟨f, ?_, e⟩
  have m := Mathri.Tan.Row.coef_le (Real.pi * ((j + a : ℕ) / 128)) (i := n) (by omega)
  have := abs_le_of_sub e
  linarith only [this, m]

/-- **The quotient is within `2^9.75` ulps of binary32**, relatively, off the zeros and the poles. -/
theorem k1T_acc {i : BitVec 32} {j : ℕ} (hi : i.toNat = 4 * j) (hj : j < 128) {r : Binary64}
    (fr : Fin64 r) (hr : |val r| ≤ 1 / 256) {A v : ℝ} (hA : A = Real.pi * (j / 128 + val r))
    (hv : v = Real.tan A) (hs0 : 1 / 2 ^ 149 ≤ |Real.sin A|) (hc0 : 1 / 2 ^ 149 ≤ |Real.cos A|)
    (hhi : |v| ≤ 2 ^ 25) (hlo : 1 / 2 ^ 149 ≤ |v|) :
    Fin64 (k1T i r) ∧ |val (k1T i r) - v| ≤ 5.1e-5 * |v| := by
  obtain ⟨f0, m0, e0⟩ := colT hi hj 0#32 0 0 rfl (by norm_num) (by norm_num)
  obtain ⟨f1, m1, e1⟩ := colT hi hj 1#32 0 1 rfl (by norm_num) (by norm_num)
  obtain ⟨g0, n0, h0⟩ := colT hi hj 256#32 64 0 rfl (by norm_num) (by norm_num)
  obtain ⟨g1, n1, h1⟩ := colT hi hj 257#32 64 1 rfl (by norm_num) (by norm_num)
  simp only [Mathri.Tan.Row.coef, add_zero] at e0 e1 h0 h1
  have hsn : Real.sin (Real.pi * (((j + 64 : ℕ) : ℝ) / 128)) = Real.cos (Real.pi * (j / 128)) := by
    rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring
  have hcn : Real.cos (Real.pi * (((j + 64 : ℕ) : ℝ) / 128)) = -Real.sin (Real.pi * (j / 128)) := by
    rw [← Real.cos_add_pi_div_two]; congr 1; push_cast; ring
  rw [hsn] at h0; rw [hcn] at h1
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sin (Real.pi * ((j : ℝ) / 128)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos (Real.pi * ((j : ℝ) / 128)) := ⟨_, rfl⟩
  have hSj := (Mathri.Tan.Row.row_spec (j := j) (by omega)).1
  have hSk := (Mathri.Tan.Row.row_spec (j := j + 64) (by omega)).1
  rw [hsn] at hSk
  rw [← hS] at e0 h1 hSj; rw [← hC] at e1 h0 hSk
  have hr1 : |val r| ≤ 1 := hr.trans (by norm_num)
  obtain ⟨gn, en, bn⟩ := rn_fma f1 fr f0 m1 hr1 m0 (by norm_num)
  obtain ⟨gd, ed, bd⟩ := rn_fma g1 fr g0 n1 hr1 n0 (by norm_num)
  have h2 : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact Real.sin_sq_add_cos_sq _
  have hφ : |Real.pi * val r| ≤ 122719 / 10000000 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have rn := RowLow.round1 (C := C) e0 e1 (weaken_η en)
  have rd := RowLow.round1 (S := C) (C := -S) h0 h1 (weaken_η ed)
  obtain ⟨φ, hφd⟩ : ∃ φ, φ = Real.pi * val r := ⟨_, rfl⟩
  rw [← hφd] at rn rd hφ
  have es : Real.sin A = S * Real.cos φ + C * Real.sin φ := by
    rw [hA, mul_add, Real.sin_add, hS, hC, hφd]
  have ec : Real.cos A = C * Real.cos φ - S * Real.sin φ := by
    rw [hA, mul_add, Real.cos_add, hS, hC, hφd]
  obtain ⟨p1, p2⟩ := Mathri.Sin.Row.parts_le' h2 (hSj.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  obtain ⟨q1, q2⟩ := Mathri.Sin.Row.parts_le' (S := C) (C := -S) (by linarith only [h2])
    (hSk.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  rw [← es] at p1 p2
  rw [show C * Real.cos φ + -S * Real.sin φ = Real.cos A by rw [ec]; ring] at q1 q2
  obtain ⟨hm, -, -, -, -⟩ := Mathri.Tan.tq_cell (j : ℤ) (X := A) (r := φ) (s := Real.sin A) (c := Real.cos A)
    (by
      rw [hφd, abs_mul, abs_of_pos Real.pi_pos]
      have := mul_le_mul_of_nonneg_left hr Real.pi_pos.le; linarith only [this, Real.pi_pos]) rfl rfl
    (by rw [hA, hφd]; congr 1; push_cast; ring) (by rw [hA, hφd]; congr 1; push_cast; ring) rfl rfl
  have hcp : 0 < |Real.cos A| := lt_of_lt_of_le (by norm_num) hc0
  obtain ⟨hd0, hq⟩ := RowLow.quot1 h2 hφ es ec hm (Real.abs_sin_le_one _) hcp
    (rn.trans (by linarith only [p1, p2, hs0]))
    (by
      rw [show C - S * φ = C + -S * φ by ring]
      exact rd.trans (by linarith only [q1, q2, hc0]))
  rw [← Real.tan_eq_sin_div_cos, ← hv] at hq
  have hv0 := abs_nonneg v
  have bq : |val (ExecFloat.Binary.fma (ct i 1#32) r (ct i 0#32)) /
      val (ExecFloat.Binary.fma (ct i 257#32) r (ct i 256#32))| ≤ 101 / 100 * |v| := by
    have := abs_le_of_sub hq; linarith only [this, hv0]
  have fq : Fin64 (k1T i r) := div_fin gn gd hd0 (bq.trans (by
    have : (101 / 100 : ℝ) * 2 ^ 25 ≤ 2 ^ (1023 : ℤ) := by
      refine (by norm_num : (101 / 100 : ℝ) * 2 ^ 25 ≤ 2 ^ (30 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hhi (by norm_num)).trans this))
  refine ⟨fq, ?_⟩
  have e := weaken_η (roundAt_err (val (ExecFloat.Binary.fma (ct i 1#32) r (ct i 0#32)) /
    val (ExecFloat.Binary.fma (ct i 257#32) r (ct i 256#32))))
  rw [← div_val gd fq] at e
  change |val (k1T i r) - _| ≤ _ at e
  have t := abs_sub_le (val (k1T i r)) (val (ExecFloat.Binary.fma (ct i 1#32) r (ct i 0#32)) /
    val (ExecFloat.Binary.fma (ct i 257#32) r (ct i 256#32))) v
  linarith only [t, e, hq, bq, hlo, hv0]

/-- **The quotient at `ρ` is within `2^-26`**, relatively, off the zeros and the poles. -/
theorem k0T_acc {i : BitVec 32} {j : ℕ} (hi : i.toNat = 4 * j) (hj : j < 128) {r : Binary64}
    (fr : Fin64 r) (hr : |val r| ≤ 1 / 256) {A v : ℝ} (hA : A = Real.pi * (j / 128 + val r))
    (hv : v = Real.tan A) (hs0 : 1 / 2 ^ 149 ≤ |Real.sin A|) (hc0 : 1 / 2 ^ 149 ≤ |Real.cos A|)
    (hhi : |v| ≤ 2 ^ 25) (hlo : 1 / 2 ^ 149 ≤ |v|) :
    Fin64 (k0T i r) ∧ |val (k0T i r) - v| ≤ 1 / 2 ^ 26 * |v| := by
  obtain ⟨f0, m0, e0⟩ := colT hi hj 0#32 0 0 rfl (by norm_num) (by norm_num)
  obtain ⟨f1, m1, e1⟩ := colT hi hj 1#32 0 1 rfl (by norm_num) (by norm_num)
  obtain ⟨g0, n0, h0⟩ := colT hi hj 256#32 64 0 rfl (by norm_num) (by norm_num)
  obtain ⟨g1, n1, h1⟩ := colT hi hj 257#32 64 1 rfl (by norm_num) (by norm_num)
  simp only [Mathri.Tan.Row.coef, add_zero] at e0 e1 h0 h1
  have hsn : Real.sin (Real.pi * (((j + 64 : ℕ) : ℝ) / 128)) = Real.cos (Real.pi * (j / 128)) := by
    rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring
  have hcn : Real.cos (Real.pi * (((j + 64 : ℕ) : ℝ) / 128)) = -Real.sin (Real.pi * (j / 128)) := by
    rw [← Real.cos_add_pi_div_two]; congr 1; push_cast; ring
  rw [hsn] at h0; rw [hcn] at h1
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sin (Real.pi * ((j : ℝ) / 128)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos (Real.pi * ((j : ℝ) / 128)) := ⟨_, rfl⟩
  have hSj := (Mathri.Tan.Row.row_spec (j := j) (by omega)).1
  have hSk := (Mathri.Tan.Row.row_spec (j := j + 64) (by omega)).1
  rw [hsn] at hSk
  rw [← hS] at e0 h1 hSj; rw [← hC] at e1 h0 hSk
  -- `ρ`
  obtain ⟨fK, vK⟩ := of_decodes (w := 0x400a51a6625307d3) (q := 7408124450506707 / 2 ^ 51) (by decide +kernel)
  have hK : |val (ExecFloat.Binary.ofNatBits 0x400a51a6625307d3 : Binary64) - Real.pi ^ 2 / 3| ≤ 1 / 10 ^ 13 := by
    have p1 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
    have p2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
    rw [vK, abs_le]; norm_num at p1 p2 ⊢
    constructor <;> linarith only [p1, p2]
  have hK4 : |val (ExecFloat.Binary.ofNatBits 0x400a51a6625307d3 : Binary64)| ≤ 4 := by rw [vK]; norm_num
  have hr1 : |val r| ≤ 1 := hr.trans (by norm_num)
  obtain ⟨gk, ek, bk⟩ := rn_mul fr fK hr1 hK4 (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rn_mul fr fr hr1 hr1 (by norm_num)
  obtain ⟨gy, ey, by'⟩ := rn_fma gk g2 fr bk b2 hr1 (by norm_num)
  change Fin64 (rhoT r) at gy
  change |val (rhoT r) - _| ≤ _ at ey
  change |val (rhoT r)| ≤ _ at by'
  obtain ⟨φ, hφd⟩ : ∃ φ, φ = Real.pi * val r := ⟨_, rfl⟩
  obtain ⟨hW, hρ⟩ := RowLow.rho_real hr hφd hK (weaken_η ek) (weaken_η e2) (weaken_η ey)
  obtain ⟨gn, en, bn⟩ := rn_fma f1 gy f0 m1 by' m0 (by norm_num)
  obtain ⟨gd, ed, bd⟩ := rn_fma g1 gy g0 n1 by' n0 (by norm_num)
  have h2 : S ^ 2 + C ^ 2 = 1 := by rw [hS, hC]; exact Real.sin_sq_add_cos_sq _
  have hφ : |φ| ≤ 122719 / 10000000 := by
    rw [hφd, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have rn := RowLow.round1 (C := C) e0 e1 (weaken_η en)
  have rd := RowLow.round1 (S := C) (C := -S) h0 h1 (weaken_η ed)
  obtain ⟨w, hw⟩ : ∃ w, w = Real.pi * val (rhoT r) := ⟨_, rfl⟩
  rw [← hw] at rn rd hW
  have hwφ : |w| ≤ 1001 / 1000 * |φ| + 1 / 2 ^ 193 := by
    rw [hw, hφd, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hρ Real.pi_pos.le; linarith only [this, Real.pi_lt_d6]
  have part : ∀ {D : ℝ}, |D| ≤ 1 → |D * w| ≤ 1001 / 1000 * |D * φ| + 1 / 2 ^ 193 := by
    intro D hD
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left hwφ (abs_nonneg D); linarith only [this, hD]
  have hS1 : |S| ≤ 1 := hS ▸ Real.abs_sin_le_one _
  have hC1 : |C| ≤ 1 := hC ▸ Real.abs_cos_le_one _
  have es : Real.sin A = S * Real.cos φ + C * Real.sin φ := by
    rw [hA, mul_add, Real.sin_add, hS, hC, hφd]
  have ec : Real.cos A = C * Real.cos φ - S * Real.sin φ := by
    rw [hA, mul_add, Real.cos_add, hS, hC, hφd]
  obtain ⟨p1, p2⟩ := Mathri.Sin.Row.parts_le' h2 (hSj.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  obtain ⟨q1, q2⟩ := Mathri.Sin.Row.parts_le' (S := C) (C := -S) (by linarith only [h2])
    (hSk.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  rw [← es] at p1 p2
  rw [show C * Real.cos φ + -S * Real.sin φ = Real.cos A by rw [ec]; ring] at q1 q2
  obtain ⟨hm, -, -, -, -⟩ := Mathri.Tan.tq_cell (j : ℤ) (X := A) (r := φ) (s := Real.sin A) (c := Real.cos A)
    (by
      rw [hφd, abs_mul, abs_of_pos Real.pi_pos]
      have := mul_le_mul_of_nonneg_left hr Real.pi_pos.le; linarith only [this, Real.pi_pos]) rfl rfl
    (by rw [hA, hφd]; congr 1; push_cast; ring) (by rw [hA, hφd]; congr 1; push_cast; ring) rfl rfl
  have hcp : 0 < |Real.cos A| := lt_of_lt_of_le (by norm_num) hc0
  -- one of the two is at least `1/2`
  have hP : 1 / 2 ^ 150 ≤ |Real.sin A| * |Real.cos A| := by
    have h3 := Real.sin_sq_add_cos_sq A
    rw [← sq_abs (Real.sin A), ← sq_abs (Real.cos A)] at h3
    have hh : 1 / 2 ≤ |Real.sin A| ∨ 1 / 2 ≤ |Real.cos A| := by
      by_contra hc
      push Not at hc
      have a1 := mul_self_le_mul_self (abs_nonneg _) hc.1.le
      have a2 := mul_self_le_mul_self (abs_nonneg _) hc.2.le
      rw [sq, sq] at h3; linarith only [h3, a1, a2]
    rcases hh with hh | hh
    · have := mul_le_mul hh hc0 (by norm_num) (abs_nonneg _); norm_num at this ⊢; linarith only [this]
    · have := mul_le_mul hs0 hh (by norm_num) (abs_nonneg _); norm_num at this ⊢; linarith only [this]
  have pS := part hC1
  have pC := part (D := -S) (by rwa [abs_neg])
  obtain ⟨hd0, hq⟩ := RowLow.quotW (β := 5 / 10 ^ 9) h2 es ec (by norm_num)
    (hW.trans (by linarith only [hm, hP])) (Real.abs_sin_le_one _) hcp
    (rn.trans (by linarith only [p1, p2, pS, hs0]))
    (by
      rw [show C - S * w = C + -S * w by ring]
      exact rd.trans (by linarith only [q1, q2, pC, hc0]))
  rw [← Real.tan_eq_sin_div_cos, ← hv] at hq
  have hv0 := abs_nonneg v
  have hq' := hq.trans (mul_le_mul_of_nonneg_right
    (by norm_num : (10002 / 10000 * (5 / 10 ^ 9 + 1 / 2 ^ 47) : ℝ) ≤ 6 / 10 ^ 9) hv0)
  have bq : |val (ExecFloat.Binary.fma (ct i 1#32) (rhoT r) (ct i 0#32)) /
      val (ExecFloat.Binary.fma (ct i 257#32) (rhoT r) (ct i 256#32))| ≤ 101 / 100 * |v| := by
    have := abs_le_of_sub hq'; linarith only [this, hv0]
  have fq : Fin64 (k0T i r) := div_fin gn gd hd0 (bq.trans (by
    have : (101 / 100 : ℝ) * 2 ^ 25 ≤ 2 ^ (1023 : ℤ) := by
      refine (by norm_num : (101 / 100 : ℝ) * 2 ^ 25 ≤ 2 ^ (30 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hhi (by norm_num)).trans this))
  refine ⟨fq, ?_⟩
  have e := weaken_η (roundAt_err (val (ExecFloat.Binary.fma (ct i 1#32) (rhoT r) (ct i 0#32)) /
    val (ExecFloat.Binary.fma (ct i 257#32) (rhoT r) (ct i 256#32))))
  rw [← div_val gd fq] at e
  change |val (k0T i r) - _| ≤ _ at e
  have t := abs_sub_le (val (k0T i r)) (val (ExecFloat.Binary.fma (ct i 1#32) (rhoT r) (ct i 0#32)) /
    val (ExecFloat.Binary.fma (ct i 257#32) (rhoT r) (ct i 256#32))) v
  linarith only [t, e, hq', bq, hlo, hv0]

end Mathri.Pi
