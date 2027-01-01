/-
The binary32 `k1`, `k2` and `k1e` at the two ends of their domain, which are most of it on a logarithmic scale, in one
pass without a branch on which end it is (`outM`): below `2^-28` `K₁(x)` and `e^x·K₁(x)` are `1/x` and `K₂(x)` is
`2/x²` up to `2^-27` relatively; from `128` on `K₁` and `K₂` round to `0`, and from `32` on `e^x·K₁(x)` is a polynomial
in `1/x` over `√x`. Each is a quotient whose two operands are selected.
-/
module

public import Mathri.Special.BesselK.F32.Ker
import Mathri.Special.BesselK.F32.Cert
import Mathri.F64.Exact
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Special.BesselK.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselI Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Special.F32 (dirM dl dir_pos Rl.dir dirIR dirIR_evalM)

set_option exponentiation.threshold 2000

/-- The word of `2^-28`. -/
def loW : BitVec 32 := 0x31800000#32

/-- How far the middle of the domain reaches from there: to `128`, scaled to `32`. -/
def spanW (sc : Bool) : BitVec 32 := if sc then 0x10800000#32 else 0x11800000#32

/-- `1` or `2`. -/
def cnW (n : ℕ) : ℕ := if n = 1 then 0x3ff0000000000000 else 0x4000000000000000

/-- `num`, times the factor of the mode if `md`. -/
def mdM (m : Mode) (md : Bool) (y : Binary64) : Binary64 := if md then mul64M m y (dirM m) else y

/-- The value at the ends in the mode `m`, times the factor of the mode if `md`. -/
def outM (m : Mode) (md fma sc : Bool) (n : ℕ) (a : Binary64) (ux : BitVec 32) : Binary64 :=
  let num := if ux.toNat < loW.toNat then ExecFloat.Binary.ofNatBits (cnW n)
    else if sc then farPM m fma (fw n) (div64M m (ExecFloat.Binary.ofNatBits wOne) a) else ExecFloat.Binary.ofNatBits 0
  let den := if sc then (if ux.toNat < loW.toNat then a else sqrt64M m a) else if n = 1 then a else mul64M m a a
  div64M m (mdM m md num) den

/-- `outM`, on `[a, ux, …]`. -/
def outIR (md fma sc : Bool) (n : ℕ) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem (if sc then "x < 2^-28: 1/x; x >= 32: a polynomial in 1/x, over sqrt(x)"
    else if n = 1 then "x < 2^-28: 1/x; x >= 128: 0" else "x < 2^-28: 2/x^2; x >= 128: 0")) <|
  .let_ "far" (if sc then .let_ "t" (.div64 (.f64 wOne) (v# 0)) (farPIR fma (fw n)) else .f64 0) <|
  .let_ "near" (.f64 (cnW n)) <|
  .let_ "num" (.ite (.ult (v# 3) (.word loW)) (v# 0) (v# 1)) <|
  .let_ "den" (if sc then .let_ "rt" (.sqrt64 (v# 3)) (.ite (.ult (v# 5) (.word loW)) (v# 4) (v# 0))
    else if n = 1 then v# 3 else .mul64 (v# 3) (v# 3)) <|
  .div64 (if md then .mul64 (v# 1) dirIR else v# 1) (v# 0)

theorem outIR_evalM (m : Mode) (md fma sc : Bool) (n : ℕ) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (outIR md fma sc n).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = outM m md fma sc n a ux := by
  unfold outIR outM mdM
  cases sc <;> cases md <;> by_cases h : n = 1 <;>
    simp only [h, Exp.evalM, Env.get, farPIR_evalM, dirIR_evalM, decide_eq_true_eq, Bool.false_eq_true, ite_true, ite_false]

/-! ## Near 0 -/

private theorem near_exp (x : ℝ) : 1 - x ≤ Real.exp (-x) ∧ Real.exp (-x) * (1 + x) ≤ 1 := by
  refine ⟨by linarith only [Real.add_one_le_exp (-x)], ?_⟩
  have h := Real.add_one_le_exp x
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; linarith only [h]

theorem near_one {x : ℝ} (hx : 0 < x) : 1 - x ≤ x * kR 1 x ∧ x * kR 1 x ≤ 1 := by
  obtain ⟨a, b⟩ := mul_kR_one_bounds hx
  obtain ⟨c, d⟩ := near_exp x
  exact ⟨c.trans a, b.trans d⟩

theorem near_two {x : ℝ} (hx : 0 < x) : 2 - 2 * x ≤ x * x * kR 2 x ∧ x * x * kR 2 x ≤ 2 + x := by
  obtain ⟨a, b⟩ := near_one hx
  have e : x * x * kR 2 x = x * (x * kR 0 x) + 2 * (x * kR 1 x) := by rw [kR_two hx]; field_simp
  have k0 := mul_nonneg hx.le (kR_zero_nonneg x)
  have k1 := (mul_le_mul_of_nonneg_left (kR_zero_le_one hx) hx.le).trans b
  have k2 := mul_le_mul_of_nonneg_left k1 hx.le
  rw [e]
  constructor <;> linarith only [a, b, mul_nonneg hx.le k0, k2]

theorem near_onee {x : ℝ} (hx : 0 < x) : 1 ≤ x * keR 1 x ∧ x * keR 1 x ≤ 1 + x := by
  obtain ⟨a, b⟩ := mul_kR_one_bounds hx
  have e : x * keR 1 x = Real.exp x * (x * kR 1 x) := by rw [keR]; ring
  have p := Real.exp_pos x
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [e]
  constructor
  · rw [← h]; exact mul_le_mul_of_nonneg_left a p.le
  · have := mul_le_mul_of_nonneg_left b p.le
    rwa [← mul_assoc (Real.exp x) (Real.exp (-x)), h, one_mul] at this

/-! ## The value -/

/-- The factor of `mdM`. -/
noncomputable def mdR (m : Mode) (md : Bool) : ℝ := if md then 1 + dl m else 1

theorem mdR_pos (m : Mode) (md : Bool) : 1 / 2 ≤ mdR m md ∧ mdR m md ≤ 2 := by
  cases md
  · norm_num [mdR]
  · exact dir_pos m

private theorem md_rl (m : Mode) (md : Bool) {y : Binary64} {v e : ℝ} (h : Rl y v e) (e0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 20)
    (v0 : 1 / 8 ≤ v) (v1 : v ≤ 9) : Rl (mdM m md y) (v * mdR m md) (e + 1 / 2 ^ 38) := by
  cases md
  · simp only [mdM, mdR, Bool.false_eq_true, ite_false, mul_one]
    exact h.mono (by linarith only [v0]) (le_add_of_nonneg_right (by positivity))
  · simp only [mdM, mdR, ite_true]
    exact Rl.dir m h e0 he (le_trans (by norm_num) v0) (v1.trans (by norm_num))

/-- The quotient, from its operands. -/
private theorem quo (m : Mode) (md : Bool) {y d : Binary64} {v e D : ℝ} (h : Rl y (D * v) e) (hd : Rl d D (1 / 2 ^ 38))
    (e0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 27 + 1 / 2 ^ 35) (v0 : 1 / 8 ≤ D * v) (v1 : D * v ≤ 9) (D0 : 1 / 2 ^ 300 ≤ D)
    (D1 : D ≤ 2 ^ 300) :
    0 < v ∧ Rl (div64M m (mdM m md y) d) (v * mdR m md) (1 / 2 ^ 26) := by
  have Dp : 0 < D := lt_of_lt_of_le (by positivity) D0
  have vp : 0 < v := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos Dp.le (not_lt.1 hc)
    linarith only [this, v0]
  refine ⟨vp, ?_⟩
  obtain ⟨m0, m1⟩ := mdR_pos m md
  have hy := md_rl m md h e0 (he.trans (by norm_num)) v0 v1
  have n0 : 1 / 16 ≤ D * v * mdR m md := le_trans (by norm_num) (mul_le_mul v0 m0 (by norm_num) (by linarith only [v0]))
  have n1 : D * v * mdR m md ≤ 18 := (mul_le_mul v1 m1 (by linarith only [m0]) (by norm_num)).trans (by norm_num)
  have q := hy.divM m hd (by positivity) (by positivity)
    ((add_le_add he le_rfl).trans (by norm_num)) (by norm_num) (by linarith only [n0]) Dp
    (by
      rw [le_div_iff₀ Dp]
      exact (mul_le_mul_of_nonneg_left D1 (by positivity)).trans (le_trans (by norm_num) n0))
    (by
      rw [div_le_iff₀ Dp]
      exact (n1.trans (by norm_num)).trans (mul_le_mul_of_nonneg_left D0 (by positivity)))
  rw [show D * v * mdR m md / D = v * mdR m md by field_simp] at q
  refine q.mono (mul_nonneg vp.le (by linarith only [m0])) ?_
  have : (1 : ℝ) / 2 ^ 27 + 1 / 2 ^ 35 + 1 / 2 ^ 38 + 1 / 2 ^ 38 + 1 / 2 ^ 38 ≤ 1 / 2 ^ 26 := by norm_num
  linarith only [he, this]

private theorem far_ok1 : ∃ E, farOK (fw 1) 1 kK (gK' 16 1) E = true := ⟨_, Cert.far1⟩

/-- **The value at the ends**, in any mode. -/
theorem out_spec (m : Mode) (md fma sc : Bool) {n : ℕ} (hn : n = 1 ∨ n = 2) (hs : sc = true → n = 1) {a : Binary64}
    (fa : Fin64 a) (h0 : 1 / 2 ^ 149 ≤ val a) (h1 : val a ≤ 2 ^ 128) {ux : BitVec 32}
    (hl : ux.toNat < loW.toNat → val a < 1 / 2 ^ 28)
    (hh : ¬ ux.toNat < loW.toNat → (if sc then 32 else 128) ≤ val a) :
    0 ≤ (if sc then keR n else kR n) (val a) ∧
      (Rl (outM m md fma sc n a ux) ((if sc then keR n else kR n) (val a) * mdR m md) (1 / 2 ^ 26) ∨
      ((Fin64 (outM m md fma sc n a ux) ∧ val (outM m md fma sc n a ux) = 0) ∧
        (if sc then keR n else kR n) (val a) ≤ 1 / 2 ^ 152)) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have ra : Rl a (val a) (1 / 2 ^ 38) := (Rl.exact fa).mono a0.le (by positivity)
  have sq : Rl (mul64M m a a) (val a * val a) (1 / 2 ^ 38) := by
    have := (Rl.exact fa).mulM m (Rl.exact fa) le_rfl le_rfl (by norm_num) (by norm_num) a0 a0
      (le_trans (by norm_num) (mul_le_mul h0 h0 (by positivity) a0.le))
      ((mul_le_mul h1 h1 a0.le (by positivity)).trans (by norm_num))
    rwa [add_zero, zero_add] at this
  have q0 : 1 / 2 ^ 300 ≤ val a * val a := le_trans (by norm_num) (mul_le_mul h0 h0 (by positivity) a0.le)
  have q1 : val a * val a ≤ 2 ^ 300 := (mul_le_mul h1 h1 a0.le (by positivity)).trans (by norm_num)
  have l0 : 1 / 2 ^ 300 ≤ val a := le_trans (by norm_num) h0
  have l1 : val a ≤ 2 ^ 300 := h1.trans (by norm_num)
  obtain ⟨o1, w1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨o2, w2⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  obtain ⟨oz, wz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at w1 w2 wz
  unfold outM
  by_cases c : ux.toNat < loW.toNat
  · have hx := hl c
    simp only [ite_eq_left c]
    cases sc with
    | true =>
      obtain rfl := hs rfl
      simp only [ite_true, cnW]
      obtain ⟨b0, b1⟩ := near_onee a0
      obtain ⟨vp, h⟩ := quo m md (y := ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (d := a) (v := keR 1 (val a))
        (e := 1 / 2 ^ 27) (D := val a) ⟨o1, by
          rw [w1, abs_le]; norm_num at hx ⊢; constructor <;> linarith only [b0, b1, hx]⟩ ra (by positivity)
        (by norm_num) (by linarith only [b0]) (by norm_num at hx ⊢; linarith only [b1, hx]) l0 l1
      exact ⟨vp.le, .inl h⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rcases hn with rfl | rfl
      · simp only [ite_true, cnW]
        obtain ⟨b0, b1⟩ := near_one a0
        obtain ⟨vp, h⟩ := quo m md (y := ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (d := a) (v := kR 1 (val a))
          (e := 1 / 2 ^ 27) (D := val a) ⟨o1, by
            rw [w1, abs_le]; norm_num at hx ⊢; constructor <;> linarith only [b0, b1, hx]⟩ ra (by positivity)
          (by norm_num) (by norm_num at hx ⊢; linarith only [b0, hx]) (by linarith only [b1]) l0 l1
        exact ⟨vp.le, .inl h⟩
      · simp only [cnW, show ¬ (2 = 1) by norm_num, ite_false]
        obtain ⟨b0, b1⟩ := near_two a0
        obtain ⟨vp, h⟩ := quo m md (y := ExecFloat.Binary.ofNatBits 0x4000000000000000) (d := mul64M m a a)
          (v := kR 2 (val a)) (e := 1 / 2 ^ 27) (D := val a * val a) ⟨o2, by
            rw [w2, abs_le]; norm_num at hx ⊢; constructor <;> linarith only [b0, b1, hx]⟩ sq (by positivity)
          (by norm_num) (by norm_num at hx ⊢; linarith only [b0, hx]) (by norm_num at hx ⊢; linarith only [b1, hx]) q0 q1
        exact ⟨vp.le, .inl h⟩
  · have hx := hh c
    simp only [ite_eq_right c]
    cases sc with
    | true =>
      obtain rfl := hs rfl
      simp only [ite_true] at hx ⊢
      have ha : 31 ≤ val a := by linarith only [hx]
      obtain ⟨E, hE⟩ := far_ok1
      obtain ⟨t1, t2⟩ := inv_okM m fa ha h1
      obtain ⟨p1, p2, p3⟩ := farOK_specM m hE fma kK_ok (by norm_num) (by positivity)
        (one_div_le_one_div_of_le (by norm_num) ha) t1 t2 (serK ha (by norm_num))
      have s1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 (by linarith only [ha])
      have s2 : √(val a) ≤ 2 ^ 300 := by
        refine (Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩); norm_num
      obtain ⟨vp, h⟩ := quo m md (v := lapK 1 0 (val a)) p1 (Rl.sqrtM m fa (by linarith only [ha])) (by positivity)
        (by norm_num) p2 p3 (le_trans (by norm_num) s1) s2
      rw [keR_eq]
      exact ⟨vp.le, .inl h⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hx ⊢
      have hn2 : n ≤ 2 := by rcases hn with rfl | rfl <;> norm_num
      have hm : Fin64 (mdM m md (ExecFloat.Binary.ofNatBits 0)) ∧ val (mdM m md (ExecFloat.Binary.ofNatBits 0)) = 0 := by
        cases md
        · exact ⟨oz, wz⟩
        · simp only [mdM, ite_true]
          have g : val (ExecFloat.Binary.ofNatBits 0 : Binary64) * val (dirM m) = 0 := by rw [wz, zero_mul]
          have := mulM_exact m oz (Mathri.Special.F32.dirM_spec m).1 (by rw [g, abs_zero]; positivity)
            (by rw [g]; exact wz ▸ onGrid_val oz)
          rwa [g] at this
      obtain ⟨kn, kl⟩ := kR_far hn2 hx
      refine ⟨kn, .inr ⟨?_, kl⟩⟩
      have hd : Fin64 (if n = 1 then a else mul64M m a a) ∧ val (if n = 1 then a else mul64M m a a) ≠ 0 := by
        by_cases e : n = 1
        · rw [ite_eq_left e]; exact ⟨fa, a0.ne'⟩
        · rw [ite_eq_right e]
          exact ⟨sq.1, by have := (sq.pos (by norm_num) (by positivity)).1; intro h; rw [h] at this; linarith only [this, mul_pos a0 a0]⟩
      obtain ⟨fd, nd⟩ := hd
      generalize (if n = 1 then a else mul64M m a a) = d at fd nd ⊢
      exact divM_zero m hm.1 fd hm.2 nd

/-! ## The last rounding at the ends -/

/-- The least word of `x` at which `1/x`, `2/x²` is a finite binary32 in every mode. -/
def tW (n : ℕ) : BitVec 32 := if n = 1 then 0x00200001#32 else 0x1fb504f4#32

/-- `1/x` or `2/x²`, times the factor of the mode if `md`. -/
def qM (m : Mode) (md : Bool) (n : ℕ) (a : Binary64) : Binary64 :=
  div64M m (mdM m md (ExecFloat.Binary.ofNatBits (cnW n))) (if n = 1 then a else mul64M m a a)

/-- The plain functions at the ends, rounded in the mode `m`, in any mode. The choice is on `x` alone, after the
division. -/
def endM (m : Mode) (n : ℕ) (a : Binary64) (ux : BitVec 32) : Binary32 :=
  if (ux - tW n).toNat < (loW - tW n).toNat then rndM m (qM m true n a)
  else if ux.toNat < loW.toNat then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0#32).toNat

/-- `endM` in round-to-nearest, where the conversion gives `+∞` by itself. -/
def endF (n : ℕ) (a : Binary64) (ux : BitVec 32) : Binary32 :=
  if ux.toNat < loW.toNat then rndF (qM .nearest false n a) else ExecFloat.Binary.ofNatBits (0#32).toNat

def qIR (md : Bool) (n : ℕ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .div64 (if md then .mul64 (.f64 (cnW n)) dirIR else .f64 (cnW n)) (if n = 1 then v# 0 else .mul64 (v# 0) (v# 0))

theorem qIR_evalM (m : Mode) (md : Bool) (n : ℕ) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (qIR md n).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = qM m md n a := by
  unfold qIR qM mdM
  cases md <;> by_cases h : n = 1 <;>
    simp only [h, Exp.evalM, Env.get, dirIR_evalM, Bool.false_eq_true, ite_true, ite_false]

/-- `endM`, on `[a, ux, …]`. -/
def endIR (n : ℕ) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f32 :=
  .note (.rem (if n = 1 then "x < 2^-28: 1/x, +inf from 2^128 on; x >= 128: 0"
    else "x < 2^-28: 2/x^2, +inf from 2^128 on; x >= 128: 0")) <|
  .let_ "r" (.rnd (qIR true n)) <|
  .let_ "e" (.ofBits (.ite (.ult (v# 2) (.word loW)) (.word 0x7f800000#32) (.word 0#32))) <|
  .ite (.ult (.isub (v# 3) (.word (tW n))) (.word (loW - tW n))) (v# 1) (v# 0)

theorem endIR_evalM (m : Mode) (n : ℕ) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (endIR n).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = endM m n a ux := by
  unfold endIR endM
  simp only [Exp.evalM, Env.get, qIR_evalM, decide_eq_true_eq]
  split_ifs <;> rfl

/-- `endF`, on `[a, ux, …]`. -/
def endNIR (n : ℕ) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f32 :=
  .note (.rem (if n = 1 then "x < 2^-28: 1/x; x >= 128: 0" else "x < 2^-28: 2/x^2; x >= 128: 0")) <|
  .let_ "r" (.rnd (qIR false n)) <|
  .let_ "z" (.ofBits (.word 0#32)) <|
  .ite (.ult (v# 3) (.word loW)) (v# 1) (v# 0)

theorem endNIR_eval (n : ℕ) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (endNIR n).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = endF n a ux := by
  unfold endNIR endF
  simp only [Exp.evalM, Env.get, qIR_evalM, decide_eq_true_eq]
  split_ifs <;> rfl

/-- The quotient near 0, in any mode. -/
theorem q_spec (m : Mode) (md : Bool) {n : ℕ} (hn : n = 1 ∨ n = 2) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 149 ≤ val a) (hl : val a < 1 / 2 ^ 28) :
    0 ≤ kR n (val a) ∧ Rl (qM m md n a) (kR n (val a) * mdR m md) (1 / 2 ^ 26) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨k0, k⟩ := out_spec m md false false (ux := 0#32) hn (by simp) fa h0 (hl.le.trans (by norm_num)) (fun _ => hl)
    (fun h => absurd (by decide) h)
  simp only [Bool.false_eq_true, ite_false] at k0 k
  refine ⟨k0, ?_⟩
  rcases k with k | ⟨-, k⟩
  · have e : outM m md false false n a 0#32 = qM m md n a := by
      unfold outM qM
      simp only [Bool.false_eq_true, ite_false, show (0#32).toNat < loW.toNat by decide, ite_true]
    rwa [e] at k
  · exfalso
    have p : 1 ≤ kR n (val a) := by
      have lo : val a ≤ 1 / 4 := hl.le.trans (by norm_num)
      rcases hn with rfl | rfl
      · obtain ⟨b, -⟩ := near_one a0
        by_contra hc
        have := mul_le_mul_of_nonneg_left (not_le.1 hc).le a0.le
        linarith only [this, b, lo]
      · obtain ⟨b, -⟩ := near_two a0
        by_contra hc
        have h1 := mul_le_mul_of_nonneg_left (not_le.1 hc).le (mul_nonneg a0.le a0.le)
        have h2 := mul_le_mul lo lo a0.le (by norm_num)
        linarith only [h1, h2, b, lo]
    have := p.trans k
    norm_num at this

/-! ## The split -/

/-- Whether `x` is in the middle of the domain, by its word. -/
def midIR {Γ : List Ty} (sc : Bool) (ux : Exp Γ .u32) : Exp Γ .bool := .ult (.isub ux (.word loW)) (.word (spanW sc))

theorem wlo : F32.wordAbs32 loW.toNat = 1 / 2 ^ 28 := by
  rw [show loW.toNat = 0x31800000 from rfl]; unfold F32.wordAbs32; norm_num

/-- Outside the middle. -/
theorem mid_not {sc : Bool} {ux : BitVec 32} (h : ¬ (ux - loW).toNat < (spanW sc).toNat) (h1 : ¬ ux.toNat < loW.toNat) :
    ¬ ux.toNat < (if sc then 0x42000000#32 else 0x43000000#32).toNat := by
  rw [BitVec.toNat_sub, show loW.toNat = 0x31800000 from rfl] at h
  rw [show loW.toNat = 0x31800000 from rfl] at h1
  have := ux.isLt
  cases sc
  · rw [show (spanW false).toNat = 0x11800000 from rfl] at h
    simp only [Bool.false_eq_true, ite_false]
    rw [show (0x43000000#32).toNat = 0x43000000 from rfl]; omega
  · rw [show (spanW true).toNat = 0x10800000 from rfl] at h
    simp only [ite_true]
    rw [show (0x42000000#32).toNat = 0x42000000 from rfl]; omega

end Mathri.Special.BesselK.F32
