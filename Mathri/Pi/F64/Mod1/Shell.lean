/-
The table-free binary64 `sinpi` and `cospi` around a kernel on `t`, `|t| ≤ 1/2`, and the word of the
shifted sum `kf`, whose low bit is the parity of `k`:

    2^-60 ≤ |x| < 2^43:
      sinpi:  kf = x + C;  t = x - (kf - C);              t ≠ 0: kS(t, kf), else a zero with x's sign
      cospi:  kf = x + C;  r = x - (kf - C);  t = 1/2 - |r|;  kC(t, kf)
    otherwise: another program for every argument (`Mathri.Pi.F64.Mod1.Far`), called, by all lanes at once.

`kS(t, kf)` and `kC(t, kf)` are `(-1)^k·sin(πt)` within `ε`, and `kC` is `+0` at a zero `t`
(`SinKer`, `CosKer`). One branch, on the word of `|x|`.
-/
module

public import Mathri.Pi.F64.Mod1.Red
public import Mathri.Pi.F64.FastRed
import Mathri.F64.Abs
import Mathri.F64.EFT
import Mathri.F64.SignBit
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Pi.Mod1D

open Mathri.IR Mathri.F64 Mathri.Pi Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The kernels -/

/-- `(-1)^K·sin(πt)` within `ε`, `K` the parity of the word of `kf`. -/
def SinKer (k : Binary64 → Binary64 → Binary64) (ε : ℝ) : Prop :=
  ∀ {t kf : Binary64} {K : ℤ}, Fin64 t → |val t| ≤ 1 / 2 → (2 : ℝ) ^ (-150 : ℤ) ≤ |val t| →
    (ExecFloat.Binary.toNatBits kf : ℤ) % 4 = K % 4 →
    Fin64 (k t kf) ∧
      |val (k t kf) - sgn K * Real.sin (Real.pi * val t)| ≤ ε * |Real.sin (Real.pi * val t)|

/-- `SinKer`, and `+0` at a zero. -/
def CosKer (k : Binary64 → Binary64 → Binary64) (ε : ℝ) : Prop :=
  SinKer k ε ∧ ∀ t kf : Binary64, Fin64 t → val t = 0 → ExecFloat.Binary.toNatBits (k t kf) = 0

/-! ## The programs -/

/-- `sinpi` around the kernel `k`, off the range test, in the context `[ax, ux, x]`; the kernel's is
`[t, kf, ax, ux, x]`. The kernel runs before the test of `t`, which is then a select in the SPMD
versions. -/
def sinMainIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64) :
    Exp (.u64 :: .u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Reduction: x = K + t, exactly, with |t| <= 1/2; K is in the low bits of kf.") <|
  .let_ "kf" (.add64 (v# 2) (.f64 (wShift false))) <|
  .let_ "t" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 (wShift false)))) <|
  .let_ "y" k <|
  .note (.rem "\nAt an integer: a zero with the sign of x.") <|
    .ite (.expect (.ult (.word 0#64) (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))) true)
    (v# 0) (.ofBits64 (.and (v# 4) (.word 0x8000000000000000#64)))

/-- `cospi`, the same. -/
def cosMainIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64) :
    Exp (.u64 :: .u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Reduction: t = 1/2 - |x - K| with K the integer nearest to x, in the low bits of kf.") <|
  .note (.rem "Then cos(pi*x) = (-1)^K * sin(pi*t).") <|
  .let_ "kf" (.add64 (v# 2) (.f64 (wShift false))) <|
  .let_ "t" (.sub64 (.f64 0x3fe0000000000000) (.ofBits64
    (.and (.bits64 (.sub64 (v# 3) (.sub64 (v# 0) (.f64 (wShift false))))) (.word 0x7fffffffffffffff#64)))) k

/-- `sinpi` around the kernel `k`, in the context `[t, kf, ax, ux, x]`. -/
def sinIR (k : Exp [.f64, .f64, .u64, .u64, .f64] .f64) (slowName : String) (slow : Exp [.f64] .f64) :
    Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "2^-60 <= |x| < 2^43; all other arguments take the slow path.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi)) true)
    (sinMainIR k)
    (.call (ps := [.f64]) (params := ["x"]) slowName .dontCare slow (.tcons (v# 2) .tnil))

/-- `cospi` around the kernel `k`, in the context `[t, kf, ax, ux, x]`. -/
def cosIR (k : Exp [.f64, .f64, .u64, .u64, .f64] .f64) (slowName : String)
    (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "2^-60 <= |x| < 2^43; all other arguments take the slow path.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi)) true)
    (cosMainIR k)
    (.call (ps := [.f64]) (params := ["x"]) slowName .dontCare slow (.tcons (v# 2) .tnil))

/-- The kernel's program. -/
def KerIR {Γ : List Ty} (e : Exp (.f64 :: .f64 :: Γ) .f64) (k : Binary64 → Binary64 → Binary64) : Prop :=
  ∀ (t kf : Binary64) (ρ : Env Γ),
    e.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons kf ρ)) = k t kf

/-- `|x|`, by its word. -/
def magF (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (bits64 x &&& 0x7fffffffffffffff#64).toNat

/-- What `sinMainIR` and `cosMainIR` compute; `ux` has the sign of a zero. -/
def sinMainU (k : Binary64 → Binary64 → Binary64) (ux : BitVec 64) (x : Binary64) : Binary64 :=
  let kf := x + f64w (wShift false)
  let t := x - (kf - f64w (wShift false))
  if (0#64).toNat < (bits64 t &&& 0x7fffffffffffffff#64).toNat then k t kf
  else ExecFloat.Binary.ofNatBits (ux &&& 0x8000000000000000#64).toNat
def sinMainF (k : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 := sinMainU k (bits64 x) x
def cosMainF (k : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let kf := x + f64w (wShift false)
  k (f64w 0x3fe0000000000000 - magF (x - (kf - f64w (wShift false)))) kf

theorem sinMainU_eval {Γ : List Ty} {e : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64}
    {k : Binary64 → Binary64 → Binary64} (hk : KerIR e k) (ax ux : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (sinMainIR e).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x ρ))) =
      sinMainU k ux x := by
  unfold sinMainIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [hk]; rfl

theorem sinMainIR_eval {e : Exp [.f64, .f64, .u64, .u64, .f64] .f64} {k : Binary64 → Binary64 → Binary64}
    (hk : KerIR e k) (ax : BitVec 64) (x : Binary64) :
    (sinMainIR e).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons (bits64 x) (.cons x .nil))) =
      sinMainF k x := sinMainU_eval hk ax _ x .nil

theorem cosMainU_eval {Γ : List Ty} {e : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64}
    {k : Binary64 → Binary64 → Binary64} (hk : KerIR e k) (ax ux : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (cosMainIR e).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x ρ))) =
      cosMainF k x := by
  unfold cosMainIR
  simp only [Exp.evalP, Env.get]
  rw [hk]; rfl

theorem cosMainIR_eval {e : Exp [.f64, .f64, .u64, .u64, .f64] .f64} {k : Binary64 → Binary64 → Binary64}
    (hk : KerIR e k) (ax : BitVec 64) (x : Binary64) :
    (cosMainIR e).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons (bits64 x) (.cons x .nil))) =
      cosMainF k x := cosMainU_eval hk ax _ x .nil

private theorem sinIR_run {e : Exp [.f64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64} (hk : KerIR e k) (name slowName : String) (slow : Fn1D)
    (x : Binary64) : (Fn1D.mk name (sinIR e slowName slow.body)).run x =
      if ((bits64 x &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat then
        sinMainF k x
      else slow.run x := by
  unfold Fn1D.run Exp.eval sinIR sinMainIR
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  rw [hk]; rfl

private theorem cosIR_run {e : Exp [.f64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64} (hk : KerIR e k) (name slowName : String) (slow : Fn1D)
    (x : Binary64) : (Fn1D.mk name (cosIR e slowName slow.body)).run x =
      if ((bits64 x &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat then
        cosMainF k x
      else slow.run x := by
  unfold Fn1D.run Exp.eval cosIR cosMainIR
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  rw [hk]; rfl

/-! ## Correctness -/

/-- The word of a binary64 value is below 1 in magnitude exactly at the zeros. -/
theorem mag_pos_iff {t : Binary64} (ft : Fin64 t) :
    (0#64).toNat < (bits64 t &&& 0x7fffffffffffffff#64).toNat ↔ val t ≠ 0 := by
  have hw := toNatBits_lt64 t
  have hb : (bits64 t).toNat = ExecFloat.Binary.toNatBits t := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  rw [toNat_and_mag64, hb, show (0#64).toNat = 0 from rfl, Nat.pos_iff_ne_zero, not_iff_not]
  exact zero_word_iff ft

theorem fast_nan {x : Binary64} (hx : ¬ Fin64 x) :
    ¬ ((bits64 x &&& 0x7fffffffffffffff#64) - wLoPi).toNat < wSpanPi.toNat := by
  have hw := (fin_iff_word64 x).not.1 hx; push Not at hw
  have hlt := toNatBits_lt64 x
  rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show wLoPi.toNat = 0x3c30000000000000 from rfl, show wSpanPi.toNat = 0x0670000000000000 from rfl]
  omega

theorem sin_shift (K : ℤ) (r : ℝ) :
    Real.sin (Real.pi * (r + K)) = sgn K * Real.sin (Real.pi * r) := by
  rw [show Real.pi * (r + K) = Real.pi * r + K * Real.pi by ring, Real.sin_add_int_mul_pi]
  congr 1
  unfold sgn
  rcases Int.even_or_odd K with h | h
  · rw [h.neg_one_zpow, ite_eq_right (by obtain ⟨k, hk⟩ := h; omega)]
  · rw [h.neg_one_zpow, ite_eq_left (by obtain ⟨k, hk⟩ := h; omega)]

theorem acc_rel {y : Binary64} {v ε : ℝ} {p : ℤ} (fy : Fin64 y) (h : |val y - v| ≤ ε * |v|)
    (hp : ε * 2 ^ 53 ≤ 2 ^ p) : Acc64 (some p) y v := by
  refine ⟨fy, h.trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (ulp_ge v) (two_zpow_pos p).le
  have h2 := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (two_zpow_pos (-53)).le (abs_nonneg v))
  have e : ε * 2 ^ 53 * (2 ^ (-53 : ℤ) * |v|) = ε * |v| := by
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; ring
  rw [e] at h2; exact h2.trans h1

/-- **`sinpi`** around a kernel, off the range test. -/
theorem sinMainU_spec {k : Binary64 → Binary64 → Binary64} {ε : ℝ} (hk : SinKer k ε) {p : ℤ}
    (hp : ε * 2 ^ 53 ≤ 2 ^ p) {x : Binary64} (hx : Fin64 x) (hd : val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|)
    (hhi : |val x| < 2 ^ 43) (ux : BitVec 64) :
    ((∀ n : ℤ, val x ≠ n) → Acc64 (some p) (sinMainU k ux x) (Real.sin (Real.pi * val x))) ∧
      ∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (sinMainU k ux x) = ux.toNat / 2 ^ 63 * 2 ^ 63 := by
  refine ⟨fun hni => ?_, fun n hn => ?_⟩
  · obtain ⟨K, hw, ft, vt, htb, ht0⟩ := red_exact false hx hd hhi
    simp only [stepE, Bool.false_eq_true, ↓reduceIte, zpow_zero, mul_one] at vt htb ht0
    have hne : val x - K ≠ 0 := fun h => hni K (by linarith only [h])
    unfold sinMainU; dsimp only
    rw [ite_eq_left ((mag_pos_iff ft).2 (by rw [vt]; exact hne))]
    obtain ⟨fy, hy⟩ := hk ft (vt ▸ htb) (vt ▸ ht0.resolve_left hne) hw
    have hv : Real.sin (Real.pi * val x) = sgn K * Real.sin (Real.pi * (val x - K)) := by
      rw [← sin_shift, sub_add_cancel]
    rw [vt] at hy
    refine acc_rel fy (ε := ε) ?_ hp
    rw [hv, abs_mul, sgn_abs, one_mul]; exact hy
  · obtain ⟨K, -, ft, vt, htb, -⟩ := red_exact false hx hd hhi
    simp only [stepE, Bool.false_eq_true, ↓reduceIte, zpow_zero, mul_one] at vt htb
    have h0 : val x - K = 0 := by
      rw [hn] at htb ⊢
      have h1 : |((n - K : ℤ) : ℝ)| < 1 := by push_cast; linarith only [htb]
      have h2 : |n - K| < 1 := by rw [← Int.cast_abs] at h1; exact_mod_cast h1
      have h3 : n - K = 0 := Int.abs_lt_one_iff.1 h2
      exact_mod_cast h3
    unfold sinMainU; dsimp only
    rw [ite_eq_right (by rw [mag_pos_iff ft, vt, h0]; simp)]
    have hw := ux.isLt
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _)]
    by_cases hs : ux < 0x8000000000000000#64
    · rw [and_sign_lt _ hs]
      rw [BitVec.lt_def] at hs
      change _ < 2 ^ 63 at hs
      show 0 = _; omega
    · rw [and_sign_ge _ hs]
      rw [BitVec.lt_def] at hs
      change ¬ _ < 2 ^ 63 at hs
      show 2 ^ 63 = _; omega

theorem sinMain_spec {k : Binary64 → Binary64 → Binary64} {ε : ℝ} (hk : SinKer k ε) {p : ℤ}
    (hp : ε * 2 ^ 53 ≤ 2 ^ p) {x : Binary64} (hx : Fin64 x) (hd : val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|)
    (hhi : |val x| < 2 ^ 43) :
    ((∀ n : ℤ, val x ≠ n) → Acc64 (some p) (sinMainF k x) (Real.sin (Real.pi * val x))) ∧
      ∀ n : ℤ, val x = n → ExecFloat.Binary.toNatBits (sinMainF k x) = zeroOf64 x := by
  have h := sinMainU_spec hk hp hx hd hhi (bits64 x)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)] at h

/-- **`sinpi`** around a kernel. -/
theorem sinIR_spec {e : Exp [.f64, .f64, .u64, .u64, .f64] .f64} {k : Binary64 → Binary64 → Binary64}
    (he : KerIR e k) {ε : ℝ} (hk : SinKer k ε) {p : ℤ} (hp : ε * 2 ^ 53 ≤ 2 ^ p) (slow : Fn1D)
    (hslow : PiSpec64 .sin slow.run (some p)) (name slowName : String) :
    PiSpec64 .sin (Fn1D.mk name (sinIR e slowName slow.body)).run (some p) := by
  have hrun := sinIR_run he name slowName slow
  refine ⟨fun x hx hni => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
  · rw [hrun x]
    split_ifs with hf
    · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hf
      exact (sinMain_spec hk hp hx (red_dom hlo) hhi).1 hni
    · exact hslow.1 x hx hni
  · rw [hrun x]
    split_ifs with hf
    · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hf
      exact (sinMain_spec hk hp hx (red_dom hlo) hhi).2 n hn
    · exact hslow.2.1 x hx n hn
  · rw [hrun x, ite_eq_right (fast_nan hnf)]; exact hslow.2.2 x hnf

/-! ### `cospi` -/

theorem cos_shift (K : ℤ) (r : ℝ) :
    Real.cos (Real.pi * (r + K)) = sgn K * Real.sin (Real.pi * (1 / 2 - |r|)) := by
  rw [show Real.pi * (r + K) = Real.pi * r + K * Real.pi by ring, Real.cos_add_int_mul_pi,
    show Real.pi * (1 / 2 - |r|) = Real.pi / 2 - Real.pi * |r| by ring, Real.sin_pi_div_two_sub]
  congr 1
  · unfold sgn
    rcases Int.even_or_odd K with h | h
    · rw [h.neg_one_zpow, ite_eq_right (by obtain ⟨k, hk⟩ := h; omega)]
    · rw [h.neg_one_zpow, ite_eq_left (by obtain ⟨k, hk⟩ := h; omega)]
  · rcases abs_choice r with h | h <;> rw [h]
    rw [mul_neg, Real.cos_neg]

/-- What the error of `t`, within `2^-55` for `1/4 ≤ |t| ≤ 1/2`, does to `sin(πt)`. -/
theorem sin_moved {t z : ℝ} (hd : |t - z| ≤ 2 ^ (-55 : ℤ)) :
    |Real.sin (Real.pi * z) - Real.sin (Real.pi * t)| ≤
      79 / 100 / 2 ^ 53 * |Real.cos (Real.pi * t)| + 1 / 2 ^ 100 := by
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  set d := Real.pi * (z - t)
  have hda : |d| ≤ 7855 / 10000 / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos hpi0, abs_sub_comm]
    have := mul_le_mul hpi.le hd (abs_nonneg _) (by norm_num)
    refine this.trans ?_; norm_num
  have e : Real.sin (Real.pi * z) - Real.sin (Real.pi * t) =
      Real.cos (Real.pi * t) * Real.sin d - Real.sin (Real.pi * t) * (1 - Real.cos d) := by
    rw [show Real.pi * z = Real.pi * t + d by simp only [d]; ring, Real.sin_add]; ring
  rw [e]
  have h1 : |Real.cos (Real.pi * t) * Real.sin d| ≤ 7855 / 10000 / 2 ^ 53 * |Real.cos (Real.pi * t)| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.abs_sin_le_abs).trans hda) (abs_nonneg _)
  have h2 : |Real.sin (Real.pi * t) * (1 - Real.cos d)| ≤ 1 / 2 ^ 100 := by
    rw [abs_mul]
    have h3 := Real.one_sub_sq_div_two_le_cos (x := d)
    have h4 := Real.cos_le_one d
    have h5 : d ^ 2 ≤ 1 / 2 ^ 105 := by
      rw [← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg d) hda 2
      refine this.trans ?_; norm_num
    have h6 : |1 - Real.cos d| ≤ 1 / 2 ^ 100 := by
      rw [abs_of_nonneg (by linarith only [h4])]; linarith only [h3, h5]
    calc _ ≤ 1 * (1 / 2 ^ 100) := mul_le_mul (Real.abs_sin_le_one _) h6 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have h7 := abs_sub (Real.cos (Real.pi * t) * Real.sin d) (Real.sin (Real.pi * t) * (1 - Real.cos d))
  have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 45 / 10000 / 2 ^ 53) (abs_nonneg (Real.cos (Real.pi * t)))
  linarith only [h1, h2, h7, this]

/-- `a·s + b·c ≤ M` on the circle, for `s ≥ 7/10`. -/
private theorem circle {a M s c : ℝ} (ha : a ≤ M - 12 / 100) (hM : 4 ≤ M) (hs : 7 / 10 ≤ s)
    (hs1 : s ≤ 1) (_hc : 0 ≤ c) (h : s ^ 2 + c ^ 2 = 1) : a * s + 79 / 100 * c ≤ M - 1 / 1000 := by
  have h1 : 79 / 100 * c ≤ 79 / 1000 + 2 * c ^ 2 := by nlinarith only [sq_nonneg (c - 79 / 400)]
  have h2 : c ^ 2 ≤ 2 * (1 - s) := by nlinarith only [h, hs1, hs]
  have h3 : a * s ≤ (M - 12 / 100) * s := mul_le_mul_of_nonneg_right ha (by linarith only [hs])
  have h4 : 4 * (1 - s) ≤ M * (1 - s) := mul_le_mul_of_nonneg_right hM (by linarith only [hs1])
  linarith only [h1, h2, h3, h4, hs]

/-- **`cospi`** around a kernel, off the range test. -/
theorem cosMain_spec {k : Binary64 → Binary64 → Binary64} {ε : ℝ} (hk : CosKer k ε) {p : ℤ}
    (hp : ε * 2 ^ 53 ≤ 2 ^ p - 12 / 100) (hp2 : 2 ≤ p) {x : Binary64} (hx : Fin64 x)
    (hd : val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|) (hhi : |val x| < 2 ^ 43) :
    ((∀ n : ℤ, val x ≠ n + 1 / 2) → Acc64 (some p) (cosMainF k x) (Real.cos (Real.pi * val x))) ∧
      ∀ n : ℤ, val x = n + 1 / 2 → ExecFloat.Binary.toNatBits (cosMainF k x) = 0 := by
  have hmag : ∀ x : Binary64, magF x = ExecFloat.Binary.abs x := fun x => by
    have hb : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
    rw [abs_eq_word x]; unfold magF
    rw [toNat_and_mag64, hb]
  have h4 : (4 : ℝ) ≤ 2 ^ p := by
    calc (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
      _ ≤ 2 ^ p := zpow_le_zpow_right₀ (by norm_num) hp2
  refine ⟨fun hnh => ?_, fun n hn => ?_⟩
  · obtain ⟨K, hw, fr, vr, hrb, -⟩ := red_exact false hx hd hhi
    simp only [stepE, Bool.false_eq_true, ↓reduceIte, zpow_zero, mul_one] at vr hrb
    unfold cosMainF; dsimp only
    rw [hmag]
    set kf := x + f64w (wShift false)
    obtain ⟨ft, htb, ht0, hz⟩ := half_sub fr (vr ▸ hrb)
    have hv : Real.cos (Real.pi * val x) = sgn K * Real.sin (Real.pi * (1 / 2 - |val (x - (kf - f64w (wShift false)))|)) := by
      rw [vr, ← cos_shift, sub_add_cancel]
    have hne : Real.cos (Real.pi * val x) ≠ 0 := by
      have := cos_pi_lower64_signed (onGrid_val hx) hnh
      intro h; rw [h, abs_zero] at this; norm_num at this
    set t := f64w 0x3fe0000000000000 - ExecFloat.Binary.abs (x - (kf - f64w (wShift false)))
    rcases hz with hz | ⟨ht4, hz⟩
    · rw [← hz] at hv
      have ht : val t ≠ 0 := fun h => hne (by rw [hv, h]; simp)
      obtain ⟨fy, hy⟩ := hk.1 ft htb (ht0.resolve_left ht) hw
      refine acc_rel fy (ε := ε) ?_ (by linarith only [hp])
      rw [hv, abs_mul, sgn_abs, one_mul]; exact hy
    · have ht : val t ≠ 0 := fun h => by rw [h, abs_zero] at ht4; norm_num at ht4
      obtain ⟨fy, hy⟩ := hk.1 ft htb (ht0.resolve_left ht) hw
      refine ⟨fy, ?_⟩
      have hm := sin_moved hz
      set y := val (k t kf)
      set z := 1 / 2 - |val (x - (kf - f64w (wShift false)))|
      rw [hv]
      have h1 : |y - sgn K * Real.sin (Real.pi * z)| ≤
          ε * |Real.sin (Real.pi * val t)| + (79 / 100 / 2 ^ 53 * |Real.cos (Real.pi * val t)| +
            1 / 2 ^ 100) := by
        have e : y - sgn K * Real.sin (Real.pi * z) = (y - sgn K * Real.sin (Real.pi * val t)) -
            sgn K * (Real.sin (Real.pi * z) - Real.sin (Real.pi * val t)) := by ring
        rw [e]
        refine (abs_sub _ _).trans (add_le_add hy ?_)
        rw [abs_mul, sgn_abs, one_mul]; exact hm
      -- `|sin(πt)| ≥ 7/10`
      have hs : 7 / 10 ≤ |Real.sin (Real.pi * val t)| := by
        have e : |Real.sin (Real.pi * val t)| = |Real.sin (Real.pi * |val t|)| := by
          rcases abs_choice (val t) with h | h <;> rw [h]
          rw [mul_neg, Real.sin_neg, abs_neg]
        rw [e]
        have hpi := Real.pi_pos
        have h3 : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi * |val t|) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hpi])
            (by have := mul_le_mul_of_nonneg_left htb hpi.le; linarith only [this])
            (by have := mul_le_mul_of_nonneg_left ht4 hpi.le; linarith only [this])
        rw [Real.sin_pi_div_four] at h3
        have h5 : (14 / 10 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        exact le_trans (by linarith only [h3, h5]) (le_abs_self _)
      have hcirc := circle (a := ε * 2 ^ 53) hp h4 hs (Real.abs_sin_le_one _)
        (abs_nonneg (Real.cos (Real.pi * val t))) (by rw [sq_abs, sq_abs]; exact Real.sin_sq_add_cos_sq _)
      have hU : 2 ^ (-53 : ℤ) ≤ ulp (sgn K * Real.sin (Real.pi * z)) := by
        refine ulp_ge_pow (E := -1) ?_
        rw [abs_mul, sgn_abs, one_mul]
        have h6 := abs_sub_abs_le_abs_sub (Real.sin (Real.pi * val t)) (Real.sin (Real.pi * z))
        rw [abs_sub_comm] at h6
        have h7 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi * val t))
          (by norm_num : (0 : ℝ) ≤ 79 / 100 / 2 ^ 53)
        rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
        norm_num at h7 hm ⊢
        linarith only [h6, h7, hm, hs]
      refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hU (two_zpow_pos p).le))
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
      have h8 := mul_le_mul_of_nonneg_right hcirc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [h8]
  · obtain ⟨K, -, fr, vr, hrb, -⟩ := red_exact false hx hd hhi
    simp only [stepE, Bool.false_eq_true, ↓reduceIte, zpow_zero, mul_one] at vr hrb
    unfold cosMainF; dsimp only
    rw [hmag]
    set kf := x + f64w (wShift false)
    obtain ⟨ft, -, -, hz⟩ := half_sub fr (vr ▸ hrb)
    refine hk.2 _ _ ft ?_
    -- `|r| = 1/2`
    have hm : |val x - K| = 1 / 2 := by
      obtain ⟨m, hm⟩ : ∃ m : ℤ, val x - K = m + 1 / 2 := ⟨n - K, by rw [hn]; push_cast; ring⟩
      rw [hm] at hrb ⊢
      obtain ⟨h1, h2⟩ := abs_le.1 hrb
      have h3 : (-2 : ℝ) < m := by linarith only [h1]
      have h4 : (m : ℝ) < 1 := by linarith only [h2]
      have h3' : (-2 : ℤ) < m := by exact_mod_cast h3
      have h4' : m < 1 := by exact_mod_cast h4
      rcases (by omega : m = 0 ∨ m = -1) with e | e <;> rw [e] <;> norm_num [abs_of_neg, abs_of_pos]
    rw [vr, hm, sub_self] at hz
    rcases hz with hz | ⟨h4', hz⟩
    · exact hz
    · exfalso
      rw [sub_zero] at hz
      norm_num at hz h4'; linarith only [hz, h4']

/-- **`cospi`** around a kernel. -/
theorem cosIR_spec {e : Exp [.f64, .f64, .u64, .u64, .f64] .f64}
    {k : Binary64 → Binary64 → Binary64} (he : KerIR e k) {ε : ℝ} (_h0 : 0 ≤ ε)
    (hk : CosKer k ε) {p : ℤ} (hp : ε * 2 ^ 53 ≤ 2 ^ p - 12 / 100) (hp2 : 2 ≤ p) (slow : Fn1D)
    (hslow : PiSpec64 .cos slow.run (some p)) (name slowName : String) :
    PiSpec64 .cos (Fn1D.mk name (cosIR e slowName slow.body)).run (some p) := by
  have hrun := cosIR_run he name slowName slow
  refine ⟨fun x hx hnh => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
  · rw [hrun x]
    split_ifs with hf
    · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hf
      exact (cosMain_spec hk hp hp2 hx (red_dom hlo) hhi).1 hnh
    · exact hslow.1 x hx hnh
  · rw [hrun x]
    split_ifs with hf
    · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hf
      exact (cosMain_spec hk hp hp2 hx (red_dom hlo) hhi).2 n hn
    · exact hslow.2.1 x hx n hn
  · rw [hrun x, ite_eq_right (fast_nan hnf)]; exact hslow.2.2 x hnf

end Mathri.Pi.Mod1D
