/-
The row kernel of `sinf` and `cosf` (`Mathri.Sin.Row`) in the caller's rounding mode, and the reduction that goes with
it, for `2^-12 ≤ |x| < 2^20`, in binary64:

    z = x·(D/π);  n = rint(z);  k = the low bits of n        D = 64 (128 for the tangent)
    r = fma(fma(x, D/π, -n), 1/D, x·Q)                       1/π = P + Q, D·P the constant of z

`rint` rounds to nearest whatever the mode (`Mathri.IR.PrimNear`), so that `|r|` is at most half a step of the table as
in round-to-nearest (`rdM_err`), and the kernel loses only the factor 2 of the directed roundings (`ksinM_err`).
-/
module

public import Mathri.IR.PrimNear
public import Mathri.F64.Mode
public import Mathri.Sin.F32.CR.Row
public import Mathri.Sin.F32.AnyMode.RowErr
import Mathri.F64.Rint
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.IR.Prim Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The programs -/

/-- `Q = RN(1/π - P)`, `P = RN(1/π)`. -/
def wRdQ : Nat := 0xbc76b01ec5417056

/-- `(r, k)`, `M` the word of `D·P` and `T` that of `1/D`. -/
def rdM (m : Mode) (M T : Nat) (x : Binary32) : Binary64 × BitVec 32 :=
  let xd := extM m x
  let z := mul64M m xd (f64w M)
  (fma64M m (fma64M m xd (f64w M) (-(rintdS z))) (f64w T) (mul64M m xd (f64w wRdQ)), rintwS z)

/-- The reduction of `x`, then `body` in the context `[r, k, n, z, xd, …]`. -/
def rdIR {Γ : List Ty} {t : Ty} (M T : Nat) (x : Exp Γ .f32) (body : Exp (.f64 :: .u32 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp Γ t :=
  .let_ "xd" (.ext x)
  (.note (.rem "n is x/pi in steps of the table, rounded to nearest in any rounding mode; k its low bits.") <|
   .let_ "z" (.mul64 (v# 0) (.f64 M))
  (.let_ "n" (.prim rintd (.tcons (v# 0) .tnil))
  (.let_ "k" (.prim rintw (.tcons (v# 1) .tnil))
  (.note (.rem "r = x/pi - n*step, with 1/pi in two doubles.") <|
   .let_ "r" (.fma64 (.fma64 (v# 3) (.f64 M) (.neg64 (v# 1))) (.f64 T) (.mul64 (v# 3) (.f64 wRdQ))) body))))

theorem rdIR_evalM (m : Mode) {Γ : List Ty} {t : Ty} (M T : Nat) (e : Exp Γ .f32)
    (body : Exp (.f64 :: .u32 :: .f64 :: .f64 :: .f64 :: Γ) t) (ρ : Env Γ) (x : Binary32)
    (h : e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = x) :
    (rdIR M T e body).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (rdM m M T x).1 (.cons (rdM m M T x).2
        (.cons (rintdS (mul64M m (extM m x) (f64w M))) (.cons (mul64M m (extM m x) (f64w M)) (.cons (extM m x) ρ))))) := by
  subst h; rfl

/-- The kernel in the mode `m`. -/
def ksinM (m : Mode) (i8 : BitVec 32) (r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  let r4 := mul64M m r2 r2
  let p01 := fma64M m (cf i8 1#32) r (cf i8 0#32)
  let p23 := fma64M m (cf i8 3#32) r (cf i8 2#32)
  let p45 := fma64M m (cf i8 5#32) r (cf i8 4#32)
  let p67 := fma64M m (cf i8 7#32) r (cf i8 6#32)
  let lo := fma64M m p23 r2 p01
  let hi := fma64M m p67 r2 p45
  fma64M m hi r4 lo

theorem ksinIR_evalM (m : Mode) {Γ : List Ty} (pool : Nat → Binary32) (i8 : BitVec 32) (r : Binary64)
    (ρ : Env Γ) : ksinIR.evalM m pool (.cons i8 (.cons r ρ)) = ksinM m i8 r := rfl

/-! ## The errors -/

private theorem wk {a b : ℝ} (h : |a - b| ≤ 2 * u * |b| + 2 * η) : |a - b| ≤ 1 / 2 ^ 52 * |b| + 2 * η := by
  have e : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rwa [e] at h

/-- **The kernel in any mode**: finite, and within `10·2^-53` relative (and `200η`) of `sin(π(j/64 + r))`. -/
theorem ksinM_err (m : Mode) {i8 : BitVec 32} {j : ℕ} (hi8 : i8.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16) :
    Fin64 (ksinM m i8 r) ∧ |val (ksinM m i8 r) - Real.sin (Real.pi * (j / 64 + val r))| ≤
      10 / 2 ^ 53 * |Real.sin (Real.pi * (j / 64 + val r))| + 200 * η := by
  obtain ⟨hS, hT⟩ := row_spec hj
  have hc : ∀ (b : BitVec 32) (i : ℕ), b.toNat = i → i < 8 → Fin64 (cf i8 b) ∧
      |val (cf i8 b)| ≤ 2 ^ 10 ∧ val (cf i8 b) =
        val (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64) := by
    intro b i hb hi
    obtain ⟨f, e⟩ := hT i hi
    rw [cf_eq hi8 hb hj hi]
    refine ⟨f, ?_, rfl⟩
    have m := coef_le (Real.pi * (j / 64)) hi
    have hε : ((εc : ℚ) : ℝ) ≤ 1 / 10 := by norm_num [εc]
    have a := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.ofNatBits
      (TS.getD (8 * j + i) 0).toNat : Binary64)) (coef (Real.sin (Real.pi * (j / 64)))
        (Real.cos (Real.pi * (j / 64))) i)
    have b := mul_le_mul hε m (abs_nonneg _) (by norm_num)
    linarith only [a, b, e, m]
  obtain ⟨f0, m0, v0⟩ := hc 0#32 0 rfl (by norm_num)
  obtain ⟨f1, m1, v1⟩ := hc 1#32 1 rfl (by norm_num)
  obtain ⟨f2, m2, v2⟩ := hc 2#32 2 rfl (by norm_num)
  obtain ⟨f3, m3, v3⟩ := hc 3#32 3 rfl (by norm_num)
  obtain ⟨f4, m4, v4⟩ := hc 4#32 4 rfl (by norm_num)
  obtain ⟨f5, m5, v5⟩ := hc 5#32 5 rfl (by norm_num)
  obtain ⟨f6, m6, v6⟩ := hc 6#32 6 rfl (by norm_num)
  obtain ⟨f7, m7, v7⟩ := hc 7#32 7 rfl (by norm_num)
  have hr1 : |val r| ≤ 1 := hrb.trans (by norm_num)
  obtain ⟨fr2, er2, mr2⟩ := rm_mul m hr hr hr1 hr1 (by norm_num)
  obtain ⟨fr4, er4, mr4⟩ := rm_mul m fr2 fr2 mr2 mr2 (by norm_num)
  obtain ⟨g01, e01, n01⟩ := rm_fma m f1 hr f0 m1 hr1 m0 (by norm_num)
  obtain ⟨g23, e23, n23⟩ := rm_fma m f3 hr f2 m3 hr1 m2 (by norm_num)
  obtain ⟨g45, e45, n45⟩ := rm_fma m f5 hr f4 m5 hr1 m4 (by norm_num)
  obtain ⟨g67, e67, n67⟩ := rm_fma m f7 hr f6 m7 hr1 m6 (by norm_num)
  obtain ⟨glo, elo, nlo⟩ := rm_fma m g23 fr2 g01 n23 mr2 n01 (by norm_num)
  obtain ⟨ghi, ehi, nhi⟩ := rm_fma m g67 fr2 g45 n67 mr2 n45 (by norm_num)
  obtain ⟨gy, ey, -⟩ := rm_fma m ghi fr4 glo nhi mr4 nlo (by norm_num)
  refine ⟨gy, ?_⟩
  rw [mul_add, Real.sin_add, show 200 * η = 100 * (2 * η) by ring]
  rw [v0, v1] at e01
  rw [v2, v3] at e23
  rw [v4, v5] at e45
  rw [v6, v7] at e67
  exact row_errM (Real.sin_sq_add_cos_sq _) hS hrb (by positivity) (by have := η_le; linarith only [this])
    (c := fun i => val (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64))
    (fun i hi => (hT i hi).2) (wk er2) (wk er4) (wk e01) (wk e23) (wk e45) (wk e67) (wk elo) (wk ehi) (wk ey)

private def qP : ℚ := 5734161139222659 / 2 ^ 54
private def qQ : ℚ := -6386095692542038 / 2 ^ 108

private theorem pq_pi : |(qP : ℝ) + qQ - 1 / Real.pi| ≤ 1 / 2 ^ 109 ∧ |(qQ : ℝ)| ≤ 2e-17 := by
  constructor
  · have h0 := Real.pi_pos
    have h1 := Mathri.Real.piLo_lt
    have h2 := Mathri.Real.lt_piHi
    unfold Mathri.Real.piLo at h1; unfold Mathri.Real.piHi at h2
    have e : (qP : ℝ) + qQ - 1 / Real.pi = ((qP + qQ) * Real.pi - 1) / Real.pi := by field_simp
    rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
    unfold qP qQ
    push_cast at h1 h2 ⊢
    constructor <;> linarith only [h1, h2]
  · unfold qQ; push_cast; norm_num [abs_le]

/-- The constants of a reduction by steps of `1/D`, `D` 64 or 128. -/
def RdOK (M T : Nat) (D : ℝ) : Prop :=
  (D = 64 ∨ D = 128) ∧ Fin64 (f64w M) ∧ val (f64w M) = D * ((5734161139222659 / 2 ^ 54 : ℚ) : ℝ) ∧ Fin64 (f64w T) ∧
    val (f64w T) = 1 / D

theorem rdOK_64 : RdOK 0x40345f306dc9c883 0x3f90000000000000 64 := by
  obtain ⟨a, b⟩ := of_decodes (w := 0x40345f306dc9c883) (q := 64 * (5734161139222659 / 2 ^ 54)) (by decide +kernel)
  obtain ⟨c, d⟩ := of_decodes (w := 0x3f90000000000000) (q := 1 / 64) (by decide +kernel)
  exact ⟨.inl rfl, a, b.trans (by push_cast; ring), c, d.trans (by norm_num)⟩

theorem rdOK_128 : RdOK 0x40445f306dc9c883 0x3f80000000000000 128 := by
  obtain ⟨a, b⟩ := of_decodes (w := 0x40445f306dc9c883) (q := 128 * (5734161139222659 / 2 ^ 54)) (by decide +kernel)
  obtain ⟨c, d⟩ := of_decodes (w := 0x3f80000000000000) (q := 1 / 128) (by decide +kernel)
  exact ⟨.inr rfl, a, b.trans (by push_cast; ring), c, d.trans (by norm_num)⟩

/-- The errors of the reduction added up. -/
private theorem rd_sum {D X P Q ip K z e q r h : ℝ} (hD : D = 64 ∨ D = 128) (hX0 : 1 / 4096 ≤ |X|) (hX : |X| ≤ 1048576)
    (hP : |P| ≤ 1 / 3) (hPQ : |P + Q - ip| ≤ 1 / 2 ^ 109) (hQ : |Q| ≤ 2e-17) (h0 : 0 ≤ h) (hh : h ≤ 1 / 2 ^ 198)
    (ez : |z - X * (D * P)| ≤ 1 / 2 ^ 52 * |X * (D * P)| + h) (hK : |z - K| ≤ 1 / 2)
    (ee : |e - (X * (D * P) + -K)| ≤ 1 / 2 ^ 52 * |X * (D * P) + -K| + h)
    (eq : |q - X * Q| ≤ 1 / 2 ^ 52 * |X * Q| + h)
    (er : |r - (e * (1 / D) + q)| ≤ 1 / 2 ^ 52 * |e * (1 / D) + q| + h) :
    |X * ip - K / D| ≤ 1 / D * (1 / 2 + 1 / 2 ^ 20) ∧
      |r - (X * ip - K / D)| ≤ 1.001 / 2 ^ 51 * |X * ip - K / D| + |X| / 2 ^ 105 := by
  have a1 : |X * P| ≤ 1 / 3 * |X| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hP (abs_nonneg _)
  have a2 : |X * Q| ≤ 2e-17 * |X| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
  have a3 : |X * P + X * Q - X * ip| ≤ 1 / 2 ^ 109 * |X| := by
    rw [show X * P + X * Q - X * ip = (P + Q - ip) * X by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hPQ (abs_nonneg _)
  generalize X * ip = Y at *
  generalize X * Q = B at *
  have key : ∀ d : ℝ, 0 < d → d ≤ 1 / 64 → 1 / 128 ≤ d → ∀ A : ℝ, A * d = X * P → |A| ≤ 44739244 →
      |z - A| ≤ 1 / 2 ^ 52 * |A| + h → |e - (A + -K)| ≤ 1 / 2 ^ 52 * |A + -K| + h →
      |r - (e * d + q)| ≤ 1 / 2 ^ 52 * |e * d + q| + h →
      |Y - K * d| ≤ d * (1 / 2 + 1 / 2 ^ 20) ∧ |r - (Y - K * d)| ≤ 1.001 / 2 ^ 51 * |Y - K * d| + |X| / 2 ^ 105 := by
    intro d d0 d1 d2 A hA hAb ez ee er
    have b1 : |A + -K| ≤ 1 / 2 + 1 / 2 ^ 26 := by
      have t := abs_add_le (A - z) (z - K)
      rw [show A - z + (z - K) = A + -K by ring, abs_sub_comm A z] at t
      linarith only [t, ez, hK, hAb, hh]
    have b2 : |A * d - K * d| ≤ d * (1 / 2 + 1 / 2 ^ 26) := by
      rw [show A * d - K * d = d * (A + -K) by ring, abs_mul, abs_of_pos d0]; exact mul_le_mul_of_nonneg_left b1 d0.le
    have b3 : |e * d - (A * d - K * d)| ≤ 1 / 2 ^ 52 * |A * d - K * d| + h := by
      rw [show e * d - (A * d - K * d) = d * (e - (A + -K)) by ring, show A * d - K * d = d * (A + -K) by ring, abs_mul, abs_mul,
        abs_of_pos d0]
      have t := mul_le_mul_of_nonneg_left ee d0.le
      have t2 : d * h ≤ h := mul_le_of_le_one_left h0 (by linarith only [d1])
      linarith only [t, t2]
    rw [hA] at b2 b3
    generalize K * d = L at *
    generalize e * d = E at *
    have c1 : |X * P - L| ≤ |Y - L| + 2.1e-17 * |X| := by
      have t := abs_add_three (Y - L) (X * P + B - Y) (-B)
      rw [show Y - L + (X * P + B - Y) + -B = X * P - L by ring, abs_neg] at t
      linarith only [t, a2, a3, abs_nonneg X]
    have c2 : |Y - L| ≤ |X * P - L| + 2.1e-17 * |X| := by
      have t := abs_add_three (X * P - L) (-(X * P + B - Y)) B
      rw [show X * P - L + -(X * P + B - Y) + B = Y - L by ring, abs_neg] at t
      linarith only [t, a2, a3, abs_nonneg X]
    have c3 : |E + q| ≤ 1.0001 * |X * P - L| + 2.1e-17 * |X| + 3 * h := by
      have t := abs_add_three (E - (X * P - L)) (X * P - L) (q - B)
      have t2 := abs_add_le (E - (X * P - L) + (X * P - L) + (q - B)) B
      rw [show E - (X * P - L) + (X * P - L) + (q - B) + B = E + q by ring] at t2
      linarith only [t, t2, b3, eq, a2, abs_nonneg X, abs_nonneg (X * P - L), h0]
    refine ⟨?_, ?_⟩
    · linarith only [c2, b2, hX, d2]
    · have t := abs_add_three (r - (E + q)) (E - (X * P - L)) (q - B)
      have t2 := abs_add_le (r - (E + q) + (E - (X * P - L)) + (q - B)) (X * P + B - Y)
      rw [show r - (E + q) + (E - (X * P - L)) + (q - B) + (X * P + B - Y) = r - (Y - L) by ring] at t2
      linarith only [t, t2, er, b3, eq, a2, a3, c1, c3, hX0, hh, abs_nonneg (Y - L), h0]
  have hb : ∀ d : ℝ, (0 : ℝ) ≤ d → d ≤ 128 → |X * (d * P)| ≤ 44739244 := by
    intro d d0 hd
    rw [show X * (d * P) = d * (X * P) by ring, abs_mul, abs_of_nonneg d0]
    have := mul_le_mul hd (a1.trans (by linarith only [hX] : 1 / 3 * |X| ≤ 349525.34)) (abs_nonneg _) (by norm_num)
    linarith only [this]
  rcases hD with rfl | rfl
  · have := key (1 / 64) (by norm_num) le_rfl (by norm_num) (X * (64 * P)) (by ring) (hb 64 (by norm_num) (by norm_num)) ez ee er
    rwa [show K * (1 / 64) = K / 64 by ring] at this
  · have := key (1 / 128) (by norm_num) (by norm_num) le_rfl (X * (128 * P)) (by ring) (hb 128 (by norm_num) le_rfl) ez ee er
    rwa [show K * (1 / 128) = K / 128 by ring] at this

/-- **The reduction**: `x/π = K/D + ρ`, `K` the low bits of `k`, and `r` is `ρ` but for `1.001·2^-51·|ρ| + 2^-105·|x|`. -/
theorem rdM_err (m : Mode) {M T : Nat} {D : ℝ} (h : RdOK M T D) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : 1 / 4096 ≤ |F32.val x|) (h2 : |F32.val x| < 1048576) :
    ∃ K : ℤ, ((rdM m M T x).2.toNat : ℤ) % 128 = K % 128 ∧ Fin64 (rdM m M T x).1 ∧
      |F32.val x / Real.pi - K / D| ≤ 1 / D * (1 / 2 + 1 / 2 ^ 20) ∧
      |val (rdM m M T x).1 - (F32.val x / Real.pi - K / D)| ≤
        1.001 / 2 ^ 51 * |F32.val x / Real.pi - K / D| + |F32.val x| / 2 ^ 105 := by
  obtain ⟨hD, fM, vM, fT, vT⟩ := h
  obtain ⟨fQ, vQ⟩ := of_decodes (w := wRdQ) (q := qQ) (by decide +kernel)
  obtain ⟨xf, xv⟩ := extM_spec m hx
  obtain ⟨hpq, hQ⟩ := pq_pi
  have hPb : |(qP : ℝ)| ≤ 1 / 3 := by unfold qP; push_cast; norm_num [abs_le]
  have hMb : |val (f64w M)| ≤ 43 := by
    rw [vM]; rcases hD with rfl | rfl <;> push_cast <;> norm_num [abs_le]
  have hTb : |val (f64w T)| ≤ 1 := by rw [vT]; rcases hD with rfl | rfl <;> norm_num [abs_le]
  have hXb : |val (extM m x)| ≤ 1048576 := by rw [xv]; exact h2.le
  have hQb : |val (f64w wRdQ)| ≤ 1 := by rw [vQ]; exact hQ.trans (by norm_num)
  obtain ⟨fz, ez, bz⟩ := rm_mul m xf fM hXb hMb (by norm_num)
  have bz' : |val (mul64M m (extM m x) (f64w M))| < 2147483648 := lt_of_le_of_lt bz (by norm_num)
  obtain ⟨K, hK, fn, vn, hk⟩ := rint_spec fz bz'
  have fnn := neg_fin fn
  have vnn := (val_neg fn).trans (congrArg Neg.neg vn)
  have bn : |val (-(rintdS (mul64M m (extM m x) (f64w M))))| ≤ 2147483649 := by
    rw [vnn, abs_neg]
    have := abs_sub_abs_le_abs_sub (K : ℝ) (val (mul64M m (extM m x) (f64w M)))
    rw [abs_sub_comm] at this; linarith only [this, hK, bz']
  obtain ⟨fe, ee, be⟩ := rm_fma m xf fM fnn hXb hMb bn (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rm_mul m xf fQ hXb hQb (by norm_num)
  obtain ⟨fr, er, -⟩ := rm_fma m fe fT fq be hTb bq (by norm_num)
  refine ⟨K, hk, fr, ?_⟩
  rw [xv, vM] at ez
  rw [xv, vM, vnn] at ee
  rw [xv, vQ] at eq
  rw [vT] at er
  have hη : 2 * η ≤ 1 / 2 ^ 198 := by have := η_le; linarith only [this]
  have := rd_sum (P := qP) (ip := 1 / Real.pi) hD h1 h2.le hPb hpq hQ (by positivity) hη (wk ez) hK (wk ee) (wk eq) (wk er)
  rwa [mul_one_div] at this

end Mathri.Sin.Row
