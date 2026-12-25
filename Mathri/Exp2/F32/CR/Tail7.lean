/-
The kernel `te·(1 + TL)·e^(L·r) - 1` of the binary32 `expm1f`, `exp2m1f` and `exp10m1f` on the table of
`2^(j/128)` with a low word, in any rounding mode (docs/expm1f.md): with `te = T_j·2^e`
(`Mathri.FastM.te_spec`), `T_j·(1 + TL_j) = 2^(j/128)` and `w0` the rounding of `c·r + TL_j`,

    r2 = r·r;  p = fma(r2, fma(r, e3, e2), fma(r, e1, e0))
    w  = fma(r2, p, w0)                 TL_j + (e^(L·r) - 1)
    y  = fma(te, w, te - 1)

is within `2^-52·(2.001·|Y| + 0.0445·X)` of `Y = X·e^(L·r) - 1`, `X = 2^(k/128)` (`tail7_spec`). There is no
sign and no division: for a negative argument `te < 1` and the same formula holds.
-/
module

public import Mathri.Exp2.F32.CR.LowTab
public import Mathri.Exp2.F32.CR.Tail8
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.FastM

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The kernel, from `w0 ≈ c·r + TL`. -/
noncomputable def tail7F (m : Mode) (C : C4) (te w0 r : Binary64) : Binary64 :=
  fma64M m te (fma64M m (mul64M m r r) (est4F m C (mul64M m r r) r) w0)
    (sub64M m te (f64w wOne64))

/-- The MathriIR of the kernel, `w0`, `te` and `r` in `v# 0`, `v# 1` and `v# 2`. -/
def tail7IR {Γ : List Ty} (C : C4) : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "y = fma(te, w, te - 1), with w = w0 + r^2*p(r)") <|
  .note (.rem "(Estrin): y approximates te*(1 + TL)*e^(L*r) - 1.") <|
  .let_ "r2" (.mul64 (v# 2) (v# 2))
    (.fma64 (v# 2) (.fma64 (v# 0) (est4IR C (v# 0) (v# 3)) (v# 1)) (.sub64 (v# 2) (.f64 wOne64)))

theorem tail7IR_evalM {Γ : List Ty} (m : Mode) (pool : ℕ → Binary32) (C : C4)
    (te w0 r : Binary64) (ρ : Env Γ) :
    (tail7IR C).evalM m pool (.cons w0 (.cons te (.cons r ρ))) = tail7F m C te w0 r := (rfl)

/-! ## The error -/

/-- `w` against `c·r + TL + r²·p`. -/
private theorem w_real {r r2 p' p w0 g w H : ℝ} (hr : |r| ≤ 1 / 127) (hH : H ≤ 1 / 2 ^ 1000)
    (er2 : |r2 - r * r| ≤ 1 / 2 ^ 52 * |r * r| + H) (hp : |p| ≤ 304 / 100)
    (ep : |p' - p| ≤ 62 / 10 / 2 ^ 52) (hg : |g| ≤ 544 / 100000)
    (e0 : |w0 - g| ≤ 544 / 100000 / 2 ^ 52 + H)
    (ew : |w - (r2 * p' + w0)| ≤ 1 / 2 ^ 52 * |r2 * p' + w0| + H) :
    |w - (g + r ^ 2 * p)| ≤ 1167 / 100000 / 2 ^ 52 ∧ |w| ≤ 1 / 100 := by
  have hH1 : H ≤ 1 / 10 ^ 9 / 2 ^ 52 := hH.trans (by norm_num)
  have hrr : |r * r| ≤ 1 / 16129 := (pm hr hr).trans (by norm_num)
  have er' : |r2 - r * r| ≤ 1 / 16128 / 2 ^ 52 := by linarith only [er2, hrr, hH1]
  have hp' : |p'| ≤ 305 / 100 := by
    have := abs_le_of_sub ep
    have n : (62 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    linarith only [this, hp, n]
  have h1 : |r2 * p' - r * r * p| ≤ 58 / 100000 / 2 ^ 52 := by
    have e : r2 * p' - r * r * p = (r2 - r * r) * p' + r * r * (p' - p) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [pm er' hp', pm hrr ep]
  have h2 : |r * r * p + g| ≤ 5629 / 1000000 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hrr hp, hg]
  have h3 : |(r2 * p' + w0) - (r * r * p + g)| ≤ 6021 / 1000000 / 2 ^ 52 := by
    have e : (r2 * p' + w0) - (r * r * p + g) = (r2 * p' - r * r * p) + (w0 - g) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, e0, hH1]
  have h4 : |r2 * p' + w0| ≤ 563 / 100000 := by
    have := abs_le_of_sub h3
    have n : (6021 : ℝ) / 1000000 / 2 ^ 52 ≤ 1 / 1000000 := by norm_num
    linarith only [this, h2, n]
  have h5 : |w - (g + r ^ 2 * p)| ≤ 1167 / 100000 / 2 ^ 52 := by
    have e : w - (g + r ^ 2 * p) = (w - (r2 * p' + w0)) + ((r2 * p' + w0) - (r * r * p + g)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [ew, h3, h4, hH1]
  refine ⟨h5, ?_⟩
  have := abs_le_of_sub h5
  have h6 : |g + r ^ 2 * p| ≤ 5629 / 1000000 := by
    rw [show g + r ^ 2 * p = r * r * p + g by ring]; exact h2
  have n : (1167 : ℝ) / 100000 / 2 ^ 52 ≤ 1 / 1000 := by norm_num
  linarith only [this, h6, n]

/-- The last operations against `Y = X·E - 1`. -/
private theorem y_real {A X E P l w d y H : ℝ} (hA : 0 < A) (hH : H ≤ A / 2 ^ 400)
    (hl : |l| ≤ 505 / 1000 / 2 ^ 52) (hX : |A * (1 + l) - X| ≤ 1 / 2 ^ 100 * A) (hE : |E - 1| ≤ 5461 / 1000000)
    (hP : |P - (E - 1)| ≤ 23 / 1000 / 2 ^ 52 + 1 / 2 ^ 80)
    (hw : |w - (P + l)| ≤ 1167 / 100000 / 2 ^ 52)
    (ed : |d - (A - 1)| ≤ 1 / 2 ^ 52 * |A - 1| + H)
    (ey : |y - (A * w + d)| ≤ 1 / 2 ^ 52 * |A * w + d| + H) :
    |y - (X * E - 1)| ≤ 1 / 2 ^ 52 * (2001 / 1000 * |X * E - 1| + 445 / 10000 * X) := by
  have hH' : H ≤ A * (1 / 10 ^ 9 / 2 ^ 52) := by
    refine hH.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by norm_num) hA.le
  have hlX : |A - X| ≤ A * (506 / 1000 / 2 ^ 52) := by
    have e : A - X = (A * (1 + l) - X) - A * l := by ring
    rw [e]
    have h1 : |A * l| ≤ A * (505 / 1000 / 2 ^ 52) := by
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hl hA.le
    refine (abs_sub _ _).trans ?_
    linarith only [h1, hX, hA]
  have hAX := abs_le.1 hlX
  -- the real value of the kernel's formula
  have hR : |A * (P + l) + (A - 1) - (X * E - 1)| ≤ A * (2578 / 100000 / 2 ^ 52) := by
    have e : A * (P + l) + (A - 1) - (X * E - 1) =
        (A * (1 + l) - X) + A * (P - (E - 1)) + (A - X) * (E - 1) := by ring
    rw [e]
    have h1 : |A * (P - (E - 1))| ≤ A * (23 / 1000 / 2 ^ 52 + 1 / 2 ^ 80) := by
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hP hA.le
    have h2 := pm hlX hE
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    linarith only [hX, h1, h2, hA]
  have hAw : |A * w - A * (P + l)| ≤ A * (1167 / 100000 / 2 ^ 52) := by
    rw [← mul_sub, abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hw hA.le
  -- `A - 1` against `Y`
  have hXE : |X * E - A| ≤ A * (5463 / 1000000) := by
    have e : X * E - A = A * (E - 1) - (A - X) * E := by ring
    rw [e]
    have h1 : |A * (E - 1)| ≤ A * (5461 / 1000000) := by
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hE hA.le
    have hE2 : |E| ≤ 2 := by
      have := abs_le.1 hE; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
    have h2 := pm hlX hE2
    refine (abs_sub _ _).trans ?_
    linarith only [h1, h2, hA]
  set Y := X * E - 1 with hY
  have hA1 : |A - 1| ≤ |Y| + A * (5463 / 1000000) := by
    have e : A - 1 = Y - (X * E - A) := by rw [hY]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith only [hXE]
  have hs : |(A * w + d) - Y| ≤ A * (43 / 1000 / 2 ^ 52) + 1 / 2 ^ 52 * |Y| := by
    have e : (A * w + d) - Y = (A * w - A * (P + l)) + (d - (A - 1)) +
        (A * (P + l) + (A - 1) - Y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    linarith only [hAw, ed, hA1, hR, hH', hA]
  have hs2 := abs_le_of_sub hs
  have e : y - Y = (y - (A * w + d)) + ((A * w + d) - Y) := by ring
  have hY0 := abs_nonneg Y
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hA2 : A ≤ X * (1 + 1 / 10 ^ 6) := by linarith only [hAX.2, hA]
  linarith only [ey, hs, hs2, hH', hA, hY0, hA2]

/-- **The kernel in any mode**: `X = 2^(k/128)`, `Y = X·e^(L·r) - 1`. -/
theorem tail7_spec (m : Mode) {T TL : List (BitVec 64)} {ε : ℚ} (hT : tabOK T 7 ε = true)
    (hTL : tlOK T TL 7 = true) {C : C4} {q0 q1 q2 q3 : ℚ} (hC : C.OK q0 q1 q2 q3)
    {L L0 R c δ : ℝ} (hP : PolyOK (fun r => c * r + r ^ 2 * (q0 + q1 * r + q2 * r ^ 2 + q3 * r ^ 3))
      L0 R δ) (hδ : δ ≤ 23 / 1000 / 2 ^ 52)
    (hL : |L - L0| ≤ 1 / 2 ^ 120) (hR : R ≤ 1 / 127) (hRL : R * |L0| ≤ 543 / 100000)
    (hRc : R * |c| ≤ 543 / 100000) {s : Binary32} {k : ℤ}
    (hs : (ExecFloat.Binary.toNatBits s : ℤ) = wBig 7 + k) (hk1 : -25600 ≤ k) (hk2 : k ≤ 25600)
    {r w0 : Binary64} (hr : Fin64 r) (hra : |val r| ≤ R) (hw0 : Fin64 w0)
    (e0 : |val w0 - (c * val r + val (tlF TL s))| ≤
      2 * u * |c * val r + val (tlF TL s)| + 2 * η) :
    Fin64 (tail7F m C (teF T 45 s) w0 r) ∧
      |val (tail7F m C (teF T 45 s) w0 r) -
          ((2 : ℝ) ^ ((k : ℝ) / (2 ^ 7 : ℕ)) * Real.exp (L * val r) - 1)| ≤
        1 / 2 ^ 52 * (2001 / 1000 *
          |(2 : ℝ) ^ ((k : ℝ) / (2 ^ 7 : ℕ)) * Real.exp (L * val r) - 1| +
          445 / 10000 * (2 : ℝ) ^ ((k : ℝ) / (2 ^ 7 : ℕ))) := by
  have he1 : -200 ≤ k / 2 ^ 7 := by norm_num; omega
  have he2 : k / 2 ^ 7 ≤ 200 := by norm_num; omega
  obtain ⟨tf, tv⟩ := te_spec hT (.inl rfl) hs (by omega) (by omega)
  have hj : (k % 2 ^ 7).toNat < 2 ^ 7 := by norm_num; omega
  obtain ⟨V1, V2⟩ := tabV_mem hT hj
  obtain ⟨-, lb, lt⟩ := tl_spec hTL hs
  obtain ⟨z1, z2⟩ := two_zpow_mem he1 he2
  rw [two_rpow_split 7 k]
  set V := tabV T 7 (k % 2 ^ 7).toNat with hVd
  set Z := (2 : ℝ) ^ (k / 2 ^ 7 : ℤ) with hZd
  set S := (2 : ℝ) ^ (((k % 2 ^ 7).toNat : ℝ) / (2 ^ 7 : ℕ))
  set l := val (tlF TL s) with hld
  have hZ0 : 0 < Z := by positivity
  rw [show (52 : ℕ) - 7 = 45 from rfl] at tf tv
  set te := teF T 45 s with hte
  have hA : 0 < V * Z := by positivity
  have hAl : 1 / 2 ^ 200 ≤ V * Z := by
    have := mul_le_mul V1 z1 (by positivity) (by linarith only [V1])
    linarith only [this]
  have hAu : V * Z ≤ 2 ^ (201 : ℤ) := by
    have := mul_le_mul V2.le z2 hZ0.le (by norm_num)
    rwa [show (2 : ℝ) * 2 ^ (200 : ℤ) = 2 ^ (201 : ℤ) by norm_num] at this
  have hr' : |val r| ≤ 1 / 127 := hra.trans hR
  obtain ⟨r2f, pf, pe, pb⟩ := est4_spec m hC hr hr'
  set p : ℝ := q0 + q1 * val r + q2 * val r ^ 2 + q3 * val r ^ 3 with hp
  set p' := est4F m C (mul64M m r r) r with hpd
  obtain ⟨-, er2, r2b⟩ := rm_mul m hr hr hr' hr' (by norm_num)
  have hcr : |c * val r| ≤ 543 / 100000 := by
    rw [abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right hra (abs_nonneg _)).trans hRc
  have hg : |c * val r + l| ≤ 544 / 100000 := by
    refine (abs_add_le _ _).trans ?_
    have n : (543 : ℝ) / 100000 + 505 / 1000 / 2 ^ 52 ≤ 544 / 100000 := by norm_num
    linarith only [hcr, lb, n]
  rw [two_u] at e0 er2
  have e0' : |val w0 - (c * val r + l)| ≤ 544 / 100000 / 2 ^ 52 + 2 * η := by
    linarith only [e0, hg]
  have hη := two_η
  have w0b : |val w0| ≤ 1 := by
    have := abs_le_of_sub e0'
    have n : (544 : ℝ) / 100000 / 2 ^ 52 + 1 / 2 ^ 1000 + 544 / 100000 ≤ 1 := by norm_num
    linarith only [this, hg, hη, n]
  have p'b : |val p'| ≤ 4 := by
    have := abs_le_of_sub pe
    have n : (62 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 100 := by norm_num
    linarith only [this, pb, n]
  obtain ⟨wf, ew, -⟩ := rm_fma m r2f pf hw0 r2b p'b w0b (by norm_num)
  rw [two_u] at ew
  obtain ⟨we, wb⟩ := w_real hr' hη er2 pb pe hg e0' ew
  set w := fma64M m (mul64M m r r) p' w0 with hwd
  obtain ⟨onf, ov⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at ov
  have big : (2 : ℝ) ^ (210 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hA1 : |V * Z - 1| ≤ 2 ^ (201 : ℤ) + 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hA, abs_one]; linarith only [hAu]
  obtain ⟨df, de⟩ := subM_err m tf onf (by
    rw [tv, ov]
    refine (hA1.trans ?_).trans big
    norm_num)
  rw [tv, ov, two_u] at de
  set d := sub64M m te (f64w wOne64) with hdd
  have db : |val d| ≤ 2 ^ (203 : ℤ) := by
    have h1 := abs_le_of_sub de
    have n : (2 : ℝ) ^ (201 : ℤ) + 1 + (1 / 2 ^ 52 * (2 ^ (201 : ℤ) + 1) + 1 / 2 ^ 1000) ≤
        2 ^ (203 : ℤ) := by norm_num
    linarith only [h1, hA1, hη, n]
  obtain ⟨yf, ye⟩ := fmaM_err' m tf wf df (by
    rw [tv]
    refine ((abs_add_le _ _).trans ?_).trans big
    have h1 : |V * Z * val w| ≤ 2 ^ (201 : ℤ) * (1 / 100) := by
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul hAu wb (abs_nonneg _) (by positivity)
    have n : (2 : ℝ) ^ (201 : ℤ) * (1 / 100) + 2 ^ (203 : ℤ) ≤ 2 ^ (210 : ℤ) := by norm_num
    linarith only [h1, db, n])
  rw [tv, two_u] at ye
  refine ⟨yf, ?_⟩
  have hHA : 2 * η ≤ V * Z / 2 ^ 400 := by
    have : (2 : ℝ) * η ≤ 1 / 2 ^ 200 / 2 ^ 400 := by norm_num
    exact this.trans (div_le_div_of_nonneg_right hAl (by positivity))
  have hLr : |L * val r| ≤ 5431 / 1000000 := by
    have e : L * val r = L0 * val r + (L - L0) * val r := by ring
    rw [e]
    have h1 : |L0 * val r| ≤ 543 / 100000 := by
      rw [abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right hra (abs_nonneg _)).trans hRL
    refine (abs_add_le _ _).trans ?_
    have h2 := pm hL hr'
    have n : (543 : ℝ) / 100000 + 1 / 2 ^ 120 * (1 / 127) ≤ 5431 / 1000000 := by norm_num
    linarith only [h1, h2, n]
  have hE : |Real.exp (L * val r) - 1| ≤ 5461 / 1000000 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := L * val r) (hLr.trans (by norm_num))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    have h2 : (L * val r) ^ 2 ≤ (5431 / 1000000) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hLr 2
    have h3 := abs_add_le (Real.exp (L * val r) - 1 - L * val r) (L * val r)
    rw [sub_add_cancel] at h3
    have n : (5431 / 1000000 : ℝ) ^ 2 + 5431 / 1000000 ≤ 5461 / 1000000 := by norm_num
    linarith only [h, h2, h3, hLr, n]
  have hPr := expPoly_real hP hL (hR.trans (by norm_num)) (hRL.trans (by norm_num)) hra
  have hAX : |V * Z * (1 + l) - S * Z| ≤ 1 / 2 ^ 100 * (V * Z) := by
    rw [show V * Z * (1 + l) - S * Z = (V * (1 + l) - S) * Z by ring, abs_mul, abs_of_pos hZ0,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right lt hZ0.le
  have we' : |val w - ((c * val r + val r ^ 2 * p) + l)| ≤ 1167 / 100000 / 2 ^ 52 := by
    rw [show c * val r + val r ^ 2 * p + l = c * val r + l + val r ^ 2 * p by ring]; exact we
  exact y_real hA hHA lb hAX hE (hPr.trans (by linarith only [hδ])) we' de ye

/-- At `r = 0`, `TL = 0` the kernel returns `te - 1`, where that is a binary64; `w0 = fma(r, c, TL)`. -/
theorem tail7_zero (m : Mode) {C : C4} {q0 q1 q2 q3 : ℚ} (hC : C.OK q0 q1 q2 q3)
    {te r l c : Binary64} (hte : Fin64 te) (hteb : |val te| ≤ 2 ^ (1000 : ℤ)) (hr : Fin64 r)
    (h0 : val r = 0) (hl : Fin64 l) (hl0 : val l = 0) (hc : Fin64 c) (hg : OnGrid (val te - 1)) :
    Fin64 (tail7F m C te (fma64M m r c l) r) ∧
      val (tail7F m C te (fma64M m r c l) r) = val te - 1 := by
  have g0 : OnGrid (0 : ℝ) := ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
  have b0 : |(0 : ℝ)| ≤ 2 ^ (1023 : ℤ) := by rw [abs_zero]; positivity
  -- `w0 = 0`
  have ew0 : val r * val c + val l = 0 := by rw [h0, hl0, zero_mul, zero_add]
  obtain ⟨w0f, w0v⟩ := fmaM_val' m hr hc hl (by rw [ew0]; exact b0)
  rw [ew0, roundAtM_of_onGrid m g0] at w0v
  obtain ⟨-, qf, -, -⟩ := est4_spec m hC hr (by rw [h0, abs_zero]; norm_num)
  obtain ⟨r2f, r2v⟩ := mulM_exact m hr hr (by rw [h0, mul_zero]; exact b0)
    (by rw [h0, mul_zero]; exact g0)
  rw [h0, mul_zero] at r2v
  -- `w = 0`
  have ew : val (mul64M m r r) * val (est4F m C (mul64M m r r) r) + val (fma64M m r c l) = 0 := by
    rw [r2v, w0v, zero_mul, zero_add]
  obtain ⟨wf, wv⟩ := fmaM_val' m r2f qf w0f (by rw [ew]; exact b0)
  rw [ew, roundAtM_of_onGrid m g0] at wv
  obtain ⟨onf, ov⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at ov
  have hb : |val te - 1| ≤ 2 ^ (1023 : ℤ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    have n : (2 : ℝ) ^ (1000 : ℤ) + 1 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hteb, n]
  obtain ⟨df, dv⟩ := subM_exact m hte onf (by rw [ov]; exact hb) (by rw [ov]; exact hg)
  rw [ov] at dv
  have ey : val te * val (fma64M m (mul64M m r r) (est4F m C (mul64M m r r) r) (fma64M m r c l)) +
      val (sub64M m te (f64w wOne64)) = val te - 1 := by rw [wv, dv, mul_zero, zero_add]
  obtain ⟨yf, yv⟩ := fmaM_val' m hte wf df (by rw [ey]; exact hb)
  exact ⟨yf, yv.trans (by rw [ey]; exact roundAtM_of_onGrid m hg)⟩

end Mathri.FastM
