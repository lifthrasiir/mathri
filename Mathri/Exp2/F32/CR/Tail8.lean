/-
The kernel `te·(1 + r·q(r))` of the binary32 exponentials on the table of `2^(j/256)`, in any
rounding mode (docs/expf.md): with `te = T_j·2^e` (`Mathri.FastM.te_spec`), `k = 256e + j`,

    r2 = r·r;  q = fma(r2, fma(r, c3, c2), fma(r, c1, c0));  y = fma(te·r, q, te)

is within `3·2^-52` of `2^(k/256)·e^(L·r)`, relatively (`tail8_spec`): the last FMA costs `2^-52`, the
table at most as much, the polynomial at most `3/4` of it.

`est4_real` bounds Estrin's scheme for four coefficients, which `Mathri.FastM.tail7_spec` shares.
-/
module

public import Mathri.Exp2.F32.CR.TabM
public import Mathri.Exp2.F32.CR.ExpPoly
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.FastM

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Four coefficients, as binary64 words. -/
structure C4 where
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ

/-- The words are the rationals `q0 … q3`, at most 3 in magnitude. -/
structure C4.OK (C : C4) (q0 q1 q2 q3 : ℚ) : Prop where
  dec : (decodes C.w0 q0 && decodes C.w1 q1 && decodes C.w2 q2 && decodes C.w3 q3) = true
  bnd : |q0| ≤ 3 ∧ |q1| ≤ 3 ∧ |q2| ≤ 3 ∧ |q3| ≤ 3

/-- `c0 + c1·r + c2·r² + c3·r³` by Estrin's scheme, `r2` for `r²`. -/
noncomputable def est4F (m : Mode) (C : C4) (r2 r : Binary64) : Binary64 :=
  fma64M m r2 (fma64M m r (f64w C.w3) (f64w C.w2)) (fma64M m r (f64w C.w1) (f64w C.w0))

def est4IR {Γ : List Ty} (C : C4) (r2 r : Exp Γ .f64) : Exp Γ .f64 :=
  .fma64 r2 (.fma64 r (.f64 C.w3) (.f64 C.w2)) (.fma64 r (.f64 C.w1) (.f64 C.w0))

/-- The kernel. -/
noncomputable def tail8F (m : Mode) (C : C4) (te r : Binary64) : Binary64 :=
  fma64M m (mul64M m te r) (est4F m C (mul64M m r r) r) te

/-- The MathriIR of the kernel, `te` in `v# 0` and `r` in `v# 1`. -/
def tail8IR {Γ : List Ty} (C : C4) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "y = te + te*r*q(r), q of degree 3 by Estrin: te = 2^(k/256) times e^(r*ln 2).") <|
  .let_ "r2" (.mul64 (v# 1) (v# 1))
    (.fma64 (.mul64 (v# 1) (v# 2)) (est4IR C (v# 0) (v# 2)) (v# 1))

theorem tail8IR_evalM {Γ : List Ty} (m : Mode) (pool : ℕ → Binary32) (C : C4) (te r : Binary64)
    (ρ : Env Γ) : (tail8IR C).evalM m pool (.cons te (.cons r ρ)) = tail8F m C te r := (rfl)

/-- One FMA in the mode `m` up to `2^1023`: finite, the rounding of the exact result. -/
theorem fmaM_val' (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

/-- One FMA in the mode `m` up to `2^1023`: finite, within `2u·|z| + 2η`. -/
theorem fmaM_err' (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        2 * u * |val a * val b + val c| + 2 * η := by
  obtain ⟨h1, h2⟩ := fmaM_val' m ha hb hc hr
  exact ⟨h1, by rw [h2]; exact roundAtM_err m _⟩

theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num
theorem two_η : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
theorem η_nonneg : 0 ≤ 2 * η := by positivity

/-- The rounding error of Estrin's scheme in any mode, on `|r| ≤ 1/127`. -/
theorem est4_real {r c0 c1 c2 c3 r2 a b q H : ℝ} (hr : |r| ≤ 1 / 127) (h0 : |c0| ≤ 3)
    (h1 : |c1| ≤ 3) (h2 : |c2| ≤ 3) (h3 : |c3| ≤ 3) (hH : H ≤ 1 / 2 ^ 1000)
    (er2 : |r2 - r * r| ≤ 1 / 2 ^ 52 * |r * r| + H)
    (ea : |a - (r * c1 + c0)| ≤ 1 / 2 ^ 52 * |r * c1 + c0| + H)
    (eb : |b - (r * c3 + c2)| ≤ 1 / 2 ^ 52 * |r * c3 + c2| + H)
    (eq : |q - (r2 * b + a)| ≤ 1 / 2 ^ 52 * |r2 * b + a| + H) :
    |q - (c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3)| ≤ 62 / 10 / 2 ^ 52 ∧
      |c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3| ≤ 304 / 100 ∧
      |r2 * b - r ^ 2 * (c2 + c3 * r)| ≤ 1 / 1700 / 2 ^ 52 := by
  have k1 : ∀ c d : ℝ, |c| ≤ 3 → |d| ≤ 3 → |r * c + d| ≤ 3024 / 1000 := by
    intro c d hc hd
    have := pm hr hc
    refine (abs_add_le _ _).trans ?_
    linarith only [this, hd]
  have hH1 : H ≤ 1 / 10 ^ 9 / 2 ^ 52 := hH.trans (by norm_num)
  have hrr : |r * r| ≤ 1 / 16129 := (pm hr hr).trans (by norm_num)
  have ka := k1 c1 c0 h1 h0
  have kb := k1 c3 c2 h3 h2
  have ea' : |a - (r * c1 + c0)| ≤ 3025 / 1000 / 2 ^ 52 := by linarith only [ea, ka, hH1]
  have eb' : |b - (r * c3 + c2)| ≤ 3025 / 1000 / 2 ^ 52 := by linarith only [eb, kb, hH1]
  have er' : |r2 - r * r| ≤ 1 / 16128 / 2 ^ 52 := by linarith only [er2, hrr, hH1]
  have hb : |b| ≤ 3025 / 1000 := by
    have := abs_le_of_sub eb'
    have n : (3025 : ℝ) / 1000 / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    linarith only [this, kb, n]
  -- r2·b
  have e2 : |r2 * b - r * r * (r * c3 + c2)| ≤ 1 / 2000 / 2 ^ 52 := by
    have e : r2 * b - r * r * (r * c3 + c2) =
        (r2 - r * r) * b + r * r * (b - (r * c3 + c2)) := by ring
    rw [e]
    have := pm er' hb
    have := pm hrr eb'
    refine (abs_add_le _ _).trans ?_
    linarith only [pm er' hb, pm hrr eb']
  have hQ : r * r * (r * c3 + c2) + (r * c1 + c0) =
      c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 := by ring
  have hQb : |r * r * (r * c3 + c2) + (r * c1 + c0)| ≤ 30245 / 10000 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hrr kb, ka]
  have hs : |(r2 * b + a) - (r * r * (r * c3 + c2) + (r * c1 + c0))| ≤ 3026 / 1000 / 2 ^ 52 := by
    have e : (r2 * b + a) - (r * r * (r * c3 + c2) + (r * c1 + c0)) =
        (r2 * b - r * r * (r * c3 + c2)) + (a - (r * c1 + c0)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [e2, ea']
  have hsa : |r2 * b + a| ≤ 3025 / 1000 := by
    have := abs_le_of_sub hs
    have n : (3026 : ℝ) / 1000 / 2 ^ 52 ≤ 1 / 10000 := by norm_num
    linarith only [this, hQb, n]
  rw [← hQ]
  refine ⟨?_, hQb.trans (by norm_num), ?_⟩
  · have e : q - (r * r * (r * c3 + c2) + (r * c1 + c0)) = (q - (r2 * b + a)) +
        ((r2 * b + a) - (r * r * (r * c3 + c2) + (r * c1 + c0))) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [eq, hs, hsa, hH1]
  · rw [show r ^ 2 * (c2 + c3 * r) = r * r * (r * c3 + c2) by ring]
    refine e2.trans ?_
    norm_num

/-- Estrin's scheme in binary64, any mode. -/
theorem est4_spec (m : Mode) {C : C4} {q0 q1 q2 q3 : ℚ} (hC : C.OK q0 q1 q2 q3) {r : Binary64}
    (hr : Fin64 r) (hra : |val r| ≤ 1 / 127) :
    Fin64 (mul64M m r r) ∧ Fin64 (est4F m C (mul64M m r r) r) ∧
      |val (est4F m C (mul64M m r r) r) -
        (q0 + q1 * val r + q2 * val r ^ 2 + q3 * val r ^ 3)| ≤ 62 / 10 / 2 ^ 52 ∧
      |(q0 : ℝ) + q1 * val r + q2 * val r ^ 2 + q3 * val r ^ 3| ≤ 304 / 100 := by
  have hdec := hC.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d0, d1⟩, d2⟩, d3⟩ := hdec
  obtain ⟨f0, v0⟩ := of_decodes d0
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨b0, b1, b2, b3⟩ := hC.bnd
  have c : ∀ q : ℚ, |q| ≤ 3 → |(q : ℝ)| ≤ 3 := by
    intro q h; have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  replace b0 := c _ b0
  replace b1 := c _ b1
  replace b2 := c _ b2
  replace b3 := c _ b3
  obtain ⟨g2, e2, a2⟩ := rm_mul m hr hr hra hra (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rm_fma m hr f1 f0 hra (v1 ▸ b1) (v0 ▸ b0) (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rm_fma m hr f3 f2 hra (v3 ▸ b3) (v2 ▸ b2) (by norm_num)
  obtain ⟨gq, eq, -⟩ := rm_fma m g2 gb ga a2 ab aa (by norm_num)
  rw [v1, v0] at ea
  rw [v3, v2] at eb
  rw [two_u] at e2 ea eb eq
  obtain ⟨h1, h2, -⟩ := est4_real hra b0 b1 b2 b3 two_η e2 ea eb eq
  exact ⟨g2, gq, h1, h2⟩

/-- `2^(k/N) = 2^(j/N)·2^e` for `k = N·e + j`. -/
theorem two_rpow_split (b : ℕ) (k : ℤ) : (2 : ℝ) ^ ((k : ℝ) / (2 ^ b : ℕ)) =
    (2 : ℝ) ^ (((k % 2 ^ b).toNat : ℝ) / (2 ^ b : ℕ)) * (2 : ℝ) ^ (k / 2 ^ b) := by
  have hN : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  have hj : (((k % 2 ^ b).toNat : ℕ) : ℤ) = k % 2 ^ b :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hk : (k : ℝ) = ((2 ^ b : ℕ) : ℝ) * ((k / 2 ^ b : ℤ) : ℝ) + ((k % 2 ^ b).toNat : ℝ) := by
    have h := Int.mul_ediv_add_emod k (2 ^ b)
    rw [← hj] at h
    exact_mod_cast h.symm
  rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add]
  congr 1
  rw [hk]
  field_simp
  ring

/-- The last operations against `A·(1 + r·Q)`. -/
private theorem tail8_real {A r Q q p y H : ℝ} (hA : 0 < A) (hH : H ≤ A / 2 ^ 400)
    (hr : |r| ≤ 1 / 255) (hQ : |Q| ≤ 304 / 100) (hq : |q - Q| ≤ 62 / 10 / 2 ^ 52)
    (ep : |p - A * r| ≤ 1 / 2 ^ 52 * |A * r| + H)
    (ey : |y - (p * q + A)| ≤ 1 / 2 ^ 52 * |p * q + A| + H) :
    |y - A * (1 + r * Q)| ≤ 106 / 100 / 2 ^ 52 * A := by
  have hH' : H ≤ A * (1 / 10 ^ 9 / 2 ^ 52) := by
    refine hH.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by norm_num) hA.le
  have hAr : |A * r| ≤ A * (1 / 255) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hr hA.le
  have ep' : |p - A * r| ≤ A * (1 / 254 / 2 ^ 52) := by linarith only [ep, hAr, hH', hA]
  have hp : |p| ≤ A * (1 / 254) := by
    have := abs_le_of_sub ep'; linarith only [this, hAr, hA]
  have hd : |p * q - A * (r * Q)| ≤ A * (37 / 1000 / 2 ^ 52) := by
    have e : p * q - A * (r * Q) = p * (q - Q) + (p - A * r) * Q := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [pm hp hq, pm ep' hQ, hA]
  have hrQ : |A * (r * Q)| ≤ A * (12 / 1000) := by
    rw [abs_mul, abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left ((pm hr hQ).trans (by norm_num)) hA.le
  have hs : |p * q + A| ≤ A * (1013 / 1000) := by
    have h1 := abs_le_of_sub hd
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hA]
    linarith only [h1, hrQ, hA]
  have e : y - A * (1 + r * Q) = (y - (p * q + A)) + (p * q - A * (r * Q)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ey, hs, hd, hH', hA]

/-- `A·(1 + P)` against `X·E`: the table (`A` within `ε·A` of `X`) and the polynomial. -/
private theorem tail8_total {A X E P y ε δ : ℝ} (hA : 0 < A) (hε : ε ≤ 1 / 2 ^ 52)
    (hδ : δ ≤ 3 / 4 / 2 ^ 52) (hX : |A - X| ≤ ε * A) (hE : |E - 1| ≤ 1 / 300)
    (hP : |P - (E - 1)| ≤ δ + 1 / 2 ^ 80) (hy : |y - A * (1 + P)| ≤ 106 / 100 / 2 ^ 52 * A) :
    |y - X * E| ≤ 3 / 2 ^ 52 * (X * E) := by
  have hE' := abs_le.1 hE
  have hX' : |A - X| ≤ 1 / 2 ^ 52 * A := hX.trans (mul_le_mul_of_nonneg_right hε hA.le)
  have h1 : |(A - X) * E| ≤ 1 / 2 ^ 52 * A * (301 / 300) :=
    pm hX' (abs_le.2 ⟨by linarith only [hE'.1], by linarith only [hE'.2]⟩)
  have h2 : |A * (P - (E - 1))| ≤ A * (751 / 1000 / 2 ^ 52) := by
    rw [abs_mul, abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left (hP.trans (by
      have : (3 : ℝ) / 4 / 2 ^ 52 + 1 / 2 ^ 80 ≤ 751 / 1000 / 2 ^ 52 := by norm_num
      linarith only [hδ, this])) hA.le
  have hXl : A * (999 / 1000) ≤ X := by
    have := (abs_le.1 hX').2; linarith only [this, hA]
  have hG : A * (995 / 1000) ≤ X * E := by
    have h3 : A * (999 / 1000) * (299 / 300) ≤ X * E :=
      mul_le_mul hXl (by linarith only [hE'.1]) (by norm_num) (by linarith only [hXl, hA])
    linarith only [h3, hA]
  have e : y - X * E = (y - A * (1 + P)) + A * (P - (E - 1)) + (A - X) * E := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [hy, h1, h2, hG, hA]

theorem two_zpow_mem {e : ℤ} (h1 : -200 ≤ e) (h2 : e ≤ 200) :
    1 / 2 ^ 200 ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ 2 ^ (200 : ℤ) := by
  refine ⟨?_, zpow_le_zpow_right₀ (by norm_num) h2⟩
  have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
  rwa [show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num] at this

/-- **The kernel in any mode**: within `3·2^-52` of `2^(k/256)·e^(L·r)`, relatively. -/
theorem tail8_spec (m : Mode) {T : List (BitVec 64)} {ε : ℚ} (hT : tabOK T 8 ε = true)
    (hε : ε ≤ 1 / 2 ^ 52) {C : C4} {q0 q1 q2 q3 : ℚ} (hC : C.OK q0 q1 q2 q3)
    {L L0 R δ : ℝ} (hP : PolyOK (fun r => r * (q0 + q1 * r + q2 * r ^ 2 + q3 * r ^ 3)) L0 R δ)
    (hδ : δ ≤ 3 / 4 / 2 ^ 52) (hL : |L - L0| ≤ 1 / 2 ^ 120) (hR : R ≤ 1 / 255)
    (hRL : R * |L0| ≤ 1 / 302) {s : Binary32} {k : ℤ}
    (hs : (ExecFloat.Binary.toNatBits s : ℤ) = wBig 8 + k) (hk1 : -51200 ≤ k) (hk2 : k ≤ 51200)
    {r : Binary64} (hr : Fin64 r) (hra : |val r| ≤ R) :
    Fin64 (tail8F m C (teF T 44 s) r) ∧
      |val (tail8F m C (teF T 44 s) r) -
          (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) * Real.exp (L * val r)| ≤
        3 / 2 ^ 52 * ((2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) * Real.exp (L * val r)) := by
  have he1 : -200 ≤ k / 2 ^ 8 := by norm_num; omega
  have he2 : k / 2 ^ 8 ≤ 200 := by norm_num; omega
  obtain ⟨tf, tv⟩ := te_spec hT (.inr rfl) hs (by omega) (by omega)
  have hj : (k % 2 ^ 8).toNat < 2 ^ 8 := by norm_num; omega
  obtain ⟨V1, V2⟩ := tabV_mem hT hj
  have hV := tab_err hT hj
  obtain ⟨z1, z2⟩ := two_zpow_mem he1 he2
  rw [two_rpow_split 8 k]
  set V := tabV T 8 (k % 2 ^ 8).toNat with hVd
  set Z := (2 : ℝ) ^ (k / 2 ^ 8 : ℤ) with hZd
  set S := (2 : ℝ) ^ (((k % 2 ^ 8).toNat : ℝ) / (2 ^ 8 : ℕ))
  have hZ0 : 0 < Z := by positivity
  rw [show (52 : ℕ) - 8 = 44 from rfl] at tf tv
  set te := teF T 44 s with hte
  have hA : 0 < V * Z := by positivity
  have hAl : 1 / 2 ^ 200 ≤ V * Z := by
    have := mul_le_mul V1 z1 (by positivity) (by linarith only [V1])
    linarith only [this]
  have hAu : V * Z ≤ 2 ^ (201 : ℤ) := by
    have := mul_le_mul V2.le z2 hZ0.le (by norm_num)
    rwa [show (2 : ℝ) * 2 ^ (200 : ℤ) = 2 ^ (201 : ℤ) by norm_num] at this
  obtain ⟨-, qf, qe, Qb⟩ := est4_spec m hC hr (hra.trans (hR.trans (by norm_num)))
  set Q : ℝ := q0 + q1 * val r + q2 * val r ^ 2 + q3 * val r ^ 3 with hQ
  have hr' : |val r| ≤ 1 / 255 := hra.trans hR
  have qb : |val (est4F m C (mul64M m r r) r)| ≤ 4 := by
    have := abs_le_of_sub qe
    have n : (62 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 100 := by norm_num
    linarith only [this, Qb, n]
  set q := est4F m C (mul64M m r r) r with hqd
  have big : (2 : ℝ) ^ (210 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨pf, pe⟩ := mulM_err m tf hr (by
    rw [tv, abs_mul, abs_of_pos hA]
    have := mul_le_mul hAu hr' (abs_nonneg _) (by positivity)
    refine (this.trans ?_).trans big
    norm_num)
  rw [tv, two_u] at pe
  have hHA : 2 * η ≤ V * Z / 2 ^ 400 := by
    have : (2 : ℝ) * η ≤ 1 / 2 ^ 200 / 2 ^ 400 := by norm_num
    refine this.trans ?_
    exact div_le_div_of_nonneg_right hAl (by positivity)
  have pb : |val (mul64M m te r)| ≤ 2 ^ (202 : ℤ) := by
    have h1 := abs_le_of_sub pe
    have h2 : |V * Z * val r| ≤ 2 ^ (201 : ℤ) * (1 / 255) := by
      rw [abs_mul, abs_of_pos hA]
      exact mul_le_mul hAu hr' (abs_nonneg _) (by positivity)
    have h3 := two_η
    have n : (2 : ℝ) ^ (201 : ℤ) * (1 / 255) + (1 / 2 ^ 52 * (2 ^ (201 : ℤ) * (1 / 255)) +
      1 / 2 ^ 1000) ≤ 2 ^ (202 : ℤ) := by norm_num
    linarith only [h1, h2, h3, n]
  have yb : |val (mul64M m te r) * val q + val te| ≤ 2 ^ (1023 : ℤ) := by
    refine ((abs_add_le _ _).trans ?_).trans big
    rw [tv, abs_of_pos hA]
    have := pm pb qb
    have n : (2 : ℝ) ^ (202 : ℤ) * 4 + 2 ^ (201 : ℤ) ≤ 2 ^ (210 : ℤ) := by norm_num
    linarith only [this, hAu, n]
  obtain ⟨yf, ye⟩ := fmaM_err' m pf qf tf yb
  rw [tv, two_u] at ye
  refine ⟨yf, ?_⟩
  have key := tail8_real hA hHA hr' Qb qe pe ye
  have hLr : |L * val r| ≤ 1 / 301 := by
    have e : L * val r = L0 * val r + (L - L0) * val r := by ring
    rw [e]
    have h1 : |L0 * val r| ≤ 1 / 302 := by
      rw [abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right hra (abs_nonneg _)).trans hRL
    refine (abs_add_le _ _).trans ?_
    have h2 := pm hL hr'
    have n : (1 : ℝ) / 302 + 1 / 2 ^ 120 * (1 / 255) ≤ 1 / 301 := by norm_num
    linarith only [h1, h2, n]
  have hE : |Real.exp (L * val r) - 1| ≤ 1 / 300 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := L * val r) (hLr.trans (by norm_num))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    have h2 : (L * val r) ^ 2 ≤ (1 / 301) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hLr 2
    have h3 := abs_add_le (Real.exp (L * val r) - 1 - L * val r) (L * val r)
    rw [sub_add_cancel] at h3
    have n : (1 / 301 : ℝ) ^ 2 + 1 / 301 ≤ 1 / 300 := by norm_num
    linarith only [h, h2, h3, hLr, n]
  have hPr := expPoly_real hP hL (hR.trans (by norm_num)) (hRL.trans (by norm_num)) hra
  have hAX : |V * Z - S * Z| ≤ ε * (V * Z) := by
    rw [← sub_mul, abs_mul, abs_of_pos hZ0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV hZ0.le
  have hε' : (ε : ℝ) ≤ 1 / 2 ^ 52 := by
    have := (Rat.cast_le (K := ℝ)).2 hε; push_cast at this; exact this
  exact tail8_total hA hε' hδ hAX hE hPr key

/-- At `r = 0` the kernel returns `te`. -/
theorem tail8_zero (m : Mode) {C : C4} {q0 q1 q2 q3 : ℚ} (hC : C.OK q0 q1 q2 q3)
    {te r : Binary64} (hte : Fin64 te) (hteb : |val te| ≤ 2 ^ (1022 : ℤ)) (hr : Fin64 r)
    (h0 : val r = 0) : Fin64 (tail8F m C te r) ∧ val (tail8F m C te r) = val te := by
  obtain ⟨-, qf, -, -⟩ := est4_spec m hC hr (by rw [h0, abs_zero]; norm_num)
  obtain ⟨pf, pv⟩ := mulM_exact m hte hr (by rw [h0, mul_zero, abs_zero]; positivity)
    (by rw [h0, mul_zero]; exact ⟨0, 0, by norm_num, by norm_num, by norm_num⟩)
  rw [h0, mul_zero] at pv
  have e : val (mul64M m te r) * val (est4F m C (mul64M m r r) r) + val te = val te := by
    rw [pv, zero_mul, zero_add]
  obtain ⟨yf, yv⟩ := fmaM_val' m pf qf hte (by
    rw [e]; exact hteb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  exact ⟨yf, yv.trans (by rw [e]; exact roundAtM_of_onGrid m (onGrid_val hte))⟩

/-- A reduction within `D·2^-52` of the exact one costs as much. -/
theorem exp_shift {X y t t' D E : ℝ} (hX : 0 < X) (hD : D ≤ 100) (hE0 : 0 ≤ E)
    (hE : E ≤ 100) (ht : |t - t'| ≤ D / 2 ^ 52)
    (hy : |y - X * Real.exp t| ≤ E / 2 ^ 52 * (X * Real.exp t)) :
    |y - X * Real.exp t'| ≤ (E + D + 1 / 100) / 2 ^ 52 * (X * Real.exp t') := by
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans ht
    by_contra h
    push Not at h
    have : D / 2 ^ 52 < 0 := div_neg_of_neg_of_pos h (by positivity)
    linarith only [this, (abs_nonneg _).trans ht]
  have hG : 0 < X * Real.exp t' := by positivity
  have hdu : D / 2 ^ 52 ≤ 100 / 2 ^ 52 := div_le_div_of_nonneg_right hD (by positivity)
  have h1 := Real.norm_exp_sub_one_sub_id_le (x := t - t') (ht.trans (hdu.trans (by norm_num)))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h1
  have h2 : (t - t') ^ 2 ≤ (100 / 2 ^ 52) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ht.trans hdu) 2
  have h3 := abs_add_le (Real.exp (t - t') - 1 - (t - t')) (t - t')
  rw [sub_add_cancel] at h3
  have h4 : |Real.exp (t - t') - 1| ≤ D / 2 ^ 52 + 1 / 1000 / 2 ^ 52 := by
    have n : (100 / 2 ^ 52 : ℝ) ^ 2 ≤ 1 / 1000 / 2 ^ 52 := by norm_num
    linarith only [h1, h2, h3, ht, n]
  have e : X * Real.exp t = X * Real.exp t' * Real.exp (t - t') := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  set G := X * Real.exp t'
  have h5 : |X * Real.exp t - G| ≤ (D / 2 ^ 52 + 1 / 1000 / 2 ^ 52) * G := by
    rw [e, show G * Real.exp (t - t') - G = (Real.exp (t - t') - 1) * G by ring, abs_mul,
      abs_of_pos hG]
    exact mul_le_mul_of_nonneg_right h4 hG.le
  have h6 : X * Real.exp t ≤ G * (1 + 1 / 10 ^ 10) := by
    have h7 := (abs_le.1 h5).2
    have n : D / 2 ^ 52 + 1 / 1000 / 2 ^ 52 ≤ 1 / 10 ^ 10 := by
      have : (100 : ℝ) / 2 ^ 52 + 1 / 1000 / 2 ^ 52 ≤ 1 / 10 ^ 10 := by norm_num
      linarith only [hdu, this]
    have h8 := mul_le_mul_of_nonneg_right n hG.le
    linarith only [h7, h8]
  have h9 : E / 2 ^ 52 * (X * Real.exp t) ≤ E / 2 ^ 52 * (G * (1 + 1 / 10 ^ 10)) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have h10 : E / 2 ^ 52 * (G * (1 / 10 ^ 10)) ≤ 1 / 1000 / 2 ^ 52 * G := by
    have h11 : E / 2 ^ 52 * (1 / 10 ^ 10) ≤ 1 / 1000 / 2 ^ 52 := by
      have : E / 2 ^ 52 ≤ 100 / 2 ^ 52 := div_le_div_of_nonneg_right hE (by positivity)
      have n : (100 : ℝ) / 2 ^ 52 * (1 / 10 ^ 10) ≤ 1 / 1000 / 2 ^ 52 := by norm_num
      linarith only [this, n]
    have := mul_le_mul_of_nonneg_right h11 hG.le
    linarith only [this]
  have e2 : y - G = (y - X * Real.exp t) + (X * Real.exp t - G) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  have e3 : (E + D + 1 / 100) / 2 ^ 52 * G = E / 2 ^ 52 * G + D / 2 ^ 52 * G +
      1 / 100 / 2 ^ 52 * G := by ring
  have hG' : 0 < 1 / 2 ^ 52 * G := by positivity
  rw [e3]
  linarith only [hy, h5, h9, h10, hG']

end Mathri.FastM
