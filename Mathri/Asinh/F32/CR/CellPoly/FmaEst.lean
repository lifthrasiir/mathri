/-
The polynomial of the CellPoly logarithm with FMA in any rounding mode (`cpSF_err`): for
`-2^-50 ≤ r ≤ 1/128 + 2^-50`, `s = fma(r2, P, r)` (`Mathri.Asinh.cpSFM`) is within `2.1·|r|/2^52`
of `log(1 + r)`, as `s = r + q` is without FMA (`Mathri.Asinh.cpS_err`).

The three linear parts are within `1.008·2^-52` of their values, `P` within `3.2·2^-52`
(absolutely, `|P| ≤ 1.02`), and the last FMA rounds `r + r²·P` once: `r²·P` errs by at most
`|r|·2^-52·(4.2/127)`, the rounding by `1.009·|r|·2^-52`, the polynomial by `|r|·2^-52`
(`cpPoly_real`).
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.FmaFn
public import Mathri.Asinh.F32.CR.CellPoly.Poly
public import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- An FMA in the mode `m` up to `2^1023`: finite, the rounding in `m` of `a·b + c`. -/
theorem cpf_fmaM (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (fma64M m a b c) ∧
      val (fma64M m a b c) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal fma64M
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

/-- **One FMA on approximations** in the mode `m`: `S` bounds `|a·b + c|`. -/
private theorem cpf_fmaA (m : Mode) {a b c : Binary64} {A B C ea eb ec MA MB S : ℝ}
    (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) (ha : |val a - A| ≤ ea) (hA : |A| ≤ MA)
    (hb : |val b - B| ≤ eb) (hB : |B| ≤ MB) (hc : |val c - C| ≤ ec)
    (hS : (MA + ea) * (MB + eb) + (|C| + ec) ≤ S) (h64 : S ≤ 2 ^ 1000) :
    Fin64 (fma64M m a b c) ∧
      |val (fma64M m a b c) - (A * B + C)| ≤
        ea * (MB + eb) + MA * eb + ec + S / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      |val (fma64M m a b c)| ≤ S + S / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 : |val a| ≤ MA + ea := by
    have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, ha, hA]
  have h2 : |val b| ≤ MB + eb := by
    have := abs_sub_abs_le_abs_sub (val b) B; linarith only [this, hb, hB]
  have h3 : |val c| ≤ |C| + ec := by
    have := abs_sub_abs_le_abs_sub (val c) C; linarith only [this, hc]
  have hp := pm h1 h2
  have hs : |val a * val b + val c| ≤ S := by
    have := abs_add_le (val a * val b) (val c); linarith only [this, hp, h3, hS]
  obtain ⟨f, v⟩ := cpf_fmaM m fa fb fc (hs.trans (h64.trans (by norm_num)))
  have e := roundAtM_err m (val a * val b + val c)
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu, ← v] at e
  have hS' : 1 / 2 ^ 52 * |val a * val b + val c| ≤ S / 2 ^ 52 := by linarith only [hs]
  refine ⟨f, ?_, ?_⟩
  · have p1 : |(val a - A) * val b| ≤ ea * (MB + eb) := pm ha h2
    have p2 : |A * (val b - B)| ≤ MA * eb := pm hA hb
    have k : val (fma64M m a b c) - (A * B + C) =
        (val (fma64M m a b c) - (val a * val b + val c)) +
          ((val a - A) * val b + A * (val b - B)) + (val c - C) := by ring
    rw [k]
    have k1 := abs_add_le ((val (fma64M m a b c) - (val a * val b + val c)) +
      ((val a - A) * val b + A * (val b - B))) (val c - C)
    have k2 := abs_add_le (val (fma64M m a b c) - (val a * val b + val c))
      ((val a - A) * val b + A * (val b - B))
    have k3 := abs_add_le ((val a - A) * val b) (A * (val b - B))
    linarith only [k1, k2, k3, e, hS', hη, p1, p2, hc]
  · have := abs_sub_abs_le_abs_sub (val (fma64M m a b c)) (val a * val b + val c)
    linarith only [this, e, hS', hη, hs]

/-- `r·b + a` by one FMA for `|a|, |b| ≤ 1` and `|r| ≤ 1/127`: within `1.008·2^-52`. -/
private theorem cpf_lin (m : Mode) {r a b : Binary64} (fr : Fin64 r) (fa : Fin64 a) (fb : Fin64 b)
    (hr : |val r| ≤ 1 / 127) (ha : |val a| ≤ 1) (hb : |val b| ≤ 1) :
    Fin64 (fma64M m r b a) ∧
      |val (fma64M m r b a) - (val r * val b + val a)| ≤ 102 / 100 / 2 ^ 52 ∧
      |val r * val b + val a| ≤ 1 + 1 / 127 := by
  obtain ⟨f, e, -⟩ := cpf_fmaA m fr fb fa (ex0 r) hr (ex0 b) hb (ex0 a) (S := 1 + 1 / 127)
    (by norm_num; linarith only [ha]) (by norm_num)
  refine ⟨f, ?_, ?_⟩
  · norm_num at e ⊢; linarith only [e]
  · have := abs_add_le (val r * val b) (val a)
    have h := pm hr hb
    linarith only [this, h, ha]

set_option maxHeartbeats 1000000 in
/-- **`s = fma(r2, P, r)` in any mode**: within `2.1·|r|/2^52` of `log(1 + r)`. -/
theorem cpSF_err (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hc : (Fin64 (f64w W.wC2) ∧ val (f64w W.wC2) = c2 ∧ |(c2 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC3) ∧ val (f64w W.wC3) = c3 ∧ |(c3 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC4) ∧ val (f64w W.wC4) = c4 ∧ |(c4 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC5) ∧ val (f64w W.wC5) = c5 ∧ |(c5 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC6) ∧ val (f64w W.wC6) = c6 ∧ |(c6 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC7) ∧ val (f64w W.wC7) = c7 ∧ |(c7 : ℝ)| ≤ 1))
    (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {r : Binary64} (fr : Fin64 r)
    (h1 : -(1 / 2 ^ 50 : ℝ) ≤ val r) (h2 : val r ≤ 1 / 128 + 1 / 2 ^ 50) :
    Fin64 (cpSFM m W r) ∧
      |val (cpSFM m W r) - Real.log (1 + val r)| ≤ 21 / 10 * |val r| / 2 ^ 52 + 1 / 2 ^ 990 ∧
      |val (cpSFM m W r)| ≤ 102 / 100 * |val r| + 1 / 2 ^ 990 := by
  obtain ⟨⟨f2, v2, b2⟩, ⟨f3, v3, b3⟩, ⟨f4, v4, b4⟩, ⟨f5, v5, b5⟩, ⟨f6, v6, b6⟩, ⟨f7, v7, b7⟩⟩ := hc
  rw [← v2] at b2; rw [← v3] at b3; rw [← v4] at b4; rw [← v5] at b5; rw [← v6] at b6
  rw [← v7] at b7
  set R := val r with hRd
  have hr : |R| ≤ 1 / 127 := by
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  have hR0 : 0 ≤ |R| := abs_nonneg R
  have hRR : |R * R| ≤ 1 / 127 * (1 / 127) := pm hr hr
  have hsq : |R * R| = |R| * |R| := abs_mul R R
  have hsq1 : |R| * |R| ≤ |R| / 127 := by
    have := mul_le_mul_of_nonneg_left hr hR0; linarith only [this]
  -- `r² ≈ R²`, relatively and absolutely
  obtain ⟨fr2, er2, -⟩ := mulS m fr fr (S := |R * R|) le_rfl (by linarith only [hRR])
  set r2 := mul64M m r r
  have hRRb : |R * R| ≤ 1 / 2 ^ 13 := hRR.trans (by norm_num)
  have er2' : |val r2 - R * R| ≤ 1 / 2 ^ 60 := by
    norm_num at hRR er2 ⊢; linarith only [hRR, er2]
  -- `r⁴ ≈ R⁴`
  obtain ⟨fr4, er4⟩ := mulA m fr2 fr2 er2' hRRb er2' hRRb (S := 1 / 2 ^ 25) (by norm_num)
    (by norm_num)
  set r4 := mul64M m r2 r2
  have er4' : |val r4 - R * R * (R * R)| ≤ 1 / 2 ^ 70 := by norm_num at er4 ⊢; linarith only [er4]
  have hR4 : |R * R * (R * R)| ≤ 1 / 2 ^ 13 * (1 / 2 ^ 13) := pm hRRb hRRb
  -- the three linear parts
  obtain ⟨fpa, epa, hpa⟩ := cpf_lin m fr f2 f3 hr b2 b3
  obtain ⟨fpb, epb, hpb⟩ := cpf_lin m fr f4 f5 hr b4 b5
  obtain ⟨fpc, epc, hpc⟩ := cpf_lin m fr f6 f7 hr b6 b7
  set pa := fma64M m r (f64w W.wC3) (f64w W.wC2)
  set pb := fma64M m r (f64w W.wC5) (f64w W.wC4)
  set pc := fma64M m r (f64w W.wC7) (f64w W.wC6)
  set A := R * val (f64w W.wC3) + val (f64w W.wC2)
  set B := R * val (f64w W.wC5) + val (f64w W.wC4)
  set C := R * val (f64w W.wC7) + val (f64w W.wC6)
  -- `t1 = fma(r2, pb, pa) ≈ R²·B + A`
  obtain ⟨ft1, et1, -⟩ := cpf_fmaA m fr2 fpb fpa er2' hRRb epb hpb epa (S := 102 / 100) (by
    have : |A| ≤ 1 + 1 / 127 := hpa
    norm_num at this ⊢; linarith only [this]) (by norm_num)
  set t1 := fma64M m r2 pb pa
  have et1' : |val t1 - (R * R * B + A)| ≤ 21 / 10 / 2 ^ 52 := by
    norm_num at et1 ⊢; linarith only [et1]
  have hT1 : |R * R * B + A| ≤ 1 + 1 / 127 + 1 / 2 ^ 13 * (1 + 1 / 127) := by
    have k1 := abs_add_le (R * R * B) A
    have k2 := pm hRRb hpb
    linarith only [k1, k2, hpa]
  -- `P = fma(r4, pc, t1) ≈ R⁴·C + (R²·B + A)`
  obtain ⟨fP, eP, -⟩ := cpf_fmaA m fr4 fpc ft1 er4' hR4 epc hpc et1' (S := 102 / 100) (by
    norm_num at hT1 ⊢; linarith only [hT1]) (by norm_num)
  set P := fma64M m r4 pc t1
  set Sx := R * R * (R * R) * C + (R * R * B + A)
  have eP' : |val P - Sx| ≤ 32 / 10 / 2 ^ 52 := by norm_num at eP ⊢; linarith only [eP]
  have hSx : |Sx| ≤ 102 / 100 := by
    have k1 := abs_add_le (R * R * (R * R) * C) (R * R * B + A)
    have k2 := pm hR4 hpc
    have k3 : 1 / 2 ^ 13 * (1 / 2 ^ 13) * (1 + 1 / 127) + (1 + 1 / 127 + 1 / 2 ^ 13 * (1 + 1 / 127))
      ≤ (102 / 100 : ℝ) := by norm_num
    linarith only [k1, k2, k3, hT1]
  -- `s = fma(r2, P, r) ≈ R²·Sx + R`
  have er2r : |val r2 - R * R| ≤ |R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000 := by rw [hsq] at er2; exact er2
  have hRRa : |R * R| ≤ |R| * |R| := le_of_eq hsq
  have hS6 : (|R| * |R| + (|R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000)) * (102 / 100 + 32 / 10 / 2 ^ 52) +
      (|R| + 0) ≤ 101 / 100 * |R| + 1 / 2 ^ 995 := by
    have : |R| * |R| ≤ 1 / 127 * |R| := by linarith only [hsq1]
    nlinarith only [this, hR0]
  obtain ⟨fs, es, bs⟩ := cpf_fmaA m fr2 fP fr er2r hRRa eP' hSx (ex0 r)
    (S := 101 / 100 * |R| + 1 / 2 ^ 995) hS6 (by linarith only [hr])
  have hdef : cpSFM m W r = fma64M m r2 P r := rfl
  rw [hdef]
  refine ⟨fs, ?_, ?_⟩
  · have hpoly : cpPolyR c2 c3 c4 c5 c6 c7 R = R * R * Sx := by
      simp only [Sx, A, B, C, cpPolyR, v2, v3, v4, v5, v6, v7]; ring
    have hp := cpPoly_real hP h1 h2
    rw [hpoly] at hp
    have k := abs_sub_le (val (fma64M m r2 P r)) (R * R * Sx + R) (Real.log (1 + R))
    have k2 : |R * R * Sx + R - Real.log (1 + R)| = |R * R * Sx - (Real.log (1 + R) - R)| := by
      congr 1; ring
    rw [k2] at k
    have q1 : (|R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000) * (102 / 100 + 32 / 10 / 2 ^ 52) ≤
        2 / 127 * |R| / 2 ^ 52 + 1 / 2 ^ 999 := by
      have : |R| * |R| ≤ 1 / 127 * |R| := by linarith only [hsq1]
      nlinarith only [this, hR0]
    have q2 : |R| * |R| * (32 / 10 / 2 ^ 52) ≤ 4 / 127 * |R| / 2 ^ 52 := by
      have : |R| * |R| ≤ 1 / 127 * |R| := by linarith only [hsq1]
      nlinarith only [this, hR0]
    have es' := es
    linarith only [k, es', q1, q2, hp, hR0]
  · have es1 := abs_sub_abs_le_abs_sub (val (fma64M m r2 P r)) (R * R * Sx + R)
    have h3 : |R * R * Sx + R| ≤ |R| * |R| * (102 / 100) + |R| := by
      have := abs_add_le (R * R * Sx) R
      have := pm hRRa hSx
      linarith
    have q1 : (|R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000) * (102 / 100 + 32 / 10 / 2 ^ 52) ≤
        2 / 127 * |R| / 2 ^ 52 + 1 / 2 ^ 999 := by
      have : |R| * |R| ≤ 1 / 127 * |R| := by linarith only [hsq1]
      nlinarith only [this, hR0]
    have q2 : |R| * |R| * (32 / 10 / 2 ^ 52) ≤ 4 / 127 * |R| / 2 ^ 52 := by
      have : |R| * |R| ≤ 1 / 127 * |R| := by linarith only [hsq1]
      nlinarith only [this, hR0]
    linarith only [es1, es, h3, hsq1, q1, q2, hR0]

end Mathri.Asinh
