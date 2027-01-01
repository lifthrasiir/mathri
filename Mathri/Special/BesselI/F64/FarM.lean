/-
The pairs of the binary64 modified Bessel functions for large arguments in any rounding mode, with FMA: `farVM`, as `farV`. Adding
a large constant would round the index of the row in the mode, so the row comes from comparisons of `u`'s word (`farIx`).
-/
module

public import Mathri.Special.BesselI.F64.Far
public import Mathri.Special.BesselI.F64.RowM
public import Mathri.Special.BesselI.F64.PairM
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Real.Cheb Mathri.Atan Mathri.Poly Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.F64.TayRow
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf hiding RowC rowOK

set_option exponentiation.threshold 2000

/-- The words of `1/128`, `3/128`, `5/128`. -/
def wF1 : BitVec 64 := 0x3f80000000000000#64
def wF3 : BitVec 64 := 0x3f98000000000000#64
def wF5 : BitVec 64 := 0x3fa4000000000000#64

/-- The start of the row of `u`, whose center `k/64` is nearest. -/
def farIx (j : ℕ) (u : Binary64) : BitVec 32 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u)).toNat < wF1.toNat then rowS j
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u)).toNat < wF3.toNat then rowS (j + 1) else rowS (j + 2)

/-- The ends of the row `k`. -/
def farW : ℕ → ℕ
  | 0 => 0
  | 1 => wF1.toNat
  | 2 => wF3.toNat
  | _ => wF5.toNat

/-- The rounding errors of the three rows in any mode. -/
def farMOK (T : List (BitVec 64)) (j : ℕ) : Bool :=
  (List.range 3).all fun k => rowMOK (rowW T (rowS (j + k)) (rowS (j + k))) (rwAt T (rowS (j + k)) 12) (farW k) (farW (k + 1)) 0

private theorem farW_dq : ∀ k < 3, dq (farW k) = (if k = 0 then 0 else (k : ℚ) / 64 - 1 / 128) ∧ dq (farW (k + 1)) = (k : ℚ) / 64 + 1 / 128 := by
  decide +kernel

private theorem eF1 : wordAbs wF1.toNat = 1 / 128 := by unfold wordAbs wF1; norm_num
private theorem eF3 : wordAbs wF3.toNat = 3 / 128 := by unfold wordAbs wF3; norm_num

/-- The row. -/
private theorem ix_ok (j : ℕ) {u : Binary64} (fu : Fin64 u) (u0 : 0 ≤ val u) (uz : val u = 0 → ExecFloat.Binary.toNatBits u % 2 ^ 63 = 0)
    (us : ExecFloat.Binary.toNatBits u < 2 ^ 63) (u1 : val u ≤ 1 / 30) :
    ∃ k < 3, farIx j u = rowS (j + k) ∧ |val u - k / 64| ≤ 1 / 2 ^ 7 := by
  have hm : ExecFloat.Binary.toNatBits u % 2 ^ 63 = ExecFloat.Binary.toNatBits u := Nat.mod_eq_of_lt us
  have hn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits u)).toNat = ExecFloat.Binary.toNatBits u % 2 ^ 63 := by
    rw [BitVec.toNat_ofNat, hm, Nat.mod_eq_of_lt (by omega)]
  have c1 := word_cmp fu (c := wF1.toNat) (by decide)
  have c3 := word_cmp fu (c := wF3.toNat) (by decide)
  have d1 := word_ge fu (c := wF1.toNat) (by decide)
  have d3 := word_ge fu (c := wF3.toNat) (by decide)
  rw [eF1, abs_of_nonneg u0] at c1 d1
  rw [eF3, abs_of_nonneg u0] at c3 d3
  unfold farIx
  rw [hn]
  by_cases h1 : ExecFloat.Binary.toNatBits u % 2 ^ 63 < wF1.toNat
  · refine ⟨0, by norm_num, by rw [ite_eq_left h1, Nat.add_zero], ?_⟩
    have := c1.1 h1
    rw [Nat.cast_zero, zero_div, sub_zero, abs_of_nonneg u0]; norm_num; linarith only [this]
  rw [ite_eq_right h1]
  by_cases h3 : ExecFloat.Binary.toNatBits u % 2 ^ 63 < wF3.toNat
  · refine ⟨1, by norm_num, by rw [ite_eq_left h3], ?_⟩
    have a := c3.1 h3
    have b := d1 h1
    rw [abs_le]; norm_num; constructor <;> linarith only [a, b]
  · refine ⟨2, by norm_num, by rw [ite_eq_right h3], ?_⟩
    have b := d3 h3
    rw [abs_le]; norm_num; constructor <;> linarith only [u1, b]

/-- **A row for `u ≈ t` in any mode.** -/
theorem farRowM_spec (m : Mode) {T : List (BitVec 64)} {j : ℕ} {g : List ℚ} {K δ e : ℚ} (hT : FarOK T j g K δ e) (hM : farMOK T j = true) {κ : ℝ}
    (hκ : |κ - K| ≤ δ) (κ0 : 0 < κ) {u : Binary64} (fu : Fin64 u) (us : ExecFloat.Binary.toNatBits u < 2 ^ 63)
    (h0 : val u = 0 ∨ 1 / 2 ^ 59 ≤ val u) (h1 : val u ≤ 1 / 30) {t W : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1 / 30) (hut : |val u - t| ≤ 67 / 64 / 2 ^ 57) (hW : |W - κ * pv g t| ≤ e) (W0 : 0 < W) :
    Pr (dirPM m T (farIx j u) u).1 (dirPM m T (farIx j u) u).2 W (146 / 2 ^ 62) (1 / 2 ^ 8) ∧ 1 / 2 ^ 81 ≤ W ∧ W ≤ 33 / 32 * 2 ^ 20 := by
  have u0 : 0 ≤ val u := by rcases h0 with h | h; exacts [h.ge, le_trans (by positivity) h]
  obtain ⟨k, hk, hi, hd'⟩ := ix_ok j fu u0 (fun h => by have := sp64_zero fu h; omega) us h1
  obtain ⟨C, hC⟩ := hT k hk
  rw [hi]
  have hMk : rowMOK (rowW T (rowS (j + k)) (rowS (j + k))) (rwAt T (rowS (j + k)) 12) (farW k) (farW (k + 1)) 0 = true := by
    simp only [farMOK, List.all_eq_true, List.mem_range] at hM; exact hM k hk
  obtain ⟨w0, w1⟩ := farW_dq k hk
  simp only [farRowOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hp⟩, hf⟩, hc⟩, i1⟩, i2⟩, n1⟩, n2⟩, n3⟩, n4⟩ := hC
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq hf)
  have vc' : val (SL.word (rwAt T (rowS (j + k)) 12)) = (k : ℝ) / 64 := by rw [show val _ = _ from vc, hc]; push_cast; rfl
  obtain ⟨fz', vz', hg'⟩ := far_z fu (c := SL.word (rwAt T (rowS (j + k)) 12)) fc vc' h0 h1 hd'
  obtain ⟨fz, vz⟩ := subM_exact m fu fc (by
    rw [vc']; refine hd'.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (1023 : ℤ)))) (by
    rw [vc', ← vz']; exact onGrid_val fz')
  rw [vc'] at vz
  unfold dirPM
  set z := ExecFloat.Binary.sub u (SL.word (rwAt T (rowS (j + k)) 12)) m
  have hg : ∃ n : ℤ, val z * 2 ^ 112 = n := by rw [vz, ← vz']; exact hg'
  have hF := polyTay_spec hp hκ
  have i1' := (Rat.cast_le (K := ℝ)).2 i1
  have i2' := (Rat.cast_le (K := ℝ)).2 i2
  push_cast at i1' i2'
  obtain ⟨d1, d2⟩ := abs_le.1 hd'
  have j0 : (if k = 0 then 0 else -(1 / 128) : ℝ) ≤ val z := by
    rw [vz]
    split_ifs with hk0
    · rw [hk0]; norm_num; exact u0
    · norm_num at d1 ⊢; linarith only [d1]
  have j1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z := by
    refine i1'.trans ?_
    split_ifs at j0 ⊢ <;> push_cast <;> linarith only [j0]
  have j2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s := by
    refine le_trans ?_ i2'
    rw [vz]; norm_num at d2 ⊢; linarith only [d2]
  have lo := (TayRow.rowOK_spec true hF hr fz hg j1 j2).2.2.2
  have hB := (row_lo true hF hr fz hg j1 j2).2
  simp only [TayRow.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hpo, -⟩, hE⟩, -⟩ := hr
  obtain ⟨hl, hz, hz1, k1, -⟩ := TayRow.polyOK_spec hF hpo j1 j2
  simp only [TayRow.polyOK, Bool.and_eq_true, decide_eq_true_eq] at hpo
  obtain ⟨⟨⟨⟨⟨⟨hrt, -⟩, f0⟩, f1⟩, -⟩, -⟩, -⟩ := hpo
  have hfin : rowFin (rowW T (rowS (j + k)) (rowS (j + k))) = true := by
    simp only [rowTayOK, Bool.and_eq_true] at hrt; exact hrt.1.1
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hP0 : (0 : ℝ) ≤ TayRow.errP C := by unfold TayRow.errP; push_cast; positivity
  have q1 := mul_le_mul_of_nonneg_right hz hP0
  have e0 : (0 : ℝ) ≤ (C.Er : ℝ) / 2 ^ 256 := by positivity
  have e1 := k1.trans (by linarith only [q1, hE', e0] : _ ≤ (C.E : ℝ) / 2 ^ 100)
  have ec : (((k : ℚ) / 64 : ℚ) : ℝ) + val z = val u := by rw [vz]; push_cast; ring
  rw [ec] at e1 lo hB
  -- the function
  have hκ2 : κ ≤ K + δ := by linarith only [(abs_le.1 hκ).2]
  have p0 : (0 : ℝ) ≤ plip g (1 / 30) := by exact_mod_cast plip_nonneg (by norm_num) g
  have he : (0 : ℝ) ≤ e := (abs_nonneg _).trans hW
  have hD : |W - κ * pv g (val u)| ≤ 67 / 64 * farD g K δ e := by
    have a := abs_pv_sub_le (R := 1 / 30) (x := t) (y := val u) (by rw [abs_of_nonneg t0]; push_cast; exact t1)
      (by rw [abs_of_nonneg u0]; push_cast; exact h1) g
    have b : |κ * (pv g t - pv g (val u))| ≤ (K + δ) * (plip g (1 / 30) * (67 / 64 / 2 ^ 57)) := by
      rw [abs_mul, abs_of_pos κ0]
      rw [abs_sub_comm t] at a
      exact mul_le_mul hκ2 (a.trans (mul_le_mul_of_nonneg_left hut p0)) (abs_nonneg _) (κ0.le.trans hκ2)
    have c := abs_add_le (W - κ * pv g t) (κ * (pv g t - pv g (val u)))
    rw [show W - κ * pv g t + κ * (pv g t - pv g (val u)) = W - κ * pv g (val u) by ring] at c
    unfold farD; push_cast
    linarith only [c, b, hW, he]
  have n1' := (Rat.cast_le (K := ℝ)).2 n1
  have n3' := (Rat.cast_le (K := ℝ)).2 n3
  have n4' := (Rat.cast_le (K := ℝ)).2 n4
  push_cast at n1' n3' n4'
  have D0 : (0 : ℝ) ≤ farD g K δ e := by
    unfold farD; push_cast
    have := mul_nonneg (κ0.le.trans hκ2) p0
    positivity
  set D : ℝ := ((farD g K δ e : ℚ) : ℝ)
  set P := κ * pv g (val u) with hP
  have E0 : (0 : ℝ) ≤ (C.E : ℝ) / 2 ^ 100 := by positivity
  set L := (C.lo : ℝ) / 2 ^ 100 - D with hL
  have L0 : 0 < L := lt_of_lt_of_le (by positivity) n3'
  have DL : D ≤ 120 / 2 ^ 62 * L := by
    have := mul_nonneg E0 (by positivity : (0 : ℝ) ≤ 2 ^ 62)
    norm_num at n1' this ⊢; linarith only [n1', this, D0]
  have hW1 : 99 / 100 * L ≤ W := by
    have a := abs_sub_abs_le_abs_sub P W
    rw [abs_sub_comm P, abs_of_pos W0] at a
    norm_num at DL; linarith only [a, lo, hD, DL, hL, L0]
  have hW2 : W ≤ 33 / 32 * 2 ^ 20 := by
    have a := abs_le_of_sub hD
    rw [abs_of_pos W0] at a
    have b := (abs_nonneg _).trans hB
    linarith only [DL, L0, hW1, W0, D0, a, hB, n4', b]
  have DW : 67 / 64 * D ≤ 128 / 2 ^ 62 * W := by linarith only [DL, hW1, L0]
  have P0 : 0 < P := by linarith only [(abs_le.1 hD).2, DW, W0]
  rw [abs_of_pos P0] at lo
  have e2 : (C.E : ℝ) / 2 ^ 100 ≤ 120 / 2 ^ 62 * P := by
    have a : L ≤ P := by linarith only [hL, lo, D0]
    have b := mul_nonneg D0 (by positivity : (0 : ℝ) ≤ 2 ^ 62)
    linarith only [n1', a, b]
  obtain ⟨r1, r2, r3, r4⟩ := rowMOK_spec m hMk hl hfin f0 f1 fz hg
    (by rw [w1, hc, vz]; push_cast; norm_num at d2 ⊢; linarith only [d2])
    (by
      rw [w0, hc]
      split_ifs at j0 ⊢ with hk0
      · rw [hk0]; push_cast; norm_num; linarith only [j0]
      · push_cast; norm_num at j0 ⊢; linarith only [j0]) P0 (ε := C.E / 2 ^ 100 / P)
    (by rw [div_le_iff₀ P0]; norm_num at e2 ⊢; linarith only [e2, P0]) (by rw [div_mul_cancel₀ _ P0.ne']; exact e1)
  have PW := abs_le.1 hD
  refine ⟨⟨r1, r2, ?_, ?_⟩, ?_, hW2⟩
  · have a := abs_sub_le (val (rowKerM m (rowW T (rowS (j + k)) (rowS (j + k))) z).1 + val (rowKerM m (rowW T (rowS (j + k)) (rowS (j + k))) z).2) P W
    rw [abs_sub_comm P] at a
    have b : (C.E : ℝ) / 2 ^ 100 + D ≤ 120 / 2 ^ 62 * L := by linarith only [n1']
    rw [add_mul, div_mul_cancel₀ _ P0.ne'] at r3
    linarith only [a, b, r3, hD, D0, hW1, PW.1, DW, W0]
  · linarith only [r4, PW.1, DW, W0]
  · linarith only [hW1, n3']

/-! ## The program -/

/-- `farV` in the mode `m`, with FMA. -/
def farVM (m : Mode) (T : List (BitVec 64)) (j : ℕ) (A ra u : Binary64) : Binary64 × Binary64 :=
  let P := dirPM m T (farIx j u) u
  rootPM m A (ExecFloat.Binary.sqrt A m) (ExecFloat.Binary.mul (ExecFloat.Binary.sqrt A m) ra m) P.1 P.2

private theorem root_real {σ s r R : ℝ} (σ1 : 1 ≤ σ) (σ2 : σ ≤ 2 ^ 270) (es : |s - σ| ≤ |σ| / 2 ^ 52 + 1 / 2 ^ 1000)
    (er : |r - 1 / (σ * σ)| ≤ |1 / (σ * σ)| / 2 ^ 52 + 1 / 2 ^ 1000) (em : |R - s * r| ≤ |s * r| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |s - σ| ≤ σ / 2 ^ 51 ∧ |R - 1 / σ| ≤ 4 / 2 ^ 52 / σ := by
  have σ0 : 0 < σ := by linarith only [σ1]
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have tn2 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * (1 / σ) * (1 / σ) := by
    have a : (1 : ℝ) / 2 ^ 270 ≤ 1 / σ := one_div_le_one_div_of_le σ0 σ2
    have b := mul_le_mul a a (by positivity) (by positivity)
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    refine le_trans (by norm_num) (c.trans (le_of_eq (by ring)))
  rw [abs_of_pos σ0] at es
  rw [abs_of_pos (by positivity : 0 < 1 / (σ * σ)), show 1 / (σ * σ) = 1 / σ * (1 / σ) by field_simp] at er
  set i := 1 / σ with hi
  have i0 : 0 < i := by positivity
  have i1 : i ≤ 1 := by rw [hi, div_le_one σ0]; exact σ1
  have si : σ * i = 1 := by rw [hi]; field_simp
  have ii := mul_pos i0 i0
  have ii1 : i * i ≤ i := by have := mul_le_mul_of_nonneg_left i1 i0.le; linarith only [this]
  have tn1 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * (i * i) := by linarith only [tn2]
  have es' : |s - σ| ≤ σ * (33 / 32 / 2 ^ 52) := by linarith only [es, tn, tn1, ii1, i1, σ1]
  have er' : |r - i * i| ≤ i * i * (33 / 32 / 2 ^ 52) := by linarith only [er, tn, tn1, ii]
  have hprod : |s * r - i| ≤ i * (34 / 16 / 2 ^ 52) := by
    have a1 : |(s - σ) * r| ≤ σ * (33 / 32 / 2 ^ 52) * (i * i * (65 / 64)) := by
      rw [abs_mul]
      have := abs_le_of_sub er'
      rw [abs_of_pos ii] at this
      exact mul_le_mul es' (by linarith only [this, ii]) (abs_nonneg _) (by positivity)
    have a2 : |σ * (r - i * i)| ≤ σ * (i * i * (33 / 32 / 2 ^ 52)) := by
      rw [abs_mul, abs_of_pos σ0]; exact mul_le_mul_of_nonneg_left er' σ0.le
    have a3 := abs_add_le ((s - σ) * r) (σ * (r - i * i))
    rw [show (s - σ) * r + σ * (r - i * i) = s * r - σ * i * i by ring, si, one_mul] at a3
    rw [show σ * (33 / 32 / 2 ^ 52) * (i * i * (65 / 64)) = σ * i * i * (33 / 32 / 2 ^ 52 * (65 / 64)) by ring, si, one_mul] at a1
    rw [show σ * (i * i * (33 / 32 / 2 ^ 52)) = σ * i * i * (33 / 32 / 2 ^ 52) by ring, si, one_mul] at a2
    linarith only [a1, a2, a3, i0]
  refine ⟨es'.trans (by linarith only [σ0]), ?_⟩
  have a1 := abs_add_le (R - s * r) (s * r - i)
  rw [sub_add_sub_cancel] at a1
  have a2 := abs_le_of_sub hprod
  rw [abs_of_pos i0] at a2
  rw [show 4 / 2 ^ 52 / σ = 4 / 2 ^ 52 * i by rw [hi]; ring]
  linarith only [a1, a2, em, tn, tn1, ii1, hprod, i0]

private theorem weakM {x y : ℝ} (h : |x - y| ≤ 2 * u * |y| + 2 * η) : |x - y| ≤ |y| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  rw [hu] at h; linarith only [h, hη]

/-- **What it gives.** -/
theorem farVM_spec (m : Mode) {T : List (BitVec 64)} {j : ℕ} {g : List ℚ} {K δ e : ℚ} (hT : FarOK T j g K δ e) (hM : farMOK T j = true) {κ : ℝ}
    (hκ : |κ - K| ≤ δ) (κ0 : 0 < κ) {A ra u : Binary64} (fA : Fin64 A) (hA : 1 ≤ val A) (hA' : val A ≤ 2 ^ 540) (fr : Fin64 ra)
    (er : |val ra - 1 / val A| ≤ |1 / val A| / 2 ^ 52 + 1 / 2 ^ 1000) (fu : Fin64 u) (us : ExecFloat.Binary.toNatBits u < 2 ^ 63)
    (h0 : val u = 0 ∨ 1 / 2 ^ 59 ≤ val u) (h1 : val u ≤ 1 / 30)
    {t W : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 30) (hut : |val u - t| ≤ 67 / 64 / 2 ^ 57) (hW : |W - κ * pv g t| ≤ e) (W0 : 0 < W) :
    Pr (farVM m T j A ra u).1 (farVM m T j A ra u).2 (W / √(val A)) (180 / 2 ^ 62) (1 / 2 ^ 8 + 1 / 2 ^ 43) ∧ 1 / 2 ^ 81 ≤ W ∧
      W ≤ 33 / 32 * 2 ^ 20 := by
  obtain ⟨hP, w0, w1⟩ := farRowM_spec m hT hM hκ κ0 fu us h0 h1 t0 t1 hut hW W0
  refine ⟨?_, w0, w1⟩
  set σ := √(val A) with hσ
  have A0 : 0 ≤ val A := by linarith only [hA]
  have σσ : val A = σ * σ := (Real.mul_self_sqrt A0).symm
  have σ1 : 1 ≤ σ := Real.one_le_sqrt.2 hA
  have σ2 : σ ≤ 2 ^ 270 := by
    rw [hσ, Real.sqrt_le_left (by positivity)]; exact hA'.trans (le_of_eq (by rw [← pow_mul]))
  obtain ⟨fs, es⟩ := sqrtM_err (m := m) fA A0
  have es := weakM es
  rw [σσ] at er
  unfold farVM
  dsimp only
  set s := ExecFloat.Binary.sqrt A m
  have i1 : 1 / (σ * σ) ≤ 1 := by
    rw [div_le_one (by positivity)]; rw [← one_mul (1 : ℝ)]; exact mul_le_mul σ1 σ1 (by norm_num) (by linarith only [σ1])
  obtain ⟨fm, em⟩ := opM_mul m fs fr (by
    have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have a := abs_le_of_sub es
    have b := abs_le_of_sub er
    rw [abs_of_pos (by linarith only [σ1] : 0 < σ)] at a
    rw [abs_of_pos (by positivity : 0 < 1 / (σ * σ))] at b
    rw [abs_mul]
    refine (mul_le_mul (show _ ≤ (2 : ℝ) ^ 270 * 4 by linarith only [a, σ2, tn, σ1]) (show _ ≤ (4 : ℝ) by linarith only [b, i1, tn]) (abs_nonneg _)
      (by positivity)).trans (by norm_num))
  obtain ⟨k1, k2⟩ := root_real σ1 σ2 es er em
  have R := rootPM_spec m hP fA fs fm σ1 σ2 σσ (le_trans (by norm_num) w0) w1 (by norm_num) (by norm_num) (by norm_num) (ρ := 4 / 2 ^ 52)
    (by norm_num) k1 k2
  have : 0 ≤ W / σ := by positivity
  exact ⟨R.fp, R.fq, R.err.trans (mul_le_mul_of_nonneg_right (by norm_num) this), R.lo⟩

end Mathri.Special.BesselI.F64
