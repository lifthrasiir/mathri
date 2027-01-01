/-
The pairs of the binary64 modified Bessel functions for large arguments: `farV` is a pair for `W/σ`, `σ = √A`, where
`W ≈ κ·g(t)` is `√a·e^(∓a)·f(a)` as a polynomial in `t = 1/a` (`Mathri.Special.BesselI.Asy`). Three rows with the centers `k/64`
hold `κ·g`, and `rootP` divides by the root. `farRowOK` checks a row, `farV_spec` is what they give.
-/
module

public import Mathri.Special.BesselI.F64.Root
public import Mathri.Special.F64.TayRow
public import Mathri.Special.F64.LogCell
public import Mathri.Special.F64.ShiftIdx
public import Mathri.Erf.F64.Row.Fn
public import Mathri.Real.ChebBound
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Real.Cheb Mathri.Atan Mathri.Poly Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.F64.TayRow
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf hiding RowC rowOK

set_option exponentiation.threshold 2000

/-! ## The Taylor polynomial of a polynomial -/

/-- `Σ S_k·z^k/2^100`, as rationals. -/
def sQ (S : List ℤ) : List ℚ := S.map fun k : ℤ => (k : ℚ) / 2 ^ 100

theorem pv_sQ (z : ℝ) : ∀ S : List ℤ, pv (sQ S) z = ev S z / 2 ^ 100
  | [] => by simp [sQ, ev]
  | k :: S => by
    have ih := pv_sQ z S
    simp only [sQ, List.map_cons, pv_cons, ev] at ih ⊢
    rw [ih]; push_cast; ring

/-- The check of `C` against `κ·g` around `c`, `κ` within `δ` of `K`. -/
def polyTay (g : List ℚ) (K δ c : ℚ) (C : RowC) : Bool :=
  let G := pshift g c
  decide (|K * G.headD 0 - C.y / 2 ^ 120| + δ * |G.headD 0| ≤ 1 / 2 ^ 107) &&
    decide (pabs (psub (psmul K G.tail) (sQ C.S)) (C.b / 2 ^ C.s) + δ * pabs G.tail (C.b / 2 ^ C.s) ≤ 4 / 2 ^ 64) &&
    decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b)

theorem polyTay_spec {g : List ℚ} {K δ c : ℚ} {C : RowC} (h : polyTay g K δ c C = true) {κ : ℝ} (hκ : |κ - K| ≤ δ) :
    Tay (fun t => κ * pv g t) c C := by
  simp only [polyTay, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, b1⟩, b2⟩ := h
  have δ0 : (0 : ℝ) ≤ δ := (abs_nonneg _).trans hκ
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1' h2'
  have e : ∀ z : ℝ, pv g (c + z) = (((pshift g c).headD 0 : ℚ) : ℝ) + z * pv (pshift g c).tail z := fun z => by
    rw [← pv_pshift]
    cases pshift g c with
    | nil => simp
    | cons a l => simp [pv_cons]
  have e0 : pv g c = (((pshift g c).headD 0 : ℚ) : ℝ) := by have := e 0; rwa [add_zero, zero_mul, add_zero] at this
  constructor
  · show |κ * pv g c - C.y / 2 ^ 120| ≤ 1 / 2 ^ 107
    rw [e0]
    set G : ℝ := (((pshift g c).headD 0 : ℚ) : ℝ)
    have t := abs_add_le (K * G - C.y / 2 ^ 120) ((κ - K) * G)
    rw [show K * G - C.y / 2 ^ 120 + (κ - K) * G = κ * G - C.y / 2 ^ 120 by ring, abs_mul (κ - K)] at t
    have := mul_le_mul_of_nonneg_right hκ (abs_nonneg G)
    linarith only [t, this, h1']
  · intro z hz1 hz2
    have s0 : (0 : ℝ) < 2 ^ C.s := by positivity
    have hz : |z| ≤ ((C.b / 2 ^ C.s : ℚ) : ℝ) := by
      push_cast
      rw [abs_le]
      have b1' : ((C.u : ℝ) + C.v) ≤ C.b := by exact_mod_cast b1
      have b2' : ((C.v : ℝ) - C.u) ≤ C.b := by exact_mod_cast b2
      refine ⟨le_trans ?_ hz1, hz2.trans (div_le_div_of_nonneg_right b1' s0.le)⟩
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [b2']) s0.le
    show |κ * pv g (c + z) - κ * pv g c - z * (ev C.S z / 2 ^ 100)| ≤ |z| * (4 / 2 ^ 64)
    rw [e, e0, ← pv_sQ]
    set G := (pshift g c).tail
    have a1 := abs_pv_le hz (psub (psmul K G) (sQ C.S))
    have a2 := abs_pv_le hz G
    rw [pv_psub, pv_psmul] at a1
    rw [show κ * ((((pshift g c).headD 0 : ℚ) : ℝ) + z * pv G z) - κ * (((pshift g c).headD 0 : ℚ) : ℝ) - z * pv (sQ C.S) z =
      z * ((K * pv G z - pv (sQ C.S) z) + (κ - K) * pv G z) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg z)
    have t := abs_add_le (K * pv G z - pv (sQ C.S) z) ((κ - K) * pv G z)
    rw [abs_mul (κ - K)] at t
    have := mul_le_mul hκ a2 (abs_nonneg _) δ0
    linarith only [t, this, h2', a1]

/-! ## The rows -/

/-- The word of `1.5·2^46`: adding it brings `64·u`, rounded, to the low bits. -/
def wSh : ℕ := 0x42d8000000000000

/-- How much `κ·g` and the function may differ: `e` for the series, the rest for the argument. -/
def farD (g : List ℚ) (K δ e : ℚ) : ℚ := e + (K + δ) * plip g (1 / 30) / 2 ^ 57

/-- The check of the row `j + k`, with the center `k/64`. -/
def farRowOK (T : List (BitVec 64)) (j : ℕ) (g : List ℚ) (K δ e : ℚ) (k : ℕ) (C : RowC) : Bool :=
  let ws := rowW T (rowS (j + k)) (rowS (j + k))
  let wc := rwAt T (rowS (j + k)) 12
  let D := farD g K δ e
  TayRow.rowOK ws C && polyTay g K δ (k / 64) C && isFinW wc && decide (dq wc = k / 64) &&
    decide (((C.u : ℚ) - C.v) / 2 ^ C.s ≤ if k = 0 then 0 else -(1 / 128)) && decide (1 / 128 ≤ ((C.u : ℚ) + C.v) / 2 ^ C.s) &&
    decide (((C.E : ℚ) / 2 ^ 100 + D) * 2 ^ 62 ≤ 120 * (C.lo / 2 ^ 100 - D)) &&
    decide ((C.Lm : ℚ) / 2 ^ 256 * 2 ^ 9 ≤ C.lo / 2 ^ 100 - D) && decide (1 / 2 ^ 80 ≤ (C.lo : ℚ) / 2 ^ 100 - D) &&
    decide (|(C.y : ℚ)| / 2 ^ 120 + pabs (rowPoly ws) (C.b / 2 ^ C.s) + (1 / 2 ^ 107 + C.b / 2 ^ C.s * TayRow.errP C) + D ≤ 2 ^ 20)

/-- The three rows, from the row `j` on. -/
def FarOK (T : List (BitVec 64)) (j : ℕ) (g : List ℚ) (K δ e : ℚ) : Prop := ∀ k < 3, ∃ C, farRowOK T j g K δ e k C = true

/-- The kernel's low part and the size of the function. -/
theorem row_lo (f : Bool) {F : ℝ → ℝ} {c : ℝ} {ws : List ℕ} {C : RowC} (hF : Tay F c C) (hr : TayRow.rowOK ws C = true)
    {z : Binary64} (fz : Fin64 z) (hg : ∃ k : ℤ, val z * 2 ^ 112 = k) (i1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z)
    (i2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    |val (rowKerF f ws z z).2| ≤ C.Lm / 2 ^ 256 ∧ |F (c + val z)| ≤
      |(C.y : ℝ)| / 2 ^ 120 + (pabs (rowPoly ws) (C.b / 2 ^ C.s) : ℚ) + (1 / 2 ^ 107 + C.b / 2 ^ C.s * TayRow.errP C) := by
  simp only [TayRow.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hp, hk⟩, -⟩, -⟩ := hr
  have hs256 : C.s ≤ 256 := by
    simp only [TayRow.polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  obtain ⟨hl, hz, hz1, -, k3⟩ := TayRow.polyOK_spec hF hp i1 i2
  have g := LogRow.zAV_good hs256 fz hz hg
  have := (LogRow.kerW_close f rowCfg_ok (by norm_num) hl hk g g hz1).2.2.2
  rw [pow_zero, mul_one] at this
  refine ⟨this, ?_⟩
  have hP0 : (0 : ℝ) ≤ TayRow.errP C := by unfold TayRow.errP; push_cast; positivity
  have q1 := mul_le_mul_of_nonneg_right hz hP0
  have q2 := abs_pv_le (r := C.b / 2 ^ C.s) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  set V := F (c + val z)
  set p := pv (rowPoly ws) (val z)
  have t1 := abs_add_le ((V - C.y / 2 ^ 120 - p) + (C.y : ℝ) / 2 ^ 120) p
  have t2 := abs_add_le (V - C.y / 2 ^ 120 - p) ((C.y : ℝ) / 2 ^ 120)
  rw [show V - C.y / 2 ^ 120 - p + (C.y : ℝ) / 2 ^ 120 + p = V by ring] at t1
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t2
  linarith only [t1, t2, k3, q1, q2]

/-- `u - k/64` is exact and on the grid of the rows. -/
theorem far_z {u c : Binary64} {k : ℕ} (fu : Fin64 u) (fc : Fin64 c) (vc : val c = (k : ℝ) / 64)
    (h0 : val u = 0 ∨ 1 / 2 ^ 59 ≤ val u) (h1 : val u ≤ 1 / 30) (hd : |val u - k / 64| ≤ 1 / 2 ^ 7) :
    Fin64 (u - c) ∧ val (u - c) = val u - k / 64 ∧ ∃ m : ℤ, val (u - c) * 2 ^ 112 = m := by
  have u0 : 0 ≤ val u := by rcases h0 with h | h; exacts [h.ge, le_trans (by positivity) h]
  have key : Fin64 (u - c) ∧ val (u - c) = val u - k / 64 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · obtain ⟨f, v⟩ := sub_ok fu fc (by rw [vc, Nat.cast_zero, zero_div, sub_zero, abs_of_nonneg u0]; exact h1.trans (by norm_num))
      refine ⟨f, ?_⟩
      rw [v, vc, Nat.cast_zero, zero_div, sub_zero]; exact roundAt_of_onGrid (onGrid_val fu)
    · have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      obtain ⟨d1, d2⟩ := abs_le.1 hd
      obtain ⟨f, v⟩ := sub_sterb fu fc (by rw [vc]; norm_num at d2 ⊢; linarith only [d2, k1]) (by rw [vc]; norm_num at d1 ⊢; linarith only [d1, k1])
        (h1.trans (by norm_num))
      exact ⟨f, by rw [v, vc]⟩
  refine ⟨key.1, key.2, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, val u * 2 ^ 112 = m := by
    rcases h0 with h | h
    · exact ⟨0, by rw [h, zero_mul, Int.cast_zero]⟩
    · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fu) (-59) (by
        rw [abs_of_nonneg u0]; refine le_trans (le_of_eq ?_) h; norm_num)
      exact ⟨m * 2, by rw [hm]; push_cast; norm_num; ring⟩
  exact ⟨m - k * 2 ^ 106, by rw [key.2, sub_mul, hm]; push_cast; ring⟩

/-- **A row for `u ≈ t`.** -/
theorem farRow_spec (f : Bool) {T : List (BitVec 64)} {j : ℕ} {g : List ℚ} {K δ e : ℚ} (hT : FarOK T j g K δ e) {κ : ℝ} (hκ : |κ - K| ≤ δ)
    (κ0 : 0 < κ) {u : Binary64} (fu : Fin64 u) (h0 : val u = 0 ∨ 1 / 2 ^ 59 ≤ val u) (h1 : val u ≤ 1 / 30) {t W : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1 / 30) (hut : |val u - t| ≤ 1 / 2 ^ 57) (hW : |W - κ * pv g t| ≤ e) (W0 : 0 < W) :
    Pr (dirP f T (rowIdx wSh (BitVec.ofNat 32 j) u) u).1 (dirP f T (rowIdx wSh (BitVec.ofNat 32 j) u) u).2 W (120 / 2 ^ 62) (1 / 2 ^ 9) ∧ 1 / 2 ^ 80 ≤ W ∧ W ≤ 2 ^ 20 := by
  have u0 : 0 ≤ val u := by rcases h0 with h | h; exacts [h.ge, le_trans (by positivity) h]
  obtain ⟨k, -, hi, hd⟩ := idx_spec (n := 6) (w := wSh) (by norm_num) (by decide +kernel) (by decide) (by decide) j fu u0
    (h1.trans (by norm_num))
  have hk : k < 3 := by
    by_contra h
    have k3 : (3 : ℝ) ≤ k := by exact_mod_cast not_lt.1 h
    have := (abs_le.1 hd).1
    norm_num at this; linarith only [this, h1, k3]
  obtain ⟨C, hC⟩ := hT k hk
  have hi' : rowIdx wSh (BitVec.ofNat 32 j) u = rowS (j + k) := hi
  rw [hi']
  simp only [farRowOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hp⟩, hf⟩, hc⟩, i1⟩, i2⟩, n1⟩, n2⟩, n3⟩, n4⟩ := hC
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq hf)
  have hd' : |val u - k / 64| ≤ 1 / 2 ^ 7 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num]; exact hd
  obtain ⟨fz, vz, hg⟩ := far_z fu (c := SL.word (rwAt T (rowS (j + k)) 12)) fc (by rw [show val _ = _ from vc, hc]; push_cast; rfl) h0 h1 hd'
  have hF := polyTay_spec hp hκ
  have i1' := (Rat.cast_le (K := ℝ)).2 i1
  have i2' := (Rat.cast_le (K := ℝ)).2 i2
  push_cast at i1' i2'
  obtain ⟨d1, d2⟩ := abs_le.1 hd'
  have j1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val (u - SL.word (rwAt T (rowS (j + k)) 12)) := by
    refine i1'.trans ?_
    rw [vz]
    split_ifs with hk0
    · rw [hk0]; norm_num; exact u0
    · norm_num at d1 ⊢; linarith only [d1]
  have j2 : val (u - SL.word (rwAt T (rowS (j + k)) 12)) ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s := by
    refine le_trans ?_ i2'
    rw [vz]; norm_num at d2 ⊢; linarith only [d2]
  obtain ⟨f1, f2, e1, lo⟩ := TayRow.rowOK_spec f hF hr fz hg j1 j2
  obtain ⟨hl, hB⟩ := row_lo f hF hr fz hg j1 j2
  have ec : (((k : ℚ) / 64 : ℚ) : ℝ) + val (u - SL.word (rwAt T (rowS (j + k)) 12)) = val u := by rw [vz]; push_cast; ring
  rw [ec] at e1 lo hB
  -- the function
  have hκ2 : κ ≤ K + δ := by linarith only [(abs_le.1 hκ).2]
  have hD : |W - κ * pv g (val u)| ≤ farD g K δ e := by
    have a := abs_pv_sub_le (R := 1 / 30) (x := t) (y := val u) (by rw [abs_of_nonneg t0]; push_cast; exact t1)
      (by rw [abs_of_nonneg u0]; push_cast; exact h1) g
    have p0 : (0 : ℝ) ≤ plip g (1 / 30) := by exact_mod_cast plip_nonneg (by norm_num) g
    have b : |κ * (pv g t - pv g (val u))| ≤ (K + δ) * (plip g (1 / 30) * (1 / 2 ^ 57)) := by
      rw [abs_mul, abs_of_pos κ0]
      rw [abs_sub_comm t] at a
      exact mul_le_mul hκ2 (a.trans (mul_le_mul_of_nonneg_left hut p0)) (abs_nonneg _) (κ0.le.trans hκ2)
    have c := abs_add_le (W - κ * pv g t) (κ * (pv g t - pv g (val u)))
    rw [show W - κ * pv g t + κ * (pv g t - pv g (val u)) = W - κ * pv g (val u) by ring] at c
    unfold farD; push_cast
    linarith only [c, b, hW]
  have n1' := (Rat.cast_le (K := ℝ)).2 n1
  have n2' := (Rat.cast_le (K := ℝ)).2 n2
  have n3' := (Rat.cast_le (K := ℝ)).2 n3
  have n4' := (Rat.cast_le (K := ℝ)).2 n4
  push_cast at n1' n2' n3' n4'
  set D : ℝ := ((farD g K δ e : ℚ) : ℝ)
  set P := κ * pv g (val u)
  have hW1 : (C.lo : ℝ) / 2 ^ 100 - D ≤ W := by
    have a := abs_sub_abs_le_abs_sub P W
    rw [abs_sub_comm P, abs_of_pos W0] at a
    linarith only [a, lo, hD]
  have hW2 : W ≤ 2 ^ 20 := by
    have a := abs_le_of_sub hD
    rw [abs_of_pos W0] at a; linarith only [a, hB, n4']
  refine ⟨⟨f1, f2, ?_, ?_⟩, n3'.trans hW1, hW2⟩
  · have a := abs_sub_le (val (dirP f T (rowS (j + k)) u).1 + val (dirP f T (rowS (j + k)) u).2) P W
    rw [abs_sub_comm P] at a
    refine a.trans ((add_le_add e1 hD).trans ?_)
    refine le_of_mul_le_mul_right (n1'.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 62)
    have := mul_le_mul_of_nonneg_left hW1 (by norm_num : (0 : ℝ) ≤ 120)
    refine this.trans (le_of_eq ?_)
    field_simp
  · refine hl.trans ?_
    linarith only [n2', hW1]

/-! ## The program -/

/-- The pair for `W/√A` at `t`: `ra = 1/A`, `u` near `t`, the rows from `j` on. -/
def farV (b : Bool) (T : List (BitVec 64)) (j : ℕ) (A ra u : Binary64) : Binary64 × Binary64 :=
  let P := dirP b T (rowIdx wSh (BitVec.ofNat 32 j) u) u
  rootP b A (ExecFloat.Binary.sqrt A) (ExecFloat.Binary.sqrt A * ra) P.1 P.2

/-- **What it gives.** -/
theorem farV_spec (f : Bool) {T : List (BitVec 64)} {j : ℕ} {g : List ℚ} {K δ e : ℚ} (hT : FarOK T j g K δ e) {κ : ℝ} (hκ : |κ - K| ≤ δ)
    (κ0 : 0 < κ) {A ra u : Binary64} (fA : Fin64 A) (hA : 1 ≤ val A) (hA' : val A ≤ 2 ^ 540) (fr : Fin64 ra)
    (vr : val ra = Model.roundAt fmt (1 / val A)) (fu : Fin64 u) (h0 : val u = 0 ∨ 1 / 2 ^ 59 ≤ val u) (h1 : val u ≤ 1 / 30)
    {t W : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 30) (hut : |val u - t| ≤ 1 / 2 ^ 57) (hW : |W - κ * pv g t| ≤ e) (W0 : 0 < W) :
    Pr (farV f T j A ra u).1 (farV f T j A ra u).2 (W / √(val A)) (140 / 2 ^ 62) (1 / 2 ^ 9 + 1 / 2 ^ 44) ∧ 1 / 2 ^ 80 ≤ W ∧ W ≤ 2 ^ 20 := by
  obtain ⟨hP, w0, w1⟩ := farRow_spec f hT hκ κ0 fu h0 h1 t0 t1 hut hW W0
  refine ⟨?_, w0, w1⟩
  set σ := √(val A) with hσ
  have A0 : 0 ≤ val A := by linarith only [hA]
  have σσ : val A = σ * σ := (Real.mul_self_sqrt A0).symm
  have σ1 : 1 ≤ σ := Real.one_le_sqrt.2 hA
  have σ2 : σ ≤ 2 ^ 270 := by
    rw [hσ, Real.sqrt_le_left (by positivity)]; exact hA'.trans (le_of_eq (by rw [← pow_mul]))
  have σ0 : 0 < σ := by linarith only [σ1]
  have fs := sqrt_fin fA A0
  have es := rerr σ
  rw [← sqrt_val fA A0, abs_of_pos σ0] at es
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have tn1 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have tn2 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * (1 / σ) * (1 / σ) := by
    have a : (1 : ℝ) / 2 ^ 270 ≤ 1 / σ := one_div_le_one_div_of_le σ0 σ2
    have b := mul_le_mul a a (by positivity) (by positivity)
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    refine le_trans (by norm_num) (c.trans (le_of_eq (by ring)))
  set s := ExecFloat.Binary.sqrt A
  -- the reciprocal root
  have er := rerr (1 / val A)
  rw [← vr, abs_of_pos (by positivity : 0 < 1 / val A), σσ, show 1 / (σ * σ) = 1 / σ * (1 / σ) by field_simp] at er
  set i := 1 / σ with hi
  have i0 : 0 < i := by positivity
  have i1 : i ≤ 1 := by rw [hi, div_le_one σ0]; exact σ1
  have si : σ * i = 1 := by rw [hi]; field_simp
  have es' : |val s - σ| ≤ σ * (33 / 32 / 2 ^ 53) := by
    norm_num at es tn tn1 ⊢; linarith only [es, tn, tn1, σ1]
  have er' : |val ra - i * i| ≤ i * i * (33 / 32 / 2 ^ 53) := by
    norm_num at er tn tn2 ⊢; linarith only [er, tn, tn2, mul_pos i0 i0]
  have hprod : |val s * val ra - i| ≤ i * (34 / 16 / 2 ^ 53) := by
    have a1 : |(val s - σ) * val ra| ≤ σ * (33 / 32 / 2 ^ 53) * (i * i * (65 / 64)) := by
      rw [abs_mul]
      have := abs_le_of_sub er'
      rw [abs_of_pos (mul_pos i0 i0)] at this
      refine mul_le_mul es' ?_ (abs_nonneg _) (by positivity)
      norm_num at this ⊢; linarith only [this, mul_pos i0 i0]
    have a2 : |σ * (val ra - i * i)| ≤ σ * (i * i * (33 / 32 / 2 ^ 53)) := by
      rw [abs_mul, abs_of_pos σ0]; exact mul_le_mul_of_nonneg_left er' σ0.le
    have a3 := abs_add_le ((val s - σ) * val ra) (σ * (val ra - i * i))
    rw [show (val s - σ) * val ra + σ * (val ra - i * i) = val s * val ra - σ * i * i by ring, si, one_mul] at a3
    rw [show σ * (33 / 32 / 2 ^ 53) * (i * i * (65 / 64)) = σ * i * i * (33 / 32 / 2 ^ 53 * (65 / 64)) by ring, si, one_mul] at a1
    rw [show σ * (i * i * (33 / 32 / 2 ^ 53)) = σ * i * i * (33 / 32 / 2 ^ 53) by ring, si, one_mul] at a2
    norm_num at a1 a2 a3 ⊢; linarith only [a1, a2, a3, i0]
  have pb : |val s * val ra| ≤ 2 := by
    have := abs_le_of_sub hprod; rw [abs_of_pos i0] at this
    norm_num at this ⊢; linarith only [this, i1]
  obtain ⟨fm, -, em⟩ := op_mul fs fr (pb.trans (le_self_pow₀ (by norm_num) (by norm_num)))
  have hr : |val (s * ra) - i| ≤ (4 / 2 ^ 53) / σ := by
    have a1 := abs_add_le (val (s * ra) - val s * val ra) (val s * val ra - i)
    rw [sub_add_sub_cancel] at a1
    have a2 := abs_le_of_sub hprod
    rw [abs_of_pos i0] at a2
    have a3 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 100 * i := by
      refine tn2.trans ?_
      have := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100 * i); linarith only [this]
    rw [show 4 / 2 ^ 53 / σ = 4 / 2 ^ 53 * i by rw [hi]; ring]
    norm_num at a1 a2 a3 em tn hprod ⊢; linarith only [a1, a2, a3, em, tn, hprod, i0]
  have R := rootP_spec f hP fA fs fm σ1 σ2 σσ (le_trans (by norm_num) w0) w1 (by norm_num) (by norm_num) (by norm_num)
    (ρ := 4 / 2 ^ 53) (by norm_num) (es'.trans (by norm_num; linarith only [σ0])) hr
  refine ⟨R.fp, R.fq, R.err.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)), R.lo⟩

end Mathri.Special.BesselI.F64
