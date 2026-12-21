/-
The cells of the fast path of the binary64 `erfc_cr` against `erfcx`: the cells of `erfc_p0`
(`Mathri.Erfc.XCell64`, `P(z) = c0 + c1·z + z²·Q(z)` by `Mathri.F64.hddM`, the Taylor check
`XCell64.tay`) of any degree, with the bound `ET` of each cell instead of `2^-57` relative
(`XCell64.okF_spec`): `|Ph + Pl - erfcx(c + z)| ≤ ET`, `lo ≤ erfcx(c + z)`, `|Pl| ≤ Ph/512` and
`2^-8 ≤ Ph ≤ 1`, `Ph + Pl ≤ 1`.
-/
module

public import Mathri.Erfc.F64.XCell

@[expose] public section

namespace Mathri.Erfc

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv tailM tailBr tailEr tailM_spec hddM_headSpec
  hi27_self TailSpec HeadSpec)
open Mathri.Exp10m1 (hornerR)

set_option exponentiation.threshold 2000

/-- The checks of a cell of the fast path: those of `XCell64.ok` but for the degree (at least one
coefficient past `c1l`) and the relative bound. -/
def XCell64.okF (e : XCell64) : Bool :=
  decide (5 ≤ e.ws.length) && isFinW e.c && e.ws.all isFinW && decide (e.w 2 < 2 ^ 64) &&
    decide (e.w 2 % 2 ^ 27 = 0) && e.qs.all (fun q => decide (|q| ≤ 8)) &&
    decide (|dq (e.w 0)| ≤ 4) && decide (|dq (e.w 1)| ≤ 1) && decide (|dq (e.w 2)| ≤ 4) &&
    decide (|dq (e.w 3)| ≤ 1) && decide (e.Br ≤ 4) && decide (1 / 2 ^ 400 ≤ |dq (e.w 2)|) &&
    decide (e.R * |dq (e.w 2)| ≤ |dq (e.w 0)|) && decide (1 / 2 ^ 1000 ≤ |dq (e.w 0)|) &&
    decide (0 ≤ e.R) && decide (e.R ≤ 1 / 2) && decide (0 < e.N) && decide (0 < e.m) &&
    decide (e.R < dq e.c) &&
    decide (1 / 2 ^ 8 + e.ET + 513 * e.L ≤ e.lo) && decide (e.hi + e.ET + e.L ≤ 1)

/-- The Ziv bound `zE` of a cell (whose `lo` is at least `2^-6`): past the cell's relative error
`ET/lo` (at most `2^-40`), `2^-62` for the rest of the fast path and `2^-64` for the roundings of
the test, a factor `1 + 2^-11` for `V ≤ H·(1 + 2^-11)` and `1 - 2^-50` for the rounding of
`H·zE`. -/
def cfZivOK (e : XCell64) (z : ℕ) : Bool :=
  isFinW z && decide (0 ≤ dq z) && decide (dq z ≤ 1) && decide (1 / 2 ^ 6 ≤ e.lo) &&
    decide (e.ET ≤ e.lo / 2 ^ 40) &&
    decide ((e.ET / e.lo + 5 / 2 ^ 64) * (1 + 1 / 2 ^ 11) ≤ dq z * (1 - 1 / 2 ^ 50))

private theorem qcast {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

private theorem fin_dq {w : ℕ} (h : isFinW w = true) : Fin64 (f64w w) ∧ val (f64w w) = dq w :=
  of_decodes (Mathri.Erf.decodes_dq h)

/-- What a cell's pair `p = (Ph, Pl)` promises. -/
def XCellConcl (e : XCell64) (z : Binary64) (p : Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - erfcx (dq e.c + val z)| ≤ e.ET ∧
    (e.lo : ℝ) ≤ erfcx (dq e.c + val z) ∧ |val p.2| ≤ val p.1 / 512 ∧
    1 / 2 ^ 8 ≤ val p.1 ∧ val p.1 ≤ 1 ∧ val p.1 + val p.2 ≤ 1

set_option maxHeartbeats 400000 in
/-- **A cell**, for any tail scheme `TL` and head scheme `HD` with the promises `TailSpec` and
`HeadSpec`; the center's `c1h` word has the property `W`. -/
theorem XCell64.okF_specG {W : Binary64 → Prop} {HD : Mode → Binary64 → Binary64 →
    Binary64 →
      Binary64 → Binary64 → Binary64 × Binary64}
    {TL : Mode → Binary64 → Binary64 → List ℕ → Binary64}
    (hTL : TailSpec TL) (hHD : HeadSpec W HD)
    (hHW : ∀ w : ℕ, w < 2 ^ 64 → w % 2 ^ 27 = 0 → W (f64w w))
    {e : XCell64} (hok : e.okF = true) (hp : e.tay = true)
    (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ e.R) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    XCellConcl e z (HD m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
      (TL m (f64w (e.w 3)) z (e.ws.drop 4))) := by
  unfold XCellConcl
  simp only [XCell64.okF, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, -⟩, hfin⟩, hw64⟩, h27⟩, h8⟩, hA0⟩, hA0l⟩, hA1⟩, hA1l⟩,
    hBr⟩, h400⟩, hc0⟩, h1000⟩, hR0⟩, hR2⟩, hN⟩, hm⟩, hRc⟩, hL⟩, hH⟩ := hok
  have hfw : ∀ k, k < 5 → isFinW (e.w k) = true := fun k hk => by
    refine List.all_eq_true.1 hfin _ ?_
    have : e.ws.getD k 0 = e.ws[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < e.ws.length)]
    unfold XCell64.w; rw [this]; exact List.getElem_mem _
  obtain ⟨f0, v0⟩ := fin_dq (hfw 0 (by norm_num))
  obtain ⟨f1, v1⟩ := fin_dq (hfw 1 (by norm_num))
  obtain ⟨f2, v2⟩ := fin_dq (hfw 2 (by norm_num))
  obtain ⟨f3, v3⟩ := fin_dq (hfw 3 (by norm_num))
  have hqfin : (e.ws.drop 4).all isFinW = true :=
    List.all_eq_true.2 fun x hx => List.all_eq_true.1 hfin x (List.mem_of_mem_drop hx)
  have hqne : e.qs ≠ [] := by
    unfold XCell64.qs; intro h; simp only [List.map_eq_nil_iff, List.drop_eq_nil_iff] at h; omega
  have h8' : ∀ c ∈ e.qs, |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hR0' : (0 : ℝ) ≤ e.R := by exact_mod_cast hR0
  obtain ⟨fr, hρ, hr⟩ := hTL m (R := e.R) (A := |dq (e.w 3)|) hR0 hR2 f3 fz
    (by rw [v3, Rat.cast_abs]) hA1l hz (forall₂_dq hqfin) h8' hqne
  set r := TL m (f64w (e.w 3)) z (e.ws.drop 4) with hrd
  have h400' : (2 : ℝ) ^ (-400 : ℤ) ≤ |val (f64w (e.w 2))| := by
    rw [v2, ← Rat.cast_abs]; have := qcast h400; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400) ▸ this
  have hc0' : (e.R : ℚ) * |dq (e.w 2)| ≤ |val (f64w (e.w 0))| := by
    rw [v0, ← Rat.cast_abs]; exact_mod_cast hc0
  have h1000' : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (f64w (e.w 0))| := by
    rw [v0, ← Rat.cast_abs]; have := qcast h1000; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000) ▸ this
  obtain ⟨fs, fl, hsl, hl⟩ := hHD m (A0 := |dq (e.w 0)|) (A0l := |dq (e.w 1)|)
    (A1 := |dq (e.w 2)|) (R := e.R) (Br := e.Br) (Er := e.Er) f0 f1 f2 fz fr
    (by rw [v0, Rat.cast_abs]) (by rw [v1, Rat.cast_abs]) (by rw [v2, Rat.cast_abs]) hz hr hρ hA0
    hA0l hA1 (by linarith only [hR2]) hBr (hHW _ hw64 h27) h400' hz0 (Or.inr ⟨hc0', h1000'⟩)
  set s := (HD m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z r).1
  set l := (HD m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z r).2
  -- the polynomial
  have hP : val (f64w (e.w 0)) + val (f64w (e.w 1)) + val z * val (f64w (e.w 2)) +
      val z * (val (f64w (e.w 3)) + val z * hornerR (val z) ((e.ws.drop 4).map dq)) =
        pv e.P (val z) := by
    rw [v0, v1, v2, v3, hornerR_eq_pv]; unfold XCell64.P XCell64.qs; simp only [pv_cons]; push_cast
    ring
  rw [hP] at hsl
  -- the Taylor check
  have hc := (abs_sub_erfcx_le_chk (c := dq e.c) (r := e.R) (P := e.P) (n := e.n) (k := e.k)
    (sub_pos.2 hRc) hN hm hz).trans (by exact_mod_cast of_decide_eq_true hp : _ ≤ (e.E : ℝ))
  -- the bounds of `erfcx`
  set X := erfcx (dq e.c + val z) with hXd
  have hpb : |pv (e.P.drop 1) (val z)| ≤ pabs (e.P.drop 1) e.R := abs_pv_le hz _
  have hpv : pv e.P (val z) = (dq (e.w 0) + dq (e.w 1) : ℚ) + val z * pv (e.P.drop 1) (val z) := by
    unfold XCell64.P; simp only [List.drop_succ_cons, List.drop_zero, pv_cons]
  have hzp : |val z * pv (e.P.drop 1) (val z)| ≤ e.R * pabs (e.P.drop 1) e.R := by
    rw [abs_mul]; exact mul_le_mul hz hpb (abs_nonneg _) hR0'
  have hlo : (e.lo : ℝ) ≤ X := by
    unfold XCell64.lo; push_cast
    rw [hpv] at hc
    have a1 := neg_abs_le (val z * pv (e.P.drop 1) (val z))
    have a2 := le_abs_self (((dq (e.w 0) + dq (e.w 1) : ℚ) : ℝ) + val z * pv (e.P.drop 1) (val z) - X)
    push_cast at a2 hc
    linarith only [hc, hzp, a1, a2]
  have hhi : X ≤ e.hi := by
    unfold XCell64.hi; push_cast
    rw [hpv] at hc
    have a1 := le_abs_self (val z * pv (e.P.drop 1) (val z))
    have a2 := neg_abs_le (((dq (e.w 0) + dq (e.w 1) : ℚ) : ℝ) + val z * pv (e.P.drop 1) (val z) - X)
    push_cast at a2 hc
    linarith only [hc, hzp, a1, a2]
  have hET : |val s + val l - X| ≤ e.ET := by
    unfold XCell64.ET; push_cast
    have := abs_sub_le (val s + val l) (pv e.P (val z)) X
    linarith only [hsl, hc, this]
  have hL' := qcast hL
  have hH' := qcast hH
  push_cast at hL' hH'
  have hl' : |val l| ≤ e.L := by unfold XCell64.L; exact hl
  have q1 := abs_le.1 hET
  have q2 := abs_le.1 hl'
  have q3 := abs_nonneg (val l)
  have q4 := q3.trans hl'
  refine ⟨fs, fl, hET, hlo, ?_, ?_, ?_, ?_⟩
  · have : (512 : ℝ) * e.L ≤ val s := by linarith only [q1.1, q2.2, hlo, hL']
    linarith only [this, hl']
  · linarith only [q1.1, q2.2, hlo, hL', q4]
  · linarith only [q1.2, q2.1, hhi, hH']
  · linarith only [q1.2, hhi, hH', q4]

/-- **A cell** (`Mathri.F64.hddM` head). -/
theorem XCell64.okF_spec {e : XCell64} (hok : e.okF = true) (hp : e.tay = true)
    (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ e.R) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    Fin64 (xPair m e z).1 ∧ Fin64 (xPair m e z).2 ∧
      |val (xPair m e z).1 + val (xPair m e z).2 - erfcx (dq e.c + val z)| ≤ e.ET ∧
      (e.lo : ℝ) ≤ erfcx (dq e.c + val z) ∧
      |val (xPair m e z).2| ≤ val (xPair m e z).1 / 512 ∧
      1 / 2 ^ 8 ≤ val (xPair m e z).1 ∧ val (xPair m e z).1 ≤ 1 ∧
      val (xPair m e z).1 + val (xPair m e z).2 ≤ 1 :=
  XCell64.okF_specG tailM_spec hddM_headSpec (fun _ hw h27 => hi27_self hw h27) hok hp m fz hz hz0

end Mathri.Erfc
