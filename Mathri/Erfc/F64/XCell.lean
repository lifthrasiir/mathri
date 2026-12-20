/-
The cells of the binary64 `erfc` kernel against `erfcx`, as checks on rationals that a generated
certificate decides (`Mathri.Erfc.F64.Cert`):

* `XCell64.tay`: the polynomial `P` of a cell of center `c` and radius `R` against the Taylor
  polynomial of `erfcx` at `c` (`Mathri.Real.erfcxChk`), one kernel check per cell.
* `XCell64.ok`: a cell of center `c` and radius `R`, `P(z) = c0 + c1·z + z²·Q(z)` evaluated by
  `Mathri.F64.hddM` at `|z| ≤ R`, is within `2^-57·erfcx(c + z)` of `erfcx(c + z)`, with
  `|Pl| ≤ Ph/512` and `2^-8 ≤ Ph ≤ 1` (`XCell64.ok_spec`).
-/
module

public import Mathri.Real.ErfcxChk
public import Mathri.Erf.F64.Poly

@[expose] public section

namespace Mathri.Erfc

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv tailM tailBr tailEr tail_spec hi27_self)
open Mathri.Exp10m1 (hornerR)

set_option exponentiation.threshold 2000

/-! ## The cells -/

/-- The relative bound of the cells, `2^-57`. -/
def xB : ℚ := 1 / 2 ^ 57

/-- A cell: the word of its center, its radius, its words `c0h, c0l, c1h, c1l, q₂, …`, the
parameters of its check (`Mathri.Real.erfcxChk`: the Taylor degree, the enclosure's index, the
centres' grid `2^-k`, the pieces) and the bound `E` it proves. -/
structure XCell64 where
  c : ℕ
  R : ℚ
  ws : List ℕ
  N : ℕ
  n : ℕ
  k : ℕ
  m : ℕ
  E : ℚ

namespace XCell64

def w (e : XCell64) (k : ℕ) : ℕ := e.ws.getD k 0
def qs (e : XCell64) : List ℚ := (e.ws.drop 4).map dq
/-- `P(z) = c0 + c1·z + z²·Q(z)`. -/
def P (e : XCell64) : List ℚ := (dq (e.w 0) + dq (e.w 1)) :: (dq (e.w 2) + dq (e.w 3)) :: e.qs
def Br (e : XCell64) : ℚ := tailBr e.R |dq (e.w 3)| e.qs
def Er (e : XCell64) : ℚ := tailEr e.R |dq (e.w 3)| e.qs
def L (e : XCell64) : ℚ := hddL |dq (e.w 0)| |dq (e.w 1)| |dq (e.w 2)| e.R e.Br
/-- The bound on `|Ph + Pl - erfcx(c + z)|`. -/
def ET (e : XCell64) : ℚ := hddE |dq (e.w 0)| |dq (e.w 1)| |dq (e.w 2)| e.R e.Br e.Er + e.E
/-- Bounds of `erfcx` on the cell, from `P`. -/
def lo (e : XCell64) : ℚ := (dq (e.w 0) + dq (e.w 1)) - e.R * pabs (e.P.drop 1) e.R - e.E
def hi (e : XCell64) : ℚ := (dq (e.w 0) + dq (e.w 1)) + e.R * pabs (e.P.drop 1) e.R + e.E

/-- The checks of a cell. -/
def ok (e : XCell64) : Bool :=
  decide (e.ws.length = 12) && isFinW e.c && e.ws.all isFinW && decide (e.w 2 < 2 ^ 64) &&
    decide (e.w 2 % 2 ^ 27 = 0) && e.qs.all (fun q => decide (|q| ≤ 8)) &&
    decide (|dq (e.w 0)| ≤ 4) && decide (|dq (e.w 1)| ≤ 1) && decide (|dq (e.w 2)| ≤ 4) &&
    decide (|dq (e.w 3)| ≤ 1) && decide (e.Br ≤ 4) && decide (1 / 2 ^ 400 ≤ |dq (e.w 2)|) &&
    decide (e.R * |dq (e.w 2)| ≤ |dq (e.w 0)|) && decide (1 / 2 ^ 1000 ≤ |dq (e.w 0)|) &&
    decide (0 ≤ e.R) && decide (e.R ≤ 1 / 2) && decide (0 < e.N) && decide (0 < e.m) &&
    decide (e.R < dq e.c) &&
    decide (e.ET ≤ xB * e.lo) && decide (1 / 2 ^ 8 + e.ET + 513 * e.L ≤ e.lo) &&
    decide (e.hi + e.ET + e.L ≤ 1)

/-- The check of the cell against the Taylor polynomial of `erfcx` at its center. -/
def tay (e : XCell64) : Bool :=
  decide (erfcxChk (dq e.c) e.R e.P e.n e.N e.k e.m ≤ e.E)

end XCell64

/-- The pair of a cell at `z`. -/
noncomputable def xPair (m : Mode) (e : XCell64) (z : Binary64) : Binary64 × Binary64 :=
  hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z (tailM m (f64w (e.w 3)) z (e.ws.drop 4))

private theorem qcast {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

private theorem fin_dq {w : ℕ} (h : isFinW w = true) : Fin64 (f64w w) ∧ val (f64w w) = dq w :=
  of_decodes (Mathri.Erf.decodes_dq h)

set_option maxHeartbeats 400000 in
/-- **A cell.** -/
theorem XCell64.ok_spec {e : XCell64} (hok : e.ok = true) (hp : e.tay = true)
    (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ e.R) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    Fin64 (xPair m e z).1 ∧ Fin64 (xPair m e z).2 ∧
      |val (xPair m e z).1 + val (xPair m e z).2 - erfcx (dq e.c + val z)| ≤
        xB * erfcx (dq e.c + val z) ∧
      |val (xPair m e z).2| ≤ val (xPair m e z).1 / 512 ∧
      1 / 2 ^ 8 ≤ val (xPair m e z).1 ∧ val (xPair m e z).1 ≤ 1 := by
  simp only [XCell64.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, -⟩, hfin⟩, hw64⟩, h27⟩, h8⟩, hA0⟩, hA0l⟩, hA1⟩, hA1l⟩,
    hBr⟩, h400⟩, hc0⟩, h1000⟩, hR0⟩, hR2⟩, hN⟩, hm⟩, hRc⟩, hB⟩, hL⟩, hH⟩ := hok
  have hfw : ∀ k, k < 12 → isFinW (e.w k) = true := fun k hk => by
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
  obtain ⟨fr, hρ, hr⟩ := tail_spec m (R := e.R) (A := |dq (e.w 3)|) hR0 hR2 f3 fz
    (by rw [v3, Rat.cast_abs]) hA1l hz (forall₂_dq hqfin) h8' hqne
  set r := tailM m (f64w (e.w 3)) z (e.ws.drop 4) with hrd
  have h400' : (2 : ℝ) ^ (-400 : ℤ) ≤ |val (f64w (e.w 2))| := by
    rw [v2, ← Rat.cast_abs]; have := qcast h400; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400) ▸ this
  have hc0' : (e.R : ℚ) * |dq (e.w 2)| ≤ |val (f64w (e.w 0))| := by
    rw [v0, ← Rat.cast_abs]; exact_mod_cast hc0
  have h1000' : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (f64w (e.w 0))| := by
    rw [v0, ← Rat.cast_abs]; have := qcast h1000; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000) ▸ this
  obtain ⟨fs, fl, hsl, hl⟩ := hddM_spec m (A0 := |dq (e.w 0)|) (A0l := |dq (e.w 1)|)
    (A1 := |dq (e.w 2)|) (R := e.R) (Br := e.Br) (Er := e.Er) f0 f1 f2 fz fr
    (by rw [v0, Rat.cast_abs]) (by rw [v1, Rat.cast_abs]) (by rw [v2, Rat.cast_abs]) hz hr hρ hA0
    hA0l hA1 (by linarith only [hR2]) hBr (hi27_self hw64 h27) h400' hz0 (Or.inr ⟨hc0', h1000'⟩)
  have hxp : xPair m e z = hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z r := rfl
  rw [hxp]
  set s := (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z r).1
  set l := (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z r).2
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
  have hB' := qcast hB
  have hL' := qcast hL
  have hH' := qcast hH
  push_cast at hB' hL' hH'
  have hxB : (0 : ℝ) ≤ xB := by unfold xB; norm_num
  have hl' : |val l| ≤ e.L := by unfold XCell64.L; exact hl
  have q1 := abs_le.1 hET
  have q2 := abs_le.1 hl'
  have q3 := abs_nonneg (val l)
  refine ⟨fs, fl, ?_, ?_, ?_, ?_⟩
  · exact hET.trans (hB'.trans (mul_le_mul_of_nonneg_left hlo hxB))
  · have : (512 : ℝ) * e.L ≤ val s := by linarith only [q1.1, q2.2, hlo, hL']
    linarith only [this, hl']
  · have q4 := q3.trans hl'
    linarith only [q1.1, q2.2, hlo, hL', q4]
  · linarith only [q1.2, q2.1, hhi, hH']

end Mathri.Erfc
