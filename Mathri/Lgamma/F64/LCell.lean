/-
The cells of `log Γ(1 + t)` on `|t| ≤ 1/2` for the binary64 `lgamma`: the cell of center `k/32`
(`k = -16 … 16`, `z = 32t - k`, `|z| ≤ R`) is a double-double head `s + l` from `Mathri.F64.hddM`
(`Mathri.Tgamma.DCell`, here with `c0 = 0` allowed: `dok0`), checked on rationals against the
Taylor model `Mathri.Real.lgTM` of `log Γ(c + h) - log Γ(c)` at `c = 1 + k/32` and FloatLib's
enclosure of `log Γ(c)` (`LCell.ok_spec`):

    |s + l - log Γ(1 + (k + z)/32)| ≤ d.E + pbnd(P - lo - T(·/32), 4 pieces) + T.e + (hi - lo)
-/
module

public import Mathri.Tgamma.F64.Cell
public import Mathri.Real.LogGammaTM
public import FloatLib.Numerics.Enclosure.Special.Gamma

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW tailM tailBr tailEr tail_spec hi27_self forall₂_dq decodes_dq
  hornerR_eq_pv)
open Mathri.Exp10m1 (hornerR)
open Mathri.Tgamma (DCell pscale pv_pscale)

set_option exponentiation.threshold 2000

/-- `DCell.ok` with `c0 = 0` allowed. -/
def dok0 (e : DCell) : Bool :=
  decide (4 < e.ws.length) && e.ws.all isFinW && decide (e.w 2 < 2 ^ 64) &&
    decide (e.w 2 % 2 ^ 27 = 0) && e.qs.all (fun q => decide (|q| ≤ 8)) &&
    decide (|dq (e.w 0)| ≤ 4) && decide (|dq (e.w 1)| ≤ 1) && decide (|dq (e.w 2)| ≤ 4) &&
    decide (|dq (e.w 3)| ≤ 1) && decide (e.Br ≤ 4) && decide (1 / 2 ^ 400 ≤ |dq (e.w 2)|) &&
    (decide (dq (e.w 0) = 0) ||
      decide (e.R * |dq (e.w 2)| ≤ |dq (e.w 0)|) && decide (1 / 2 ^ 1000 ≤ |dq (e.w 0)|)) &&
    decide (0 ≤ e.R) && decide (e.R ≤ 1 / 2)

private theorem qcast {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

private theorem fin_dq {w : ℕ} (h : isFinW w = true) : Fin64 (f64w w) ∧ val (f64w w) = dq w :=
  of_decodes (decodes_dq h)

/-- **A cell of a double-double head** (`DCell.ok_spec`, with `c0 = 0` allowed). -/
theorem dok0_spec {e : DCell} (hok : dok0 e = true) (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ e.R) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    Fin64 (e.eval m z).1 ∧ Fin64 (e.eval m z).2 ∧
      |val (e.eval m z).1 + val (e.eval m z).2 - pv e.P (val z)| ≤ e.E ∧
      |val (e.eval m z).2| ≤ e.L := by
  simp only [dok0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hfin⟩, hw64⟩, h27⟩, h8⟩, hA0⟩, hA0l⟩, hA1⟩, hA1l⟩, hBr⟩,
    h400⟩, hc0⟩, hR0⟩, hR2⟩ := hok
  have hfw : ∀ k, k < 4 → isFinW (e.w k) = true := fun k hk => by
    refine List.all_eq_true.1 hfin _ ?_
    have : e.ws.getD k 0 = e.ws[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < e.ws.length)]
    unfold DCell.w; rw [this]; exact List.getElem_mem _
  obtain ⟨f0, v0⟩ := fin_dq (hfw 0 (by norm_num))
  obtain ⟨f1, v1⟩ := fin_dq (hfw 1 (by norm_num))
  obtain ⟨f2, v2⟩ := fin_dq (hfw 2 (by norm_num))
  obtain ⟨f3, v3⟩ := fin_dq (hfw 3 (by norm_num))
  have hqfin : (e.ws.drop 4).all isFinW = true :=
    List.all_eq_true.2 fun x hx => List.all_eq_true.1 hfin x (List.mem_of_mem_drop hx)
  have hqne : e.qs ≠ [] := by
    unfold DCell.qs; intro h; simp only [List.map_eq_nil_iff, List.drop_eq_nil_iff] at h; omega
  have h8' : ∀ c ∈ e.qs, |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  obtain ⟨fr, hρ, hr⟩ := tail_spec m (R := e.R) (A := |dq (e.w 3)|) hR0 hR2 f3 fz
    (by rw [v3, Rat.cast_abs]) hA1l hz (forall₂_dq hqfin) h8' hqne
  have h400' : (2 : ℝ) ^ (-400 : ℤ) ≤ |val (f64w (e.w 2))| := by
    rw [v2, ← Rat.cast_abs]; have := qcast h400; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400) ▸ this
  have hc0' : val (f64w (e.w 0)) = 0 ∨ ((e.R : ℝ) * ((|dq (e.w 2)| : ℚ) : ℝ) ≤
      |val (f64w (e.w 0))| ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (f64w (e.w 0))|) := by
    rcases hc0 with h | ⟨h1, h2⟩
    · left; rw [v0, h]; simp
    · right
      refine ⟨by rw [v0, ← Rat.cast_abs]; exact_mod_cast h1, ?_⟩
      rw [v0, ← Rat.cast_abs]; have := qcast h2; push_cast at this ⊢
      exact (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000) ▸ this
  obtain ⟨fs, fl, hsl, hl⟩ := hddM_spec m (A0 := |dq (e.w 0)|) (A0l := |dq (e.w 1)|)
    (A1 := |dq (e.w 2)|) (R := e.R) (Br := e.Br) (Er := e.Er) f0 f1 f2 fz fr
    (by rw [v0, Rat.cast_abs]) (by rw [v1, Rat.cast_abs]) (by rw [v2, Rat.cast_abs]) hz hr hρ hA0
    hA0l hA1 (hR2.trans (by norm_num)) hBr (hi27_self hw64 h27) h400' hz0 hc0'
  have hP : val (f64w (e.w 0)) + val (f64w (e.w 1)) + val z * val (f64w (e.w 2)) +
      val z * (val (f64w (e.w 3)) + val z * hornerR (val z) ((e.ws.drop 4).map dq)) =
        pv e.P (val z) := by
    rw [v0, v1, v2, v3, hornerR_eq_pv]; unfold DCell.P DCell.qs; simp only [pv_cons]; push_cast
    ring
  rw [hP] at hsl
  exact ⟨fs, fl, hsl, hl⟩

/-- The bound of a cell, `2^-60`. -/
def lB : ℚ := 1 / 2 ^ 60

/-- A cell of `log Γ(c + z/32)`, `c = 1 + k/32`, `|z| ≤ R`: its double-double head, `k`, and the
parameters of the Taylor model (`N`, `n`, `K`, radius `1/64`) and of the enclosure (`p`). -/
structure LCell where
  d : DCell
  k : ℤ
  N : ℕ
  n : ℕ
  K : ℕ
  p : ℕ

namespace LCell

def c (g : LCell) : ℚ := 1 + g.k / 32
def T (g : LCell) : TMod :=
  if h : 0 < g.c then lgTM g.c (1 / 64) h g.N g.n g.K else ⟨[], 0⟩
def I (g : LCell) : RationalInterval := Enclosure.lgamma g.c g.p
/-- `P(z) - lo - T(z/32)`. -/
def D (g : LCell) : List ℚ := padd g.d.P (psmul (-1) (padd [g.I.lo] (pscale g.T.p (1 / 32))))
/-- The bound of `|D|` on `|z| ≤ R`, from four pieces. -/
def DB (g : LCell) : ℚ := pbnd g.D (-g.d.R) (2 * g.d.R / 4) 4
/-- The bound on `|s + l - log Γ(c + z/32)|`. -/
def ET (g : LCell) : ℚ := g.d.E + g.DB + g.T.e + (g.I.hi - g.I.lo)

def ok (g : LCell) : Bool :=
  dok0 g.d && decide (|g.k| ≤ 16) && decide (g.d.R = 1 / 2) && decide (g.ET ≤ lB) &&
    decide (g.d.L ≤ 1 / 2 ^ 6) && decide (pabs g.d.P g.d.R ≤ 1)

end LCell

/-- **A cell of `log Γ`.** -/
theorem LCell.ok_spec {g : LCell} (hok : g.ok = true) (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 2) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    Fin64 (g.d.eval m z).1 ∧ Fin64 (g.d.eval m z).2 ∧
      |val (g.d.eval m z).1 + val (g.d.eval m z).2 -
        Real.log (Real.Gamma (1 + (g.k + val z) / 32))| ≤ 1 / 2 ^ 60 ∧
      |val (g.d.eval m z).2| ≤ 1 / 2 ^ 6 ∧ |pv g.d.P (val z)| ≤ 1 := by
  simp only [LCell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hd, hk⟩, hR⟩, hET⟩, hL⟩, hP⟩ := hok
  have hzR : |val z| ≤ g.d.R := by rw [hR]; push_cast; exact hz
  obtain ⟨fs, fl, hsl, hl⟩ := dok0_spec hd m fz hzR hz0
  have hk' := abs_le.1 hk
  have hk1 : (-16 : ℚ) ≤ g.k := by exact_mod_cast hk'.1
  have hc : 0 < g.c := by unfold LCell.c; linarith only [hk1]
  have hc' : (1 : ℚ) / 64 < g.c := by unfold LCell.c; linarith only [hk1]
  have hT : g.T = lgTM g.c (1 / 64) hc g.N g.n g.K := by simp [LCell.T, hc]
  have hz32 : |val z / 32| ≤ ((1 / 64 : ℚ) : ℝ) := by
    rw [abs_div]; push_cast; norm_num; linarith only [hz]
  have htm := tm_lgTM hc (by norm_num) hc' g.N g.n g.K (val z / 32) hz32
  rw [← hT] at htm
  -- the enclosure of `log Γ(c)`
  have hpole : ∀ m : ℕ, g.c ≠ -(m : ℚ) := by
    intro m e; have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith only [hc, e, this]
  obtain ⟨i1, i2⟩ := (Enclosure.lgamma_spec hpole g.p).1
  have hIlo : ((g.I.lo : ℚ) : ℝ) ≤ Real.log (Real.Gamma g.c) := i1
  have hIhi : Real.log (Real.Gamma g.c) ≤ ((g.I.hi : ℚ) : ℝ) := i2
  -- the polynomial difference
  have hR0 : (0 : ℚ) ≤ g.d.R := by rw [hR]; norm_num
  have hD := abs_pv_le_pbnd g.D (w := 2 * g.d.R / 4) (by positivity) 4 (-g.d.R) (s := val z)
    (by push_cast; linarith only [(abs_le.1 hzR).1]) (by push_cast; linarith only [(abs_le.1 hzR).2])
  have hpv : pv g.D (val z) = pv g.d.P (val z) - g.I.lo - pv g.T.p (val z / 32) := by
    unfold LCell.D
    rw [pv_padd, pv_psmul, pv_padd, pv_pscale]; simp only [pv_cons, pv_nil]; push_cast; ring_nf
  rw [hpv] at hD
  have hDB : (pbnd g.D (-g.d.R) (2 * g.d.R / 4) 4 : ℝ) = g.DB := rfl
  rw [hDB] at hD
  have harg : (g.c : ℝ) + val z / 32 = 1 + (g.k + val z) / 32 := by
    unfold LCell.c; push_cast; ring
  simp only at htm
  rw [harg] at htm
  have hET' : ((g.d.E + g.DB + g.T.e + (g.I.hi - g.I.lo) : ℚ) : ℝ) ≤ 1 / 2 ^ 60 := by
    have := qcast hET; unfold LCell.ET lB at this; push_cast at this ⊢; linarith only [this]
  push_cast at hET'
  refine ⟨fs, fl, ?_, ?_, ?_⟩
  · have a1 := abs_le.1 hsl
    have a2 := abs_le.1 hD
    have a3 := abs_le.1 htm
    rw [abs_le]; constructor <;>
      linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hIlo, hIhi, hET']
  · exact hl.trans (by have := qcast hL; push_cast at this; linarith only [this])
  · exact (abs_pv_le hzR g.d.P).trans (by have := qcast hP; push_cast at this; linarith only [this])

end Mathri.Lgamma
