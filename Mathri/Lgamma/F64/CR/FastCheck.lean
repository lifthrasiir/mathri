/-
The checks of the certificates of the cells of the fast paths of the correctly rounded binary64
`tgamma` and `lgamma` (`Mathri.Lgamma.F64.CR.FastData`), on rationals, and what they give:

* `tgOK`: the Taylor model of `Γ(c + h)` (`tgE`: `exp` of `lgTMK` times `exp` of the enclosure of
  `log Γ(c)`), and `|P - E| + e ≤ (|E| - e)/2^73` on `m` pieces of `[-1/64, 1/64]`;
* `lgOK`: `|P - (log Γ(c) + T)| + e ≤ 2^-75` on `m` pieces (`T` of `lgTMK`);
* `zfOK`: `|H - T/h| + e ≤ (|H| - e)/2^73` on `m` pieces of `[-R, R]` (`T` of `zTMK`, relative),
  and the constant `a0`.

`cellQ` is the cell's polynomial on rationals (`Mathri.Lgamma.cellPv`, see `pv_cellQ`).
-/
module

public import Mathri.Lgamma.F64.CR.FastData
public import Mathri.Real.LogGammaTM1K
public import Mathri.Real.ListPoly
public import Mathri.Erf.F32.Poly
public import Mathri.Tgamma.F64.Cell
public import FloatLib.Numerics.Enclosure.Special.Gamma

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real Mathri.F64 FloatLib.Numerics FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData
open Mathri.Erf (dq isFinW)
open Mathri.Tgamma (pscale pv_pscale)

/-- The coefficients of a cell on rationals. -/
def cellQ (ws : List Nat) : List ℚ :=
  (List.range 4).map (fun j => dq (ws.getD (2 * j) 0) + dq (ws.getD (2 * j + 1) 0)) ++
    (ws.drop 8).map dq

/-! ## Pieces -/

/-- `|d| + e ≤ (|p| - e)/2^73` on `|s| ≤ r`, by the coefficients. -/
def pieceOK (d p : List ℚ) (e r : ℚ) : Bool :=
  let lb := |p.headI| - r * pabs p.tail r - e
  decide (pabs d r + e ≤ lb / 2 ^ 73)

/-- `pieceOK` on `m` pieces of width `w` from `a`. -/
def relOK (D P : List ℚ) (e w a : ℚ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    pieceOK (pshift D (a + w / 2)) (pshift P (a + w / 2)) e (w / 2) && relOK D P e w (a + w) m

private theorem abs_head_sub_le {p : List ℚ} {r : ℚ} {s : ℝ} (hs : |s| ≤ r) :
    ((|p.headI| - r * pabs p.tail r : ℚ) : ℝ) ≤ |pv p s| := by
  have hr : (0 : ℝ) ≤ r := (abs_nonneg s).trans hs
  cases p with
  | nil =>
    change ((|(0 : ℚ)| - r * 0 : ℚ) : ℝ) ≤ |(0 : ℝ)|
    simp
  | cons a t =>
    have ht := abs_pv_le hs t
    have h1 : |s * pv t s| ≤ r * pabs t r := by
      rw [abs_mul]; exact mul_le_mul hs ht (abs_nonneg _) hr
    have h2 := abs_sub_abs_le_abs_sub (a : ℝ) (-(s * pv t s))
    rw [sub_neg_eq_add, abs_neg] at h2
    simp only [List.headI, List.tail_cons, pv_cons]
    push_cast
    linarith only [h1, h2]

private theorem pieceOK_spec {d p : List ℚ} {e r : ℚ} (h : pieceOK d p e r = true) {s : ℝ}
    (hs : |s| ≤ r) : |pv d s| + e ≤ (|pv p s| - e) / 2 ^ 73 := by
  simp only [pieceOK, decide_eq_true_eq] at h
  have h1 := abs_pv_le hs d
  have h2 := abs_head_sub_le (p := p) hs
  have h3 := (Rat.cast_le (K := ℝ)).2 h
  generalize pabs d r = A at h1 h3
  generalize pabs p.tail r = B at h2 h3
  push_cast at h2 h3
  linarith only [h1, h2, h3]

theorem relOK_spec {D P : List ℚ} {e w : ℚ} : ∀ (m : ℕ) (a : ℚ), relOK D P e w a m = true →
    0 < m → ∀ {s : ℝ}, (a : ℝ) ≤ s → s ≤ a + m * w → |pv D s| + e ≤ (|pv P s| - e) / 2 ^ 73
  | 0, _, _, hm, _, _, _ => absurd hm (lt_irrefl 0)
  | m + 1, a, h, _, s, h1, h2 => by
    simp only [relOK, Bool.and_eq_true] at h
    by_cases hs : s ≤ a + w
    · have hs' : |s - ((a + w / 2 : ℚ) : ℝ)| ≤ ((w / 2 : ℚ) : ℝ) := by
        rw [abs_le]; push_cast; constructor <;> linarith only [h1, hs]
      have := pieceOK_spec h.1 hs'
      rwa [pv_pshift, pv_pshift,
        show ((a + w / 2 : ℚ) : ℝ) + (s - ((a + w / 2 : ℚ) : ℝ)) = s by ring] at this
    · have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0
          norm_num at h2
          exact absurd h2 hs
        · exact h0
      refine relOK_spec m (a + w) h.2 hm (by push_cast; linarith only [hs]) ?_
      push_cast at h2 ⊢
      linarith only [h2]

/-! ## The cells of `Γ` and `log Γ` -/

/-- The parameters of the check of a cell: `N`, `n`, `K`, `B` of `lgTMK`, the precision `p` of
`log Γ(c)`, the degree `D` of the models, the terms `M`, `M0` of the exponentials, the pieces. -/
structure CellP where
  N : ℕ
  n : ℕ
  K : ℕ
  B : ℕ
  p : ℕ
  D : ℕ
  M : ℕ
  M0 : ℕ
  m : ℕ

/-- The center of the cell `k`. -/
def cc (k : ℕ) : ℚ := (16 + k) / 32

/-- `log Γ(c)`, midpoint and radius. -/
def lg0 (c : ℚ) (a : CellP) : ℚ × ℚ := imid a.K (Enclosure.lgamma c a.p)

private theorem lg0_spec {c : ℚ} (hc : 0 < c) (a : CellP) :
    |Real.log (Real.Gamma c) - (lg0 c a).1| ≤ (lg0 c a).2 := by
  have hpole : ∀ m : ℕ, c ≠ -(m : ℚ) := fun m e => by
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith only [this, e, hc]
  have h := (Enclosure.lgamma_spec hpole a.p).1
  rw [lgamma_eq_log_abs] at h
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  rw [abs_of_pos (Real.Gamma_pos_of_pos hcR)] at h
  exact abs_sub_imid h

/-- The Taylor model of `log Γ(c + h) - log Γ(c)`. -/
def fcLgT (c : ℚ) (a : CellP) : TMod :=
  if h : 0 < c then lgTMK a.B c (1 / 64) h a.N a.n a.K else ⟨[], 0⟩

private theorem lgT_spec {c : ℚ} (hc : (1 : ℚ) / 64 < c) (a : CellP) :
    TM (1 / 64) (fun h => Real.log (Real.Gamma (c + h)) - Real.log (Real.Gamma c)) (fcLgT c a) := by
  have h0 : 0 < c := lt_trans (by norm_num) hc
  unfold fcLgT; rw [dite_eq_left h0]
  exact tm_lgTMK a.B h0 (by norm_num) hc a.N a.n a.K

/-- The Taylor model of `Γ(c + h)`, from `log Γ(c)` (`m`, `e`) and `log Γ(c + h) - log Γ(c)`. -/
def tgE (i : ℚ × ℚ) (T : TMod) (a : CellP) : TMod :=
  tmRed (1 / 64) a.D a.K (tmMul (1 / 64) (tmExp (1 / 64) 1 a.K a.M0 ⟨[i.1], i.2⟩)
    (tmExp (1 / 64) a.D a.K a.M T))

/-- The side conditions of the exponentials. -/
def expOK (i : ℚ × ℚ) (T : TMod) (a : CellP) : Bool :=
  decide (0 < a.M) && decide (0 < a.M0) && decide (pabs [i.1] (1 / 64) + i.2 ≤ 1) &&
    decide (pabs T.p (1 / 64) + T.e ≤ 1)

private theorem tgE_spec {c : ℚ} (hc : (1 : ℚ) / 64 < c) (a : CellP)
    (he : expOK (lg0 c a) (fcLgT c a) a = true) :
    TM (1 / 64) (fun h => Real.Gamma (c + h)) (tgE (lg0 c a) (fcLgT c a) a) := by
  have h0 : 0 < c := lt_trans (by norm_num) hc
  simp only [expOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hM, hM0⟩, hU0⟩, hU⟩ := he
  have hA : TM (1 / 64) (fun _ => Real.log (Real.Gamma c)) ⟨[(lg0 c a).1], (lg0 c a).2⟩ := by
    intro x _
    simp only [pv_cons, pv_nil, mul_zero, add_zero]
    exact lg0_spec h0 a
  have h := tm_red (tm_mul (tm_exp hA 1 a.K a.M0 hM0 hU0)
    (tm_exp (lgT_spec hc a) a.D a.K a.M hM hU)) a.D a.K
  intro x hx
  have := h x hx
  simp only at this ⊢
  have hcR : ((1 / 64 : ℚ) : ℝ) < c := by exact_mod_cast hc
  have hxc : (0 : ℝ) < c + x := by
    have h1 := neg_abs_le x
    linarith only [h1, hx, hcR]
  have hcR0 : (0 : ℝ) < c := by exact_mod_cast h0
  have e : Real.exp (Real.log (Real.Gamma c)) *
      Real.exp (Real.log (Real.Gamma (c + x)) - Real.log (Real.Gamma c)) =
        Real.Gamma (c + x) := by
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log (Real.Gamma_pos_of_pos hxc)]
  rw [e] at this
  exact this

private theorem pieces_cover {m : ℕ} (hm : 0 < m) (r : ℚ) :
    ((-r : ℚ) : ℝ) + m * ((2 * r / m : ℚ) : ℝ) = r := by
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast; field_simp; ring

/-- The check of a cell of `Γ`. -/
def tgOKw (ws : List ℕ) (c : ℚ) (a : CellP) : Bool :=
  let i := lg0 c a
  let T := fcLgT c a
  let E := tgE i T a
  ws.all isFinW && expOK i T a && decide (0 < a.m) &&
    relOK (padd (pscale (cellQ ws) 32) (psmul (-1) E.p)) E.p E.e (2 * (1 / 64) / a.m)
      (-(1 / 64)) a.m

theorem tgOKw_spec {ws : List ℕ} {c : ℚ} {a : CellP} (hc : (1 : ℚ) / 64 < c)
    (h : tgOKw ws c a = true) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    ws.all isFinW = true ∧
      |pv (cellQ ws) z - Real.Gamma (c + z / 32)| ≤ Real.Gamma (c + z / 32) / 2 ^ 73 := by
  simp only [tgOKw, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfin, hexp⟩, hm⟩, hrel⟩ := h
  refine ⟨hfin, ?_⟩
  have hE := tgE_spec hc a hexp
  generalize hEdef : tgE (lg0 c a) (fcLgT c a) a = E at hE hrel
  set s : ℝ := z / 32 with hsdef
  have hs : |s| ≤ ((1 / 64 : ℚ) : ℝ) := by
    rw [hsdef, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; push_cast; linarith only [hz]
  have hs1 := abs_le.1 hs
  have h1 := relOK_spec a.m (-(1 / 64)) hrel hm (s := s) (by
      have := hs1.1; push_cast at this ⊢; linarith only [this]) (by
      rw [pieces_cover hm]; exact hs1.2)
  have h2 := hE s hs
  simp only at h2
  have hD : pv (padd (pscale (cellQ ws) 32) (psmul (-1) E.p)) s =
      pv (cellQ ws) z - pv E.p s := by
    rw [pv_padd, pv_psmul, pv_pscale, hsdef,
      show ((32 : ℚ) : ℝ) * (z / 32) = z by push_cast; ring]
    push_cast; ring
  rw [hD] at h1
  have hcR : ((1 / 64 : ℚ) : ℝ) < c := by exact_mod_cast hc
  have hG : 0 < Real.Gamma (c + s) := by
    refine Real.Gamma_pos_of_pos ?_
    have := hs1.1; linarith only [this, hcR]
  have h3 := abs_sub_abs_le_abs_sub (pv E.p s) (Real.Gamma (c + s))
  rw [abs_of_pos hG, abs_sub_comm (pv E.p s)] at h3
  have h4 := abs_sub_le (pv (cellQ ws) z) (pv E.p s) (Real.Gamma (c + s))
  rw [abs_sub_comm (pv E.p s)] at h4
  linarith only [h1, h2, h3, h4]

/-- The check of a cell of `log Γ`. -/
def lgOKw (ws : List ℕ) (c : ℚ) (a : CellP) : Bool :=
  let i := lg0 c a
  let T := fcLgT c a
  ws.all isFinW && decide (0 < a.m) &&
    decide (pbnd (padd (pscale (cellQ ws) 32) (psmul (-1) (padd [i.1] T.p))) (-(1 / 64))
      (2 * (1 / 64) / a.m) a.m + (i.2 + T.e) ≤ 1 / 2 ^ 75)

theorem lgOKw_spec {ws : List ℕ} {c : ℚ} {a : CellP} (hc : (1 : ℚ) / 64 < c)
    (h : lgOKw ws c a = true) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    ws.all isFinW = true ∧
      |pv (cellQ ws) z - Real.log (Real.Gamma (c + z / 32))| ≤ 1 / 2 ^ 75 := by
  have h0 : 0 < c := lt_trans (by norm_num) hc
  simp only [lgOKw, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hfin, hm⟩, hb⟩ := h
  refine ⟨hfin, ?_⟩
  have hi := lg0_spec h0 a
  have hT := lgT_spec hc a
  generalize lg0 c a = i at hi hb
  generalize fcLgT c a = T at hT hb
  set s : ℝ := z / 32 with hsdef
  have hs : |s| ≤ ((1 / 64 : ℚ) : ℝ) := by
    rw [hsdef, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; push_cast; linarith only [hz]
  have hs1 := abs_le.1 hs
  have h2 := hT s hs
  simp only at h2
  have h1 := abs_pv_le_pbnd (padd (pscale (cellQ ws) 32) (psmul (-1) (padd [i.1] T.p)))
    (w := 2 * (1 / 64) / a.m) (by positivity) a.m (-(1 / 64)) (s := s) (by
      have := hs1.1; push_cast at this ⊢; linarith only [this]) (by
      rw [pieces_cover hm]; exact hs1.2)
  have hD : pv (padd (pscale (cellQ ws) 32) (psmul (-1) (padd [i.1] T.p))) s =
      pv (cellQ ws) z - (i.1 + pv T.p s) := by
    rw [pv_padd, pv_psmul, pv_padd, pv_pscale, hsdef,
      show ((32 : ℚ) : ℝ) * (z / 32) = z by push_cast; ring]
    simp only [pv_cons, pv_nil]; push_cast; ring
  rw [hD] at h1
  have hbR := (Rat.cast_le (K := ℝ)).2 hb
  generalize pbnd (padd (pscale (cellQ ws) 32) (psmul (-1) (padd [i.1] T.p))) (-(1 / 64))
    (2 * (1 / 64) / a.m) a.m = A at h1 hbR
  push_cast at hbR
  have e : pv (cellQ ws) z - Real.log (Real.Gamma (c + s)) =
      (pv (cellQ ws) z - (i.1 + pv T.p s)) - ((Real.log (Real.Gamma (c + s)) -
        Real.log (Real.Gamma c) - pv T.p s) + (Real.log (Real.Gamma c) - i.1)) := by ring
  rw [e]
  have a1 := abs_sub (pv (cellQ ws) z - (i.1 + pv T.p s)) ((Real.log (Real.Gamma (c + s)) -
    Real.log (Real.Gamma c) - pv T.p s) + (Real.log (Real.Gamma c) - i.1))
  have a2 := abs_add_le (Real.log (Real.Gamma (c + s)) - Real.log (Real.Gamma c) - pv T.p s)
    (Real.log (Real.Gamma c) - i.1)
  linarith only [a1, a2, h1, h2, hi, hbR]

/-! ## The zero cells -/

/-- The parameters of the check of a zero cell: the shift `j` of `zTMK`, its `N`, `n`, `K`, `B`
and `N'`, the precision `p` of `log |Γ(c)|`, the pieces, of `[-ρ, ρ]` with `ρ ≥ R` (a few bits long,
to keep the numbers of the pieces small). -/
structure ZfP where
  j : ℕ
  N : ℕ
  n : ℕ
  K : ℕ
  B : ℕ
  N' : ℕ
  p : ℕ
  m : ℕ
  ρ : ℚ

/-- The Taylor model of `log |Γ(c + h)| - log |Γ(c)|`. -/
def zfT (c R : ℚ) (a : ZfP) : TMod :=
  if h : 0 < c + a.j then zTMK a.B c R a.j h a.N a.n a.K a.N' else ⟨[], 0⟩

/-- A relative model with the first `D` coefficients rounded to multiples of `2^-K`. -/
def red1 (R : ℚ) (D K : ℕ) (T : TMod) : TMod :=
  let q := (T.p.take D).map (rdK K)
  ⟨q, ruK K (T.e + pabs (padd T.p (psmul (-1) q)).tail R)⟩

private theorem tm1_red1 {R : ℚ} {f : ℝ → ℝ} {T : TMod} (h : TM1 R f T) (D K : ℕ)
    (h0 : (padd T.p (psmul (-1) (red1 R D K T).p)).headI = 0) : TM1 R f (red1 R D K T) := by
  intro x hx
  have h1 := h x hx
  have hq : (red1 R D K T).p = (T.p.take D).map (rdK K) := rfl
  have he : T.e + pabs (padd T.p (psmul (-1) (red1 R D K T).p)).tail R ≤ (red1 R D K T).e :=
    le_ruK K _
  generalize (red1 R D K T).p = q at h0 he ⊢
  have hd : pv (padd T.p (psmul (-1) q)) x = pv T.p x - pv q x := by
    rw [pv_padd, pv_psmul]; push_cast; ring
  generalize padd T.p (psmul (-1) q) = d at h0 he hd
  have hb : |pv d x| ≤ pabs d.tail R * |x| := by
    have e : pv d x = x * pv d.tail x := by
      cases d with
      | nil => simp
      | cons a t => simp only [List.headI] at h0; simp [h0]
    rw [e, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_pv_le hx _) (abs_nonneg _)
  have heR := (Rat.cast_le (K := ℝ)).2 he
  generalize pabs d.tail R = A at hb heR
  push_cast at heR
  have h2 := abs_sub_le (f x) (pv T.p x) (pv q x)
  rw [← hd] at h2
  have h3 := mul_le_mul_of_nonneg_right heR (abs_nonneg x)
  linarith only [h1, h2, h3, hb]

/-- `a0` within `2^-106·|a0|` of `log |Γ(c)|` (exactly, at the zeros `1` and `2`). -/
def a0OK (c a0 : ℚ) (I : RationalInterval) : Bool :=
  decide ((c = 1 ∨ c = 2) ∧ a0 = 0) ||
    decide (|a0 - I.lo| ≤ |a0| / 2 ^ 106 ∧ |a0 - I.hi| ≤ |a0| / 2 ^ 106)

private theorem a0OK_spec {c a0 : ℚ} {p : ℕ} (hc : ∀ m : ℕ, c ≠ -(m : ℚ))
    (h : a0OK c a0 (Enclosure.lgamma c p) = true) :
    |(a0 : ℝ) - Real.log (abs (Real.Gamma c))| ≤ |(a0 : ℝ)| / 2 ^ 106 := by
  simp only [a0OK, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hc12, h0⟩ | ⟨h1, h2⟩
  · have hG : Real.Gamma c = 1 := by
      rcases hc12 with e | e
      · rw [e, Rat.cast_one, Real.Gamma_one]
      · rw [e, Rat.cast_ofNat, Real.Gamma_two]
    rw [hG, h0]; simp
  · have h3 := (Enclosure.lgamma_spec hc p).1
    rw [lgamma_eq_log_abs] at h3
    obtain ⟨i1, i2⟩ := h3
    have r1 := (Rat.cast_le (K := ℝ)).2 h1
    have r2 := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at r1 r2
    have b1 := abs_le.1 r1
    have b2 := abs_le.1 r2
    rw [abs_le]
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, i1, i2]

/-- The check of the zero cell `z = [c, a0h, a0l, R, h0h, h0l, …]`. -/
def zfOKw (z : List ℕ) (a : ZfP) : Bool :=
  let c := dq (z.getD 0 0)
  let R := dq (z.getD 3 0)
  let a0 := dq (z.getD 1 0) + dq (z.getD 2 0)
  let T0 := zfT c R a
  let T := red1 R (a.N' + 2) a.K T0
  z.all isFinW && decide (0 ≤ R) && decide (0 < c + a.j) && decide (R < c + a.j) &&
    (List.range a.j).all (fun i => decide (R < |c + i|)) &&
    (List.range (a.j + 1)).all (fun i => decide (c ≠ -(i : ℚ))) &&
    decide ((padd T0.p (psmul (-1) T.p)).headI = 0) &&
    decide (T.p ≠ []) && decide (T.p.headI = 0) && a0OK c a0 (Enclosure.lgamma c a.p) &&
    decide (0 < a.m) && decide (R ≤ a.ρ) &&
    relOK (padd (cellQ (z.drop 4)) (psmul (-1) T.p.tail)) (cellQ (z.drop 4)) T.e
      (2 * a.ρ / a.m) (-a.ρ) a.m

theorem zfOKw_spec {z : List ℕ} {a : ZfP} (h : zfOKw z a = true) :
    let c : ℝ := dq (z.getD 0 0)
    let a0 : ℝ := dq (z.getD 1 0) + dq (z.getD 2 0)
    z.all isFinW = true ∧ |a0 - Real.log (abs (Real.Gamma c))| ≤ |a0| / 2 ^ 106 ∧
      ∀ u : ℝ, u ≠ 0 → |u| ≤ dq (z.getD 3 0) →
        |pv (cellQ (z.drop 4)) u -
            (Real.log |Real.Gamma (c + u)| - Real.log |Real.Gamma c|) / u| ≤
          |pv (cellQ (z.drop 4)) u| / 2 ^ 73 := by
  intro c a0
  simp only [zfOKw, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfin, hR0⟩, hcm⟩, hRm⟩, hj⟩, hpoles⟩, h0⟩, hne⟩, hhd⟩, ha0⟩,
    hm⟩, hρ⟩, hrel⟩ := h
  have hpole : ∀ m : ℕ, dq (z.getD 0 0) ≠ -(m : ℚ) := by
    intro m e
    by_cases hm' : m ≤ a.j
    · have := (List.all_eq_true.1 hpoles) m (List.mem_range.2 (by omega))
      exact of_decide_eq_true this e
    · have h1 : ((a.j : ℚ)) + 1 ≤ m := by exact_mod_cast (by omega : a.j + 1 ≤ m)
      linarith only [h1, e, hcm]
  refine ⟨hfin, ?_, ?_⟩
  · have := a0OK_spec hpole ha0
    push_cast at this
    exact this
  intro u hu0 hu
  have hT : TM1 (dq (z.getD 3 0))
      (fun h => Real.log |Real.Gamma (c + h)| - Real.log |Real.Gamma c|)
      (zfT (dq (z.getD 0 0)) (dq (z.getD 3 0)) a) := by
    unfold zfT; rw [dite_eq_left hcm]
    exact tm1_zTMK a.B hcm hR0 hRm
      (fun i hi => of_decide_eq_true ((List.all_eq_true.1 hj) i (List.mem_range.2 hi)))
      a.N a.n a.K a.N'
  generalize zfT (dq (z.getD 0 0)) (dq (z.getD 3 0)) a = T0 at hT h0 hne hhd hrel
  replace hT := tm1_red1 hT (a.N' + 2) a.K h0
  generalize red1 (dq (z.getD 3 0)) (a.N' + 2) a.K T0 = T at hT hne hhd hrel
  have h2 := hT u hu
  simp only at h2
  have huR := abs_le.1 hu
  have hρR := (Rat.cast_le (K := ℝ)).2 hρ
  have h1 := relOK_spec a.m (-a.ρ) hrel hm (s := u) (by
      push_cast; linarith only [huR.1, hρR]) (by
      rw [pieces_cover hm]; linarith only [huR.2, hρR])
  have hp : pv T.p u = u * pv T.p.tail u := by
    cases hTp : T.p with
    | nil => exact absurd hTp hne
    | cons x t =>
      rw [hTp] at hhd; simp only [List.headI] at hhd
      simp [pv_cons, hhd]
  have hD : pv (padd (cellQ (z.drop 4)) (psmul (-1) T.p.tail)) u =
      pv (cellQ (z.drop 4)) u - pv T.p.tail u := by
    rw [pv_padd, pv_psmul]; push_cast; ring
  rw [hD] at h1
  set f := Real.log |Real.Gamma (c + u)| - Real.log |Real.Gamma c|
  have h3 : |pv T.p.tail u - f / u| ≤ T.e := by
    have e : pv T.p.tail u - f / u = -(f - pv T.p u) / u := by
      rw [hp]; field_simp; ring
    rw [e, abs_div, abs_neg, div_le_iff₀ (abs_pos.2 hu0)]
    exact h2
  have h4 := abs_sub_le (pv (cellQ (z.drop 4)) u) (pv T.p.tail u) (f / u)
  have he : (0 : ℝ) ≤ T.e := (abs_nonneg _).trans h3
  linarith only [h1, h3, h4, he]

end Mathri.Lgamma
