/-
The data of the `erfi` kernels as checks on rationals that generated certificates decide
(`Mathri.Special.Erfi.F32.Cert`, `Mathri.Special.Erfi.F64.Cert`).

* `ICell`: the cell `[i/16, (i + 1)/16]` of `g x = e^(-x²)·erfi x` around `(2i + 1)/32`: a fine
  polynomial `F`, its coefficients the integers `f` over `2^100`, and the words `ws` of the program's.
* `chainOK i`: the residual of `F_i` in the equation of `g` and its jump from `F_(i-1)` (from `0` for
  `i = 0`), so that `F_i` is within `(i + 1)·2^-70` of `g` on its cell (`chain`).
* `ICell.ok`: Horner's scheme on `ws` is within `2^-50·g` of `g` on the cell, and `g ≥ 1/64`.
* `smallOK`: `a·Q(a²)`, `Q` by Horner's scheme, against `erfi a` for `a ≤ 7/16`.
-/
module

public import Mathri.Special.Erfi.Real
public import Mathri.Erf.F32.Poly

@[expose] public section

namespace Mathri.Special.Erfi

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv)
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerE_nonneg hornerM_err)

/-- The value of a polynomial at a rational. -/
def evq : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * evq cs x

theorem evq_eq : ∀ (p : List ℚ) (x : ℚ), ((evq p x : ℚ) : ℝ) = pv p x
  | [], x => by simp [evq]
  | c :: cs, x => by simp only [evq, pv_cons]; push_cast; rw [evq_eq cs x]

/-- A cell: the fine polynomial over `2^100` and the program's words. -/
structure ICell where
  f : List ℤ
  ws : List ℕ

/-- The fine polynomial. -/
def ICell.F (e : ICell) : List ℚ := e.f.map fun z => (z : ℚ) / 2 ^ 100

/-- The center of the cell `i`. -/
def ctr (i : ℕ) : ℚ := (2 * i + 1) / 32

/-- `2/√π` as midpoint and radius. -/
def kq : ℚ × ℚ := enclMid (erfK0Encl 120)

theorem kq_spec : |kpi - kq.1| ≤ kq.2 := abs_sub_enclMid (erfK0Encl_contains 120)

/-- The residual of `F` in `g' = 2/√π - 2x·g` around `c`. -/
def resid (c : ℚ) (F : List ℚ) : List ℚ :=
  padd (padd (pder F) (psmul 2 (pmul [c, 1] F))) [-kq.1]

theorem resid_spec (c : ℚ) (F : List ℚ) (h : ℝ) :
    pv (resid c F) h = pv (pder F) h + 2 * (c + h) * pv F h - kq.1 := by
  simp only [resid, pv_padd, pv_psmul, pv_pmul, pv_cons, pv_nil]; push_cast; ring

/-- The checks of the chain at the cell `i`. -/
def chainOK (cells : List ICell) (i : ℕ) : Bool :=
  let F := (cells.getD i ⟨[], []⟩).F
  decide (pabs (resid (ctr i) F) (1 / 32) + kq.2 ≤ 1 / 2 ^ 68) &&
    decide (|(if i = 0 then 0 else evq (cells.getD (i - 1) ⟨[], []⟩).F (1 / 32)) -
      evq F (-(1 / 32))| ≤ 1 / 2 ^ 71)

/-- **The chain**: `F_i` is within `(i + 1)·2^-70` of `g` on its cell. -/
theorem chain {cells : List ICell} {N : ℕ}
    (hok : ((List.range N).all fun i => chainOK cells i) = true) :
    ∀ i < N, ∀ h : ℝ, |h| ≤ 1 / 32 →
      |pv (cells.getD i ⟨[], []⟩).F h - g (ctr i + h)| ≤ (i + 1) / 2 ^ 70 := by
  intro i
  induction i with
  | zero =>
    intro hi h hh
    have ho := List.all_eq_true.1 hok 0 (List.mem_range.2 hi)
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, ite_true] at ho
    obtain ⟨o1, o2⟩ := ho
    have o1' := (Rat.cast_le (K := ℝ)).2 o1
    have o2' := (Rat.cast_le (K := ℝ)).2 o2
    push_cast at o1' o2'
    rw [evq_eq] at o2'; push_cast at o2'
    have hc : ((ctr 0 : ℚ) : ℝ) = 1 / 32 := by unfold ctr; norm_num
    have hs := g_step (F := (cells.getD 0 ⟨[], []⟩).F) (c := ctr 0) (r := 1 / 32)
      (E := 1 / 2 ^ 71) (ε := 1 / 2 ^ 68) (by rw [hc]) (by positivity)
      (fun t ht => by
        have hr := abs_pv_le (r := 1 / 32) (s := t) (by push_cast; exact ht)
          (resid (ctr 0) (cells.getD 0 ⟨[], []⟩).F)
        have hk := kq_spec
        rw [resid_spec] at hr
        have := abs_sub_le (pv (pder (cells.getD 0 ⟨[], []⟩).F) t +
          2 * (ctr 0 + t) * pv (cells.getD 0 ⟨[], []⟩).F t) (kq.1 : ℝ) kpi
        rw [abs_sub_comm (kq.1 : ℝ) kpi] at this
        linarith only [this, hr, hk, o1'])
      (by
        rw [hc, sub_self, g, erfi_zero, mul_zero, sub_zero]
        rw [zero_sub, abs_neg] at o2'; exact o2') hh
    refine hs.trans ?_
    norm_num
  | succ i ih =>
    intro hi h hh
    have hp := ih (by omega) (1 / 32) (by rw [abs_of_pos (by norm_num)])
    have ho := List.all_eq_true.1 hok (i + 1) (List.mem_range.2 hi)
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel] at ho
    obtain ⟨o1, o2⟩ := ho
    have o1' := (Rat.cast_le (K := ℝ)).2 o1
    have o2' := (Rat.cast_le (K := ℝ)).2 o2
    push_cast at o1' o2'
    rw [evq_eq, evq_eq] at o2'; push_cast at o2'
    have hc : ((ctr (i + 1) : ℚ) : ℝ) = (2 * i + 3) / 32 := by unfold ctr; push_cast; ring
    have hc' : ((ctr i : ℚ) : ℝ) = (2 * i + 1) / 32 := by unfold ctr; push_cast; ring
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hs := g_step (F := (cells.getD (i + 1) ⟨[], []⟩).F) (c := ctr (i + 1)) (r := 1 / 32)
      (E := (i + 1) / 2 ^ 70 + 1 / 2 ^ 71) (ε := 1 / 2 ^ 68)
      (by rw [hc]; linarith only [hi0]) (by positivity)
      (fun t ht => by
        have hr := abs_pv_le (r := 1 / 32) (s := t) (by push_cast; exact ht)
          (resid (ctr (i + 1)) (cells.getD (i + 1) ⟨[], []⟩).F)
        have hk := kq_spec
        rw [resid_spec] at hr
        have := abs_sub_le (pv (pder (cells.getD (i + 1) ⟨[], []⟩).F) t +
          2 * (ctr (i + 1) + t) * pv (cells.getD (i + 1) ⟨[], []⟩).F t) (kq.1 : ℝ) kpi
        rw [abs_sub_comm (kq.1 : ℝ) kpi] at this
        linarith only [this, hr, hk, o1'])
      (by
        rw [show ((ctr (i + 1) : ℚ) : ℝ) - 1 / 32 = ctr i + 1 / 32 by rw [hc, hc']; ring]
        have := abs_sub_le (pv (cells.getD (i + 1) ⟨[], []⟩).F (-(1 / 32)))
          (pv (cells.getD i ⟨[], []⟩).F (1 / 32)) (g (ctr i + 1 / 32))
        rw [abs_sub_comm] at o2'
        linarith only [this, hp, o2']) hh
    refine hs.trans ?_
    push_cast
    linarith only [hi0]

/-! ## The program's polynomials -/

/-- A lower bound of `g` on the cell, below `2^-60` of `F`. -/
def ICell.lo (e : ICell) : ℚ := e.F.headD 0 - 1 / 32 * pabs e.F.tail (1 / 32) - 1 / 2 ^ 60

/-- The checks of the program's words. -/
def ICell.ok (e : ICell) : Bool :=
  e.ws.all isFinW && decide (e.ws ≠ []) && (e.ws.map dq).all (fun q => decide (|q| ≤ 8)) &&
    decide (hornerE (1 / 32) (e.ws.map dq) +
      pbnd (padd (e.ws.map dq) (psmul (-1) e.F)) (-(1 / 32)) (1 / 64) 4 + 1 / 2 ^ 60 ≤
        1 / 2 ^ 50 * e.lo) && decide (1 / 64 ≤ e.lo)

/-- **A cell of the program**, in any mode. -/
theorem ICell.ok_spec {e : ICell} (hok : e.ok = true) {G : ℝ → ℝ}
    (hG : ∀ h : ℝ, |h| ≤ 1 / 32 → |pv e.F h - G h| ≤ 1 / 2 ^ 60) (m : IR.Mode) {h : Binary64}
    (hh : Fin64 h) (hr : |val h| ≤ 1 / 32) :
    Fin64 (hornerM m h e.ws) ∧ |val (hornerM m h e.ws) - G (val h)| ≤ 1 / 2 ^ 50 * G (val h) ∧
      1 / 64 ≤ G (val h) := by
  simp only [ICell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hfin, hne⟩, h8⟩, hb⟩, h64⟩ := hok
  have h8' : ∀ c ∈ e.ws.map dq, |c| ≤ 8 := by
    intro c hc; exact of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne' : e.ws.map dq ≠ [] := by simpa using hne
  have hr' : |val h| ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; exact hr
  obtain ⟨hf, he⟩ := hornerM_err m (R := 1 / 32) (by norm_num) (by norm_num) hh hr'
    (forall₂_dq hfin) h8' hne'
  rw [hornerR_eq_pv] at he
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have hp := abs_pv_le_pbnd (padd (e.ws.map dq) (psmul (-1) e.F)) (w := 1 / 64) (by norm_num)
    (s := val h) 4 (-(1 / 32)) (by push_cast; linarith only [r1]) (by push_cast; linarith only [r2])
  rw [pv_padd, pv_psmul] at hp
  have hg := hG _ hr
  have hlo : (e.lo : ℝ) ≤ G (val h) := by
    have h1 : (e.lo : ℝ) = (e.F.headD 0 : ℚ) - 1 / 32 * (pabs e.F.tail (1 / 32) : ℚ) - 1 / 2 ^ 60 := by
      unfold ICell.lo; push_cast; ring
    have h2 : pv e.F (val h) = (e.F.headD 0 : ℚ) + val h * pv e.F.tail (val h) := by
      cases e.F <;> simp
    have h3 := abs_pv_le hr' e.F.tail
    have h4 : |val h * pv e.F.tail (val h)| ≤ 1 / 32 * (pabs e.F.tail (1 / 32) : ℚ) := by
      rw [abs_mul]; exact mul_le_mul hr h3 (abs_nonneg _) (by norm_num)
    rw [h1]
    linarith only [(abs_le.1 hg).2, (abs_le.1 h4).1, h2]
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  have h64' := (Rat.cast_le (K := ℝ)).2 h64
  push_cast at hb' h64' hp
  refine ⟨hf, ?_, by linarith only [h64', hlo]⟩
  have t1 := abs_sub_le (val (hornerM m h e.ws)) (pv (e.ws.map dq) (val h)) (G (val h))
  have t2 := abs_sub_le (pv (e.ws.map dq) (val h)) (pv e.F (val h)) (G (val h))
  rw [show pv (e.ws.map dq) (val h) + -1 * pv e.F (val h) =
    pv (e.ws.map dq) (val h) - pv e.F (val h) by ring] at hp
  linarith only [t1, t2, he, hp, hg, hb', hlo]

/-! ## Near `0` -/

/-- The error of the derivative of `a·Q(a²)` for `a² ≤ 49/256`, with `M` terms of `e^z`. -/
def smallErr (Q : List ℚ) (M : ℕ) : ℚ :=
  pabs (padd (padd Q (psmul 2 (0 :: pder Q))) (psmul (-kq.1) (pexpT [0, 1] M))) (49 / 256) +
    kq.2 * pabs (pexpT [0, 1] M) (49 / 256) +
    2 * ((49 / 256) ^ M * ((M + 1) / (M.factorial * M)))

/-- The checks of the small path. -/
def smallOK (ws : List ℕ) (M : ℕ) : Bool :=
  ws.all isFinW && decide (ws ≠ []) && (ws.map dq).all (fun q => decide (|q| ≤ 8)) &&
    decide (0 < M) && decide (pabs (ws.map dq) (49 / 256) + hornerE (49 / 256) (ws.map dq) ≤ 100) &&
    decide (hornerE (49 / 256) (ws.map dq) + smallErr (ws.map dq) M ≤ 1 / 2 ^ 51)

/-- The small path: Horner's scheme at a binary64 `|z| ≤ 49/256` against `Q(z)`, and `a·Q(a²)`
against `erfi a`. -/
theorem smallOK_split {ws : List ℕ} {M : ℕ} (hok : smallOK ws M = true) (m : IR.Mode)
    {z : Binary64} (hz : Fin64 z) (hzr : |val z| ≤ 49 / 256) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 7 / 16) :
    Fin64 (hornerM m z ws) ∧ |val (hornerM m z ws)| ≤ 100 ∧ ∃ E₁ E₂ : ℝ,
      |val (hornerM m z ws) - pv (ws.map dq) (val z)| ≤ E₁ ∧
      |a * pv (ws.map dq) (a ^ 2) - erfi a| ≤ E₂ * a ∧ E₁ + E₂ ≤ 1 / 2 ^ 51 := by
  simp only [smallOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hfin, hne⟩, h8⟩, hM⟩, h100⟩, hb⟩ := hok
  have h8' : ∀ c ∈ ws.map dq, |c| ≤ 8 := by
    intro c hc; exact of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne' : ws.map dq ≠ [] := by simpa using hne
  have hsq : ∀ {t : ℝ}, |t| ≤ 7 / 16 → |t ^ 2| ≤ 49 / 256 := fun {t} ht => by
    rw [abs_pow]
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    norm_num at this ⊢; exact this
  replace hzr : |val z| ≤ ((49 / 256 : ℚ) : ℝ) := by push_cast; exact hzr
  obtain ⟨hf, he⟩ := hornerM_err m (R := 49 / 256) (by norm_num) (by norm_num) hz hzr
    (forall₂_dq hfin) h8' hne'
  rw [hornerR_eq_pv] at he
  set Q := ws.map dq with hQ
  have hk1 := kpi_one
  have hk2 := kpi_two
  have hst := small_step (Q := Q) (r := 7 / 16) (ε := smallErr Q M) (fun t ht => by
    have hz2 := hsq ht
    have hz2' : |t ^ 2| ≤ ((49 / 256 : ℚ) : ℝ) := by push_cast; exact hz2
    have p1 := abs_pv_le hz2' (padd (padd Q (psmul 2 (0 :: pder Q)))
      (psmul (-kq.1) (pexpT [0, 1] M)))
    have p2 := abs_pv_le hz2' (pexpT [0, 1] M)
    have p3 := Real.exp_bound (x := t ^ 2) (n := M) (hz2.trans (by norm_num)) hM
    have e0 : pv [0, 1] (t ^ 2) = t ^ 2 := by simp
    have p4 := pv_pexpT [0, 1] (t ^ 2) M
    rw [e0] at p4
    rw [← p4] at p3
    simp only [pv_padd, pv_psmul, pv_cons] at p1
    push_cast at p1
    set T := pv (pexpT [0, 1] M) (t ^ 2) with hT
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hz2 M
    have hfac : (0 : ℝ) ≤ ((M : ℝ) + 1) / (M.factorial * M) := by positivity
    have p5 : |Real.exp (t ^ 2) - T| ≤ (49 / 256) ^ M * (((M : ℝ) + 1) / (M.factorial * M)) := by
      refine p3.trans ?_
      have := mul_le_mul_of_nonneg_right hpow hfac
      push_cast at this ⊢; exact this
    have q1 : |(kq.1 - kpi) * T| ≤ kq.2 * (pabs (pexpT [0, 1] M) (49 / 256) : ℚ) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul kq_spec p2 (abs_nonneg _) ((abs_nonneg _).trans kq_spec)
    have q2 : |kpi * (T - Real.exp (t ^ 2))| ≤
        2 * ((49 / 256) ^ M * (((M : ℝ) + 1) / (M.factorial * M))) := by
      rw [abs_mul, abs_of_pos (by linarith only [hk1] : 0 < kpi), abs_sub_comm]
      exact mul_le_mul hk2 p5 (abs_nonneg _) (by norm_num)
    have e1 : pv Q (t ^ 2) + 2 * t ^ 2 * pv (pder Q) (t ^ 2) - kpi * Real.exp (t ^ 2) =
        (pv Q (t ^ 2) + 2 * (0 + t ^ 2 * pv (pder Q) (t ^ 2)) + -kq.1 * T) + (kq.1 - kpi) * T +
          kpi * (T - Real.exp (t ^ 2)) := by ring
    have t1 := abs_add_le ((pv Q (t ^ 2) + 2 * (0 + t ^ 2 * pv (pder Q) (t ^ 2)) + -kq.1 * T) +
      (kq.1 - kpi) * T) (kpi * (T - Real.exp (t ^ 2)))
    have t2 := abs_add_le (pv Q (t ^ 2) + 2 * (0 + t ^ 2 * pv (pder Q) (t ^ 2)) + -kq.1 * T)
      ((kq.1 - kpi) * T)
    rw [e1]
    unfold smallErr
    push_cast
    linarith only [t1, t2, p1, q1, q2]) (a := a) (by rw [abs_of_nonneg ha0]; exact ha)
  rw [abs_of_nonneg ha0] at hst
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at hb'
  refine ⟨hf, ?_, _, _, he, hst, hb'⟩
  have hp := abs_pv_le hzr Q
  have h100' := (Rat.cast_le (K := ℝ)).2 h100
  push_cast at h100'
  have t1 := abs_sub_abs_le_abs_sub (val (hornerM m z ws)) (pv Q (val z))
  linarith only [t1, he, hp, h100']

/-- `a·Q(a²)` against `erfi a`: Horner's scheme `y` at a binary64 `z = a²`. -/
theorem smallOK_spec {ws : List ℕ} {M : ℕ} (hok : smallOK ws M = true) (m : IR.Mode)
    {z : Binary64} (hz : Fin64 z) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 7 / 16) (hza : val z = a ^ 2) :
    Fin64 (hornerM m z ws) ∧ |a * val (hornerM m z ws) - erfi a| ≤ 1 / 2 ^ 51 * erfi a ∧
      |val (hornerM m z ws)| ≤ 100 := by
  obtain ⟨hf, h100, E₁, E₂, he, hst, hb⟩ := smallOK_split hok m hz (by
    rw [hza, abs_of_nonneg (sq_nonneg a)]
    have := pow_le_pow_left₀ ha0 ha 2
    norm_num at this ⊢; exact this) ha0 ha
  refine ⟨hf, ?_, h100⟩
  rw [hza] at he
  have hle := le_erfi ha0
  have t1 := abs_sub_le (a * val (hornerM m z ws)) (a * pv (ws.map dq) (a ^ 2)) (erfi a)
  rw [← mul_sub, abs_mul, abs_of_nonneg ha0] at t1
  have t2 := mul_le_mul_of_nonneg_left he ha0
  have t3 := mul_le_mul_of_nonneg_left hb ha0
  linarith only [t1, t2, t3, hst, hle]

/-- A polynomial moves by at most the bound of its derivative. -/
theorem pv_lip (P : List ℚ) {r : ℚ} {s t : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ r) :
    |pv P s - pv P t| ≤ (pabs (pder P) r : ℚ) * |s - t| := by
  have := (convex_Icc (-(r : ℝ)) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hasDerivAt_pv P u).hasDerivWithinAt) (fun u hu => by
      rw [Real.norm_eq_abs]; exact abs_pv_le (abs_le.2 ⟨hu.1, hu.2⟩) (pder P))
    (abs_le.1 ht) (abs_le.1 hs)
  exact this

end Mathri.Special.Erfi
