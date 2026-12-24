/-
A cell of `mathri_lgammaf_cr` (`Mathri.Lgamma.F32.CR.Estrin.Spec`): a polynomial of degree 11 by
Estrin's scheme with FMA against `log |R(q, x)|` (`Mathri.Tgamma.cellR`), that is
`log |Γ(x)·(x - q)|` next to a pole and `log Γ(x)` elsewhere:

    log |R| = log Γ(3 + t) - Σ log |t + a|,   t = t₀ + h,   the offsets `a` of `Mathri.Tgamma.denA`
    log |t + a| = log |t₀ + a| + log (1 + h/(t₀ + a))

The check `lcellOK` compares the coefficients with the Taylor model of `log Γ(3 + t)` on
`|t| ≤ 9/16`, the logarithms' series and one enclosure of `log (Π|t₀ + a|/2)` (`lcellOK_spec`).
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.Check
public import Mathri.Real.LogGammaTM1
public import FloatLib.Numerics.Enclosure.Elementary.Image

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real Mathri.F64 Mathri.Erf Mathri.Tgamma FloatLib.Floats FloatLib.Numerics

/-- Estrin's scheme of degree 11. -/
def est12 : Tr := .fma .h4 (.fma .h4 (.quad 8) (.quad 4)) (.quad 0)

theorem est12_real (h : ℝ) {cs : List ℚ} (hl : cs.length = 12) : est12.real h cs = pv cs h := by
  match cs, hl with
  | [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], _ =>
    simp only [est12, Tr.quad, Tr.h4, Tr.h2, Tr.real, pv_cons, pv_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    ring

/-- `W` is a Taylor model of `log Γ(3 + h) - log 2` on `|h| ≤ 9/16`. -/
def LogGammaWTM (W : TMod) : Prop :=
  TM (9 / 16) (fun h => Real.log (Real.Gamma (3 + h)) - Real.log 2) W

theorem tm_lgW (N n K : ℕ) : LogGammaWTM (lgW N n K) := by
  have hL := tm_up (tm_lgTM (c := 3) (r := 9 / 16) (by norm_num) (by norm_num) (by norm_num) N n K) K
  have h3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  intro h hh
  have := hL h hh
  simp only at this ⊢
  push_cast at this
  rw [h3] at this; exact this

/-- `Π |t₀ + a|`. -/
def denK (t₀ : ℚ) : List ℤ → ℚ
  | [] => 1
  | a :: l => |t₀ + a| * denK t₀ l

/-- `Σ log (1 + h/(t₀ + a))`. -/
def denL (t₀ : ℚ) : List ℤ → TMod
  | [] => ⟨[], 0⟩
  | a :: l => tmAdd (lnTM1 (t₀ + a) (1 / 16) 20) (denL t₀ l)

/-- The offsets stay away from `0`. -/
def denOK (t₀ : ℚ) (l : List ℤ) : Bool := l.all fun a => decide (1 / 16 < |t₀ + a|)

private theorem den_spec {t₀ : ℚ} {h : ℝ} (hh : |h| ≤ 1 / 16) : ∀ {l : List ℤ}, denOK t₀ l = true →
    0 < denK t₀ l ∧ (0 : ℝ) ≤ (denL t₀ l).e ∧ ∃ s : ℝ,
      Real.log |(l.map fun a : ℤ => (t₀ + h) + (a : ℝ)).prod| = Real.log (denK t₀ l) + s ∧
      (l.map fun a : ℤ => (t₀ + h) + (a : ℝ)).prod ≠ 0 ∧ |s - pv (denL t₀ l).p h| ≤ (denL t₀ l).e
  | [], _ => ⟨one_pos, by simp [denL], 0, by simp [denK], by simp, by simp [denL]⟩
  | a :: l, hok => by
    simp only [denOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨k0, e0, s, hs, hne, he⟩ := den_spec (l := l) hh hok.2
    have ha : t₀ + a ≠ 0 := fun h0 => by
      have := hok.1; rw [h0, abs_zero] at this; norm_num at this
    have haR : (t₀ : ℝ) + a ≠ 0 := by exact_mod_cast ha
    have ha16 : 1 / 16 < |(t₀ : ℝ) + a| := by
      have := (Rat.cast_lt (K := ℝ)).2 hok.1; push_cast at this; exact this
    have hx : |h / ((t₀ : ℝ) + a)| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.2 haR)]; exact hh.trans_lt ha16
    have h1 : 0 < 1 + h / ((t₀ : ℝ) + a) := by linarith only [(abs_lt.1 hx).1]
    have t1 := tm1_lnTM1 (a := t₀ + a) (r := 1 / 16) ha (by norm_num) hok.1 20 h (by push_cast; exact hh)
    have ef : (t₀ + h) + (a : ℝ) = ((t₀ : ℝ) + a) * (1 + h / ((t₀ : ℝ) + a)) := by field_simp; ring
    have el : (0 : ℝ) ≤ (lnTM1 (t₀ + a) (1 / 16) 20).e := by
      have h3 : (1 / 16 : ℚ) / |t₀ + a| < 1 := (div_lt_one (abs_pos.2 ha)).2 hok.1
      have : (0 : ℚ) ≤ (lnTM1 (t₀ + a) (1 / 16) 20).e := by
        unfold lnTM1
        exact div_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (by linarith only [h3]))
      exact_mod_cast this
    refine ⟨mul_pos (abs_pos.2 ha) k0, by simp only [denL, tmAdd]; push_cast; exact add_nonneg el e0,
      Real.log (1 + h / ((t₀ : ℝ) + a)) + s, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, abs_mul, Real.log_mul (abs_ne_zero.2 (by
        rw [ef]; exact mul_ne_zero haR h1.ne')) (abs_ne_zero.2 hne), hs, ef, abs_mul,
        Real.log_mul (abs_ne_zero.2 haR) (abs_ne_zero.2 h1.ne'), abs_of_pos h1]
      have k0R : (0 : ℝ) < denK t₀ l := by exact_mod_cast k0
      simp only [denK]; push_cast
      rw [Real.log_mul (abs_ne_zero.2 haR) k0R.ne']; ring
    · rw [List.map_cons, List.prod_cons, ef]
      exact mul_ne_zero (mul_ne_zero haR h1.ne') hne
    · simp only [denL, tmAdd, pv_padd]; push_cast at t1 ⊢
      have e : Real.log (1 + h / ((t₀ : ℝ) + a)) + s - (pv (lnTM1 (t₀ + a) (1 / 16) 20).p h +
          pv (denL t₀ l).p h) = (Real.log (1 + h / ((t₀ : ℝ) + a)) - pv (lnTM1 (t₀ + a) (1 / 16) 20).p h) +
          (s - pv (denL t₀ l).p h) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (t1.trans ?_) he)
      exact mul_le_of_le_one_right el (hh.trans (by norm_num))

/-- The data of a check: the polynomial in multiples of `2^-160`, `log (Π|t₀ + a|/2)` in multiples of
`2^-80`, and the parts of width `2/2^s`. -/
structure PoleCell where
  s : ℕ
  k : ℤ
  A : List ℤ

/-- The model of `log |R|`, but for its constant `k`. -/
def lcellP (W : TMod) (i : ℕ) (k : ℚ) : List ℚ :=
  padd (padd (pshift W.p (cellT i)) (psmul (-1) (denL (cellT i) (denA (cellQ i))).p)) [-k]

/-- The check of the cell `i`. -/
def lcellOK (W : TMod) (ws : List ℕ) (i : ℕ) (C : PoleCell) : Bool :=
  let K := denK (cellT i) (denA (cellQ i)) / 2
  ws.all isFinW && decide (ws.length = 12) && decide (4 ≤ C.s) &&
    denOK (cellT i) (denA (cellQ i)) && decide (0 < K) &&
    decide (C.k / 2 ^ 80 - 1 / 2 ^ 70 ≤ (Enclosure.log K 90).lo) &&
    decide ((Enclosure.log K 90).hi ≤ C.k / 2 ^ 80 + 1 / 2 ^ 70) &&
    decide (pabs (padd (padd (ws.map dq) (psmul (-1) (lcellP W i (C.k / 2 ^ 80))))
      (psmul (-1) (C.A.map fun z : ℤ => (z : ℚ) / 2 ^ 160))) (1 / 16) + W.e +
        (denL (cellT i) (denA (cellQ i))).e ≤ 1 / 2 ^ 56) &&
    (List.range (2 ^ (C.s - 4))).all (chebZOK C.A 160 C.s (2 ^ (C.s - 4)) (1 / 2 ^ 50)) &&
    est12.ok (-1 / 16) (1 / 16) (ws.map dq) &&
    decide ((est12.bnd (-1 / 16) (1 / 16) (ws.map dq)).mag ≤ 3) &&
    decide ((est12.bnd (-1 / 16) (1 / 16) (ws.map dq)).e ≤ 1 / 2 ^ 50)

/-- **A cell**: absolute accuracy `17/2^53`. -/
theorem lcellOK_spec {W : TMod} (hW : LogGammaWTM W) {ws : List ℕ} {i : ℕ} {C : PoleCell}
    (hok : lcellOK W ws i C = true) (hi : i < 44) {h : Binary64} (hf : Fin64 h)
    (hr : |val h| ≤ 1 / 16) {x : ℝ} (hx : x = (((i : ℤ) - 19 : ℤ) : ℝ) / 8 + val h)
    (ht : |x - cellQ i| ≤ 9 / 16) (h0 : x - cellQ i ≠ 0) :
    Fin64 (est12.flt h ws) ∧ |val (est12.flt h ws)| ≤ 4 ∧
      |val (est12.flt h ws) - Real.log (|cellR (cellQ i) x|)| ≤ 17 / 2 ^ 53 := by
  simp only [lcellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfin, hl⟩, hs4⟩, hden⟩, hK0⟩, k1⟩, k2⟩, hA⟩, hch⟩, hTok⟩, hm⟩, he⟩ := hok
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have hq : ∀ i < 44, -2 ≤ cellQ i ∧ cellQ i ≤ 3 := by decide
  obtain ⟨q1, q2⟩ := hq i hi
  set q := cellQ i with hqd
  have htx : x - q = (cellT i : ℝ) + val h := by
    rw [hx]; unfold cellT; push_cast; ring
  -- the scheme
  have hold := Tr.spec hf (a := -1 / 16) (b := 1 / 16) (by push_cast; linarith only [h1])
    (by push_cast; exact h2) (getD_dq hfin) est12 hTok
  have hm' := (Rat.cast_le (K := ℝ)).2 hm
  have he' := (Rat.cast_le (K := ℝ)).2 he
  push_cast at hm' he'
  have hy4 : |val (est12.flt h ws)| ≤ 4 := by
    refine hold.abs_le.2.1.trans ?_
    have h3 : (1 : ℝ) / 2 ^ 50 ≤ 1 := by norm_num
    linarith only [hm', he', h3]
  obtain ⟨yf, -, -, ye⟩ := hold
  rw [est12_real _ (by simpa using hl)] at ye
  refine ⟨yf, hy4, ?_⟩
  -- the logarithm of `R`
  obtain ⟨dk0, de0, s, hs, hne, hse⟩ := den_spec (h := val h) hr hden
  have hRD := cellR_mul_den q1 q2 ht h0
  have hDe : denR q (x - q) = ((denA q).map fun a : ℤ => (cellT i + val h) + (a : ℝ)).prod := by
    rw [denR, htx]
  have hG0 : 0 < Real.Gamma (3 + (x - q)) := Real.Gamma_pos_of_pos (by linarith only [(abs_le.1 ht).1])
  have hR0 : cellR q x ≠ 0 := fun h3 => by rw [h3, zero_mul] at hRD; exact hG0.ne hRD
  have hlog : Real.log |cellR q x| = Real.log (Real.Gamma (3 + (x - q))) -
      (Real.log (denK (cellT i) (denA q)) + s) := by
    have h3 := congrArg (fun z => Real.log |z|) hRD
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 hR0) (abs_ne_zero.2 (by rw [hDe]; exact hne)), hDe, hs,
      abs_of_pos hG0] at h3
    linarith only [h3]
  have hK : Real.log ((denK (cellT i) (denA q) / 2 : ℚ) : ℝ) =
      Real.log (denK (cellT i) (denA q)) - Real.log 2 := by
    push_cast; exact Real.log_div (by exact_mod_cast dk0.ne') two_ne_zero
  have hKe := (Enclosure.converges_log hK0).contains 90
  have k1' := (Rat.cast_le (K := ℝ)).2 k1
  have k2' := (Rat.cast_le (K := ℝ)).2 k2
  push_cast at k1' k2'
  have hk : |Real.log ((denK (cellT i) (denA q) / 2 : ℚ) : ℝ) - C.k / 2 ^ 80| ≤ 1 / 2 ^ 70 := by
    rw [abs_le]; constructor
    · linarith only [hKe.1, k1']
    · linarith only [hKe.2, k2']
  rw [hK] at hk
  -- the polynomial of the check
  obtain ⟨z1, z2⟩ := toZ_fix C.A
  obtain ⟨T, hT, t1, t2⟩ := cell_part hs4 hr
  have b1 := chebZOK_spec (e := 1 / 2 ^ 50) z1
    (by rw [z2]; exact List.all_eq_true.1 hch T (List.mem_range.2 hT)) t1 t2
  have b2 := abs_pv_le (r := 1 / 16) (s := val h) (by push_cast; exact hr)
    (padd (padd (ws.map dq) (psmul (-1) (lcellP W i (C.k / 2 ^ 80))))
      (psmul (-1) (C.A.map fun z : ℤ => (z : ℚ) / 2 ^ 160)))
  have b3 := hW (x - q) (by push_cast; exact ht)
  simp only at b3
  have e3 : pv (lcellP W i (C.k / 2 ^ 80)) (val h) = pv W.p (x - q) +
      -1 * pv (denL (cellT i) (denA q)).p (val h) + -(C.k / 2 ^ 80) := by
    rw [lcellP, pv_padd, pv_padd, pv_psmul, pv_pshift, ← htx]
    simp only [pv_cons, pv_nil, mul_zero, add_zero]; push_cast; rfl
  rw [pv_padd, pv_padd, pv_psmul, pv_psmul, e3] at b2
  have hA' := (Rat.cast_le (K := ℝ)).2 hA
  push_cast at b1 b2 hA'
  set Z := pv (C.A.map fun z : ℤ => (z : ℚ) / 2 ^ 160) (val h)
  set P := pv (ws.map dq) (val h)
  set w := pv W.p (x - q)
  set dl := pv (denL (cellT i) (denA q)).p (val h)
  have e : val (est12.flt h ws) - Real.log |cellR q x| = (val (est12.flt h ws) - P) + Z +
      (P + -1 * (w + -1 * dl + -(C.k / 2 ^ 80)) + -1 * Z) +
      -(Real.log (Real.Gamma (3 + (x - q))) - Real.log 2 - w) + (s - dl) +
      (Real.log (denK (cellT i) (denA q)) - Real.log 2 - C.k / 2 ^ 80) := by rw [hlog]; ring
  rw [e]
  have a6 : ∀ a b c d f g : ℝ, |a + b + c + d + f + g| ≤ |a| + |b| + |c| + |d| + |f| + |g| :=
    fun a b c d f g => (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
        le_rfl)) le_rfl)) le_rfl)
  refine (a6 _ _ _ _ _ _).trans ?_
  rw [abs_neg]
  have tot : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 50 + 1 / 2 ^ 56 + 1 / 2 ^ 70 ≤ 17 / 2 ^ 53 := by norm_num
  linarith only [ye, he', b1, b2, b3, hA', hse, hk, tot]

end Mathri.Lgamma
