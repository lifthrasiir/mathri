/-
`|R(A) - tanh A| ≤ Ka·tanh A` for a rational function `R = ap/aq` (coefficient lists over `ℚ`),
by exact polynomial arithmetic on cells that the kernel runs (`decide +kernel`):

* on a cell `|A - c| ≤ h` of `[1/8, Xc]`, `e^(-2A) = e^(-2c)·e^(-2t)` with `e^(-2c)` in `[l, u]`
  and `e^(-2t)` between Taylor's polynomials `tl` and `tu`; the two inequalities, linear in
  `e^(-2A)`, become polynomial ones in `t` (`eCellOK`), and the next cell's `[l, u]` follows by
  one product with an enclosure of `e^(-4h)` (`eCellsOK`);
* below `1/8`, `tanh A` is within `A·2^-58` of `A·T(A²)` (`Mathri.Sinh.tanh_poly`), and the check is
  `|P(S) - Q(S)·T(S)| ≤ Kp·Q(S)` on cells of `S = A²` (`sCellOK`).

A polynomial is bounded on `|t| ≤ h` by its quadratic part, exactly (`loQ`), and the rest by the
absolute values of its coefficients (`loB`).
-/
module

public import Mathri.Real.Tanh
public import Mathri.Sinh.F32.RatTanh

@[expose] public section

namespace Mathri.Sinh.Cell

open Mathri.Sinh

/-! ## Polynomials over `ℚ` -/

def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)

def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

/-- `p(c + t)` as a polynomial in `t`. -/
def pshift (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => padd [a] (pmul [c, 1] (pshift c p))

/-- `p(A²)` as a polynomial in `A`. -/
def peven : List ℚ → List ℚ
  | [] => []
  | c :: p => c :: 0 :: peven p

theorem hb_nil (x : ℝ) : hb [] x = 0 := rfl
theorem hb_cons (c : ℚ) (p : List ℚ) (x : ℝ) : hb (c :: p) x = c + x * hb p x := rfl

theorem hb_padd (p q : List ℚ) (x : ℝ) : hb (padd p q) x = hb p x + hb q x := by
  induction p generalizing q with
  | nil => simp [padd, hb_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, hb_nil]
    | cons b q => simp only [padd, hb_cons, ih]; push_cast; ring

theorem hb_pscale (c : ℚ) (p : List ℚ) (x : ℝ) : hb (pscale c p) x = c * hb p x := by
  induction p with
  | nil => simp [pscale, hb_nil]
  | cons a p ih =>
    simp only [pscale, List.map_cons, hb_cons] at ih ⊢; rw [ih]; push_cast; ring

theorem hb_pmul (p q : List ℚ) (x : ℝ) : hb (pmul p q) x = hb p x * hb q x := by
  induction p with
  | nil => simp [pmul, hb_nil]
  | cons a p ih =>
    simp only [pmul, hb_padd, hb_pscale, hb_cons, ih]; push_cast; ring

theorem hb_pshift (c : ℚ) (p : List ℚ) (t : ℝ) : hb (pshift c p) t = hb p (c + t) := by
  induction p with
  | nil => simp [pshift, hb_nil]
  | cons a p ih =>
    simp only [pshift, hb_padd, hb_pmul, hb_cons, hb_nil, ih]; push_cast; ring

theorem hb_peven (p : List ℚ) (A : ℝ) : hb (peven p) A = hb p (A ^ 2) := by
  induction p with
  | nil => simp [peven, hb_nil]
  | cons a p ih => simp only [peven, hb_cons, ih]; push_cast; ring

/-- `hornerR` from `c` is `hb` of `c :: ds`. -/
theorem hornerR_hb (S : ℝ) (c : ℚ) (ds : List ℚ) :
    Mathri.Kernel.hornerR S (c : ℝ) (ds.map (fun q : ℚ => (q : ℝ))) = hb (c :: ds) S := by
  induction ds generalizing c with
  | nil => simp [Mathri.Kernel.hornerR, hb_cons, hb_nil]
  | cons d ds ih =>
    simp only [List.map_cons, Mathri.Kernel.hornerR, ih, hb_cons]; ring

/-! ## Bounds on `|t| ≤ h` -/

theorem hbAbs_nonneg' (cs : List ℚ) {b : ℚ} (hb0 : 0 ≤ b) : 0 ≤ hbAbs cs b := by
  induction cs with
  | nil => simp [hbAbs]
  | cons c cs ih => simp only [hbAbs]; have := abs_nonneg c; positivity

theorem hb_abs_le' (cs : List ℚ) {x : ℝ} {b : ℚ} (h1 : |x| ≤ b) : |hb cs x| ≤ hbAbs cs b := by
  have hb0 : (0 : ℝ) ≤ b := (abs_nonneg x).trans h1
  induction cs with
  | nil => simp [hb, hbAbs]
  | cons c cs ih =>
    simp only [hb, hbAbs]; push_cast
    have hB : (0 : ℝ) ≤ (hbAbs cs b : ℝ) := by
      exact_mod_cast hbAbs_nonneg' cs (by exact_mod_cast hb0)
    calc |(c : ℝ) + x * hb cs x| ≤ |(c : ℝ)| + |x| * |hb cs x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      _ ≤ |(c : ℝ)| + b * (hbAbs cs b : ℝ) := by
          have := mul_le_mul h1 ih (abs_nonneg _) hb0; linarith only [this]

/-- A lower bound of `c0 + c1·t + c2·t²` on `|t| ≤ h`. -/
def loQ (c0 c1 c2 h : ℚ) : ℚ :=
  if 0 < c2 then max (c0 - |c1| * h + min 0 c2 * h * h) (c0 - c1 * c1 / (4 * c2))
  else c0 - |c1| * h + min 0 c2 * h * h

theorem loQ_le (c0 c1 c2 h : ℚ) {t : ℝ} (ht : |t| ≤ h) :
    (loQ c0 c1 c2 h : ℝ) ≤ c0 + c1 * t + c2 * t ^ 2 := by
  have hh : (0 : ℝ) ≤ h := (abs_nonneg t).trans ht
  have ht2 : t ^ 2 ≤ (h : ℝ) * h := by
    have := abs_le.1 ht; nlinarith only [this.1, this.2, hh]
  have a : (c0 : ℝ) - |(c1 : ℝ)| * h + min 0 (c2 : ℝ) * h * h ≤ c0 + c1 * t + c2 * t ^ 2 := by
    have k1 : -(|(c1 : ℝ)| * h) ≤ c1 * t := by
      have := abs_mul (c1 : ℝ) t
      have k := neg_abs_le ((c1 : ℝ) * t)
      have k' : |(c1 : ℝ)| * |t| ≤ |(c1 : ℝ)| * h := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      linarith only [this, k, k']
    have k2 : min 0 (c2 : ℝ) * h * h ≤ c2 * t ^ 2 := by
      rcases le_total 0 (c2 : ℝ) with hc | hc
      · rw [min_eq_left hc]; simp only [zero_mul]; positivity
      · rw [min_eq_right hc, mul_assoc]
        exact mul_le_mul_of_nonpos_left ht2 hc
    linarith only [k1, k2]
  unfold loQ
  split_ifs with hc
  · push_cast
    refine max_le a ?_
    have hc' : (0 : ℝ) < c2 := by exact_mod_cast hc
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2 * (c2 : ℝ) * t + c1), hc']
  · push_cast; exact a

/-- `p = c0 + c1·t + c2·t² + t³·(rest)`. -/
theorem hb_split (p : List ℚ) (t : ℝ) :
    hb p t = (p.getD 0 0 : ℝ) + (p.getD 1 0 : ℝ) * t + (p.getD 2 0 : ℝ) * t ^ 2 +
      t ^ 3 * hb (p.drop 3) t := by
  match p with
  | [] => simp [hb]
  | [a] => simp [hb]
  | [a, b] => simp [hb]; ring
  | a :: b :: c :: r => simp [hb]; ring

/-- A lower bound of `p` on `|t| ≤ h`. -/
def loB (p : List ℚ) (h : ℚ) : ℚ :=
  loQ (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) h - h ^ 3 * hbAbs (p.drop 3) h

/-- An upper bound of `p` on `|t| ≤ h`. -/
def upB (p : List ℚ) (h : ℚ) : ℚ := -loB (pscale (-1) p) h

theorem loB_le (p : List ℚ) {h : ℚ} {t : ℝ} (ht : |t| ≤ h) : (loB p h : ℝ) ≤ hb p t := by
  have hh : (0 : ℝ) ≤ h := (abs_nonneg t).trans ht
  rw [hb_split p t]
  have q := loQ_le (p.getD 0 0) (p.getD 1 0) (p.getD 2 0) h ht
  have r := hb_abs_le' (p.drop 3) ht
  have t3 : |t ^ 3| ≤ (h : ℝ) ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht 3
  have hA : (0 : ℝ) ≤ hbAbs (p.drop 3) h := by
    exact_mod_cast hbAbs_nonneg' _ (by exact_mod_cast hh)
  have k : |t ^ 3 * hb (p.drop 3) t| ≤ (h : ℝ) ^ 3 * hbAbs (p.drop 3) h := by
    rw [abs_mul]; exact mul_le_mul t3 r (abs_nonneg _) (by positivity)
  have k' := neg_abs_le (t ^ 3 * hb (p.drop 3) t)
  unfold loB; push_cast
  linarith only [q, k, k']

theorem le_upB (p : List ℚ) {h : ℚ} {t : ℝ} (ht : |t| ≤ h) : hb p t ≤ (upB p h : ℝ) := by
  have := loB_le (pscale (-1) p) ht
  rw [hb_pscale] at this
  unfold upB; push_cast at this ⊢; linarith only [this]

/-! ## Cells with `e^(-2A)` -/

/-- The check on `|A - c| ≤ h`, with `l ≤ e^(-2c) ≤ u`. -/
def eCellOK (ap aq tl tu : List ℚ) (Ka c h l u : ℚ) : Bool :=
  let apc := pshift c ap
  let aqc := pshift c aq
  let V' := padd apc (pscale (1 - Ka) aqc)
  let Fu := padd (padd apc (pscale (-(1 + Ka)) aqc)) (pscale u (pmul tu (padd apc (pscale (1 + Ka) aqc))))
  let Fl := padd (padd apc (pscale (-(1 - Ka)) aqc)) (pscale l (pmul tl V'))
  decide (0 < loB aqc h) && decide (0 ≤ loB V' h) && decide (upB Fu h ≤ 0) &&
    decide (0 ≤ loB Fl h) && decide (0 ≤ l) && decide (0 ≤ loB tl h)

/-- `thX` from `E = e^(-2A)`. -/
theorem thX_E (A : ℝ) : thX A = (1 - Real.exp (-2 * A)) / (1 + Real.exp (-2 * A)) := by
  unfold thX
  have : (0 : ℝ) < 1 + Real.exp (-2 * A) := by positivity
  field_simp

/-- From `X·(1 + E)` between `(1 ∓ K)·Y·(1 - E)`. -/
theorem ratio_of {X Y E K : ℝ} (hY : 0 < Y) (hE : 0 < E)
    (hu : X * (1 + E) ≤ (1 + K) * Y * (1 - E)) (hl : (1 - K) * Y * (1 - E) ≤ X * (1 + E)) :
    |X / Y - (1 - E) / (1 + E)| ≤ K * ((1 - E) / (1 + E)) := by
  have h1E : 0 < 1 + E := by linarith only [hE]
  have hd : X / Y - (1 - E) / (1 + E) = (X * (1 + E) - Y * (1 - E)) / (Y * (1 + E)) := by
    field_simp
  have hr : K * ((1 - E) / (1 + E)) = K * Y * (1 - E) / (Y * (1 + E)) := by
    field_simp
  rw [hd, hr, abs_div, abs_of_pos (mul_pos hY h1E)]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hY h1E).le
  rw [abs_le]; constructor <;> nlinarith only [hu, hl]

theorem eCell_sound {ap aq tl tu : List ℚ} {Ka c h l u : ℚ} (hK : (0 : ℝ) ≤ Ka)
    (hT : ∀ t : ℝ, |t| ≤ h → (hb tl t ≤ Real.exp (-2 * t) ∧ Real.exp (-2 * t) ≤ hb tu t))
    (hl : (l : ℝ) ≤ Real.exp (-2 * c)) (hu : Real.exp (-2 * c) ≤ u)
    (hok : eCellOK ap aq tl tu Ka c h l u = true) {A : ℝ} (hA : |A - c| ≤ h) :
    0 < hb aq A ∧ |hb ap A / hb aq A - thX A| ≤ Ka * thX A := by
  simp only [eCellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hQ, hV'⟩, hFu⟩, hFl⟩, hl0⟩, htl⟩ := hok
  set t := A - c with htd
  have hAt : A = c + t := by rw [htd]; ring
  have sh : ∀ p : List ℚ, hb (pshift c p) t = hb p A := fun p => by rw [hb_pshift, ← hAt]
  -- the facts at `t`
  have q := loB_le (pshift c aq) hA
  have v := loB_le (padd (pshift c ap) (pscale (1 - Ka) (pshift c aq))) hA
  have fu := le_upB (padd (padd (pshift c ap) (pscale (-(1 + Ka)) (pshift c aq)))
    (pscale u (pmul tu (padd (pshift c ap) (pscale (1 + Ka) (pshift c aq)))))) hA
  have fl := loB_le (padd (padd (pshift c ap) (pscale (-(1 - Ka)) (pshift c aq)))
    (pscale l (pmul tl (padd (pshift c ap) (pscale (1 - Ka) (pshift c aq)))))) hA
  have tl0 := loB_le tl hA
  simp only [hb_padd, hb_pscale, hb_pmul, sh] at q v fu fl
  push_cast at q v fu fl
  have hQr : (0 : ℝ) < loB (pshift c aq) h := by exact_mod_cast hQ
  have hVr : (0 : ℝ) ≤ loB (padd (pshift c ap) (pscale (1 - Ka) (pshift c aq))) h := by
    exact_mod_cast hV'
  have hFur : (upB (padd (padd (pshift c ap) (pscale (-(1 + Ka)) (pshift c aq)))
    (pscale u (pmul tu (padd (pshift c ap) (pscale (1 + Ka) (pshift c aq)))))) h : ℝ) ≤ 0 := by
    exact_mod_cast hFu
  have hFlr : (0 : ℝ) ≤ loB (padd (padd (pshift c ap) (pscale (-(1 - Ka)) (pshift c aq)))
    (pscale l (pmul tl (padd (pshift c ap) (pscale (1 - Ka) (pshift c aq)))))) h := by
    exact_mod_cast hFl
  have hl0r : (0 : ℝ) ≤ l := by exact_mod_cast hl0
  have htlr : (0 : ℝ) ≤ loB tl h := by exact_mod_cast htl
  set X := hb ap A
  set Y := hb aq A
  set E := Real.exp (-2 * A) with hEd
  have hY : 0 < Y := by linarith only [q, hQr]
  have hE : E = Real.exp (-2 * c) * Real.exp (-2 * t) := by
    rw [hEd, ← Real.exp_add, hAt]; ring_nf
  obtain ⟨hT1, hT2⟩ := hT t hA
  have he0 := Real.exp_pos (-2 * t)
  have hc0 := Real.exp_pos (-2 * c)
  -- `l·tl ≤ E ≤ u·tu`
  have hEu : E ≤ u * hb tu t := by
    rw [hE]; exact mul_le_mul hu hT2 he0.le (hc0.le.trans hu)
  have hEl : l * hb tl t ≤ E := by
    rw [hE]; exact mul_le_mul hl hT1 (by linarith only [tl0, htlr]) hc0.le
  have hV : 0 ≤ X + (1 - Ka) * Y := by linarith only [v, hVr]
  have hV2 : 0 ≤ X + (1 + Ka) * Y := by nlinarith only [hV, hY, hK]
  have hEpos : 0 < E := Real.exp_pos _
  refine ⟨hY, ?_⟩
  rw [thX_E]
  refine ratio_of hY hEpos ?_ ?_
  · have k : E * (X + (1 + Ka) * Y) ≤ u * hb tu t * (X + (1 + Ka) * Y) :=
      mul_le_mul_of_nonneg_right hEu hV2
    nlinarith only [k, fu, hFur]
  · have k : l * hb tl t * (X + (1 - Ka) * Y) ≤ E * (X + (1 - Ka) * Y) :=
      mul_le_mul_of_nonneg_right hEl hV
    nlinarith only [k, fl, hFlr]

/-- Rounding down and up to `2^-64`. -/
def rdq (x : ℚ) : ℚ := (⌊x * 2 ^ 64⌋ : ℚ) / 2 ^ 64
def ruq (x : ℚ) : ℚ := (⌈x * 2 ^ 64⌉ : ℚ) / 2 ^ 64

theorem rdq_le (x : ℚ) : rdq x ≤ x := by
  unfold rdq; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

theorem le_ruq (x : ℚ) : x ≤ ruq x := by
  unfold ruq; rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _

/-- `n` cells of width `2h` from centre `c`. -/
def eCellsOK (ap aq tl tu : List ℚ) (Ka h glo ghi : ℚ) : ℕ → ℚ → ℚ → ℚ → Bool
  | 0, _, _, _ => true
  | n + 1, c, l, u => eCellOK ap aq tl tu Ka c h l u &&
      eCellsOK ap aq tl tu Ka h glo ghi n (c + 2 * h) (rdq (l * glo)) (ruq (u * ghi))

theorem eCells_sound {ap aq tl tu : List ℚ} {Ka h glo ghi : ℚ} (hK : (0 : ℝ) ≤ Ka)
    (hT : ∀ t : ℝ, |t| ≤ h → (hb tl t ≤ Real.exp (-2 * t) ∧ Real.exp (-2 * t) ≤ hb tu t))
    (hg0 : (0 : ℝ) ≤ glo) (hgl : (glo : ℝ) ≤ Real.exp (-4 * h))
    (hgu : Real.exp (-4 * h) ≤ ghi) :
    ∀ (n : ℕ) (c l u : ℚ), (l : ℝ) ≤ Real.exp (-2 * c) → Real.exp (-2 * c) ≤ u →
      eCellsOK ap aq tl tu Ka h glo ghi (n + 1) c l u = true →
      ∀ A : ℝ, c - h ≤ A → A ≤ c + h + 2 * h * n →
        0 < hb aq A ∧ |hb ap A / hb aq A - thX A| ≤ Ka * thX A := by
  intro n
  induction n with
  | zero =>
    intro c l u hl hu hok A h1 h2
    simp only [eCellsOK, Bool.and_eq_true] at hok
    push_cast at h2
    exact eCell_sound hK hT hl hu hok.1 (by rw [abs_le]; constructor <;> linarith only [h1, h2])
  | succ n ih =>
    intro c l u hl hu hok A h1 h2
    rw [eCellsOK, Bool.and_eq_true] at hok
    obtain ⟨hc, hrest⟩ := hok
    rcases le_or_gt A (c + h) with hle | hgt
    · exact eCell_sound hK hT hl hu hc (by rw [abs_le]; constructor <;> linarith only [h1, hle])
    · have hl0 : (0 : ℝ) ≤ l := by
        simp only [eCellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact_mod_cast hc.1.2
      have he : Real.exp (-2 * ((c + 2 * h : ℚ) : ℝ)) =
          Real.exp (-2 * c) * Real.exp (-4 * h) := by
        rw [← Real.exp_add]; push_cast; ring_nf
      refine ih (c + 2 * h) (rdq (l * glo)) (ruq (u * ghi)) ?_ ?_ hrest A ?_ ?_
      · rw [he]
        calc ((rdq (l * glo) : ℚ) : ℝ) ≤ ((l * glo : ℚ) : ℝ) := by exact_mod_cast rdq_le _
          _ = l * glo := by push_cast; ring
          _ ≤ Real.exp (-2 * c) * Real.exp (-4 * h) :=
            mul_le_mul hl hgl hg0 (Real.exp_pos _).le
      · rw [he]
        calc Real.exp (-2 * c) * Real.exp (-4 * h) ≤ u * ghi :=
              mul_le_mul hu hgu (Real.exp_pos _).le ((Real.exp_pos _).le.trans hu)
          _ = ((u * ghi : ℚ) : ℝ) := by push_cast; ring
          _ ≤ ((ruq (u * ghi) : ℚ) : ℝ) := by exact_mod_cast le_ruq _
      · push_cast; linarith only [hgt]
      · push_cast at h2 ⊢; linarith only [h2]

end Mathri.Sinh.Cell
