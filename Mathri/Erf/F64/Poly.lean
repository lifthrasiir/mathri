/-
The polynomials of the binary64 `erf` kernel against `erf`, as checks on rationals that a generated
certificate decides (`Mathri.Erf.F64.Cert`):

* `tailM`: the tail `c1l + z·Q(z)` of a double-double head (`Mathri.F64.hddM`) in any mode, within
  `tailEr` of its value and at most `tailBr` (`tail_spec`);
* `ECell64.ok`: a cell of center `c`, `P(z) = c0 + c1·z + z²·Q(z)` evaluated by `hddM` at
  `|z| ≤ 1/32`, is within `(2^-54 - 2^-60)·erf(c + z)` of `erf(c + z)`, with `|l| ≤ |s|/4`
  (`ECell64.ok_spec`), from `Mathri.Real.abs_sub_erf_le_cellErr`;
* `smallOK64`: the small path `x·(c1 + w·S(w))`, `w = x·x`, `2^-30 ≤ |x| < 1/16`, in the same terms
  (`small64_spec`), from `Mathri.Real.abs_sub_erf_div_le`.
-/
module

public import Mathri.Erf.F32.Poly
public import Mathri.F64.HornerDD
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM hornerR hornerB hornerE hornerM_err hornerR_le hornerBE_le
  hornerB_nonneg hornerE_nonneg)

set_option exponentiation.threshold 2000

/-- The relative bound of the kernel, `2^-54 - 2^-60` (`Mathri.F64.fixDD_faithful`). -/
def e64B : ℚ := 1 / 2 ^ 54 - 1 / 2 ^ 60

/-! ## The tail -/

/-- The tail `c1l + z·Q(z)` in the mode `m`. -/
noncomputable def tailM (m : Mode) (c1l z : Binary64) (qs : List ℕ) : Binary64 :=
  add64M m c1l (mul64M m z (hornerM m z qs))

/-- The bound on `|Q(z)|` as computed. -/
def tailBq (R : ℚ) (qs : List ℚ) : ℚ := hornerB R qs + hornerE R qs

def tailEt (R : ℚ) (qs : List ℚ) : ℚ := ddU * (R * tailBq R qs) + ddH

def tailEr2 (R A : ℚ) (qs : List ℚ) : ℚ := ddU * (A + R * tailBq R qs + tailEt R qs) + ddH

/-- The bound on `|r|`, for `|c1l| ≤ A`. -/
def tailBr (R A : ℚ) (qs : List ℚ) : ℚ := A + R * tailBq R qs + tailEt R qs + tailEr2 R A qs

/-- The bound on `|r - (c1l + z·Q(z))|`. -/
def tailEr (R A : ℚ) (qs : List ℚ) : ℚ := R * hornerE R qs + tailEt R qs + tailEr2 R A qs

theorem rnd_le' {v z : ℝ} {B : ℝ} (he : |v - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |v - z| ≤ (ddU : ℝ) * B + ddH := by
  have hU : ((ddU : ℚ) : ℝ) = 2 * u := by unfold ddU u; push_cast; norm_num
  have hH : ((ddH : ℚ) : ℝ) = 2 * η := by unfold ddH η; push_cast; norm_num
  rw [hU, hH]
  have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 2 * u)
  linarith only [he, this]

theorem tail_spec (m : Mode) {R A : ℚ} (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2) {c1l z : Binary64}
    {ws : List ℕ} {qs : List ℚ} (fc : Fin64 c1l) (fz : Fin64 z) (hc : |val c1l| ≤ A) (hA : A ≤ 1)
    (hzR : |val z| ≤ R) (hws : List.Forall₂ (fun w c => decodes w c = true) ws qs)
    (h8 : ∀ c ∈ qs, |c| ≤ 8) (hne : qs ≠ []) :
    Fin64 (tailM m c1l z ws) ∧
      |val (tailM m c1l z ws) - (val c1l + val z * hornerR (val z) qs)| ≤ tailEr R A qs ∧
      |val (tailM m c1l z ws)| ≤ tailBr R A qs := by
  obtain ⟨fq, eq⟩ := hornerM_err m hR hR2 fz hzR hws h8 hne
  obtain ⟨hB16, hE1⟩ := hornerBE_le R hR hR2 qs h8
  have hRr : (R : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hR2; push_cast at this; exact this
  have hR0 : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hBq : |val (hornerM m z ws)| ≤ tailBq R qs := by
    have h1 := hornerR_le hR hzR qs
    have h2 := abs_sub_abs_le_abs_sub (val (hornerM m z ws)) (hornerR (val z) qs)
    unfold tailBq; push_cast; linarith only [h1, h2, eq]
  have hBq0 : (0 : ℝ) ≤ tailBq R qs := (abs_nonneg _).trans hBq
  have hBq17 : (tailBq R qs : ℝ) ≤ 17 := by
    unfold tailBq; push_cast
    have h1 : (hornerB R qs : ℝ) ≤ 16 := by exact_mod_cast hB16
    have h2 : (hornerE R qs : ℝ) ≤ 1 := by exact_mod_cast hE1
    linarith only [h1, h2]
  have hzq : |val z * val (hornerM m z ws)| ≤ R * tailBq R qs := by
    rw [abs_mul]; exact mul_le_mul hzR hBq (abs_nonneg _) hR0
  have hRB : (R : ℝ) * tailBq R qs ≤ 9 := by
    have := mul_le_mul hRr hBq17 hBq0 (by norm_num); linarith only [this]
  have hRB0 : (0 : ℝ) ≤ R * tailBq R qs := mul_nonneg hR0 hBq0
  obtain ⟨ft, et, -⟩ := rm_mul m fz fq (hzR.trans hRr) hBq (by
    have := mul_le_mul_of_nonneg_right hRr hBq0; linarith only [this, hBq17])
  set t := mul64M m z (hornerM m z ws) with htd
  have et' : |val t - val z * val (hornerM m z ws)| ≤ tailEt R qs := by
    unfold tailEt; push_cast; exact rnd_le' et hzq
  have hU0 : (0 : ℝ) ≤ ddU := by unfold ddU; positivity
  have hH0 : (0 : ℝ) ≤ ddH := by unfold ddH; positivity
  have hEt0 : (0 : ℝ) ≤ tailEt R qs := (abs_nonneg _).trans et'
  have hEt1 : (tailEt R qs : ℝ) ≤ 1 := by
    unfold tailEt; push_cast
    have hU : (ddU : ℝ) ≤ 1 / 2 ^ 52 := by unfold ddU; push_cast; norm_num
    have hH : (ddH : ℝ) ≤ 1 / 2 ^ 1000 := by unfold ddH; push_cast; norm_num
    have := mul_le_mul hU (by linarith only [hRB] : (R : ℝ) * tailBq R qs ≤ 9) hRB0 (by norm_num)
    linarith only [this, hH]
  have htb : |val t| ≤ R * tailBq R qs + tailEt R qs := by
    have := abs_sub_abs_le_abs_sub (val t) (val z * val (hornerM m z ws)); linarith only [hzq, et', this]
  have hA' : (A : ℝ) ≤ 1 := by exact_mod_cast hA
  have hsum : |val c1l + val t| ≤ A + R * tailBq R qs + tailEt R qs :=
    (abs_add_le _ _).trans (by linarith only [hc, htb])
  obtain ⟨fr, er, -⟩ := rm_add m fc ft hc htb (by linarith only [hA', hRB, hEt1])
  have er' : |val (add64M m c1l t) - (val c1l + val t)| ≤ tailEr2 R A qs := by
    unfold tailEr2; push_cast; exact rnd_le' er hsum
  refine ⟨fr, ?_, ?_⟩
  · have hq : |val z * val (hornerM m z ws) - val z * hornerR (val z) qs| ≤ R * hornerE R qs := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul hzR eq (abs_nonneg _) hR0
    have e1 : val (add64M m c1l t) - (val c1l + val z * hornerR (val z) qs) =
        (val (add64M m c1l t) - (val c1l + val t)) + (val t - val z * val (hornerM m z ws)) +
          (val z * val (hornerM m z ws) - val z * hornerR (val z) qs) := by ring
    unfold tailM; rw [← htd, e1]
    unfold tailEr; push_cast
    have a1 := abs_add_le ((val (add64M m c1l t) - (val c1l + val t)) + (val t - val z * val (hornerM m z ws)))
      (val z * val (hornerM m z ws) - val z * hornerR (val z) qs)
    have a2 := abs_add_le (val (add64M m c1l t) - (val c1l + val t)) (val t - val z * val (hornerM m z ws))
    linarith only [a1, a2, er', et', hq]
  · unfold tailM; rw [← htd]
    have := abs_sub_abs_le_abs_sub (val (add64M m c1l t)) (val c1l + val t)
    unfold tailBr; push_cast; linarith only [hsum, er', this]

/-- A tail scheme `TL` keeps the promise of `tail_spec`. -/
def TailSpec (TL : Mode → Binary64 → Binary64 → List ℕ → Binary64) : Prop :=
  ∀ (m : Mode) {R A : ℚ}, 0 ≤ R → R ≤ 1 / 2 →
  ∀ {c1l z : Binary64} {ws : List ℕ} {qs : List ℚ},
    Fin64 c1l → Fin64 z → |val c1l| ≤ A → A ≤ 1 → |val z| ≤ R →
    List.Forall₂ (fun w c => decodes w c = true) ws qs → (∀ c ∈ qs, |c| ≤ 8) →
    qs ≠ [] →
    Fin64 (TL m c1l z ws) ∧
      |val (TL m c1l z ws) - (val c1l + val z * hornerR (val z) qs)| ≤ tailEr R A qs ∧
      |val (TL m c1l z ws)| ≤ tailBr R A qs

theorem tailM_spec : TailSpec tailM := by
  intro m R A hR hR2
  exact tail_spec m hR hR2

/-- A head scheme `HD` keeps the promise of `Mathri.F64.hddM_spec`, for a `c1h` with the property
`W` (`hddM` asks for a narrow one). -/
def HeadSpec (W : Binary64 → Prop)
    (HD : Mode → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 →
    Binary64 × Binary64) :
    Prop :=
  ∀ (m : Mode) {c0h c0l c1h z r : Binary64} {A0 A0l A1 R Br Er : ℚ} {ρ : ℝ},
    Fin64 c0h → Fin64 c0l → Fin64 c1h → Fin64 z → Fin64 r →
    |val c0h| ≤ A0 → |val c0l| ≤ A0l → |val c1h| ≤ A1 → |val z| ≤ R →
    |val r| ≤ Br → |val r - ρ| ≤ Er →
    A0 ≤ 4 → A0l ≤ 1 → A1 ≤ 4 → R ≤ 1 → Br ≤ 4 →
    W c1h → (2 : ℝ) ^ (-400 : ℤ) ≤ |val c1h| →
    (val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) →
    (val c0h = 0 ∨ (R * A1 ≤ |val c0h| ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val c0h|)) →
    Fin64 (HD m c0h c0l c1h z r).1 ∧ Fin64 (HD m c0h c0l c1h z r).2 ∧
      |val (HD m c0h c0l c1h z r).1 + val (HD m c0h c0l c1h z r).2 -
        (val c0h + val c0l + val z * val c1h + val z * ρ)| ≤ hddE A0 A0l A1 R Br Er ∧
      |val (HD m c0h c0l c1h z r).2| ≤ hddL A0 A0l A1 R Br

theorem hddM_headSpec : HeadSpec (fun c => NoFma.hi c 27 = c) hddM := @hddM_spec

/-- The same for the head with `c0 = 0`, relative to `z` (the small path): the high part `s` has
`|z|·(1 - 2^-26)·|c1h| ≤ |s| ≤ 5`. -/
def HeadSpec0 (W : Binary64 → Prop)
    (HD : Mode → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 →
    Binary64 × Binary64) :
    Prop :=
  ∀ (m : Mode) {c1h z r : Binary64} {A1 Br Er ρ : ℝ},
    Fin64 c1h → Fin64 z → Fin64 r → |val c1h| ≤ A1 → |val z| ≤ 1 → |val r| ≤ Br →
    |val r - ρ| ≤ Er → A1 ≤ 4 → Br ≤ 4 → W c1h → (2 : ℝ) ^ (-400 : ℤ) ≤
    |val c1h| →
    (2 : ℝ) ^ (-400 : ℤ) ≤ |val z| →
    Fin64 (HD m (f64w 0) (f64w 0) c1h z r).1 ∧ Fin64 (HD m (f64w 0) (f64w 0) c1h z r).2 ∧
      |val z| * ((1 - 1 / 2 ^ 26) * |val c1h|) ≤ |val (HD m (f64w 0) (f64w 0) c1h z r).1| ∧
      |val (HD m (f64w 0) (f64w 0) c1h z r).1| ≤ 5 ∧
      |val (HD m (f64w 0) (f64w 0) c1h z r).1 + val (HD m (f64w 0) (f64w 0) c1h z r).2 -
        (val z * val c1h + val z * ρ)| ≤
          |val z| * (Er + 3 / 2 ^ 52 * (A1 / 2 ^ 26 + Br) + 1 / 2 ^ 600) ∧
      |val (HD m (f64w 0) (f64w 0) c1h z r).2| ≤
        |val z| * (2 * (A1 / 2 ^ 26 + Br) + 1 / 2 ^ 600)

theorem hddM_headSpec0 : HeadSpec0 (fun c => NoFma.hi c 27 = c) hddM := by
  intro m c1h z r A1 Br Er ρ f1 fz fr h1 hz hr hρ hA1 hBr hc1w hc1n hz0
  obtain ⟨fs, fl, vs, hsl, hl⟩ := hddM_spec0 m f1 fz fr h1 hz hr hρ hA1 hBr hc1w hc1n hz0
  obtain ⟨-, -, -, hzl, hzh⟩ := NoFma.hi_spec fz
    (Or.inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hz0)) 26 ⟨le_rfl,
    by norm_num⟩
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num] at hzl
  have hhi : |val z| * (1 - 1 / 2 ^ 26) ≤ |val (NoFma.hi z 26)| := by
    have := abs_sub_abs_le_abs_sub (val z) (val (NoFma.hi z 26)); linarith only [this, hzl]
  have hs : |val (hddM m (f64w 0) (f64w 0) c1h z r).1| = |val (NoFma.hi z 26)| * |val c1h| := by
    rw [vs, abs_mul]
  refine ⟨fs, fl, ?_, ?_, hsl, hl⟩
  · rw [hs, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hhi (abs_nonneg _)
  · rw [hs]
    have k1 : |val (NoFma.hi z 26)| ≤ 1 := by linarith only [hzh, hz]
    have k2 : |val (NoFma.hi z 26)| * |val c1h| ≤ 1 * 4 :=
      mul_le_mul k1 (h1.trans hA1) (abs_nonneg _) (by norm_num)
    linarith only [k2]

/-! ## The cells -/

/-- A word with its low 27 bits clear is its own high part. -/
theorem hi27_self {w : ℕ} (hw : w < 2 ^ 64) (h27 : w % 2 ^ 27 = 0) : NoFma.hi (f64w w) 27 = f64w w := by
  unfold NoFma.hi
  rw [NoFma.hiWord_eq _ _ (by norm_num), toNatBits_ofNatBits64 w hw, h27, Nat.sub_zero]

/-- A cell: the word of its center, its words `c0h, c0l, c1h, c1l, q₂, …`, and the parameters of
its check (`erfCellErr`). -/
structure ECell64 where
  c : ℕ
  ws : List ℕ
  M : ℕ
  n : ℕ
  m : ℕ

namespace ECell64

def w (e : ECell64) (k : ℕ) : ℕ := e.ws.getD k 0
def qs (e : ECell64) : List ℚ := (e.ws.drop 4).map dq
/-- `P(z) = c0 + c1·z + z²·Q(z)`. -/
def P (e : ECell64) : List ℚ := (dq (e.w 0) + dq (e.w 1)) :: (dq (e.w 2) + dq (e.w 3)) :: e.qs
def Br (e : ECell64) : ℚ := tailBr (1 / 32) |dq (e.w 3)| e.qs
def Er (e : ECell64) : ℚ := tailEr (1 / 32) |dq (e.w 3)| e.qs
def L (e : ECell64) : ℚ := hddL |dq (e.w 0)| |dq (e.w 1)| |dq (e.w 2)| (1 / 32) e.Br
/-- The bound on `|s + l - erf(c + z)|`. -/
def ET (e : ECell64) : ℚ :=
  hddE |dq (e.w 0)| |dq (e.w 1)| |dq (e.w 2)| (1 / 32) e.Br e.Er +
    erfCellErr (dq e.c) (1 / 32) e.P e.M e.n e.m
/-- A lower bound of `erf` on the cell. -/
def lo (e : ECell64) : ℚ := (Enclosure.erf (dq e.c - 1 / 32) e.n).lo

/-- The checks of a cell of radius `1/32`. -/
def ok (e : ECell64) : Bool :=
  decide (e.ws.length = 12) && isFinW e.c && e.ws.all isFinW && decide (e.w 2 < 2 ^ 64) &&
    decide (e.w 2 % 2 ^ 27 = 0) && e.qs.all (fun q => decide (|q| ≤ 8)) &&
    decide (|dq (e.w 0)| ≤ 4) && decide (|dq (e.w 1)| ≤ 1) && decide (|dq (e.w 2)| ≤ 4) &&
    decide (|dq (e.w 3)| ≤ 1) && decide (e.Br ≤ 4) && decide (1 / 2 ^ 400 ≤ |dq (e.w 2)|) &&
    decide (1 / 32 * |dq (e.w 2)| ≤ |dq (e.w 0)|) && decide (1 / 2 ^ 1000 ≤ |dq (e.w 0)|) &&
    decide (pabs (erfU (dq e.c)) (1 / 32) ≤ 1) && decide (0 < e.M) && decide (0 < e.m) &&
    decide (e.ET ≤ e64B * e.lo) && decide (e.ET + 5 * e.L + 1 / 2 ^ 1000 ≤ e.lo)

end ECell64

private theorem qcast {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

private theorem fin_dq {w : ℕ} (h : isFinW w = true) : Fin64 (f64w w) ∧ val (f64w w) = dq w :=
  of_decodes (decodes_dq h)

/-- The conclusion of a cell's check at `z`, for the pair `p`. -/
def CellConcl (e : ECell64) (z : Binary64) (p : Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - erf (dq e.c + val z)| ≤ e64B * erf (dq e.c +
  val z) ∧
    |val p.2| ≤ |val p.1| / 4 ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val p.1| ∧
    |val p.1| ≤ 2 ^ (1000 : ℤ) ∧
    |val p.2| ≤ e.L ∧ |val p.1 + val p.2 - erf (dq e.c + val z)| ≤ e.ET

/-- **A cell**, for any tail scheme `TL` and head scheme `HD` with the promises `TailSpec` and
`HeadSpec`; the center's `c1h` word has the property `W`. -/
theorem ECell64.ok_specG {W : Binary64 → Prop} {HD : Mode → Binary64 → Binary64 →
    Binary64 →
      Binary64 → Binary64 → Binary64 × Binary64} {TL : Mode → Binary64 → Binary64 →
      List ℕ →
        Binary64}
    (hTL : TailSpec TL) (hHD : HeadSpec W HD) (hHW : ∀ w : ℕ, w < 2 ^ 64 → w % 2 ^ 27 = 0 →
      W (f64w w))
    {e : ECell64} (hok : e.ok = true) (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 32) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    CellConcl e z (HD m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
      (TL m (f64w (e.w 3)) z (e.ws.drop 4))) := by
  unfold CellConcl
  simp only [ECell64.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, -⟩, hfin⟩, hw64⟩, h27⟩, h8⟩, hA0⟩, hA0l⟩, hA1⟩, hA1l⟩, hBr⟩,
    h400⟩, hc0⟩, h1000⟩, hU⟩, hM⟩, hm⟩, hB⟩, hL⟩ := hok
  have hfw : ∀ k, k < 12 → isFinW (e.w k) = true := fun k hk => by
    refine List.all_eq_true.1 hfin _ ?_
    have : e.ws.getD k 0 = e.ws[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < e.ws.length)]
    unfold ECell64.w; rw [this]; exact List.getElem_mem _
  obtain ⟨f0, v0⟩ := fin_dq (hfw 0 (by norm_num))
  obtain ⟨f1, v1⟩ := fin_dq (hfw 1 (by norm_num))
  obtain ⟨f2, v2⟩ := fin_dq (hfw 2 (by norm_num))
  obtain ⟨f3, v3⟩ := fin_dq (hfw 3 (by norm_num))
  have hqfin : (e.ws.drop 4).all isFinW = true :=
    List.all_eq_true.2 fun x hx => List.all_eq_true.1 hfin x (List.mem_of_mem_drop hx)
  have hqne : e.qs ≠ [] := by
    unfold ECell64.qs; intro h; simp only [List.map_eq_nil_iff, List.drop_eq_nil_iff] at h; omega
  have h8' : ∀ c ∈ e.qs, |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  obtain ⟨fr, hρ, hr⟩ := hTL m (R := 1 / 32) (A :=
      |dq (e.w 3)|) (by norm_num) (by norm_num) f3 fz
    (by rw [v3, Rat.cast_abs]) hA1l (by push_cast; exact hz) (forall₂_dq hqfin) h8' hqne
  set r := TL m (f64w (e.w 3)) z (e.ws.drop 4) with hrd
  have h400' : (2 : ℝ) ^ (-400 : ℤ) ≤ |val (f64w (e.w 2))| := by
    rw [v2, ← Rat.cast_abs]; have := qcast h400; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400) ▸ this
  have hc0' : (1 / 32 : ℚ) * |dq (e.w 2)| ≤ |val (f64w (e.w 0))| := by
    rw [v0, ← Rat.cast_abs]; exact_mod_cast hc0
  have h1000' : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (f64w (e.w 0))| := by
    rw [v0, ← Rat.cast_abs]; have := qcast h1000; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000) ▸ this
  obtain ⟨fs, fl, hsl, hl⟩ := hHD m (A0 := |dq (e.w 0)|) (A0l := |dq (e.w 1)|) (A1 :=
      |dq (e.w 2)|)
    (R := 1 / 32) (Br := e.Br) (Er := e.Er) f0 f1 f2 fz fr (by rw [v0, Rat.cast_abs])
    (by rw [v1, Rat.cast_abs]) (by rw [v2, Rat.cast_abs]) (by push_cast; exact hz) hr hρ hA0 hA0l
    hA1 (by norm_num) hBr (hHW _ hw64 h27) h400' hz0 (Or.inr ⟨hc0', h1000'⟩)
  set s := (HD m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z r).1
  set l := (HD m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z r).2
  -- the polynomial
  have hP : val (f64w (e.w 0)) + val (f64w (e.w 1)) + val z * val (f64w (e.w 2)) +
      val z * (val (f64w (e.w 3)) + val z * hornerR (val z) ((e.ws.drop 4).map dq)) =
        pv e.P (val z) := by
    rw [v0, v1, v2, v3, hornerR_eq_pv]; unfold ECell64.P ECell64.qs; simp only [pv_cons]; push_cast
    ring
  rw [hP] at hsl
  have hc := abs_sub_erf_le_cellErr (c := dq e.c) (r := 1 / 32) (P := e.P) (n := e.n) hM hm hU
    (h := val z) (by push_cast; exact hz)
  have hlo := ((Enclosure.converges_erf (dq e.c - 1 / 32)).contains e.n).1
  have hmono : erf ((dq e.c - 1 / 32 : ℚ) : ℝ) ≤ erf (dq e.c + val z) := by
    refine strictMono_erf.monotone ?_
    push_cast; linarith only [neg_abs_le (val z), hz]
  have hlo' : (e.lo : ℝ) ≤ erf (dq e.c + val z) := hlo.trans hmono
  have hET : |val s + val l - erf (dq e.c + val z)| ≤ e.ET := by
    unfold ECell64.ET; push_cast
    have := abs_sub_le (val s + val l) (pv e.P (val z)) (erf (dq e.c + val z))
    linarith only [hsl, hc, this]
  have hB' := qcast hB
  have hL' := qcast hL
  push_cast at hB' hL'
  have hE0 : (0 : ℝ) ≤ e64B := by unfold e64B; norm_num
  have hl' : |val l| ≤ e.L := by unfold ECell64.L; exact hl
  have hs1 : |val s| ≥ e.lo - e.ET - e.L := by
    have a1 := abs_sub_abs_le_abs_sub (erf (dq e.c + val z)) (val s + val l)
    rw [abs_sub_comm] at a1
    have a2 := abs_add_le (val s) (val l)
    have a3 : erf (dq e.c + val z) ≤ |erf (dq e.c + val z)| := le_abs_self _
    linarith only [hlo', hET, hl', a1, a2, a3]
  refine ⟨fs, fl, ?_, ?_, ?_, ?_, hl', hET⟩
  · exact hET.trans (hB'.trans (mul_le_mul_of_nonneg_left hlo' hE0))
  · linarith only [hs1, hl', hL']
  · have h2 : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 := by norm_num
    rw [h2]; have q1 := abs_nonneg (val l); linarith only [hs1, hl', hL', q1]
  · have h1 := erf_lt_one (dq e.c + val z)
    have q1 := abs_nonneg (val l)
    have q2 := abs_nonneg (val s + val l - erf (dq e.c + val z))
    have h0 : 0 ≤ erf (dq e.c + val z) := by
      have : (0 : ℝ) ≤ e.lo := by linarith only [hL', hl', hET, q1, q2]
      linarith only [this, hlo']
    have b1 := abs_sub_abs_le_abs_sub (val s + val l) (erf (dq e.c + val z))
    have b2 := abs_sub_abs_le_abs_sub (val s) (-val l)
    rw [abs_neg, sub_neg_eq_add] at b2
    rw [abs_of_nonneg h0] at b1
    have b3 : (2 : ℝ) ^ (1000 : ℤ) ≥ 4 := by norm_num
    have b4 : (e.ET : ℝ) ≤ 1 := by linarith only [hL', hl', q1, hlo', h1]
    linarith only [b1, b2, b3, b4, hET, hl', h1, hL', hlo', q1]

/-- **A cell.** -/
theorem ECell64.ok_spec {e : ECell64} (hok : e.ok = true) (m : Mode) {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 32) (hz0 : val z = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val z|) :
    Fin64 (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
        (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).1 ∧
      Fin64 (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
        (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).2 ∧
      |val (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
          (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).1 +
        val (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
          (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).2 - erf (dq e.c + val z)| ≤
        e64B * erf (dq e.c + val z) ∧
      |val (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
          (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).2| ≤
        |val (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
          (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).1| / 4 ∧
      (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
          (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).1| ∧
      |val (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
          (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).1| ≤ 2 ^ (1000 : ℤ) ∧
      |val (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
          (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).2| ≤ e.L ∧
      |val (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
          (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).1 +
        val (hddM m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) z
          (tailM m (f64w (e.w 3)) z (e.ws.drop 4))).2 - erf (dq e.c + val z)| ≤ e.ET := by
  exact ECell64.ok_specG tailM_spec hddM_headSpec (fun _ hw h27 => hi27_self hw h27) hok m fz hz hz0

/-! ## The small path -/

/-- `w = x·x ≤ (1/16)²`, and a bound on `w` as computed. -/
def smW : ℚ := 1 / 256
def smR : ℚ := 1 / 255

/-- The small path's words `[c1h, c1l, r₁, …]` and its bounds: `S(w) = c1 + w·R(w)`, `S ≈ erf √w/√w`. -/
def smRs (S : List ℕ) : List ℚ := (S.drop 2).map dq
def smP (S : List ℕ) : List ℚ := (dq (S.getD 0 0) + dq (S.getD 1 0)) :: smRs S
def smDw : ℚ := ddU * smW + ddH
def smBr (S : List ℕ) : ℚ := tailBr smR |dq (S.getD 1 0)| (smRs S)
def smEr (S : List ℕ) : ℚ := tailEr smR |dq (S.getD 1 0)| (smRs S) + plip (0 :: smRs S) smR * smDw
def smEs (S : List ℕ) (N n m : ℕ) : ℚ := erfSmallErr (smP S) smW N n m
/-- A lower bound of `erf a/a` on `a² ≤ 1/256`. -/
def smL (S : List ℕ) (N n m : ℕ) : ℚ :=
  dq (S.getD 0 0) + dq (S.getD 1 0) - smW * pabs (smRs S) smW - smEs S N n m
/-- The bound on `|s + l - erf x|/|x|`. -/
def smE (S : List ℕ) (N n m : ℕ) : ℚ :=
  smEr S + 3 / 2 ^ 52 * (|dq (S.getD 0 0)| / 2 ^ 26 + smBr S) + 1 / 2 ^ 600 + smEs S N n m

/-- The checks of the small path. -/
def smallOK64 (S : List ℕ) (N n m : ℕ) : Bool :=
  decide (3 ≤ S.length) && S.all isFinW && decide (S.getD 0 0 < 2 ^ 64) &&
    decide (S.getD 0 0 % 2 ^ 27 = 0) && (smRs S).all (fun q => decide (|q| ≤ 8)) &&
    decide (|dq (S.getD 0 0)| ≤ 4) && decide (|dq (S.getD 1 0)| ≤ 1) &&
    decide (1 / 2 ^ 400 ≤ |dq (S.getD 0 0)|) && decide (smBr S ≤ 4) && decide (0 < m) &&
    decide (smW + smDw ≤ smR) && decide (0 < smL S N n m) &&
    decide (smE S N n m ≤ e64B * smL S N n m) &&
    decide (4 * (2 * (|dq (S.getD 0 0)| / 2 ^ 26 + smBr S) + 1 / 2 ^ 600) ≤
      (1 - 1 / 2 ^ 26) * |dq (S.getD 0 0)|)

/-- The conclusion of the small path's check at `x`, for the pair `p`. -/
def SmallConcl (S : List ℕ) (N n mm : ℕ) (x : Binary64) (p : Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - erf (val x)| ≤ e64B * |erf (val x)| ∧
    |val p.2| ≤ |val p.1| / 4 ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val p.1| ∧
    |val p.1| ≤ 2 ^ (1000 : ℤ) ∧
    |val p.2| ≤
      |val x| * (2 * (((|dq (S.getD 0 0)| : ℚ) : ℝ) / 2 ^ 26 + ((smBr S : ℚ) : ℝ)) +
      1 / 2 ^ 600) ∧
    |val p.1 + val p.2 - erf (val x)| ≤ |val x| * smE S N n mm

/-- **The small path**, `2^-30 ≤ |x| < 1/16`, for any tail scheme `TL` and head scheme `HD`
with the promises `TailSpec` and `HeadSpec0`; the word of `c1h` has the property `W`. -/
theorem small64_specG {W : Binary64 → Prop} {HD : Mode → Binary64 → Binary64 → Binary64 →
      Binary64 → Binary64 → Binary64 × Binary64} {TL : Mode → Binary64 → Binary64 →
      List ℕ →
        Binary64}
    (hTL : TailSpec TL) (hHD : HeadSpec0 W HD) (hHW : ∀ w : ℕ, w < 2 ^ 64 → w % 2 ^ 27 = 0 →
      W (f64w w))
    {S : List ℕ} {N n mm : ℕ} (hok : smallOK64 S N n mm = true) (m : Mode)
    {x : Binary64} (fx : Fin64 x) (hx0 : (2 : ℝ) ^ (-30 : ℤ) ≤ |val x|) (hx1 : |val x| < 1 / 16) :
    SmallConcl S N n mm x (HD m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
      (TL m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))) := by
  unfold SmallConcl
  simp only [smallOK64, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hfin⟩, hw64⟩, h27⟩, h8⟩, hA1⟩, hA1l⟩, h400⟩, hBr⟩, hm⟩, hRw⟩, hL0⟩, hE⟩,
    h4⟩ := hok
  have hfw : ∀ k, k < S.length → isFinW (S.getD k 0) = true := fun k hk => by
    refine List.all_eq_true.1 hfin _ ?_
    have : S.getD k 0 = S[k]'hk := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [this]; exact List.getElem_mem _
  obtain ⟨f0, v0⟩ := fin_dq (hfw 0 (by omega))
  obtain ⟨f1, v1⟩ := fin_dq (hfw 1 (by omega))
  have hqfin : (S.drop 2).all isFinW = true :=
    List.all_eq_true.2 fun x hx => List.all_eq_true.1 hfin x (List.mem_of_mem_drop hx)
  have hqne : smRs S ≠ [] := by
    unfold smRs; intro h; simp only [List.map_eq_nil_iff, List.drop_eq_nil_iff] at h; omega
  have h8' : ∀ c ∈ smRs S, |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hxa := abs_nonneg (val x)
  have hx2 : val x * val x ≤ 1 / 256 := by
    have : |val x| * |val x| ≤ 1 / 16 * (1 / 16) := mul_le_mul hx1.le hx1.le hxa (by norm_num)
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at this; linarith only [this]
  have hx20 := mul_self_nonneg (val x)
  -- w = x·x
  obtain ⟨fw, ew, -⟩ := rm_mul m fx fx (A := 1) (B := 1) (by linarith only [hx1]) (by linarith only [hx1]) (by norm_num)
  set w := mul64M m x x with hwd
  have hwx : |val w - val x * val x| ≤ smDw := by
    unfold smDw smW; push_cast
    exact rnd_le' ew (by rw [abs_of_nonneg hx20]; exact hx2)
  have hRw' := qcast hRw
  have hwR : |val w| ≤ smR := by
    have := abs_sub_abs_le_abs_sub (val w) (val x * val x)
    rw [abs_of_nonneg hx20] at this
    push_cast at hRw' ⊢; unfold smW at hRw'; push_cast at hRw'; linarith only [hx2, hwx, this, hRw']
  have hx2R : |val x * val x| ≤ (smR : ℝ) := by
    rw [abs_of_nonneg hx20]; unfold smR; push_cast; linarith only [hx2]
  obtain ⟨fr, hρ, hr⟩ := hTL m (R := smR) (A := |dq (S.getD 1 0)|) (by unfold smR; norm_num)
    (by unfold smR; norm_num) f1 fw (by rw [v1, Rat.cast_abs]) hA1l hwR (forall₂_dq hqfin) h8' hqne
  set r := TL m (f64w (S.getD 1 0)) w (S.drop 2) with hrd
  -- ρ in x²
  have hlip := abs_pv_sub_le hwR hx2R (0 :: smRs S)
  simp only [pv_cons, Rat.cast_zero, zero_add] at hlip
  have hρ' : |val r - (val (f64w (S.getD 1 0)) + val x * val x * pv (smRs S) (val x * val x))| ≤
      smEr S := by
    have hρ2 : |val r - (val (f64w (S.getD 1 0)) + val w * pv (smRs S) (val w))| ≤
        tailEr smR |dq (S.getD 1 0)| (smRs S) := by
      rw [← hornerR_eq_pv]; exact hρ
    have hpl : (0 : ℝ) ≤ plip (0 :: smRs S) smR := by
      exact_mod_cast plip_nonneg (by unfold smR; norm_num) _
    have hm2 := mul_le_mul_of_nonneg_left hwx hpl
    have t1 := abs_sub_le (val r) (val (f64w (S.getD 1 0)) + val w * pv (smRs S) (val w))
      (val (f64w (S.getD 1 0)) + val x * val x * pv (smRs S) (val x * val x))
    have e1 : val (f64w (S.getD 1 0)) + val w * pv (smRs S) (val w) -
        (val (f64w (S.getD 1 0)) + val x * val x * pv (smRs S) (val x * val x)) =
        val w * pv (smRs S) (val w) - val x * val x * pv (smRs S) (val x * val x) := by ring
    rw [e1] at t1
    unfold smEr; push_cast
    linarith only [t1, hρ2, hlip, hm2]
  -- the head
  have h400' : (2 : ℝ) ^ (-400 : ℤ) ≤ |val (f64w (S.getD 0 0))| := by
    rw [v0, ← Rat.cast_abs]; have := qcast h400; push_cast at this ⊢
    exact (by norm_num : (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400) ▸ this
  have hx400 : (2 : ℝ) ^ (-400 : ℤ) ≤ |val x| :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hx0
  have hBr' : ((smBr S : ℚ) : ℝ) ≤ 4 := by exact_mod_cast hBr
  have hA1' : ((|dq (S.getD 0 0)| : ℚ) : ℝ) ≤ 4 := by exact_mod_cast hA1
  obtain ⟨fs, fl, hslo', hs5, hsl, hl⟩ := hHD m (A1 := ((|dq (S.getD 0 0)| : ℚ) : ℝ))
    (Br := ((smBr S : ℚ) : ℝ)) (Er := ((smEr S : ℚ) : ℝ)) f0 fx fr (by rw [v0, Rat.cast_abs])
    (by linarith only [hx1]) (by unfold smBr; exact hr) hρ' hA1' hBr' (hHW _ hw64 h27) h400' hx400
  set s := (HD m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x r).1
  set l := (HD m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x r).2
  -- the polynomial against `erf x/x`
  have hxp : 0 < |val x| := lt_of_lt_of_le (zpow_pos (by norm_num) _) hx0
  have hsq : |val x| ^ 2 = val x * val x := by rw [sq_abs, sq]
  have hc := abs_sub_erf_div_le (qs := smP S) (W := smW) (N := N) (n := n) hm hxp
    (by rw [hsq]; unfold smW; push_cast; linarith only [hx2])
  rw [hsq] at hc
  set G := erf |val x| / |val x| with hG
  have hxne : val x ≠ 0 := fun h => by rw [h, abs_zero] at hxp; exact lt_irrefl _ hxp
  have herf : erf (val x) = val x * G := by
    rw [hG]
    rcases le_or_gt 0 (val x) with h | h
    · rw [abs_of_nonneg h]; field_simp
    · rw [abs_of_neg h, erf_neg]; field_simp
  clear_value G
  have hpv : pv (smP S) (val x * val x) =
      dq (S.getD 0 0) + dq (S.getD 1 0) + val x * val x * pv (smRs S) (val x * val x) := by
    unfold smP; simp only [pv_cons]; push_cast; ring
  have hval : val x * val (f64w (S.getD 0 0)) +
      val x * (val (f64w (S.getD 1 0)) + val x * val x * pv (smRs S) (val x * val x)) =
      val x * pv (smP S) (val x * val x) := by rw [hpv, v0, v1]; ring
  rw [hval] at hsl
  -- `G` from below
  have hrs : |pv (smRs S) (val x * val x)| ≤ pabs (smRs S) smW :=
    abs_pv_le (by rw [abs_of_nonneg hx20]; unfold smW; push_cast; linarith only [hx2]) _
  have hGL : (smL S N n mm : ℝ) ≤ G := by
    have h1 : val x * val x * pv (smRs S) (val x * val x) ≥ -(smW * pabs (smRs S) smW : ℚ) := by
      have hp0 : (0 : ℝ) ≤ pabs (smRs S) smW := (abs_nonneg _).trans hrs
      have a1 := neg_abs_le (val x * val x * pv (smRs S) (val x * val x))
      rw [abs_mul, abs_of_nonneg hx20] at a1
      have a2 := mul_le_mul_of_nonneg_left hrs hx20
      have a3 : val x * val x * pabs (smRs S) smW ≤ (smW : ℝ) * pabs (smRs S) smW :=
        mul_le_mul_of_nonneg_right (by unfold smW; push_cast; linarith only [hx2]) hp0
      push_cast
      linarith only [a1, a2, a3]
    have h2 := (abs_le.1 hc).2
    unfold smL smEs; push_cast at h1 ⊢; linarith only [h1, h2, hpv]
  have hL0' : (0 : ℝ) < smL S N n mm := by exact_mod_cast hL0
  have hG0 : 0 < G := lt_of_lt_of_le hL0' hGL
  have habs : |erf (val x)| = |val x| * G := by rw [herf, abs_mul, abs_of_pos hG0]
  have hE' := qcast hE
  have h4' := qcast h4
  push_cast at hE' h4'
  have hB0 : (0 : ℝ) ≤ e64B := by unfold e64B; norm_num
  -- `|s|` from below
  have hc1 : (0 : ℝ) ≤ |val (f64w (S.getD 0 0))| := abs_nonneg _
  have hslo : |val x| * ((1 - 1 / 2 ^ 26) * |(dq (S.getD 0 0) : ℝ)|) ≤ |val s| := by
    rw [← v0]; exact hslo'
  have hT : |val s + val l - erf (val x)| ≤ |val x| * smE S N n mm := by
    have e1 : val s + val l - erf (val x) = (val s + val l - val x * pv (smP S) (val x * val x)) +
        val x * (pv (smP S) (val x * val x) - G) := by rw [herf]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h2 := mul_le_mul_of_nonneg_left hc hxa
    unfold smE smEs; push_cast at h2 hsl ⊢
    linarith only [hsl, h2]
  refine ⟨fs, fl, ?_, ?_, ?_, ?_, hl, hT⟩
  · rw [habs]
    have h3 := mul_le_mul_of_nonneg_left hE' hxa
    have h4 := mul_le_mul_of_nonneg_left hGL (mul_nonneg hxa hB0)
    linarith only [hT, h3, h4]
  · have h5 := mul_le_mul_of_nonneg_left h4' hxa
    push_cast at hl
    linarith only [h5, hslo, hl]
  · have : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-30 : ℤ) * ((1 - 1 / 2 ^ 26) * 2 ^ (-400 : ℤ)) := by
      norm_num
    refine this.trans (le_trans ?_ hslo)
    rw [← Rat.cast_abs] at *
    refine mul_le_mul hx0 (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity) hxa
    rw [Rat.cast_abs, ← v0]; exact h400'
  · exact hs5.trans (by norm_num)


/-- **The small path**, `2^-30 ≤ |x| < 1/16`. -/
theorem small64_spec {S : List ℕ} {N n mm : ℕ} (hok : smallOK64 S N n mm = true) (m : Mode)
    {x : Binary64} (fx : Fin64 x) (hx0 : (2 : ℝ) ^ (-30 : ℤ) ≤ |val x|) (hx1 : |val x| < 1 / 16) :
    Fin64 (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
        (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).1 ∧
      Fin64 (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
        (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).2 ∧
      |val (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
          (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).1 +
        val (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
          (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).2 - erf (val x)| ≤
        e64B * |erf (val x)| ∧
      |val (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
          (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).2| ≤
        |val (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
          (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).1| / 4 ∧
      (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
          (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).1| ∧
      |val (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
          (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).1| ≤ 2 ^ (1000 : ℤ) ∧
      |val (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
          (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).2| ≤
        |val x| * (2 * (((|dq (S.getD 0 0)| : ℚ) : ℝ) / 2 ^ 26 + ((smBr S : ℚ) : ℝ)) +
        1 / 2 ^ 600)
          ∧
      |val (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
          (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).1 +
        val (hddM m (f64w 0) (f64w 0) (f64w (S.getD 0 0)) x
          (tailM m (f64w (S.getD 1 0)) (mul64M m x x) (S.drop 2))).2 - erf (val x)| ≤
        |val x| * smE S N n mm := by
  exact small64_specG tailM_spec hddM_headSpec0 (fun _ hw h27 => hi27_self hw h27) hok m fx hx0 hx1

end Mathri.Erf
