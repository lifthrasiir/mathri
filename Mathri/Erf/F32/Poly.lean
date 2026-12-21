/-
The polynomials of the binary32 `erf` kernel against `erf`, as checks on rationals that a generated
certificate decides (`Mathri.Erf.F32.Cert`):

* `ECell.ok`: a cell of center `c` and coefficient words `ws`, evaluated by Horner's scheme in any
  mode at `|h| ≤ 1/32`, is within `2^-50·erf(c + h)` of `erf(c + h)` (`ECell.ok_spec`), from
  `Mathri.Real.abs_sub_erf_le_cellErr` and `Mathri.Exp10m1.hornerM_err`;
* `smallOK`: the polynomial `Q` of the small path is within `erfSmallErr` of `erf a/a` on
  `a² ≤ 49/256` (`Mathri.Real.abs_sub_erf_div_le`), and the rest of the bound of the small path
  (`Mathri.Erf.F32.Kernel`) fits in `2^-50`.
-/
module

public import Mathri.Real.Erf
public import Mathri.Exp10m1.Horner

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerR hornerE hornerM_err)

/-- The rational value of a binary64 word, `0` when it has none. -/
def dq (w : ℕ) : ℚ := (ExecFloat.Binary.toRat? (f64w w)).getD 0

/-- Whether a binary64 word is finite. -/
def isFinW (w : ℕ) : Bool := (ExecFloat.Binary.toRat? (f64w w)).isSome

theorem decodes_dq {w : ℕ} (h : isFinW w = true) : decodes w (dq w) = true := by
  unfold isFinW at h; unfold decodes dq
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  rw [hq]; simp

theorem forall₂_dq : ∀ {ws : List ℕ}, ws.all isFinW = true →
    List.Forall₂ (fun w c => decodes w c = true) ws (ws.map dq)
  | [], _ => .nil
  | w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .cons (decodes_dq h.1) (forall₂_dq h.2)

theorem hornerR_eq_pv (r : ℝ) : ∀ cs : List ℚ, hornerR r cs = pv cs r
  | [] => rfl
  | [c] => by simp [hornerR]
  | c :: d :: cs => by rw [hornerR, hornerR_eq_pv r (d :: cs)]; rfl

/-- The relative bound of the kernel, `2^-50`. -/
def erfB : ℚ := 1 / 2 ^ 50

/-! ## The cells -/

/-- A cell: the word of its center, its coefficient words, and the parameters of its check
(`erfCellErr`). -/
structure ECell where
  c : ℕ
  ws : List ℕ
  M : ℕ
  n : ℕ
  m : ℕ

/-- The checks of a cell of radius `1/32`. -/
def ECell.ok (e : ECell) : Bool :=
  isFinW e.c && e.ws.all isFinW && decide (e.ws ≠ []) &&
    (e.ws.map dq).all (fun q => decide (|q| ≤ 8)) && decide (0 < e.M) && decide (0 < e.m) &&
    decide (pabs (erfU (dq e.c)) (1 / 32) ≤ 1) &&
    decide (hornerE (1 / 32) (e.ws.map dq) + erfCellErr (dq e.c) (1 / 32) (e.ws.map dq) e.M e.n e.m ≤
      erfB * (Enclosure.erf (dq e.c - 1 / 32) e.n).lo)

theorem erfB_pos : (0 : ℝ) < erfB := by unfold erfB; norm_num

/-- What a Horner scheme `HM` on binary64 words promises in any mode: the statement of
`Mathri.Exp10m1.hornerM_err`, so the certificates of `Mathri.Erf.ECell.ok` and `smallOK` apply. -/
def HornerErr (HM : IR.Mode → Binary64 → List Nat → Binary64) : Prop :=
  ∀ (m : IR.Mode) {R : ℚ}, 0 ≤ R → R ≤ 1 / 2 → ∀ {r : Binary64}, Fin64 r →
  |val r| ≤ R →
    ∀ {ws : List Nat} {cs : List ℚ}, List.Forall₂ (fun w c => decodes w c = true) ws cs →
      (∀ c ∈ cs, |c| ≤ 8) → cs ≠ [] →
      Fin64 (HM m r ws) ∧ |val (HM m r ws) - hornerR (val r) cs| ≤ hornerE R cs

theorem hornerM_HornerErr : HornerErr hornerM :=
  fun m _ hR hR2 _ hr hrR _ _ hw hb hne => hornerM_err m hR hR2 hr hrR hw hb hne

/-- **A cell**, for any Horner scheme with the promise `HornerErr` . -/
theorem ECell.ok_specG {HM : IR.Mode → Binary64 → List Nat → Binary64} (hHM : HornerErr HM)
    {e : ECell} (hok : e.ok = true) (m : IR.Mode) {h : Binary64} (hh : Fin64 h)
    (hr : |val h| ≤ 1 / 32) :
    Fin64 (HM m h e.ws) ∧
      |val (HM m h e.ws) - erf (dq e.c + val h)| ≤
        erfB * erf (dq e.c + val h) := by
  simp only [ECell.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hfin⟩, hne⟩, h8⟩, hM⟩, hm⟩, hU⟩, hb⟩ := hok
  have h8' : ∀ c ∈ e.ws.map dq, |c| ≤ 8 := by
    intro c hc; exact of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne' : e.ws.map dq ≠ [] := by simpa using hne
  have hr' : |val h| ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; exact hr
  obtain ⟨hf, he⟩ := hHM m (R := 1 / 32) (by norm_num) (by norm_num) hh
    hr' (forall₂_dq hfin) h8' hne'
  refine ⟨hf, ?_⟩
  have hc := abs_sub_erf_le_cellErr (c := dq e.c) (r := 1 / 32) (P := e.ws.map dq)
    (n := e.n) hM hm hU (h := val h) hr'
  rw [← hornerR_eq_pv] at hc
  have hlo := ((Enclosure.converges_erf (dq e.c - 1 / 32)).contains e.n).1
  have hmono : erf ((dq e.c - 1 / 32 : ℚ) : ℝ) ≤ erf (dq e.c + val h) := by
    refine strictMono_erf.monotone ?_
    push_cast; linarith [neg_abs_le (val h)]
  have hb' : ((hornerE (1 / 32) (e.ws.map dq) +
      erfCellErr (dq e.c) (1 / 32) (e.ws.map dq) e.M e.n e.m : ℚ) : ℝ) ≤
      erfB * (Enclosure.erf (dq e.c - 1 / 32) e.n).lo := by exact_mod_cast hb
  have hB := erfB_pos
  push_cast at hb'
  calc |val (HM m h e.ws) - erf (dq e.c + val h)|
      ≤ |val (HM m h e.ws) - hornerR (val h) (e.ws.map dq)| +
        |hornerR (val h) (e.ws.map dq) - erf (dq e.c + val h)| := abs_sub_le _ _ _
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hlo.trans hmono) hB.le
        linarith only [he, hc, hb', this]

/-- **A cell.** -/
theorem ECell.ok_spec {e : ECell} (hok : e.ok = true) (m : IR.Mode) {h : Binary64} (hh : Fin64 h)
    (hr : |val h| ≤ 1 / 32) :
    Fin64 (hornerM m h e.ws) ∧
      |val (hornerM m h e.ws) - erf (dq e.c + val h)| ≤ erfB * erf (dq e.c + val h) :=
  ECell.ok_specG hornerM_HornerErr hok m hh hr

/-! ## The small path -/

/-- `49/256 = (7/16)²`. -/
def wW : ℚ := 49 / 256

/-- The radius of `w = a·a` as computed: `(7/16)²` and a little more. -/
def wR : ℚ := 1 / 5

/-- The bound of the small path on `Q(w)` against `erf a/a`, the parts of its relative bound
(`Mathri.Erf.F32.Kernel`): `E` on `|q - erf a/a|`, `L` below `erf a/a`, and their sum within `2^-50`
(`erfB`). -/
def smallE (Q : List ℕ) (N n m : ℕ) : ℚ :=
  hornerE wR (Q.map dq) + plip (Q.map dq) wR * (wW / 2 ^ 51 + 1 / 2 ^ 1000) +
    erfSmallErr (Q.map dq) wW N n m

/-- A lower bound of `erf a/a` on `a² ≤ 49/256`. -/
def smallL (Q : List ℕ) (N n m : ℕ) : ℚ :=
  (Q.map dq).headD 0 - wR * pabs ((Q.map dq).tail) wR - erfSmallErr (Q.map dq) wW N n m

/-- The checks of the small path. -/
def smallOK (Q : List ℕ) (N n m : ℕ) : Bool :=
  Q.all isFinW && decide (Q ≠ []) && (Q.map dq).all (fun q => decide (|q| ≤ 8)) && decide (0 < m) &&
    decide (pabs (Q.map dq) wR + hornerE wR (Q.map dq) ≤ 2) && decide (1 ≤ smallL Q N n m) &&
    decide (smallE Q N n m / smallL Q N n m + (1 + smallE Q N n m / smallL Q N n m) / 2 ^ 52 +
      1 / 2 ^ 900 ≤ erfB)

end Mathri.Erf
