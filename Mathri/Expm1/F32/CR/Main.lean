/-
The checks of a CellPoly `expm1f` instance and its middle path: for `2^-25 ≤ |x|` below the ends
of the kernel's range, `rnd(y)` is the rounding of `e^x - 1` in the mode `m` (`crMain`), from the
axiom `Mathri.TMD.expm1f_cell` and the checks of `CROK`:

* away from the 25-bit grid (the axiom's unlisted inputs), `y` lies within `13·2^-52·|e^x - 1|`
  of `e^x - 1` (`crSmallM_err`; `Mathri.Sinh.hcpEmMain` and `crNegY_err` for the kernel), so in
  the cell of `|e^x - 1|` widened by `2^-48·|e^x - 1|`;
* the listed inputs have `y` evaluated in each mode (`crEvalOK`, `crEvalRun`): it rounds as a
  binary64 `z'` strictly inside the listed cell, of the sign of `e^x - 1` (mostly `z' = y`; where
  `y` falls on an end of the cell, `z'` is its neighbour inside).
-/
module

public import Mathri.Expm1.F32.CR.Fn
public import Mathri.Expm1.F32.CR.TMD
public import Mathri.Sinh.F32.CR.CellPoly.Check
public import Mathri.Sinh.F32.CR.CellPoly.Poly
public import Mathri.F32.Directed
import Mathri.Expm1.F32.CR.Small
import Mathri.Expm1.F32.CR.Parts
import Mathri.Expm1.F32.Bounds
import Mathri.Expm1.F32.Word
import Mathri.Expm1.Real
import Mathri.Sinh.F32.CR.CellPoly.Ker
import Mathri.Sinh.F32.CR.CellPoly.RedReal
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Sinh Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- Every evaluated input `(w, zs)`: `w` is a binary32 word listed in `near` with a cell `n`, and
the second word of `zs` at `modeIx m` lies in that cell with the sign of `w`, for every mode. -/
def crEvalOK (near : List (ℕ × ℕ)) (ev : List (ℕ × List (ℕ × ℕ))) : Bool :=
  ev.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => allModes.all fun m =>
        hcpInCellS (decide (2 ^ 31 ≤ p.1)) n (f64w (p.2.getD (modeIx m) (0, 0)).2)
    | none => false

/-- At every evaluated input `(w, zs)`, with `(z, z')` the pair of `zs` at `modeIx m`: `y` is
`z` in the mode `m`, and `z` rounds in `m` as `z'`. -/
def crEvalRun (m : Mode) (W : HCPWords) (ev : List (ℕ × List (ℕ × ℕ))) : Bool :=
  ev.all fun p =>
    decide (crYM m W (BitVec.ofNat 32 p.1) = f64w (p.2.getD (modeIx m) (0, 0)).1) &&
      decide (rndM m (f64w (p.2.getD (modeIx m) (0, 0)).1) =
        rndM m (f64w (p.2.getD (modeIx m) (0, 0)).2))

/-- Every listed word is among `keys`. -/
def crCover (near : List (ℕ × ℕ)) (keys : List ℕ) : Bool :=
  near.all fun p => keys.contains p.1

theorem crEvalRun_append {m : Mode} {W : HCPWords} {a b : List (ℕ × List (ℕ × ℕ))}
    (ha : crEvalRun m W a = true) (hb : crEvalRun m W b = true) :
    crEvalRun m W (a ++ b) = true := by
  unfold crEvalRun at *
  rw [List.all_append, ha, hb, Bool.and_true]

/-- What a generated instance checks. -/
structure CROK (W : HCPWords) (c1 c2 c3 c4 c5 c6 : ℚ) (near : List (ℕ × ℕ))
    (ev : List (ℕ × List (ℕ × ℕ))) : Prop where
  coeffs : HCoeffs W c1 c2 c3 c4 c5 c6
  poly : HPolyOK c1 c2 c3 c4 c5 c6
  tab : hcpTabOK W.M = true
  evalOK : crEvalOK near ev = true
  cover : crCover near (ev.map Prod.fst) = true
  run : ∀ m : Mode, crEvalRun m W ev = true

theorem crEval_spec {near : List (ℕ × ℕ)} {ev : List (ℕ × List (ℕ × ℕ))}
    (hok : crEvalOK near ev = true) {m : Mode} {W : HCPWords}
    (hrun : crEvalRun m W ev = true) {p : ℕ × List (ℕ × ℕ)} (hp : p ∈ ev) :
    p.1 < 2 ^ 32 ∧ ∃ n z', near.lookup p.1 = some n ∧
      rndM m (crYM m W (BitVec.ofNat 32 p.1)) = rndM m z' ∧
      hcpInCellS (decide (2 ^ 31 ≤ p.1)) n z' = true := by
  have hr := List.all_eq_true.1 hrun p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have ho := List.all_eq_true.1 hok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨hw, ho⟩ := ho
  refine ⟨hw, ?_⟩
  cases hl : near.lookup p.1 with
  | none => rw [hl] at ho; exact absurd ho (by simp)
  | some n =>
    rw [hl] at ho
    refine ⟨n, _, rfl, by rw [hr.1]; exact hr.2, List.all_eq_true.1 ho m (mem_allModes m)⟩

theorem crCover_spec {near : List (ℕ × ℕ)} {keys : List ℕ} (h : crCover near keys = true)
    {w n : ℕ} (hl : near.lookup w = some n) : w ∈ keys := by
  unfold crCover at h
  have h1 := List.all_eq_true.1 h _ (mem_of_lookup hl)
  simpa only [List.contains_iff_mem] using h1

/-! ## The error of `y` -/

private theorem ih_lt {A : ℝ} (hA : A < 11629080 / 2 ^ 17) :
    A * ((hcpIHq .sinh : ℚ) : ℝ) < 130 := by
  have e : ((hcpIHq .sinh : ℚ) : ℝ) = 387270501 / 2 ^ 28 := by
    unfold hcpIHq hcpIHe; push_cast; norm_num
  rw [e]
  rcases le_or_gt A 0 with h | h
  · nlinarith only [h]
  · nlinarith only [hA, h]

/-- The model's kernel at the word of `x`: `em` on `|x|`, then the finish of the sign. -/
private theorem crKerM_eq (m : Mode) (W : HCPWords) (x : Binary32) :
    crKerM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
      let em := hcpEmOf m W (hcpRedM m .sinh (extM m (ExecFloat.Binary.abs x))).1
        (hcpRedM m .sinh (extM m (ExecFloat.Binary.abs x))).2
      if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then div64M m (-em) (add64M m em (f64w wH1))
      else em := by
  have hw := F32.bits32_lt x
  have e1 : (ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat) : Binary32) =
      ExecFloat.Binary.abs x := by
    rw [← F32.toNatBits_abs, ExecFloat.Binary.ofNatBits_toNatBits]
  have e2 : decide ((0x7fffffff#32).toNat < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat) =
      decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) := by
    rw [F32.wordOf_toNat x, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl]
    simp only [decide_eq_decide]
    omega
  unfold crKerM
  simp only [e1, e2, decide_eq_true_eq]

/-- **`y` against `e^x - 1`**, for `2^-25 ≤ |x|` below the ends of the kernel's range: within
`13·2^-52·|e^x - 1|`, and at most the largest binary32. -/
theorem crY_err (m : Mode) {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ}
    (hC : HCoeffs W c1 c2 c3 c4 c5 c6) (hP : HPolyOK c1 c2 c3 c4 c5 c6) (hT : hcpTabOK W.M = true)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 25 ≤ |F32.val x|) (hlo' : -18 < F32.val x)
    (hhi : F32.val x < 11629080 / 2 ^ 17) (hex : ExecFloat.Binary.toNatBits x ≠ wEx) :
    Fin64 (crYM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      |val (crYM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) -
          (Real.exp (F32.val x) - 1)| ≤ 13 / 2 ^ 52 * |Real.exp (F32.val x) - 1| := by
  have hw := F32.bits32_lt x
  set X := F32.val x
  have hx0 : X ≠ 0 := by intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  have hsign := neg_iff hx hx0
  have hax : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
  have hF0 : 0 ≤ |Real.exp X - 1| := abs_nonneg _
  unfold crYM
  have hne : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ≠ BitVec.ofNat 32 wEx := by
    intro h; apply hex
    have := congrArg BitVec.toNat h
    rwa [F32.word32_toNat, show (BitVec.ofNat 32 wEx).toNat = wEx from rfl] at this
  dsimp only
  rw [ite_eq_right hne, hax, show (BitVec.ofNat 32 wCSmall).toNat = 0x3a800000 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3a800000
  · rw [ite_eq_left hs]
    have hX : |X| < 1 / 2 ^ 10 := by
      have := (ax_lt_iff hx (by norm_num)).1 hs; rwa [wa10] at this
    have hxx : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat :
        Binary32) = x := by
      rw [F32.wordOf_toNat x, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [hxx]
    obtain ⟨f, e⟩ := crSmallM_err m hx hlo hX
    exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) hF0)⟩
  rw [ite_eq_right hs, crKerM_eq]
  dsimp only
  have hA0 : 1 / 2 ^ 12 ≤ |X| := by
    have := mt (ax_lt_iff hx (by norm_num)).2 hs; rw [wa10, not_lt] at this
    linarith only [this]
  set a := ExecFloat.Binary.abs x
  have haf : F32.Fin32 a := F32.abs_fin hx
  have hav : F32.val a = |X| := F32.val_abs hx
  have hA1 : |X| < 11629080 / 2 ^ 17 := by
    rw [abs_lt]; constructor <;> linarith only [hlo', hhi]
  obtain ⟨fem, eem⟩ := hcpEmMain m hC hP hT .sinh haf (by rw [hav]; exact hA0)
    (ih_lt (by rw [hav]; exact hA1))
  rw [show hcpS .sinh = 1 from rfl, one_mul, hav] at eem
  set em := hcpEmOf m W (hcpRedM m .sinh (extM m a)).1 (hcpRedM m .sinh (extM m a)).2
  set E := Real.exp |X| - 1
  have hE0 : 1 / 2 ^ 13 ≤ E := by
    have := Real.add_one_le_exp |X|; linarith only [this, hA0]
  by_cases hn : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left hn]
    have hneg := hsign.1 hn
    have hE1 : E ≤ 2 ^ 130 := by
      have h18 : |X| ≤ 18 := by rw [abs_of_neg hneg]; linarith only [hlo']
      have : Real.exp |X| ≤ Real.exp 18 := Real.exp_le_exp.2 h18
      have h3 : Real.exp 18 ≤ 2 ^ 130 := by
        have := Real.exp_one_lt_d9
        have h4 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        calc Real.exp 1 ^ 18 ≤ (2.7182818286 : ℝ) ^ 18 :=
              pow_le_pow_left₀ (Real.exp_pos 1).le this.le 18
          _ ≤ 2 ^ 130 := by norm_num
      linarith only [this, h3]
    obtain ⟨fy, ey⟩ := crNegY_err m fem hE0 hE1 (by norm_num) (by norm_num) eem
    refine ⟨fy, ?_⟩
    -- `-E/(E + 1) = e^x - 1`
    have hEq : -(E / (E + 1)) = Real.exp X - 1 := by
      simp only [E]
      rw [abs_of_neg hneg, sub_add_cancel, Real.exp_neg]
      have := Real.exp_pos X
      field_simp
      ring
    have hF : |Real.exp X - 1| = E / (E + 1) := by
      rw [← hEq, abs_neg, abs_of_nonneg (div_nonneg (by linarith only [hE0])
        (by linarith only [hE0]))]
    rw [hF, ← hEq]
    have hq : 0 ≤ E / (E + 1) := div_nonneg (by linarith only [hE0]) (by linarith only [hE0])
    have : (10 / 2 ^ 52 + 21 / 10 / 2 ^ 52) * (E / (E + 1)) ≤ 13 / 2 ^ 52 * (E / (E + 1)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hq
    linarith only [ey, this]
  · rw [ite_eq_right hn]
    have hpos : 0 ≤ X := by by_contra hc; exact hn (hsign.2 (not_le.1 hc))
    refine ⟨fem, ?_⟩
    have hEX : E = Real.exp X - 1 := by simp only [E, abs_of_nonneg hpos]
    rw [hEX] at eem
    have hF : |Real.exp X - 1| = Real.exp X - 1 := abs_of_nonneg (by
      have := Real.add_one_le_exp X; linarith only [this, hpos])
    rw [hF]
    have : 10 / 2 ^ 52 * (Real.exp X - 1) ≤ 13 / 2 ^ 52 * (Real.exp X - 1) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by rw [← hF]; exact hF0)
    linarith only [eem, this]

/-! ## The middle path -/

private theorem maxR_eq : F32.maxR = 2 ^ 128 * (1 - 1 / 2 ^ 24) := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-- **The middle path**: for `2^-25 ≤ |x|` below the ends of the kernel's range, `rnd(y)` is the
rounding of `e^x - 1` in the mode `m`. -/
theorem crMain {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {ev : List (ℕ × List (ℕ × ℕ))}
    (h : CROK W c1 c2 c3 c4 c5 c6 Mathri.TMD.expm1fCellNear ev) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 25 ≤ |F32.val x|) (hlo' : -18 < F32.val x)
    (hhi : F32.val x < 11629080 / 2 ^ 17) :
    F32.IsRound m (Real.exp (F32.val x) - 1)
      (rndM m (crYM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) := by
  have hw := F32.bits32_lt x
  set X := F32.val x
  have hx0 : X ≠ 0 := by intro h0; rw [h0, abs_zero] at hlo; norm_num at hlo
  have hsign := neg_iff hx hx0
  have hFp : 0 < |Real.exp X - 1| := abs_pos.2 (fun h0 => hx0 (by
    have := Real.exp_eq_one_iff X |>.1 (by linarith only [h0]); exact this))
  have hFs : Real.exp X - 1 < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    rw [expm1_neg_iff]; exact hsign.symm
  -- the axiom at `x`
  have hlo25 : 0x33000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc
    have := (ax_lt_iff hx (by norm_num)).1 (not_le.1 hc)
    rw [wa25] at this; linarith only [this, hlo]
  have hax' : match Mathri.TMD.expm1fCellNear.lookup (ExecFloat.Binary.toNatBits x) with
      | some n => F32.g25 n < |Real.exp X - 1| ∧ |Real.exp X - 1| < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < |Real.exp X - 1| - 1 / 2 ^ 48 * |Real.exp X - 1| ∧
          |Real.exp X - 1| + 1 / 2 ^ 48 * |Real.exp X - 1| < F32.g25 (n + 1) := by
    by_cases hn : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
    · have hneg := hsign.1 hn
      have h18 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41900000 := by
        rw [ax_lt_iff hx (by norm_num), wa18, abs_of_neg hneg]; linarith only [hlo']
      exact Mathri.TMD.expm1f_cell.2 x (by omega) (by omega)
    · have hpos : 0 ≤ X := by by_contra hc; exact hn (hsign.2 (not_le.1 hc))
      have hhi' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b17218 := by
        rw [ax_lt_iff hx (by norm_num), waHi, abs_of_nonneg hpos]; exact hhi
      exact Mathri.TMD.expm1f_cell.1 x (by omega) (by omega)
  cases hl : Mathri.TMD.expm1fCellNear.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hax'
    obtain ⟨n, c1', c2'⟩ := hax'
    have hex : ExecFloat.Binary.toNatBits x ≠ wEx := by
      intro he
      rw [he] at hl
      exact absurd hl (by decide)
    obtain ⟨yf, ye⟩ := crY_err m h.coeffs h.poly h.tab hx hlo hlo' hhi hex
    set y := crYM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    set F := Real.exp X - 1
    have hya : |(|val y| - |F|)| ≤ 13 / 2 ^ 52 * |F| :=
      (abs_abs_sub_abs_le_abs_sub (val y) F).trans ye
    have hya' := abs_le.1 hya
    have hb : 13 / 2 ^ 52 * |F| < 1 / 2 ^ 48 * |F| := mul_lt_mul_of_pos_right (by norm_num) hFp
    have hy0 : 0 < |val y| := by linarith only [hya'.1, hb, hFp, c1', g25_nonneg n]
    have hyne : val y ≠ 0 := abs_pos.1 hy0
    have hsy : val y < 0 ↔ F < 0 := by
      have hye := abs_le.1 ye
      rcases lt_or_gt_of_ne (show F ≠ 0 from abs_pos.1 hFp) with hF | hF
      · rw [abs_of_neg hF] at hye hb
        constructor
        · intro _; exact hF
        · intro _; linarith only [hye.2, hb, hF]
      · rw [abs_of_pos hF] at hye hb
        constructor
        · intro h1; linarith only [hye.1, h1, hb, hF]
        · intro h1; linarith only [h1, hF]
    have hmax : |val y| ≤ F32.maxR := by
      have hFt : |F| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) := by
        have := exp_le_top hx hhi
        have he := Real.exp_pos X
        rw [abs_le]; constructor <;> linarith only [this, he]
      rw [maxR_eq]
      have : 13 / 2 ^ 52 * |F| ≤ 13 / 2 ^ 52 * (2 ^ 128 * (1 - 1 / 2 ^ 20)) :=
        mul_le_mul_of_nonneg_left hFt (by norm_num)
      linarith only [hya'.2, hFt, this]
    exact F32.isRound_of_cell_signed m n yf hyne hsy hmax
      (by linarith only [hya'.1, c1', hb]) (by linarith only [hya'.2, c2', hb])
      (by linarith only [c1', hFp, hb])
      (by linarith only [c2', show (0 : ℝ) < 1 / 2 ^ 48 * |F| by positivity])
  | some n =>
    rw [hl] at hax'
    obtain ⟨hv1, hv2⟩ := hax'
    have hmem := crCover_spec h.cover hl
    obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hmem
    obtain ⟨-, n', z', hl', hrz, hz⟩ := crEval_spec h.evalOK (h.run m) hp
    rw [hp1] at hl' hrz hz
    rw [hl] at hl'
    cases hl'
    rw [hrz]
    obtain ⟨zf, z0, zs, z1, z2, zmax⟩ := hcpInCellS_spec hz
    refine F32.isRound_of_cell_signed m n zf z0 ?_ zmax z1 z2 hv1 hv2
    rw [zs, hFs, decide_eq_true_iff]

end Mathri.Expm1
