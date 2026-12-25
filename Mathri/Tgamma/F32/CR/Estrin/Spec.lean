/-
`mathri_tgammaf_cr` by 44 cells (`Mathri.Tgamma.tgEstFn`), from the axiom `Mathri.TMD.tgammaf_cell`
and the checks of an instance (`TgEstOK`): in round-to-nearest-even

* in a cell, an input that the axiom lists gives the result of the program of every mode (checked one
  by one), any other a value within `2^-48·|Γ(x)|` of `Γ(x)` (`tgKer_spec`), so in the cell of `Γ(x)`;
* elsewhere, and in the other modes, that program runs.
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.Fn
public import Mathri.Tgamma.F32.CR.Spec
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.F64.Err
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.CellPoly Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1)
open Mathri.Real (TMod)
open Mathri.F32 (inf32 ninf32 zero32)

/-- The check of an input: in a cell, the result is that of `g`. -/
def tgSameOK (T : List (BitVec 64)) (g : Fn1) (w : ℕ) : Bool :=
  !decide (poleIn (ExecFloat.Binary.ofNatBits w)) ||
    decide (ExecFloat.Binary.toNatBits (rndF (tgKer T (ExecFloat.Binary.ofNatBits w))) =
      ExecFloat.Binary.toNatBits (g.run (ExecFloat.Binary.ofNatBits w)))

/-- The checks of an instance. -/
structure TgEstOK (T : List (BitVec 64)) (G : TMod) (near : List (ℕ × ℕ)) (g : Fn1) : Prop where
  tm : GammaWTM G
  cells : ∀ i < 44, ∃ C, gcellOK G (row16 T 14 (BitVec.ofNat 32 i)) i C = true
  same : (near.all fun p => tgSameOK T g p.1) = true

private theorem tgSameOK_run {T : List (BitVec 64)} {g : Fn1} {x : Binary32}
    (h : tgSameOK T g (ExecFloat.Binary.toNatBits x) = true) (hi : poleIn x) :
    rndF (tgKer T x) = g.run x := by
  unfold tgSameOK at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  simp only [hi, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF (tgKer T x)), h,
    ExecFloat.Binary.ofNatBits_toNatBits]

/-- What the reduction leaves of the domain. -/
theorem poleIn_dom {x : Binary32} (h : poleIn x) :
    F32.Fin32 x ∧ 1 / 2 ^ 18 < |F32.val x| ∧ -5 / 2 ≤ F32.val x ∧ F32.val x < 13 / 2 ∧
      ∀ n : ℤ, F32.val x ≠ n := by
  obtain ⟨hx, hd, -, -, hq, hne, hp⟩ := pole_red h
  have hi := h.1
  set i := (magI 3 19 x).toNat
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have i1 : (i : ℝ) ≤ 43 := by exact_mod_cast (by omega : i ≤ 43)
  push_cast at d1 d2
  refine ⟨hx, ?_, by linarith only [d1, i0], by linarith only [d2, i1], fun n hn => ?_⟩
  · by_cases h24 : i < 24
    · have h18 := (hp h24).2.2
      by_cases hq0 : cellQ i = 0
      · rwa [hq0, Int.cast_zero, sub_zero] at h18
      · have : ∀ j : ℕ, j < 24 → cellQ j ≤ 0 := by decide
        have h1 : cellQ i ≤ -1 := by have := this i h24; omega
        have h2 : ((cellQ i : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1
        rw [abs_of_neg (by linarith only [q2, h2])]
        have : (1 : ℝ) / 2 ^ 18 < 7 / 16 := by norm_num
        linarith only [this, q2, h2]
    · have h2 : (24 : ℝ) ≤ i := by exact_mod_cast (not_lt.1 h24)
      rw [abs_of_pos (by linarith only [d1, h2])]
      have : (1 : ℝ) / 2 ^ 18 < 9 / 16 := by norm_num
      linarith only [this, d1, h2]
  · rw [hn] at q1 q2 hne
    have a1 : (-1 : ℝ) < (n - cellQ i : ℤ) := by push_cast; linarith only [q1]
    have a2 : ((n - cellQ i : ℤ) : ℝ) < 1 := by push_cast; linarith only [q2]
    have b1 : -1 < n - cellQ i := by exact_mod_cast a1
    have b2 : n - cellQ i < 1 := by exact_mod_cast a2
    exact hne (by exact_mod_cast (by omega : n = cellQ i))

/-- **The kernel** in a cell: relative accuracy `2^-48`; `|Γ(x)| ≥ 2^-9` there. -/
theorem tgKer_spec {T : List (BitVec 64)} {G : TMod} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : TgEstOK T G near g) {x : Binary32} (hin : poleIn x) :
    Fin64 (tgKer T x) ∧ |val (tgKer T x)| ≤ 2 ^ 41 ∧
      |val (tgKer T x) - Real.Gamma (F32.val x)| ≤ 1 / 2 ^ 48 * |Real.Gamma (F32.val x)| ∧
      1 / 2 ^ 9 ≤ |Real.Gamma (F32.val x)| := by
  obtain ⟨hx, hd, hrf, hrv, hq, hne, hp⟩ := pole_red hin
  have hi := hin.1
  have hside := side_iff hi
  obtain ⟨C, hC⟩ := h.cells _ hi
  set i := (magI 3 19 x).toNat with hid
  have hib : magI 3 19 x = BitVec.ofNat 32 i := by rw [hid, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨ef, ev⟩ := ext_spec hrf
  rw [hrv] at ev
  obtain ⟨gf, g20, hRlo, ge⟩ := gcellOK_spec h.tm hC hi (h := cellH x) ef
    (by unfold cellH; rw [ev]; exact hd) (x := F32.val x)
    (by unfold cellH; rw [ev]; ring) hq (sub_ne_zero.2 hne)
  -- the divisor
  obtain ⟨df, dv, d1, d2⟩ : F32.Fin32 (tgD x) ∧
      cellR (cellQ i) (F32.val x) = Real.Gamma (F32.val x) * F32.val (tgD x) ∧
      1 / 2 ^ 18 ≤ |F32.val (tgD x)| ∧ |F32.val (tgD x)| ≤ 1 := by
    have hc : ∀ j : ℕ, j < 44 → (cellQ j ≤ 0 ↔ j < 24) := by decide
    unfold tgD
    by_cases h24 : i < 24
    · obtain ⟨tf, tv, t18⟩ := hp h24
      rw [ite_eq_left (hside.2 h24), tv]
      refine ⟨tf, ?_, t18.le, hq.trans (by norm_num)⟩
      unfold cellR; rw [ite_eq_left ((hc i hi).2 h24)]
    · obtain ⟨wf, ov⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [ite_eq_right fun h => h24 (hside.1 h), ov]
      refine ⟨wf, ?_, by push_cast; norm_num, by push_cast; norm_num⟩
      unfold cellR; rw [ite_eq_right fun h => h24 ((hc i hi).1 h)]; push_cast; ring
  obtain ⟨df', dv'⟩ := ext_spec df
  set d := F32.val (tgD x) with hdd
  set Γx := Real.Gamma (F32.val x) with hΓ
  have hdp : 0 < |d| := lt_of_lt_of_le (by norm_num) d1
  have hd0 : d ≠ 0 := abs_pos.1 hdp
  obtain ⟨o1, o2⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at o2
  set g0 := est14.flt (cellH x) (row16 T 14 (BitVec.ofNat 32 i)) with hg0
  -- `1/d`
  have hinv : |1 / d| ≤ 2 ^ 18 := by
    rw [abs_div, abs_one, div_le_iff₀ hdp]
    have := mul_le_mul_of_nonneg_left d1 (show (0 : ℝ) ≤ 2 ^ 18 by norm_num)
    norm_num at this ⊢; linarith only [this]
  have hinv1 : 1 ≤ |1 / d| := by rw [abs_div, abs_one, le_div_iff₀ hdp, one_mul]; exact d2
  set q := f64w 0x3ff0000000000000 / extF (tgD x) with hqd
  have hqf : Fin64 q := div_fin o1 df' (by rw [dv']; exact hd0) (by
    rw [o2, dv']; exact hinv.trans ((by norm_num : (2 : ℝ) ^ 18 ≤ 2 ^ 64).trans two64_le))
  have hu : u = 1 / 2 ^ 53 := u_val
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  have qe : |val q - 1 / d| ≤ 2 / 2 ^ 53 * |1 / d| := by
    have h1 : val q = Model.roundAt fmt (1 / d) := by
      rw [hqd, div_val df' hqf, dv']; unfold f64w; rw [o2]
    have h2 := roundAt_err (1 / d)
    rw [← h1, hu] at h2
    have h3 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 53 * 1 := by norm_num
    have h4 := mul_le_mul_of_nonneg_left hinv1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have e : 2 / 2 ^ 53 * |1 / d| = 1 / 2 ^ 53 * |1 / d| + 1 / 2 ^ 53 * |1 / d| := by ring
    rw [e]; linarith only [h2, h3, h4, hη]
  have qa : |val q| ≤ 2 ^ 19 := by
    have h1 := abs_sub_abs_le_abs_sub (val q) (1 / d)
    have h2 := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 2 / 2 ^ 53 by norm_num)
    have h3 : (2 : ℝ) / 2 ^ 53 * 2 ^ 18 + 2 ^ 18 ≤ 2 ^ 19 := by norm_num
    linarith only [h1, h2, h3, qe, hinv]
  -- the product
  obtain ⟨yf, ye, ya⟩ := rn_mul gf hqf g20 qa (by norm_num)
  have hker : tgKer T x = g0 * q := by unfold tgKer; rw [hib]
  rw [hker]
  refine ⟨yf, ya.trans (by norm_num), ?_⟩
  set R := cellR (cellQ i) (F32.val x) with hR
  have hΓR : Γx = R * (1 / d) := by rw [dv]; field_simp
  have hΓa : |Γx| = |R| * |1 / d| := by rw [hΓR, abs_mul]
  have hΓlo : 1 / 2 ^ 9 ≤ |Γx| := by
    rw [hΓa]
    calc (1 : ℝ) / 2 ^ 9 = 1 / 2 ^ 9 * 1 := by ring
      _ ≤ |R| * |1 / d| := mul_le_mul hRlo hinv1 (by norm_num) (abs_nonneg _)
  -- `g·q` against `Γ`
  have hgq : |val g0 * val q - Γx| ≤ 7 / 2 ^ 51 * |Γx| := by
    have e : val g0 * val q - Γx = (val g0 - R) * (1 / d) + R * (val q - 1 / d) +
        (val g0 - R) * (val q - 1 / d) := by rw [hΓR]; ring
    rw [e]
    have t1 : |(val g0 - R) * (1 / d)| ≤ 6 / 2 ^ 51 * |Γx| := by
      rw [abs_mul, hΓa, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ge (abs_nonneg _)
    have t2 : |R * (val q - 1 / d)| ≤ 2 / 2 ^ 53 * |Γx| := by
      rw [abs_mul, hΓa]
      calc |R| * |val q - 1 / d| ≤ |R| * (2 / 2 ^ 53 * |1 / d|) :=
            mul_le_mul_of_nonneg_left qe (abs_nonneg _)
        _ = _ := by ring
    have t3 : |(val g0 - R) * (val q - 1 / d)| ≤ 6 / 2 ^ 51 * (2 / 2 ^ 53) * |Γx| := by
      rw [abs_mul, hΓa]
      calc |val g0 - R| * |val q - 1 / d| ≤ 6 / 2 ^ 51 * |R| * (2 / 2 ^ 53 * |1 / d|) :=
            mul_le_mul ge qe (abs_nonneg _) (by positivity)
        _ = _ := by ring
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hs : (6 / 2 ^ 51 + 2 / 2 ^ 53 + 6 / 2 ^ 51 * (2 / 2 ^ 53) : ℝ) * |Γx| ≤
        7 / 2 ^ 51 * |Γx| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [t1, t2, t3, hs]
  have h1 := abs_sub_le (val (g0 * q)) (val g0 * val q) Γx
  have h2 := abs_sub_abs_le_abs_sub (val g0 * val q) Γx
  rw [hu] at ye
  have h3 : (1 : ℝ) / 2 ^ 53 * |val g0 * val q| ≤ 1 / 2 ^ 53 * (2 * |Γx|) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have : (7 : ℝ) / 2 ^ 51 * |Γx| ≤ 1 * |Γx| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h2, hgq, this]
  have h4 : η ≤ 1 / 2 ^ 100 * |Γx| := by
    refine hη.trans ?_
    calc (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 9) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hΓlo (by norm_num)
  have h5 : (7 / 2 ^ 51 + 2 / 2 ^ 53 + 1 / 2 ^ 100 : ℝ) * |Γx| ≤ 1 / 2 ^ 48 * |Γx| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  exact ⟨by linarith only [h1, hgq, ye, h3, h4, h5], hΓlo⟩

/-- **`mathri_tgammaf_cr` in every mode**, from the checks, the axiom's statement and the program
`g` of every mode. -/
theorem tgEst_spec {T : List (BitVec 64)} {G : TMod} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : TgEstOK T G near g) (hax : Mathri.TMD.TgammafCell near)
    (hg : ∀ m, TgammaSpec32RM m (g.runM m)) (cold name : String) (m : Mode) :
    TgammaSpec32RM m ((tgEstFn T cold g name).runM m) := by
  unfold tgEstFn
  rw [poleFn_runM]
  split_ifs with hm
  swap
  · exact hg m
  subst hm
  have hgn := hg .nearest
  rw [show g.runM .nearest = g.run from funext g.runM_nearest] at hgn
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hgn
  have hrun := tgEstFn_run T cold g name
  have off : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ ∀ n : ℤ, F32.val x ≠ n) →
      (poleRnFn (tgFast T) cold g name).run x = g.run x := fun x hx => by
    rw [hrun, ite_eq_right]
    exact fun hi => hx ⟨(poleIn_dom hi).1, (poleIn_dom hi).2.2.2.2⟩
  refine ⟨fun x hx hreg => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [hrun]
    split_ifs with hi
    swap
    · exact g1 x hx hreg
    obtain ⟨-, x18, x1, x2, xint⟩ := poleIn_dom hi
    obtain ⟨yf, y40, ye, -⟩ := tgKer_spec h hi
    have hB : Mathri.TMD.tgB (F32.val x) = 1 / 2 ^ 48 := by
      unfold Mathri.TMD.tgB
      rw [ite_eq_right (not_lt.2 x18.le), ite_eq_left ⟨x1, x2⟩]
    have hc := hax x hx (lt_trans (one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_right₀ (by norm_num) (by norm_num))) x18) (by linarith only [x1])
      (by linarith only [x2]) hreg (fun n _ _ => by exact_mod_cast xint n) (fun k hk he => by
        rw [he] at x18
        exact absurd x18 (not_lt.2 (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega)))))
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n =>
      have hs := List.all_eq_true.1 h.same _ (mem_of_lookup hl)
      dsimp only at hs
      rw [tgSameOK_run hs hi]
      exact g1 x hx hreg
    | none =>
      rw [hl, hB] at hc
      obtain ⟨n, c1, c2⟩ := hc
      set F := Real.Gamma (F32.val x)
      have hF0 : 0 < |F| := abs_pos.2 (_root_.Real.Gamma_ne_zero hreg)
      set y := tgKer T x
      have hsm : 0 ≤ 1 / 2 ^ 48 * |F| := by positivity
      have hlt : 1 / 2 ^ 48 * |F| < |F| := mul_lt_of_lt_one_left hF0 (by norm_num)
      have y1 : |F| - 1 / 2 ^ 48 * |F| ≤ |val y| := by
        have := abs_sub_abs_le_abs_sub F (val y)
        rw [abs_sub_comm] at this; linarith only [ye, this]
      have y2 : |val y| ≤ |F| + 1 / 2 ^ 48 * |F| := by
        have := abs_sub_abs_le_abs_sub (val y) F; linarith only [ye, this]
      refine isRound_of_cellOK .nearest (n := n) ⟨yf, ?_, ?_, ?_, by linarith only [y1, c1],
        by linarith only [y2, c2], by linarith only [c1, hsm], by linarith only [c2, hsm]⟩
      · intro h0; rw [h0, abs_zero] at y1; linarith only [y1, hlt]
      · obtain ⟨a1, a2⟩ := abs_le.1 ye
        rcases abs_cases F with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at a1 a2 hlt
        · constructor <;> intro h'
          · linarith only [h', a1, hlt]
          · linarith only [h', h0]
        · constructor <;> intro h'
          · exact h0
          · linarith only [a2, hlt]
      · refine y40.trans ?_
        rw [F32.maxR, F32.posMax_eq]; norm_num
  · rw [off x fun h => F32.nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => h.2 0 (by push_cast; exact (F32.of_decodes (w := 0) (q := 0) (by decide +kernel)).2.trans (by norm_num))]
    exact g3
  · rw [off _ fun h => h.2 0 (by push_cast; exact (F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)).2.trans (by norm_num))]
    exact g4
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g5
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g6
  · rw [off x fun h => h.2 (-(n : ℤ)) (by rw [hv]; push_cast; ring)]; exact g7 x hx n hn hv

end Mathri.Tgamma
