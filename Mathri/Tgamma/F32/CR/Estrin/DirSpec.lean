/-
`mathri_tgammaf_cr` in every mode with the cells of `Mathri.Tgamma.tgdFn` outside round-to-nearest, from the
axiom `Mathri.TMD.tgammaf_cell` and the checks of an instance (`TgDirOK`): in a cell, an input that the axiom
lists gives the result of the program of every mode (checked one by one in each mode), any other a value
within `2^-48·|Γ(x)|` of `Γ(x)` (`tgdKer_spec`), so in the cell of `Γ(x)`. Elsewhere that program runs.
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.DirCheck
public import Mathri.Tgamma.F32.CR.Estrin.DirFn
public import Mathri.Tgamma.F32.CR.Estrin.Spec
import Mathri.Lgamma.F32.CR.Estrin.NoFma.Spec
import Mathri.F64.ModeDiv
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F64.Err
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.CellPoly Mathri.Erf Mathri.Lgamma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1)
open Mathri.Real (TMod)

/-- The check of an input in the mode `m`: in a cell, the result is that of `g`. -/
def tgdSameOK (T : List (BitVec 64)) (X : List (BitVec 32)) (g : Fn1) (w : ℕ) (m : Mode) : Bool :=
  !decide (tgdIn X m (ExecFloat.Binary.ofNatBits w)) ||
    decide (ExecFloat.Binary.toNatBits (rndM m (tgdKer m T (ExecFloat.Binary.ofNatBits w))) =
      ExecFloat.Binary.toNatBits (g.runM m (ExecFloat.Binary.ofNatBits w)))

/-- The checks of an instance, beside those of round-to-nearest (`Mathri.Tgamma.TgEstOK`). -/
structure TgDirOK (T : List (BitVec 64)) (G : TMod) (near : List (ℕ × ℕ)) (g : Fn1)
    (X : List (BitVec 32)) : Prop where
  tm : GammaWTM G
  cells : ∀ i < 44, ∃ C, gcellOK G (row16 T 14 (BitVec.ofNat 32 i)) i C = true
  cellsM : ∀ i < 44, gcellMOK G (row16 T 14 (BitVec.ofNat 32 i)) i = true
  same : ∀ m, m ≠ .nearest → (near.all fun p => tgdSameOK T X g p.1 m) = true

private theorem tgdSameOK_run {T : List (BitVec 64)} {X : List (BitVec 32)} {g : Fn1} {x : Binary32}
    {m : Mode} (h : tgdSameOK T X g (ExecFloat.Binary.toNatBits x) m = true) (hi : tgdIn X m x) :
    rndM m (tgdKer m T x) = g.runM m x := by
  unfold tgdSameOK at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  simp only [hi, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndM m (tgdKer m T x)), h,
    ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## The reduction -/

private theorem hard_near : ∀ m : Mode, ∀ w ∈ [0xb0d6f2ca, 0xa77a8e47, 0xb0e17820, 0x2ad345de, 0xb2e0e260],
    ¬ tgdFar (lgmT m (ExecFloat.Binary.ofNatBits w)) := by
  intro m; cases m <;> decide +kernel

/-- **The reduction**: `Mathri.Lgamma.lgm_red`, whose own exceptions have `|t| ≤ 2^-18`. -/
private theorem tgd_red {X : List (BitVec 32)} {m : Mode} {x : Binary32} (h : tgdIn X m x) :
    F32.Fin32 x ∧ (lgmI m x).toNat < 44 ∧
      |F32.val x - (((lgmI m x).toNat : ℤ) - 19 : ℤ) / 8| ≤ 1 / 16 ∧
      Fin64 (lgmH m x) ∧ val (lgmH m x) = F32.val x - (((lgmI m x).toNat : ℤ) - 19 : ℤ) / 8 ∧
      |F32.val x - cellQ (lgmI m x).toNat| ≤ 9 / 16 ∧ F32.val x ≠ cellQ (lgmI m x).toNat ∧
      F32.Fin32 (lgmT m x) ∧ F32.val (lgmT m x) = F32.val x - cellQ (lgmI m x).toNat ∧
      1 / 2 ^ 18 < |F32.val x - cellQ (lgmI m x).toNat| := by
  obtain ⟨-, hi, hf, -⟩ := h
  have hn : lgmNormal (lgmT m x) := by
    unfold tgdFar at hf; unfold lgmNormal
    exact lt_trans (by decide) hf
  have hh : ¬ lgmHard x := fun hh => by
    have hw := F32.bits32_lt x
    have key : ∀ w : ℕ, w < 2 ^ 32 → lgmWd x = BitVec.ofNat 32 w → x = ExecFloat.Binary.ofNatBits w := by
      intro w hw' e
      have e' := congrArg BitVec.toNat e
      unfold lgmWd at e'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hw'] at e'
      rw [← e', ExecFloat.Binary.ofNatBits_toNatBits]
    have fin : ∀ w ∈ [0xb0d6f2ca, 0xa77a8e47, 0xb0e17820, 0x2ad345de, 0xb2e0e260],
        x = ExecFloat.Binary.ofNatBits w → False := fun w hw' e => hard_near m w hw' (e ▸ hf)
    rcases hh with e | e | e | e | e
    · exact fin _ (by simp) (key 0xb0d6f2ca (by norm_num) e)
    · exact fin _ (by simp) (key 0xa77a8e47 (by norm_num) e)
    · exact fin _ (by simp) (key 0xb0e17820 (by norm_num) e)
    · exact fin _ (by simp) (key 0x2ad345de (by norm_num) e)
    · exact fin _ (by simp) (key 0xb2e0e260 (by norm_num) e)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, tf, tv, -⟩ := lgm_red ⟨hi, hn, hh⟩
  refine ⟨a1, a2, a3, a4, a5, a6, a7, tf, tv, ?_⟩
  have hw : 0x36800000 < ExecFloat.Binary.toNatBits (lgmT m x) % 2 ^ 31 := by
    have e : (lgmWd (lgmT m x)).toNat = ExecFloat.Binary.toNatBits (lgmT m x) := by
      unfold lgmWd; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt _)]
    unfold tgdFar at hf
    rw [BitVec.toNat_and, e, show (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at hf
    exact hf
  have := (F32.word_cmp32 tf (c := 0x36800000) (by norm_num)).2.2 hw
  rw [tv, show F32.wordAbs32 0x36800000 = 1 / 2 ^ 18 by unfold F32.wordAbs32; norm_num] at this
  exact this

/-- What the reduction leaves of the domain. -/
theorem tgdIn_dom {X : List (BitVec 32)} {m : Mode} {x : Binary32} (h : tgdIn X m x) :
    F32.Fin32 x ∧ 1 / 2 ^ 18 < |F32.val x| ∧ -5 / 2 ≤ F32.val x ∧ F32.val x < 13 / 2 ∧
      ∀ n : ℤ, F32.val x ≠ n := by
  obtain ⟨hx, hi, hd, -, -, hq, hne, -, -, h18⟩ := tgd_red h
  set i := (lgmI m x).toNat
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have i1 : (i : ℝ) ≤ 43 := by exact_mod_cast (by omega : i ≤ 43)
  push_cast at d1 d2
  refine ⟨hx, ?_, by linarith only [d1, i0], by linarith only [d2, i1], fun n hn => ?_⟩
  · by_cases h24 : i < 24
    · by_cases hq0 : cellQ i = 0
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

/-- **The kernel** in a cell, in any mode: relative accuracy `2^-48`; `|Γ(x)| ≥ 2^-9` there. -/
theorem tgdKer_spec {T : List (BitVec 64)} {G : TMod} {near : List (ℕ × ℕ)} {g : Fn1} {X : List (BitVec 32)}
    {m : Mode} (h : TgDirOK T G near g X) {x : Binary32} (hin : tgdIn X m x) :
    Fin64 (tgdKer m T x) ∧ |val (tgdKer m T x)| ≤ 2 ^ 41 ∧
      |val (tgdKer m T x) - Real.Gamma (F32.val x)| ≤ 1 / 2 ^ 48 * |Real.Gamma (F32.val x)| ∧
      1 / 2 ^ 9 ≤ |Real.Gamma (F32.val x)| := by
  obtain ⟨hx, hi, hd, ef, ev, hq, hne, tf, tv, t18⟩ := tgd_red hin
  obtain ⟨C, hC⟩ := h.cells _ hi
  have hCM := h.cellsM _ hi
  set i := (lgmI m x).toNat with hid
  have hib : lgmI m x = BitVec.ofNat 32 i := by rw [hid, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨gf, g20, hRlo, ge⟩ := gcellM_spec m h.tm hC hCM hi (h := lgmH m x) ef (by rw [ev]; exact hd)
    (x := F32.val x) (by rw [ev]; ring) hq (sub_ne_zero.2 hne)
  -- the divisor
  obtain ⟨df, dv, d1, d2⟩ : F32.Fin32 (tgdD m x) ∧
      cellR (cellQ i) (F32.val x) = Real.Gamma (F32.val x) * F32.val (tgdD m x) ∧
      1 / 2 ^ 18 ≤ |F32.val (tgdD m x)| ∧ |F32.val (tgdD m x)| ≤ 1 := by
    have hc : ∀ j : ℕ, j < 44 → (cellQ j ≤ 0 ↔ j < 24) := by decide
    unfold tgdD
    by_cases h24 : i < 24
    · rw [ite_eq_left h24, tv]
      refine ⟨tf, ?_, t18.le, hq.trans (by norm_num)⟩
      unfold cellR; rw [ite_eq_left ((hc i hi).2 h24)]
    · obtain ⟨wf, ov⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      have ov' : F32.val (lgmW 0x3f800000#32) = ((1 : ℚ) : ℝ) := ov
      rw [ite_eq_right h24, ov']
      refine ⟨wf, ?_, by push_cast; norm_num, by push_cast; norm_num⟩
      unfold cellR; rw [ite_eq_right fun h => h24 ((hc i hi).1 h)]; push_cast; ring
  obtain ⟨df', dv'⟩ := extM_spec m df
  set d := F32.val (tgdD m x) with hdd
  set Γx := Real.Gamma (F32.val x) with hΓ
  have hdp : 0 < |d| := lt_of_lt_of_le (by norm_num) d1
  have hd0 : d ≠ 0 := abs_pos.1 hdp
  obtain ⟨o1, o2⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at o2
  set g0 := est14.fltFM m (lgmH m x) (row16 T 14 (BitVec.ofNat 32 i)) with hg0
  -- `1/d`
  have hinv : |1 / d| ≤ 2 ^ 18 := by
    rw [abs_div, abs_one, div_le_iff₀ hdp]
    have := mul_le_mul_of_nonneg_left d1 (show (0 : ℝ) ≤ 2 ^ 18 by norm_num)
    norm_num at this ⊢; linarith only [this]
  have hinv1 : 1 ≤ |1 / d| := by rw [abs_div, abs_one, le_div_iff₀ hdp, one_mul]; exact d2
  set q := ExecFloat.Binary.div (f64w 0x3ff0000000000000) (extM m (tgdD m x)) m with hqd
  have o2' : val (f64w 0x3ff0000000000000) = 1 := o2
  have big : ∀ k : ℕ, k ≤ 64 → (2 : ℝ) ^ k ≤ 2 ^ (1023 : ℤ) := fun k hk => by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hu : 2 * u = 2 / 2 ^ 53 := by rw [u_val]; ring
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by have := η_le; linarith only [this]
  obtain ⟨hqf, qe⟩ := divM_relErr m o1 df' (by rw [dv']; exact hd0)
    (by rw [o2', dv']
        refine le_trans ?_ hinv1
        rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    (by rw [o2', dv']; exact hinv.trans (big 18 (by norm_num)))
  rw [o2', dv', hu, ← hqd] at qe
  have qa : |val q| ≤ 2 ^ 19 := by
    have h1 := abs_sub_abs_le_abs_sub (val q) (1 / d)
    have h2 := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 2 / 2 ^ 53 by norm_num)
    have h3 : (2 : ℝ) / 2 ^ 53 * 2 ^ 18 + 2 ^ 18 ≤ 2 ^ 19 := by norm_num
    linarith only [h1, h2, h3, qe, hinv]
  -- the product
  obtain ⟨yf, ye, ya⟩ := rm_mul m gf hqf g20 qa (by norm_num)
  have hker : tgdKer m T x = ExecFloat.Binary.mul g0 q m := by unfold tgdKer; rw [hib]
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
  have hgq : |val g0 * val q - Γx| ≤ 59 / 2 ^ 54 * |Γx| := by
    have e : val g0 * val q - Γx = (val g0 - R) * (1 / d) + R * (val q - 1 / d) +
        (val g0 - R) * (val q - 1 / d) := by rw [hΓR]; ring
    rw [e]
    have t1 : |(val g0 - R) * (1 / d)| ≤ 27 / 2 ^ 53 * |Γx| := by
      rw [abs_mul, hΓa, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ge (abs_nonneg _)
    have t2 : |R * (val q - 1 / d)| ≤ 2 / 2 ^ 53 * |Γx| := by
      rw [abs_mul, hΓa]
      calc |R| * |val q - 1 / d| ≤ |R| * (2 / 2 ^ 53 * |1 / d|) :=
            mul_le_mul_of_nonneg_left qe (abs_nonneg _)
        _ = _ := by ring
    have t3 : |(val g0 - R) * (val q - 1 / d)| ≤ 27 / 2 ^ 53 * (2 / 2 ^ 53) * |Γx| := by
      rw [abs_mul, hΓa]
      calc |val g0 - R| * |val q - 1 / d| ≤ 27 / 2 ^ 53 * |R| * (2 / 2 ^ 53 * |1 / d|) :=
            mul_le_mul ge qe (abs_nonneg _) (by positivity)
        _ = _ := by ring
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hs : (27 / 2 ^ 53 + 2 / 2 ^ 53 + 27 / 2 ^ 53 * (2 / 2 ^ 53) : ℝ) * |Γx| ≤
        59 / 2 ^ 54 * |Γx| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [t1, t2, t3, hs]
  have h1 := abs_sub_le (val (ExecFloat.Binary.mul g0 q m)) (val g0 * val q) Γx
  have h2 := abs_sub_abs_le_abs_sub (val g0 * val q) Γx
  rw [hu] at ye
  have h3 : (2 : ℝ) / 2 ^ 53 * |val g0 * val q| ≤ 2 / 2 ^ 53 * ((1 + 1 / 2 ^ 20) * |Γx|) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have : (59 : ℝ) / 2 ^ 54 * |Γx| ≤ 1 / 2 ^ 20 * |Γx| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h2, hgq, this]
  have h4 : 2 * η ≤ 1 / 2 ^ 100 * |Γx| := by
    refine hη.trans ?_
    calc (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 9) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hΓlo (by norm_num)
  have h5 : (59 / 2 ^ 54 + 2 / 2 ^ 53 * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 100 : ℝ) * |Γx| ≤ 1 / 2 ^ 48 * |Γx| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  exact ⟨by linarith only [h1, hgq, ye, h3, h4, h5], hΓlo⟩

/-- **`mathri_tgammaf_cr` in every mode**, with these cells outside round-to-nearest. -/
theorem tgEstDir_spec {T : List (BitVec 64)} {G : TMod} {near : List (ℕ × ℕ)} {g : Fn1}
    {X : List (BitVec 32)} (h : TgEstOK T G near g) (h' : TgDirOK T G near g X)
    (hax : Mathri.TMD.TgammafCell near) (hg : ∀ m, TgammaSpec32RM m (g.runM m)) (cold name : String)
    (m : Mode) : TgammaSpec32RM m ((tgEstDirFn T X cold g name).runM m) := by
  rw [tgEstDirFn_runM]
  split_ifs with hm
  · subst hm
    have := tgEst_spec h hax hg cold name .nearest
    unfold tgEstFn at this
    rwa [poleFn_runM, ite_eq_left rfl] at this
  have hrun : (tgdFn T X cold g name).runM m = fun x =>
      if tgdIn X m x then rndM m (tgdKer m T x) else g.runM m x := funext fun x => tgdFn_runM _ _ _ _ _ _ _
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hg m
  have off : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ ∀ n : ℤ, F32.val x ≠ n) →
      (tgdFn T X cold g name).runM m x = g.runM m x := fun x hx => by
    rw [hrun]; dsimp only
    rw [ite_eq_right]
    exact fun hi => hx ⟨(tgdIn_dom hi).1, (tgdIn_dom hi).2.2.2.2⟩
  refine ⟨fun x hx hreg => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [hrun]; dsimp only
    split_ifs with hi
    swap
    · exact g1 x hx hreg
    obtain ⟨-, x18, x1, x2, xint⟩ := tgdIn_dom hi
    obtain ⟨yf, y40, ye, -⟩ := tgdKer_spec h' hi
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
      have hs := List.all_eq_true.1 (h'.same m hm) _ (mem_of_lookup hl)
      dsimp only at hs
      rw [tgdSameOK_run hs hi]
      exact g1 x hx hreg
    | none =>
      rw [hl, hB] at hc
      obtain ⟨n, c1, c2⟩ := hc
      set F := Real.Gamma (F32.val x)
      have hF0 : 0 < |F| := abs_pos.2 (_root_.Real.Gamma_ne_zero hreg)
      set y := tgdKer m T x
      have hsm : 0 ≤ 1 / 2 ^ 48 * |F| := by positivity
      have hlt : 1 / 2 ^ 48 * |F| < |F| := mul_lt_of_lt_one_left hF0 (by norm_num)
      have y1 : |F| - 1 / 2 ^ 48 * |F| ≤ |val y| := by
        have := abs_sub_abs_le_abs_sub F (val y)
        rw [abs_sub_comm] at this; linarith only [ye, this]
      have y2 : |val y| ≤ |F| + 1 / 2 ^ 48 * |F| := by
        have := abs_sub_abs_le_abs_sub (val y) F; linarith only [ye, this]
      refine isRound_of_cellOK m (n := n) ⟨yf, ?_, ?_, ?_, by linarith only [y1, c1],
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
