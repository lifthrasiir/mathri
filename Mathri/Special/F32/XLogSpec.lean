/-
**The programs of `x·g(y)` are faithful** (`xlFn_spec`), around a binary64 `l` that is `g` within
`2^-50` relative on the binary32 `y > lo` (`IsLog`): the product adds `2^-53`, and the last rounding
ends within one ulp, or at an infinity where the largest finite value is within one ulp.
-/
module

public import Mathri.Special.F32.XLogFn
import Mathri.Special.F32.RoundClose
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.F32.XLog

open Mathri.F32 Mathri.F32.Pair FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (extF rndF d64)

set_option exponentiation.threshold 2000

private theorem ulp_neg (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Model.ulpAt_mono fmt (by rw [abs_neg])) (Model.ulpAt_mono fmt (by rw [abs_neg]))

private theorem ulp_nonneg (v : ℝ) : 0 ≤ ulp v := by
  obtain ⟨c, -, hc, -⟩ := ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

private theorem maxR_eq : maxR = 340282346638528859811704183484516925440 := by
  rw [maxR, posMax_eq]; norm_num

private theorem rnd_pos {P : Binary64} {s : ℝ} (fP : F64.Fin64 P) (h0 : 0 ≤ F64.val P)
    (h : |F64.val P - s| ≤ 1 / 2 ^ 40 * |s| + 1 / 2 ^ 160) :
    (Fin32 (rndF P) ∧ |val (rndF P) - s| ≤ 2 ^ (0 : ℤ) * ulp s) ∨
      (rndF P = inf32 ∧ maxR < s + 2 ^ (0 : ℤ) * ulp s) := by
  have p := abs_nonneg s
  have t : (1 : ℝ) / 2 ^ 160 ≤ 1 / 2 ^ 152 := by norm_num
  by_cases hT : F64.val P < 340282356779733661637539395458142568448
  · refine .inl (rnd_close_max fP ?_ hT ?_)
    · rw [show (Model.posMaxFinite fmt).toReal = maxR from rfl, maxR_eq]; linarith only [h0]
    · linarith only [h, t, p]
  · have hT' := not_lt.1 hT
    refine .inr ⟨F64.rnd_inf fP hT', ?_⟩
    rw [maxR_eq]
    have := ulp_nonneg s
    have t1 : (1 : ℝ) / 2 ^ 160 ≤ 1 := by norm_num
    have h1 := (abs_le.1 h).2
    have hs : 0 < s := by
      by_contra hc
      rw [abs_of_nonpos (not_lt.1 hc)] at h1
      linarith only [h1, hT', not_lt.1 hc, t1]
    rw [abs_of_pos hs] at h1
    rw [zpow_zero, one_mul]
    linarith only [h1, hT', this, t1]

/-- **The last rounding**, for either sign. -/
theorem rsign_spec {P : Binary64} {s : ℝ} (fP : F64.Fin64 P)
    (h : |F64.val P - s| ≤ 1 / 2 ^ 40 * |s| + 1 / 2 ^ 160) : Close (rsign P) s 0 := by
  have z : F64.Fin64 (d64 0) ∧ F64.val (d64 0) = 0 := by
    have := F64.of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
  unfold rsign
  by_cases hn : P < d64 0
  · have hn' := (F64.lt_iff fP z.1).1 hn
    rw [z.2] at hn'
    rw [ite_eq_left (decide_eq_true hn)]
    have hv := F64.val_neg fP
    rcases rnd_pos (P := -P) (s := -s) (F64.neg_fin fP) (by rw [hv]; linarith only [hn'])
      (by rw [hv, show -F64.val P - -s = -(F64.val P - s) by ring, abs_neg, abs_neg]; exact h) with
      ⟨f, e⟩ | ⟨f, e⟩
    · left
      rw [ulp_neg] at e
      refine ⟨neg_fin f, ?_⟩
      rw [val_neg f, show -val (rndF (-P)) - s = -(val (rndF (-P)) - -s) by ring, abs_neg]
      exact e
    · right; right
      rw [ulp_neg] at e
      refine ⟨by rw [f]; decide, by linarith only [e]⟩
  · have hn' := not_lt.1 (fun k => hn ((F64.lt_iff fP z.1).2 k))
    rw [z.2] at hn'
    rw [ite_eq_right (fun k => hn (of_decide_eq_true k))]
    rcases rnd_pos fP hn' h with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- `l` is `g` on the binary32 numbers above `lo`, within `2^-50` relative. -/
def IsLog (l : Binary64 → Binary64) (g : ℝ → ℝ) (lo : ℝ) : Prop :=
  ∀ y : Binary32, Fin32 y → lo < val y → F64.Fin64 (l (extF y)) ∧ |g (val y)| ≤ 128 ∧
    |F64.val (l (extF y)) - g (val y)| ≤ 1 / 2 ^ 50 * |g (val y)| + 1 / 2 ^ 400

/-- The kernel. -/
theorem ker_spec {l : Binary64 → Binary64} {g : ℝ → ℝ} {lo : ℝ} (hl : IsLog l g lo) {x y : Binary32}
    (fx : Fin32 x) (fy : Fin32 y) (hy : lo < val y) : Close (ker l x y) (val x * g (val y)) 0 := by
  obtain ⟨fX, vX⟩ := F64.ext_spec fx
  obtain ⟨fL, hg, hL⟩ := hl y fy hy
  have hx := abs_val_le_max fx
  have h128 : maxR ≤ 2 ^ 128 := by rw [maxR_eq]; norm_num
  replace hx := hx.trans h128
  unfold ker
  set L := l (extF y)
  set G := g (val y)
  set X := val x
  have t400 : (1 : ℝ) / 2 ^ 400 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have a0 := abs_nonneg X
  have e1 : |X * (F64.val L - G)| ≤ 1 / 2 ^ 50 * |X * G| + 1 / 2 ^ 200 := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hL a0
    have h2 := mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 400)
    have h3 : (2 : ℝ) ^ 128 * (1 / 2 ^ 400) ≤ 1 / 2 ^ 200 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    generalize (1 : ℝ) / 2 ^ 200 = w at *
    generalize (1 : ℝ) / 2 ^ 400 = w' at *
    linarith only [h1, h2, h3]
  have e2 : |X * G| ≤ 2 ^ 136 := by
    rw [abs_mul]
    refine (mul_le_mul hx hg (abs_nonneg _) (by positivity)).trans ?_
    norm_num
  have t200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 160 / 4 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 160 ≤ 1 := by norm_num
  have e3 : |X * F64.val L| ≤ |X * G| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200 := by
    have := abs_add_le (X * G) (X * (F64.val L - G))
    rw [show X * G + X * (F64.val L - G) = X * F64.val L by ring] at this
    linarith only [this, e1]
  have big : (2 : ℝ) ^ 138 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e137 : (2 : ℝ) ^ 138 = 4 * 2 ^ 136 := by norm_num
  have one136 : (1 : ℝ) ≤ 2 ^ 136 := one_le_pow₀ (by norm_num)
  obtain ⟨fP, -, hP⟩ := F64.op_mul fX fL (by
    rw [vX]
    refine le_trans ?_ big
    rw [e137]
    generalize (2 : ℝ) ^ 136 = B at *
    linarith only [e3, e2, t200, t1, one136, abs_nonneg (X * G)])
  rw [vX] at hP
  refine rsign_spec fP ?_
  have t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tri := abs_sub_le (F64.val (extF x * L)) (X * F64.val L) (X * G)
  rw [← mul_sub] at tri
  generalize (1 : ℝ) / 2 ^ 1000 = w at *
  generalize (1 : ℝ) / 2 ^ 200 = w' at *
  linarith only [tri, hP, e1, e3, t200, t1000, abs_nonneg (X * G)]

/-! ## The special inputs -/

private theorem pos_word {x : Binary32} (h : Pos x) : (wd x).toNat < (0x80000000#32).toNat := by
  rw [wd_toNat]
  rcases h with rfl | ⟨f, h⟩
  · decide
  · by_contra hc
    have := (val_word_sign x f).2.1 (not_lt.1 hc)
    linarith only [this, h]

private theorem neg_word {x : Binary32} (h : Neg x) : ¬ (wd x).toNat < (0x80000000#32).toNat := by
  rw [wd_toNat]
  rcases h with rfl | ⟨f, h⟩
  · decide
  · intro hc
    have := (val_word_sign x f).1 hc
    linarith only [this, h]

private theorem sInf_pos {x : Binary32} (h : Pos x) : sInf x = inf32 := by
  unfold sInf; rw [ite_eq_left (decide_eq_true (pos_word h))]; rfl
private theorem sInf_neg {x : Binary32} (h : Neg x) : sInf x = ninf32 := by
  unfold sInf; rw [ite_eq_right (fun k => neg_word h (of_decide_eq_true k))]; rfl
private theorem nInf_pos {x : Binary32} (h : Pos x) : nInf x = ninf32 := by
  unfold nInf; rw [ite_eq_left (decide_eq_true (pos_word h))]; rfl
private theorem nInf_neg {x : Binary32} (h : Neg x) : nInf x = inf32 := by
  unfold nInf; rw [ite_eq_right (fun k => neg_word h (of_decide_eq_true k))]; rfl

private theorem not_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = false) :
    ¬ (0x7f800000#32).toNat < (wAbs x).toNat := fun k => by
  rw [(nan_iff_wAbs x).2 k] at h; exact Bool.noConfusion h

private theorem wAbs_zero_iff (x : Binary32) : wAbs x = 0#32 ↔ Fin32 x ∧ val x = 0 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [wAbs_toNat] at h1
    exact zero_of_magword h1
  · rintro ⟨f, h⟩
    apply BitVec.eq_of_toNat_eq
    rw [wAbs_toNat, word_zero f h]; rfl

private theorem pn_props {x : Binary32} (h : Pos x ∨ Neg x) :
    ExecFloat.Binary.isNaN x = false ∧ wAbs x ≠ 0#32 := by
  rcases h with (rfl | ⟨f, h⟩) | (rfl | ⟨f, h⟩)
  · exact ⟨by decide, by decide⟩
  · exact ⟨not_nan_of_fin f, fun k => h.ne' ((wAbs_zero_iff x).1 k).2⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨not_nan_of_fin f, fun k => h.ne ((wAbs_zero_iff x).1 k).2⟩

/-- The cold function on `x ≠ 0` and no NaN. -/
private theorem cold_eq {lo pt x y : Binary32} (hx : Pos x ∨ Neg x)
    (hy : ExecFloat.Binary.isNaN y = false) :
    cold lo pt x y = if y = inf32 then sInf x else if y = ninf32 then qnan else if y < lo then qnan
      else if y < pt then nInf x else if pt < y then sInf x else qnan := by
  obtain ⟨h1, h2⟩ := pn_props hx
  have e1 : wd inf32 = 0x7f800000#32 := by decide
  have e2 : wd ninf32 = 0xff800000#32 := by decide
  unfold cold
  rw [ite_eq_right (fun k => not_nan h1 (of_decide_eq_true k)),
    ite_eq_right (fun k => not_nan hy (of_decide_eq_true k)),
    ite_eq_right (fun k => h2 (of_decide_eq_true k)), ← e1, ← e2]
  simp only [decide_eq_true_eq, wd_eq_iff]

/-- The main path is on finite `x ≠ 0` and finite `y > lo` alone. -/
private theorem shell_cold {lo pt x y : Binary32} (kr : Binary32 → Binary32 → Binary32)
    (h : ¬ (Fin32 x ∧ val x ≠ 0 ∧ Fin32 y ∧ lo < y)) : shell lo pt kr x y = cold lo pt x y := by
  unfold shell
  split_ifs with h1 h2 h3
  · refine absurd ⟨?_, ?_, (fin_iff_wAbs y).2 (of_decide_eq_true h2), of_decide_eq_true h3⟩ h
    all_goals
      have h1' := of_decide_eq_true h1
      have e := wAbs_toNat x
      have lt := (wAbs x).isLt
      rw [BitVec.toNat_sub] at h1'
      simp only [BitVec.toNat_ofNat] at h1'
    · exact (fin_iff_wAbs x).2 (by omega)
    · intro k
      have := word_zero ((fin_iff_wAbs x).2 (by omega)) k
      omega
  all_goals rfl

private theorem shell_main {lo pt x y : Binary32} (kr : Binary32 → Binary32 → Binary32) (fx : Fin32 x)
    (hx : val x ≠ 0) (fy : Fin32 y) (hy : lo < y) : shell lo pt kr x y = kr x y := by
  unfold shell
  have h0 : (wAbs y).toNat < (0x7f800000#32).toNat := (fin_iff_wAbs y).1 fy
  have h1 := (fin_iff_wAbs x).1 fx
  have h2 : (wAbs x).toNat ≠ 0 := by rw [wAbs_toNat]; exact word_nonzero fx hx
  have h3 : (wAbs x - 1#32).toNat < (0x7f7fffff#32).toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [ite_eq_left (decide_eq_true h3), ite_eq_left (decide_eq_true h0),
    ite_eq_left (decide_eq_true hy)]

private theorem qnan_nan : ExecFloat.Binary.isNaN qnan = true := by decide

theorem shell_ends {lo pt : Binary32} (flo : Fin32 lo) (fpt : Fin32 pt) (hlp : val lo < val pt)
    (kr : Binary32 → Binary32 → Binary32) : Ends (val lo) (val pt) (shell lo pt kr) := by
  have infp : ∀ x : Binary32, x = inf32 ∨ x = ninf32 → (Pos x ∨ Neg x) ∧ ¬ Fin32 x := by
    rintro x (rfl | rfl)
    · exact ⟨.inl (.inl rfl), by decide⟩
    · exact ⟨.inr (.inl rfl), by decide⟩
  have fne : ∀ y : Binary32, Fin32 y → y ≠ inf32 ∧ y ≠ ninf32 := fun y f =>
    ⟨by rintro rfl; exact absurd f (by decide), by rintro rfl; exact absurd f (by decide)⟩
  refine ⟨fun x y h => ?_, fun x y fx hx hy => ?_, fun x y hx hy => ?_, fun x y hx fy hy => ?_,
    fun x y h hy => ?_, fun x y h => ?_⟩
  · rw [shell_cold kr (fun k => h.elim (fun h => nan_not_fin h k.1) (fun h => nan_not_fin h k.2.2.1))]
    unfold cold
    by_cases h1 : (0x7f800000#32).toNat < (wAbs x).toNat
    · rw [ite_eq_left (decide_eq_true h1)]; exact qnan_nan
    · have h2 : (0x7f800000#32).toNat < (wAbs y).toNat :=
        (nan_iff_wAbs y).1 (h.resolve_left fun h => h1 ((nan_iff_wAbs x).1 h))
      rw [ite_eq_right (fun k => h1 (of_decide_eq_true k)), ite_eq_left (decide_eq_true h2)]
      exact qnan_nan
  · rw [shell_cold kr (fun k => k.2.1 hx)]
    unfold cold
    rw [ite_eq_right (fun k => not_nan (not_nan_of_fin fx) (of_decide_eq_true k)),
      ite_eq_right (fun k => not_nan hy (of_decide_eq_true k)),
      ite_eq_left (decide_eq_true ((wAbs_zero_iff x).2 ⟨fx, hx⟩))]
    rfl
  · rcases hy with rfl | ⟨fy, hy⟩
    · rw [shell_cold kr (fun k => absurd k.2.2.1 (by decide)), cold_eq hx (by decide),
        ite_eq_right (by decide), ite_eq_left rfl]
      exact qnan_nan
    · have hy' := (lt_iff fy flo).2 hy
      rw [shell_cold kr (fun k => absurd ((lt_iff flo fy).1 k.2.2.2) (not_lt.2 hy.le)),
        cold_eq hx (not_nan_of_fin fy), ite_eq_right (fne y fy).1, ite_eq_right (fne y fy).2,
        ite_eq_left hy']
      exact qnan_nan
  · obtain ⟨p, nf⟩ := infp x hx
    have a1 : ¬ y < lo := fun k => by
      have := (lt_iff fy flo).1 k; rw [hy] at this; exact absurd this (not_lt.2 hlp.le)
    have a2 : ¬ y < pt := fun k => by
      have := (lt_iff fy fpt).1 k; rw [hy] at this; exact lt_irrefl _ this
    have a3 : ¬ pt < y := fun k => by
      have := (lt_iff fpt fy).1 k; rw [hy] at this; exact lt_irrefl _ this
    rw [shell_cold kr (fun k => nf k.1), cold_eq p (not_nan_of_fin fy), ite_eq_right (fne y fy).1,
      ite_eq_right (fne y fy).2, ite_eq_right a1, ite_eq_right a2, ite_eq_right a3]
    exact qnan_nan
  · have fy : Fin32 y := h.elim (·.2.1) (·.1)
    have hlo : val lo ≤ val y := h.elim (·.2.2.le) (·.2.ge)
    have a1 : ¬ y < lo := fun k => absurd ((lt_iff fy flo).1 k) (not_lt.2 hlo)
    have a2 := (lt_iff fy fpt).2 hy
    have key : Pos x ∨ Neg x → shell lo pt kr x y = nInf x := fun p => by
      rw [shell_cold kr (fun k => h.elim (fun h => (infp x h.1).2 k.1)
          (fun h => absurd ((lt_iff flo fy).1 k.2.2.2) (not_lt.2 h.2.le))),
        cold_eq p (not_nan_of_fin fy), ite_eq_right (fne y fy).1, ite_eq_right (fne y fy).2,
        ite_eq_right a1, ite_eq_left a2]
    exact ⟨fun p => by rw [key (.inl p), nInf_pos p], fun p => by rw [key (.inr p), nInf_neg p]⟩
  · have key : Pos x ∨ Neg x → shell lo pt kr x y = sInf x := fun p => by
      rcases h with rfl | ⟨h1, fy, hy⟩
      · rw [shell_cold kr (fun k => absurd k.2.2.1 (by decide)), cold_eq p (by decide),
          ite_eq_left rfl]
      · have a1 : ¬ y < lo := fun k => absurd ((lt_iff fy flo).1 k) (not_lt.2 (hlp.trans hy).le)
        have a2 : ¬ y < pt := fun k => absurd ((lt_iff fy fpt).1 k) (not_lt.2 hy.le)
        rw [shell_cold kr (fun k => (infp x h1).2 k.1), cold_eq p (not_nan_of_fin fy),
          ite_eq_right (fne y fy).1, ite_eq_right (fne y fy).2, ite_eq_right a1, ite_eq_right a2,
          ite_eq_left ((lt_iff fpt fy).2 hy)]
    exact ⟨fun p => by rw [key (.inl p), sInf_pos p], fun p => by rw [key (.inr p), sInf_neg p]⟩

/-- **The program is faithful.** -/
theorem xlFn_spec (nm sfx : String) {lo pt : Nat} {qlo qpt : ℝ}
    (hlo : Fin32 (ExecFloat.Binary.ofNatBits lo : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits lo : Binary32) = qlo)
    (hpt : Fin32 (ExecFloat.Binary.ofNatBits pt : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits pt : Binary32) = qpt) (hlp : qlo < qpt) {l : IR.Fn1D}
    {g : ℝ → ℝ} (hl : IsLog l.run g qlo) (name : String) :
    Spec32 g qlo qpt (xlFn nm sfx lo pt l name).run 0 := by
  have hr : (xlFn nm sfx lo pt l name).run = shell (ExecFloat.Binary.ofNatBits lo)
      (ExecFloat.Binary.ofNatBits pt) (ker l.run) := funext₂ fun x y => xlFn_run nm sfx lo pt l name x y
  rw [hr]
  obtain ⟨flo, vlo⟩ := hlo
  obtain ⟨fpt, vpt⟩ := hpt
  have he := shell_ends flo fpt (by rw [vlo, vpt]; exact hlp) (ker l.run)
  rw [vlo, vpt] at he
  refine ⟨fun x y fx fy hy => ?_, he⟩
  by_cases h0 : val x = 0
  · rw [he.2.1 x y fx h0 (not_nan_of_fin fy), h0, zero_mul]
    have z : Fin32 zero32 ∧ val zero32 = 0 := by
      have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
    refine .inl ⟨z.1, ?_⟩
    rw [z.2, sub_self, abs_zero, zpow_zero, one_mul]; exact ulp_nonneg 0
  · rw [shell_main (ker l.run) fx h0 fy ((lt_iff flo fy).2 (by rw [vlo]; exact hy))]
    exact ker_spec hl fx fy hy

end Mathri.F32.XLog
