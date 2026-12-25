/-
The promises of the binary32 `log1mexp` of `Mathri.Special.Exprel.F32.CellFn`, `_cr` and `_in`, from the
statement of the axiom (`Mathri.TMD.LmCell`), the checks of the exceptions and any binary64
`log1mexp` within `2^3` ulp: the binary64 `v` lies in the cell of `-log1mexp x` (`lmV_cell`), so the
rounding of `-v` is that of `log1mexp x` and its ends enclose it strictly.
-/
module

public import Mathri.Special.Exprel.F32.CellFn
public import Mathri.Special.Exprel.F32.CR.TMD
public import Mathri.Special.Exprel.F64.Promise
public import Mathri.Special.Logistic.F32.Shell
import Mathri.Special.Logistic.F64.Err
import Mathri.F32.CellNeg
import Mathri.F32.EndsX
import Mathri.F32.InMin
import Mathri.F32.Word
import Mathri.F32.Class
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.F64 Mathri.CellPoly Mathri.Special.Logistic FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 tail2FM endsW Ends32)
open Mathri.TMD (LmCell)

set_option exponentiation.threshold 2000

/-! ## The value in its cell -/

/-- Up to `-104` the magnitude is below the first point of the grid. -/
theorem log1mexp_104 {x : ℝ} (h : x ≤ -104) : -log1mexp x < 1 / 2 ^ 150 := by
  have hl := Real.log_two_lt_d9
  have h1 : Real.exp x * (51 / 50) ≤ 1 / 2 ^ 150 := by
    have a := Real.add_one_le_exp (-x - 150 * Real.log 2)
    have b : Real.exp x * Real.exp (-x - 150 * Real.log 2) = 1 / 2 ^ 150 := by
      rw [← Real.exp_add, show x + (-x - 150 * Real.log 2) = -((150 : ℕ) * Real.log 2) by
        push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [← b]
    exact mul_le_mul_of_nonneg_left (by linarith only [a, h, hl]) (Real.exp_pos x).le
  have h2 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 100 := by norm_num
  have h3 := Real.exp_pos x
  have h4 : 0 < 1 - Real.exp x := by linarith only [h1, h2, h3]
  refine (log1mexp_le (by linarith only [h])).trans_lt ?_
  rw [div_lt_iff₀ h4]
  have h5 : (1 : ℝ) / 2 ^ 150 * (99 / 100) ≤ 1 / 2 ^ 150 * (1 - Real.exp x) :=
    mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) (by positivity)
  linarith only [h1, h3, h5]

/-- From `-104` to `-2^-149` the magnitude is far from the ends of binary32. -/
theorem log1mexp_top {x : ℝ} (h : -104 ≤ x) (h1 : x ≤ -(1 / 2 ^ 149)) : -log1mexp x ≤ 2 ^ 126 := by
  have a := Real.add_one_le_exp (-x)
  have p := Real.exp_pos x
  have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have b : Real.exp x * (-x + 1) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left a p.le).trans_eq e
  -- `1 - e^x ≥ -x·e^x` and `e^x ≥ 1/2^160`
  have c : 1 / 2 ^ 160 ≤ Real.exp x := two_pow_le_exp 160 (by push_cast; linarith only [h])
  have d : 1 / 2 ^ 160 * (1 / 2 ^ 149) ≤ Real.exp x * -x :=
    mul_le_mul c (by linarith only [h1]) (by positivity) p.le
  have d' : (1 : ℝ) / 2 ^ 309 ≤ 1 - Real.exp x := by
    have : (1 : ℝ) / 2 ^ 160 * (1 / 2 ^ 149) = 1 / 2 ^ 309 := by norm_num
    linarith only [b, d, this]
  have f := Real.log_le_log (by positivity) d'
  rw [one_div, Real.log_inv, Real.log_pow] at f
  have hl := Real.log_two_lt_d9
  have g : (309 : ℝ) ≤ 2 ^ 126 := by norm_num
  unfold log1mexp
  push_cast at f
  linarith only [f, hl, g]

/-- A negative binary32 is at most `-2^-149`. -/
theorem neg_min {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x < 0) :
    F32.val x ≤ -(1 / 2 ^ 149) := by
  obtain ⟨m, e, hm, -, he⟩ := F32.onGrid_val hx
  have hg : (0 : ℝ) < 2 ^ e := two_zpow_pos e
  have mp : (m : ℝ) ≤ -1 := by
    have : (m : ℝ) < 0 := by
      by_contra hc
      have := mul_nonneg (not_lt.1 hc) hg.le
      linarith only [this, hm, h0]
    have h1 : m < 0 := by exact_mod_cast this
    exact_mod_cast (by omega : m ≤ -1)
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  have h3 : m * (2 : ℝ) ^ e ≤ -1 * 2 ^ e := mul_le_mul_of_nonneg_right mp hg.le
  have h4 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
  rw [hm, ← h4]; linarith only [h2, h3]

/-- **`log1mexp`**: for a finite `x < 0`, `lmV` lies in the cell of `-log1mexp x`. -/
theorem lmV_cell {K : Binary64 → Binary64} (hK : Spec64 LmDom log1mexp LmEnds64 K 3)
    {X near : List (ℕ × ℕ)} (hax : LmCell near) (hX : excOK X near = true)
    (hC : excCover near X = true) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x < 0) :
    -log1mexp (F32.val x) ≤ 2 ^ 126 ∧
    ∃ n, InCell n (lmV K X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x))
      (-log1mexp (F32.val x)) := by
  obtain ⟨yf, yv⟩ := ext_spec hx
  have cM104 := const_lt yf dM104
  push_cast at cM104
  have hp : 0 < -log1mexp (F32.val x) := by linarith only [log1mexp_neg h0]
  unfold lmV
  simp only [cM104, decide_eq_true_eq, yv]
  by_cases h104 : -104 < F32.val x
  · simp only [h104, ite_true]
    have hb := log1mexp_top h104.le (neg_min hx h0)
    obtain ⟨kf, kv⟩ := hK.1 (extF x) yf (by rw [yv]; exact h0)
    rw [yv] at kv
    have hge : 1 / 2 ^ 1000 ≤ |log1mexp (F32.val x)| := by
      rw [abs_of_neg (log1mexp_neg h0)]
      exact (two_pow_le_exp 1000 (by push_cast; linarith only [h104])).trans (log1mexp_ge h0)
    have hu := ulp_rel hge
    rw [abs_of_neg (log1mexp_neg h0)] at hu
    refine ⟨hb, pick_cell_eps (by positivity) (by norm_num) (hax x hx h104 h0) hX hC hp hb
      (neg_fin kf) ?_⟩
    rw [val_neg kf, show -val (K (extF x)) - -log1mexp (F32.val x) =
      -(val (K (extF x)) - log1mexp (F32.val x)) by ring, abs_neg]
    refine kv.trans ?_
    have e : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
    have e2 : (1 : ℝ) / 2 ^ 49 = 8 * (1 / 2 ^ 52) := by norm_num
    rw [e, e2]; linarith only [hu]
  · simp only [h104, ite_false]
    have h1 := log1mexp_104 (not_lt.1 h104)
    exact ⟨h1.le.trans (by norm_num),
      0, const_cell dTiny 0 (by rw [g_zero]; norm_num) (by rw [g_one]; norm_num)
      (by norm_num) (by rw [g_zero]; exact hp) (by rw [g_one]; exact h1)⟩

/-! ## The ends -/

/-- **The ends of `-a`, `a` in the cell of `F`**: `[-2^-149, -0]` above `-2^-149` (the cell and `-F`
lie above it too), and the ends of `-F` otherwise. -/
theorem negEnds_cell (m : IR.Mode) {a : Binary64} {F : ℝ} {n : ℕ} (h : InCell n a F) :
    F32.EnclX (negEnds m (-a)).1 (negEnds m (-a)).2.1 (-F) := by
  obtain ⟨ha, ha1, ha2, hmax, hF1, hF2⟩ := h
  have hg : 0 ≤ F32.g25 n := g25_nonneg n
  have hF0 : 0 < F := by linarith only [hg, hF1]
  have ha0 : 0 < val a := by linarith only [hg, ha1]
  obtain ⟨wf, wv⟩ := of_decodes (w := wM149) (q := -(1 / 2 ^ 149)) (by unfold wM149; decide +kernel)
  have wv' : val (f64w wM149) = -2 ^ (-149 : ℤ) := by rw [wv]; push_cast; norm_num
  have hc : f64w wM149 < -a ↔ val a < 2 ^ (-149 : ℤ) := by
    rw [lt_iff wf (neg_fin ha), wv', val_neg ha, neg_lt_neg_iff]
  unfold negEnds
  by_cases hv : val a < 2 ^ (-149 : ℤ)
  · rw [ite_eq_left (decide_eq_true (hc.2 hv))]
    have hn : n ≤ 1 := by
      by_contra hn
      have := g25_ge2 (n := n) (by omega)
      linarith only [this, ha1, hv]
    have := g25_le2 (n := n + 1) (by omega)
    exact F32.enclX_min_neg (by linarith only [hF0]) (by linarith only [hF2, this])
  · rw [ite_eq_right (by rw [decide_eq_true_eq, hc]; exact hv)]
    have hn : 2 ≤ n := by
      by_contra hn
      have := g25_le2 (n := n + 1) (by omega)
      linarith only [this, ha2, not_lt.1 hv]
    have h149 := g25_ge2 hn
    have ea : |val (-a)| = val a := by rw [val_neg ha, abs_neg, abs_of_pos ha0]
    have eF : |-F| = F := by rw [abs_neg, abs_of_pos hF0]
    exact F32.tail2M_enclX_cell_signed m (neg_fin ha) (n := n)
      (by rw [ea]; exact hmax) (by rw [eF]; linarith only [h149, hF1])
      (by rw [val_neg ha]; constructor <;> intro _ <;> linarith only [ha0, hF0])
      (by rw [ea]; exact ha1) (by rw [ea]; exact ha2) (by rw [eF]; exact hF1) (by rw [eF]; exact hF2)

/-! ## The shell on its cases -/

section
variable {β : Type} {out : Binary64 → β} {c : BitVec 32 → β} {X : List (ℕ × ℕ)}
  {K : Binary64 → Binary64}

theorem lmG_fin {x : Binary32} (hx : F32.Fin32 x) :
    lmG K X out c x = if F32.val x < 0 then
      out (-(lmV K X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)))
      else if F32.val x = 0 then c 0xff800000#32 else c 0x7fc00000#32 := by
  have hb := F32.bits32_lt x
  have h1 := fin_word.1 hx
  obtain ⟨-, -, s3, s4⟩ := F32.val_word_sign x hx
  obtain ⟨yf, yv⟩ := ext_spec hx
  have c0 := lt_const yf d0
  push_cast at c0
  rw [yv] at c0
  have hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 ↔ F32.val x = 0 := by
    constructor
    · intro h; apply s4
      have := congrArg BitVec.toNat h
      rwa [F32.word_abs_toNat _ hb] at this
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [F32.word_abs_toNat _ hb]
      by_contra h2; exact s3 h2 h
  unfold lmG
  simp only [F32.word_abs_toNat _ hb, show (0x7f800000#32).toNat = 0x7f800000 from rfl, h1,
    c0, hz, decide_true, ite_true, decide_eq_true_eq]

theorem lmG_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    lmG K X out c x = c 0x7fc00000#32 := by
  obtain ⟨h1, h2, h3⟩ := nan_word hx
  unfold lmG
  simp only [F32.word_abs_toNat _ (F32.bits32_lt x), show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    h1, decide_false, Bool.false_eq_true, ite_false, ite_self]
  rw [ite_eq_right (by rw [decide_eq_true_eq]; exact fun h => h3 ((word_eq_iff x _ (by norm_num)).1 h))]

theorem lmG_inf : lmG K X out c inf32 = c 0x7fc00000#32 := by
  unfold lmG inf32; simp +decide only [ite_true, ite_false]

theorem lmG_ninf : lmG K X out c ninf32 = c 0x80000000#32 := by
  unfold lmG ninf32; simp +decide only [ite_true, ite_false]
end

/-! ## The promises -/

section
variable {K : Binary64 → Binary64} {X near : List (ℕ × ℕ)}

theorem lm_cr (hK : Spec64 LmDom log1mexp LmEnds64 K 3) (hax : LmCell near)
    (hX : excOK X near = true) (hC : excCover near X = true) :
    Spec32CR LmDom log1mexp LmEnds (lmG K X (rndM .nearest) cF32) := by
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · have hd' : F32.val x < 0 := hd
    rw [lmG_fin hx, ite_eq_left hd']
    obtain ⟨hb, n, af, a1, a2, a3, v1, v2⟩ := lmV_cell hK hax hX hC hx hd'
    set a := lmV K X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)
    have a0 : 0 < val a := (g25_nonneg n).trans_lt a1
    have hn := log1mexp_neg hd'
    have ea : |val (-a)| = val a := by rw [val_neg af, abs_neg, abs_of_pos a0]
    have eF : |log1mexp (F32.val x)| = -log1mexp (F32.val x) := abs_of_neg hn
    exact rn_of_isRound (F32.isRound_of_cell_signed .nearest n (neg_fin af)
      (by rw [val_neg af]; linarith only [a0])
      (by rw [val_neg af]; exact ⟨fun _ => hn, fun _ => by linarith only [a0]⟩)
      (by rw [ea]; exact a3) (by rw [ea]; exact a1) (by rw [ea]; exact a2) (by rw [eF]; exact v1)
      (by rw [eF]; exact v2)) (by rw [eF]; exact hb)
  · rw [lmG_nan hx]; exact nan32
  · rw [lmG_fin hx, ite_eq_right h0.not_gt, ite_eq_right h0.ne']; exact nan32
  · rw [lmG_fin hx, ite_eq_right h0.not_lt, ite_eq_left h0]; rfl
  · rw [lmG_inf]; exact nan32
  · rw [lmG_ninf]; rfl

theorem lm_in (hK : Spec64 LmDom log1mexp LmEnds64 K 3) (hax : LmCell near)
    (hX : excOK X near = true) (hC : excCover near X = true) :
    Spec32In LmDom log1mexp LmEnds (fun x =>
      ((lmG K X (negEnds .nearest) cEnds x).1, (lmG K X (negEnds .nearest) cEnds x).2.1)) := by
  refine ⟨fun x hx hd => ?_, ⟨fun x hx => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_, ?_, ?_⟩,
    ⟨fun x hx => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_, ?_, ?_⟩⟩
  · have hd' : F32.val x < 0 := hd
    dsimp only
    rw [lmG_fin hx, ite_eq_left hd']
    obtain ⟨-, n, hn⟩ := lmV_cell hK hax hX hC hx hd'
    have := negEnds_cell .nearest hn
    rwa [neg_neg] at this
  · dsimp only; rw [lmG_nan hx]; exact nan32
  · dsimp only; rw [lmG_fin hx, ite_eq_right h0.not_gt, ite_eq_right h0.ne']; exact nan32
  · dsimp only; rw [lmG_fin hx, ite_eq_right h0.not_lt, ite_eq_left h0]; rfl
  · dsimp only; rw [lmG_inf]; exact nan32
  · dsimp only; rw [lmG_ninf]; rfl
  · dsimp only; rw [lmG_nan hx]; exact nan32
  · dsimp only; rw [lmG_fin hx, ite_eq_right h0.not_gt, ite_eq_right h0.ne']; exact nan32
  · dsimp only; rw [lmG_fin hx, ite_eq_right h0.not_lt, ite_eq_left h0]; rfl
  · dsimp only; rw [lmG_inf]; exact nan32
  · dsimp only; rw [lmG_ninf]; rfl
end

end Mathri.Special.Exprel
