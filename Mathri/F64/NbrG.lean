/-
The neighbour test (`Mathri.F64.Nbr`, `Mathri.F64.NbrS`) for a kernel value `a + b` whose error is
not proportional to it: its bound `g`, a binary64 computed with the value, narrows `w`,

    w = RN(half a unit of s - g);  lo = a + (b - w);  hi = a + (b + w)

so that the test rejects only what the error of this input requires (`nbr_abg`), where a constant
share of the unit (`nbr_ab`) would take the largest one. `nbrABGIR` is the program.
-/
module

public import Mathri.F64.NbrIR
public import Mathri.F64.NbrS
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `53·2^52 + 4`: `w` before `g` is taken off, half a unit but for four units in its last place. -/
def wNbrG : BitVec 64 := 0x0350000000000004#64

/-- The half width: half a unit of `s`'s binade, less `g`. -/
def nbrW (s g : Binary64) : Binary64 := nbrHalf wNbrG s - g

/-- The ends of `a + b`, `w` from the binade of `s` and the error bound `g`. -/
def nbrABG (s a b g : Binary64) : Binary64 × Binary64 :=
  (a + (b - nbrW s g), a + (b + nbrW s g))

/-- `w = 2^i·(1 - δ)` with `δ·2^i > g`. -/
private theorem nbrW_spec {s g : Binary64} (fs : Fin64 s) (fg : Fin64 g)
    (hs1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val s|) (hs2 : |val s| ≤ 2 ^ (1002 : ℤ)) (hg0 : 0 ≤ val g)
    (hg1 : val g ≤ |val s| / 2 ^ 57 * (7 / 4)) :
    Fin64 (nbrW s g) ∧ ∃ (i : ℤ) (δ : ℝ), val (nbrW s g) = 2 ^ i * (1 - δ) ∧ δ ≤ 1 / 4 ∧
      val g < δ * 2 ^ i ∧ 2 ^ i * 2 ^ 53 ≤ |val s| := by
  obtain ⟨f0, i, v0, i1, i2⟩ :=
    nbrHalf_spec (K := wNbrG) (D := 4) (by decide) (by norm_num) (by norm_num) fs hs1
  have hi := two_zpow_pos i
  have hη : η ≤ 2 ^ i / 2 ^ 100 := by
    have h1 : η = 2 ^ (-900 : ℤ) / 2 ^ 175 := by unfold η; norm_num
    rw [h1]
    refine (div_le_div_of_nonneg_right (hs1.trans i2.le) (by norm_num)).trans ?_
    norm_num; linarith only [hi]
  have hb : (2 : ℝ) ^ (1002 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1002 + 21 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have hz : |val (nbrHalf wNbrG s) - val g| ≤ 2 ^ i := by
    rw [v0, abs_le]; norm_num at hg1 i2 ⊢; constructor <;> linarith only [hg0, hg1, i2, hi]
  have fw : Fin64 (nbrHalf wNbrG s - g) := sub_fin f0 fg
    (hz.trans (by norm_num at i1 hb ⊢; linarith only [i1, hi, hs2, hb]))
  have ew := roundAt_err (val (nbrHalf wNbrG s) - val g)
  rw [← sub_val fw, u_val] at ew
  unfold nbrW
  set w := val (nbrHalf wNbrG s - g)
  have ew' : |w - (val (nbrHalf wNbrG s) - val g)| ≤ 2 ^ i * (2 / 2 ^ 53) := by
    norm_num at ew hη ⊢; linarith only [ew, hη, hz, hi]
  obtain ⟨e1, e2⟩ := abs_le.1 ew'
  rw [v0] at e1 e2
  have hc : (1 - w / 2 ^ i) * 2 ^ i = 2 ^ i - w := by field_simp
  refine ⟨fw, i, 1 - w / 2 ^ i, by field_simp; ring, ?_, ?_, i1⟩
  · refine le_of_mul_le_mul_right ?_ hi
    rw [hc]; norm_num at e1 hg1 i2 ⊢; linarith only [e1, hg1, i2, hi]
  · rw [hc]; norm_num at e2 ⊢; linarith only [e2, hi]

private theorem nbr_abg' {s a b g : Binary64} {Y e κ : ℝ} (fs : Fin64 s) (fa : Fin64 a) (fb : Fin64 b)
    (fg : Fin64 g) (hs1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val s|) (hsa : |val s| ≤ 2 * |val a|)
    (ha2 : |val a| ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2) (hq : |val b| ≤ κ * |val a|)
    (hg1 : val g ≤ |val s| / 2 ^ 57 * (7 / 4)) (hV : |val a + val b - Y| ≤ e)
    (he : e + (κ / 2 ^ 53 + 1 / 2 ^ 100) * |val a| ≤ val g)
    (h : nbrOKS (nbrABG s a b g).1 (nbrABG s a b g).2) :
    EnclX (nbrABG s a b g).1 (nbrABG s a b g).2 Y := by
  have hs0 : 0 < |val s| := (two_zpow_pos _).trans_le hs1
  have ha0 : 0 < |val a| := by linarith only [hs0, hsa]
  have hκ0 : 0 ≤ κ := by
    by_contra hc
    exact absurd (abs_nonneg (val b)) (not_le.2 (hq.trans_lt (mul_neg_of_neg_of_pos (not_le.1 hc) ha0)))
  have hρ0 : 0 ≤ (κ / 2 ^ 53 + 1 / 2 ^ 100) * |val a| := by positivity
  have he0 := (abs_nonneg _).trans hV
  have h2' : (2 : ℝ) ^ (1002 : ℤ) = 2 * 2 ^ (1001 : ℤ) := by
    rw [show (1002 : ℤ) = 1001 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  obtain ⟨fw, i, δ, vw, hδ, hgδ, i1⟩ := nbrW_spec fs fg hs1 (by linarith only [h2', hsa, ha2])
    (by linarith only [he, he0, hρ0]) hg1
  have hi := two_zpow_pos i
  have hδ0 : 0 ≤ δ := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hi
    linarith only [this, hgδ, he, he0, hρ0]
  set w := val (nbrW s g)
  have hw0 : 0 ≤ w := by rw [vw]; exact mul_nonneg hi.le (by linarith only [hδ])
  have hwa : w ≤ |val a| / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hδ0] : 1 - δ ≤ 1) hi.le
    rw [← vw] at this
    norm_num at i1 ⊢; linarith only [this, i1, hsa]
  have hwb : |w| ≤ |val a| / 2 ^ 52 := by rw [abs_of_nonneg hw0]; exact hwa
  have hκa := mul_le_mul_of_nonneg_right hκ ha0.le
  have hb : (2 : ℝ) ^ (1001 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1001 + 22 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have hη : η ≤ |val a| / 2 ^ 170 := by
    have h1 : η = 2 ^ (-900 : ℤ) / 2 ^ 175 := by unfold η; norm_num
    rw [h1]
    refine (div_le_div_of_nonneg_right (hs1.trans hsa) (by norm_num)).trans ?_
    norm_num; linarith only [ha0]
  have h1 := (abs_sub (val b) w).trans (add_le_add hq hwb)
  have h2 := (abs_add_le (val b) w).trans (add_le_add hq hwb)
  have f1 : Fin64 (b - nbrW s g) := sub_fin fb fw
    (h1.trans (by norm_num at hb ⊢; linarith only [hκa, ha0, ha2, hb]))
  have f2 : Fin64 (b + nbrW s g) := add_fin fb fw
    (h2.trans (by norm_num at hb ⊢; linarith only [hκa, ha0, ha2, hb]))
  have rnd : ∀ z : ℝ, |z| ≤ κ * |val a| + |val a| / 2 ^ 52 →
      |Model.roundAt fmt z - z| ≤ (κ / 2 ^ 53 + 1 / 2 ^ 100) * |val a| := by
    intro z hz
    have e := roundAt_err z
    rw [u_val] at e
    norm_num at e hz hη ⊢; linarith only [e, hz, hη, ha0]
  have ef := rnd _ h1
  have eg := rnd _ h2
  rw [← sub_val f1] at ef
  rw [← add_val f2] at eg
  have hρ1 : (κ / 2 ^ 53 + 1 / 2 ^ 100) * |val a| ≤ |val a| / 2 ^ 50 := by
    norm_num at hκa ⊢; linarith only [hκa, ha0]
  unfold nbrABG at h ⊢
  dsimp only at h ⊢
  set f := b - nbrW s g
  set k := b + nbrW s g
  have small : ∀ z r : ℝ, |z| ≤ κ * |val a| + |val a| / 2 ^ 52 → |r - z| ≤ |val a| / 2 ^ 50 →
      |r| ≤ 6 / 10 * |val a| := by
    intro z r hz hr
    have := abs_sub_abs_le_abs_sub r z
    norm_num at hz hr ⊢; linarith only [this, hz, hr, hκa, ha0]
  have hf3 := small _ _ h1 (ef.trans hρ1)
  have hk3 := small _ _ h2 (eg.trans hρ1)
  have fl : Fin64 (a + f) := add_fin fa f1
    ((abs_add_le _ _).trans (by linarith only [hf3, ha2, hb, ha0]))
  have fh : Fin64 (a + k) := add_fin fa f2
    ((abs_add_le _ _).trans (by linarith only [hk3, ha2, hb, ha0]))
  refine (nbrS_core (V := val a + val b) (w := w) (δ := δ) (i := i) fl fh ?_ h (add_val fl)
    (add_val fh) ?_ ?_ vw hδ hV (lt_of_le_of_lt he hgδ)).1
  · have e1 := roundAt_err (val a + val f)
    rw [← add_val fl, u_val] at e1
    have e2 : 4 / 10 * |val a| ≤ |val a + val f| := by
      have := abs_sub_abs_le_abs_sub (val a) (-val f)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, hf3]
    have e3 : |val a + val f| ≤ 2 * |val a| :=
      (abs_add_le _ _).trans (by linarith only [hf3, ha0])
    have e4 := abs_sub_abs_le_abs_sub (val a + val f) (val (a + f))
    rw [abs_sub_comm] at e4
    have e5 : (2 : ℝ) ^ (-1022 : ℤ) * 100 ≤ 2 ^ (-900 : ℤ) := by
      rw [show (-900 : ℤ) = -1022 + 122 by norm_num, zpow_add₀ (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left (by norm_num : (100 : ℝ) ≤ 2 ^ (122 : ℤ))
        (two_zpow_pos (-1022)).le]
    norm_num at e1 hη ⊢; norm_num at e5 hs1
    linarith only [e1, e2, e3, e4, e5, hη, hs1, hsa, ha0]
  · rw [show val a + val f - (val a + val b - w) = val f - (val b - w) by ring]; exact ef
  · rw [show val a + val k - (val a + val b + w) = val k - (val b + w) by ring]; exact eg

/-- **The ends of `a + b` with an error bound**: strict when they pass the neighbour test, for
`a + b` within `e` of `Y` and `g` at least `e` and the roundings of `b ± w`, `|b| ≤ B`. -/
theorem nbr_abg {s a b g : Binary64} {Y e B : ℝ} (fs : Fin64 s) (fa : Fin64 a) (fb : Fin64 b)
    (fg : Fin64 g) (hs1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val s|) (hsa : |val s| ≤ 2 * |val a|)
    (ha2 : |val a| ≤ 2 ^ (1001 : ℤ)) (hB : |val b| ≤ B) (hBa : B ≤ |val a| / 2)
    (hg1 : val g ≤ |val s| / 2 ^ 57 * (7 / 4)) (hV : |val a + val b - Y| ≤ e)
    (he : e + (B / 2 ^ 53 + |val a| / 2 ^ 100) ≤ val g)
    (h : nbrOKS (nbrABG s a b g).1 (nbrABG s a b g).2) :
    EnclX (nbrABG s a b g).1 (nbrABG s a b g).2 Y := by
  have ha0 : 0 < |val a| := by
    have := (two_zpow_pos (-900)).trans_le hs1
    linarith only [this, hsa]
  have h1 : B / |val a| * |val a| = B := by field_simp
  refine nbr_abg' (κ := B / |val a|) fs fa fb fg hs1 hsa ha2 ?_ (by rw [h1]; exact hB) hg1 hV ?_ h
  · rw [div_le_iff₀ ha0]; linarith only [hBa]
  · have : (B / |val a| / 2 ^ 53 + 1 / 2 ^ 100) * |val a| = B / 2 ^ 53 + |val a| / 2 ^ 100 := by
      field_simp
    rw [this]; exact he

/-- The ends of `a + b` with the error bound `g`, `slow` in the context `[hi, lo, w, …]`. -/
def nbrABGIR {Γ : List Ty} (s a b g : Var Γ .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "w" (.sub64 (nbrHalfIR wNbrG (.var s)) (.var g))
  (.let_ "lo" (.add64 (.var a.succ) (.sub64 (.var b.succ) (v# 0)))
  (.let_ "hi" (.add64 (.var a.succ.succ) (.add64 (.var b.succ.succ) (v# 1)))
    (nbrEndSIR slow)))

theorem nbrABGIR_eval {Γ : List Ty} (s a b g : Var Γ .f64)
    {slow : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])} (ρ : Env Γ)
    {z : Binary64 × Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c ρ))) = (z.1, z.2, ())) :
    (nbrABGIR s a b g slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((nbrSelS (nbrABG (ρ.get s) (ρ.get a) (ρ.get b) (ρ.get g)) z).1,
        (nbrSelS (nbrABG (ρ.get s) (ρ.get a) (ρ.get b) (ρ.get g)) z).2, ()) := by
  simp only [nbrABGIR, nbrHalfIR, nbrEndSIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSelS nbrABG nbrOKS nbrW nbrHalf
  dsimp only
  split_ifs <;> rfl

end Mathri.F64
