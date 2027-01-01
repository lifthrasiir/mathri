/-
A faithful ending of a double-double `h + l` in every directed mode that costs no more latency than `h + l`
itself, where `Mathri.F64.fixDD` takes three operations more: `h + (l + N/4)`, `N` one unit of `h` or so, in the
direction against the mode (`nudgeN`). The sum is then on the far side of the value from where the mode rounds,
by less than half a unit, and so rounds to a neighbour of the value (`nudge_faithful` in `Mathri.F64.NudgeOut`).

`N = (h - fma(h, 2^-60, h)) + (h - fma(h, -2^-60, h))`: of the two products one rounds back to `h` and the other to
the neighbour of `h` on the side to which the mode rounds (`nudgeN_spec`).
-/
module

public import Mathri.F64.Directed
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.FastSum
import all Mathri.F64.TinyStep

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics Mathri.IR

set_option exponentiation.threshold 2000

/-- `2^-60` and `-2^-60`. -/
def wNuUp : Nat := 0x3c30000000000000
def wNuDn : Nat := 0xbc30000000000000
/-- `1/4`. -/
def wQuarter : Nat := 0x3fd0000000000000

/-- A unit of `h`, or half of one, away from where the mode rounds. -/
noncomputable def nudgeN (m : Mode) (h : Binary64) : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.sub h (ExecFloat.Binary.fma h (ExecFloat.Binary.ofNatBits wNuUp) h m) m)
    (ExecFloat.Binary.sub h (ExecFloat.Binary.fma h (ExecFloat.Binary.ofNatBits wNuDn) h m) m) m

/-- `h + l`, faithful. -/
noncomputable def nudgeDD (m : Mode) (h l : Binary64) : Binary64 :=
  ExecFloat.Binary.add h
    (ExecFloat.Binary.fma (nudgeN m h) (ExecFloat.Binary.ofNatBits wQuarter) l m) m

section
variable {Γ : List Ty}

/-- `nudgeN`, on `[h, …]`. -/
def nudgeNIR : Exp (.f64 :: Γ) .f64 :=
  .add64 (.sub64 (v# 0) (.fma64 (v# 0) (.f64 wNuUp) (v# 0)))
    (.sub64 (v# 0) (.fma64 (v# 0) (.f64 wNuDn) (v# 0)))

theorem nudgeNIR_evalM (m : Mode) (pool : Nat → Binary32) (h : Binary64) (ρ : Env Γ) :
    nudgeNIR.evalM m pool (.cons h ρ) = nudgeN m h := rfl

/-- `nudgeDD`, on `[l, h, …]`. -/
def nudgeDDIR : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "h + l, moved by a quarter of a unit or so against the direction in which the mode rounds:\n\
      within an ulp of the result in every directed mode.") <|
    .let_ "h1" (v# 1)
    (.let_ "N" nudgeNIR (.add64 (v# 3) (.fma64 (v# 0) (.f64 wQuarter) (v# 2))))

theorem nudgeDDIR_evalM (m : Mode) (pool : Nat → Binary32) (h l : Binary64) (ρ : Env Γ) :
    nudgeDDIR.evalM m pool (.cons l (.cons h ρ)) = nudgeDD m h l := rfl

end

/-! ## On the grid -/

private theorem sterbenz_onGrid {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h1 : u ≤ 2 * v) (h2 : v ≤ 2 * u) :
    OnGrid (u - v) := by
  have := onGrid_roundAtM .nearest (u - v)
  rwa [show Model.roundAt fmt (u - v) .nearest = u - v from sterbenz hu hv h1 h2] at this

/-- Rounding down a little above a grid point gives it back. -/
private theorem stay {g x : ℝ} (hg : OnGrid g) (h0 : g ≠ 0) (h1 : g ≤ x) (h2 : x < g + |g| / 2 ^ 53) :
    Model.roundAt fmt x .down = g := by
  have p := (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) x).2.1
  change Model.roundAt fmt x .down ≤ x at p
  have q := Model.roundAt_mono fmt h1 .down
  rw [roundAtM_of_onGrid .down hg] at q
  by_contra hne
  have d := grid_dist hg (onGrid_roundAtM .down x) h0 hne
  rw [abs_of_nonneg (show 0 ≤ Model.roundAt fmt x .down - g by linarith only [q])] at d
  linarith only [d, p, h2]

/-- Rounding down a little below a grid point gives the one before. -/
private theorem step {g x : ℝ} (hg : OnGrid g) (h0 : 2 ^ (-900 : ℤ) ≤ |g|) (h1 : g - |g| / 2 ^ 58 ≤ x)
    (h2 : x < g) : |g| / 2 ^ 53 ≤ g - Model.roundAt fmt x .down ∧
      g - Model.roundAt fmt x .down ≤ |g| * (1 / 2 ^ 52 + 1 / 2 ^ 57) := by
  have hp := two_zpow_pos (-900)
  have h0' : 0 < |g| := hp.trans_le h0
  have p := (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) x).2.1
  change Model.roundAt fmt x .down ≤ x at p
  have hne : Model.roundAt fmt x .down ≠ g := fun h => by rw [h] at p; linarith only [p, h2]
  have d := grid_dist hg (onGrid_roundAtM .down x) (abs_pos.1 h0') hne
  rw [abs_sub_comm, abs_of_pos (show 0 < g - Model.roundAt fmt x .down by linarith only [p, h2])] at d
  refine ⟨d, ?_⟩
  have e := (abs_le.1 (roundAtM_err .down x)).1
  have ax : |x| ≤ |g| * (1 + 1 / 2 ^ 58) := by
    have : |x - g| ≤ |g| / 2 ^ 58 := by rw [abs_le]; constructor <;> linarith only [h1, h2, h0']
    have := abs_le_of_sub this
    linarith only [this]
  have hη : 2 * η ≤ |g| / 2 ^ 70 := by
    have : 2 * η ≤ 2 ^ (-900 : ℤ) / 2 ^ 70 := by unfold η; norm_num
    exact this.trans (div_le_div_of_nonneg_right h0 (by norm_num))
  rw [u_eq] at e
  linarith only [e, ax, hη, h1, h0']

/-- The two values of `nudgeN` in round-down. -/
private theorem down_two {g : ℝ} (hg : OnGrid g) (h0 : 2 ^ (-900 : ℤ) ≤ |g|) :
    ∃ N : ℝ, |g| / 2 ^ 53 ≤ N ∧ N ≤ |g| * (1 / 2 ^ 52 + 1 / 2 ^ 57) ∧
      ((g - Model.roundAt fmt (g * (1 / 2 ^ 60) + g) .down = 0 ∧
          g - Model.roundAt fmt (g * -(1 / 2 ^ 60) + g) .down = N) ∨
        (g - Model.roundAt fmt (g * (1 / 2 ^ 60) + g) .down = N ∧
          g - Model.roundAt fmt (g * -(1 / 2 ^ 60) + g) .down = 0)) := by
  have hg0 : 0 < |g| := (two_zpow_pos _).trans_le h0
  rcases lt_or_gt_of_ne (abs_pos.1 hg0) with h | h
  · rw [abs_of_neg h] at hg0
    have a := step (x := g * (1 / 2 ^ 60) + g) hg h0 (by rw [abs_of_neg h]; linarith only [hg0])
      (by linarith only [hg0])
    have b := stay (x := g * -(1 / 2 ^ 60) + g) hg h.ne (by linarith only [hg0])
      (by rw [abs_of_neg h]; linarith only [hg0])
    exact ⟨_, a.1, a.2, .inr ⟨rfl, by rw [b, sub_self]⟩⟩
  · rw [abs_of_pos h] at hg0
    have a := step (x := g * -(1 / 2 ^ 60) + g) hg h0 (by rw [abs_of_pos h]; linarith only [hg0])
      (by linarith only [hg0])
    have b := stay (x := g * (1 / 2 ^ 60) + g) hg h.ne' (by linarith only [hg0])
      (by rw [abs_of_pos h]; linarith only [hg0])
    exact ⟨_, a.1, a.2, .inl ⟨by rw [b, sub_self], rfl⟩⟩

/-- The direction of the nudge: up in round-down, down in round-up, away from zero in round-toward-zero. -/
noncomputable def nudgeDir (m : Mode) (h : ℝ) : ℝ :=
  match m with
  | .down => 1
  | .up => -1
  | _ => if 0 ≤ h then 1 else -1

private theorem up_neg (x : ℝ) : Model.roundAt fmt x .up = -Model.roundAt fmt (-x) .down := by
  have := Model.roundAt_neg fmt (-x) .up
  rw [neg_neg] at this
  exact this

private theorem dir_two {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {g : ℝ} (hg : OnGrid g)
    (h0 : 2 ^ (-900 : ℤ) ≤ |g|) :
    ∃ N : ℝ, |g| / 2 ^ 53 ≤ nudgeDir m g * N ∧ nudgeDir m g * N ≤ |g| * (1 / 2 ^ 52 + 1 / 2 ^ 57) ∧
      ((g - Model.roundAt fmt (g * (1 / 2 ^ 60) + g) m = 0 ∧
          g - Model.roundAt fmt (g * -(1 / 2 ^ 60) + g) m = N) ∨
        (g - Model.roundAt fmt (g * (1 / 2 ^ 60) + g) m = N ∧
          g - Model.roundAt fmt (g * -(1 / 2 ^ 60) + g) m = 0)) := by
  have dn := down_two hg h0
  have up : ∃ N : ℝ, |g| / 2 ^ 53 ≤ -1 * N ∧ -1 * N ≤ |g| * (1 / 2 ^ 52 + 1 / 2 ^ 57) ∧
      ((g - Model.roundAt fmt (g * (1 / 2 ^ 60) + g) .up = 0 ∧
          g - Model.roundAt fmt (g * -(1 / 2 ^ 60) + g) .up = N) ∨
        (g - Model.roundAt fmt (g * (1 / 2 ^ 60) + g) .up = N ∧
          g - Model.roundAt fmt (g * -(1 / 2 ^ 60) + g) .up = 0)) := by
    obtain ⟨N, a, b, c⟩ := down_two (onGrid_neg hg) (by rwa [abs_neg])
    rw [abs_neg] at a b
    refine ⟨-N, by linarith only [a], by linarith only [b], ?_⟩
    rw [up_neg, up_neg, show -(g * (1 / 2 ^ 60) + g) = -g * (1 / 2 ^ 60) + -g by ring,
      show -(g * -(1 / 2 ^ 60) + g) = -g * -(1 / 2 ^ 60) + -g by ring]
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact .inl ⟨by linarith only [c1], by linarith only [c2]⟩
    · exact .inr ⟨by linarith only [c1], by linarith only [c2]⟩
  have hg0 : 0 < |g| := (two_zpow_pos _).trans_le h0
  rcases hm with rfl | rfl | rfl
  · obtain ⟨N, a, b, c⟩ := dn
    exact ⟨N, by unfold nudgeDir; rwa [one_mul], by unfold nudgeDir; rwa [one_mul], c⟩
  · exact up
  · unfold nudgeDir
    dsimp only
    rcases lt_or_gt_of_ne (abs_pos.1 hg0) with h | h
    · rw [ite_eq_right (not_le.2 h), rz_up (by linarith only [h]), rz_up (by linarith only [h])]
      exact up
    · rw [ite_eq_left h.le, rz_down (by linarith only [h]), rz_down (by linarith only [h])]
      obtain ⟨N, a, b, c⟩ := dn
      exact ⟨N, by rwa [one_mul], by rwa [one_mul], c⟩

/-- **The nudge**: a unit of `h` or half of one, in the direction `nudgeDir`. -/
theorem nudgeN_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h : Binary64} (fh : Fin64 h)
    (h0 : 2 ^ (-900 : ℤ) ≤ |val h|) (h1 : |val h| ≤ 2 ^ (900 : ℤ)) :
    Fin64 (nudgeN m h) ∧ |val h| / 2 ^ 53 ≤ nudgeDir m (val h) * val (nudgeN m h) ∧
      nudgeDir m (val h) * val (nudgeN m h) ≤ |val h| * (1 / 2 ^ 52 + 1 / 2 ^ 57) := by
  obtain ⟨fu, vu⟩ : Fin64 (ExecFloat.Binary.ofNatBits wNuUp : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wNuUp : Binary64) = 1 / 2 ^ 60 := by
    have := of_decodes (w := wNuUp) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
  obtain ⟨fd, vd⟩ : Fin64 (ExecFloat.Binary.ofNatBits wNuDn : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wNuDn : Binary64) = -(1 / 2 ^ 60) := by
    have := of_decodes (w := wNuDn) (q := -(1 / 2 ^ 60)) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
  have hp := two_zpow_pos (-900)
  have hh : 0 < |val h| := hp.trans_le h0
  have big : 4 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have sz : ∀ c : ℝ, |c| ≤ 1 → |val h * c + val h| ≤ 2 ^ (1023 : ℤ) := by
    intro c hc
    have a := abs_add_le (val h * c) (val h)
    rw [abs_mul] at a
    have b := mul_le_mul_of_nonneg_left hc hh.le
    generalize (2 : ℝ) ^ (900 : ℤ) = T at *
    generalize (2 : ℝ) ^ (1023 : ℤ) = V at *
    linarith only [a, b, h1, big, hh]
  obtain ⟨f1, v1⟩ := fmaM_val m fh fu fh (sz _ (by rw [vu]; norm_num))
  obtain ⟨f2, v2⟩ := fmaM_val m fh fd fh (sz _ (by rw [vd]; norm_num))
  rw [vu] at v1
  rw [vd] at v2
  obtain ⟨N, n1, n2, n3⟩ := dir_two hm (onGrid_val fh) h0
  rw [← v1, ← v2] at n3
  unfold nudgeN
  generalize ExecFloat.Binary.fma h (ExecFloat.Binary.ofNatBits wNuUp) h m = U at *
  generalize ExecFloat.Binary.fma h (ExecFloat.Binary.ofNatBits wNuDn) h m = D at *
  have aN : |N| ≤ |val h| / 2 := by
    have : |nudgeDir m (val h)| = 1 := by unfold nudgeDir; split <;> [simp; simp; (split_ifs <;> simp)]
    have e : |N| = |nudgeDir m (val h) * N| := by rw [abs_mul, this, one_mul]
    rw [e, abs_le]
    constructor <;> linarith only [n1, n2, hh]
  have szN : |N| ≤ 2 ^ (1023 : ℤ) := by
    generalize (2 : ℝ) ^ (900 : ℤ) = T at *
    generalize (2 : ℝ) ^ (1023 : ℤ) = V at *
    linarith only [aN, h1, big, hh]
  have near : ∀ x : Binary64, Fin64 x → |val h - val x| ≤ |val h| / 2 → OnGrid (val h - val x) := by
    intro x fx hx
    have k := abs_le.1 hx
    rcases le_total 0 (val h) with hs | hs
    · rw [abs_of_nonneg hs] at k
      exact sterbenz_onGrid (onGrid_val fh) (onGrid_val fx) (by linarith only [k.1, k.2, hs]) (by linarith only [k.1, k.2, hs])
    · rw [abs_of_nonpos hs] at k
      have := sterbenz_onGrid (onGrid_neg (onGrid_val fh)) (onGrid_neg (onGrid_val fx)) (by linarith only [k.1, k.2, hs]) (by linarith only [k.1, k.2, hs])
      have := onGrid_neg this
      rwa [show -(-val h - -val x) = val h - val x by ring] at this
  have sub : ∀ x : Binary64, Fin64 x → ∀ w, val h - val x = w → (w = 0 ∨ w = N) →
      Fin64 (ExecFloat.Binary.sub h x m) ∧ val (ExecFloat.Binary.sub h x m) = w := by
    intro x fx w hw hc
    have hw2 : |w| ≤ |val h| / 2 := by
      rcases hc with rfl | rfl
      · rw [abs_zero]; linarith only [hh]
      · exact aN
    have := subM_exact m fh fx (by
      rw [hw]
      rcases hc with rfl | rfl
      · rw [abs_zero]; positivity
      · exact szN) (near x fx (by rwa [hw]))
    exact ⟨this.1, this.2.trans hw⟩
  have gN : OnGrid N := by
    rcases n3 with ⟨-, h⟩ | ⟨h, -⟩
    · have := near D f2 (by rwa [h]); rwa [h] at this
    · have := near U f1 (by rwa [h]); rwa [h] at this
  have fin : ∀ {a b : Binary64}, Fin64 a → Fin64 b → val a + val b = N →
      Fin64 (ExecFloat.Binary.add a b m) ∧ val (ExecFloat.Binary.add a b m) = N := by
    intro a b fa fb hab
    have := addM_exact m fa fb (by rwa [hab]) (by rwa [hab])
    exact ⟨this.1, this.2.trans hab⟩
  rcases n3 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨g1, w1⟩ := sub U f1 _ e1 (.inl rfl)
    obtain ⟨g2, w2⟩ := sub D f2 _ e2 (.inr rfl)
    obtain ⟨g, w⟩ := fin g1 g2 (by rw [w1, w2, zero_add])
    exact ⟨g, by rw [w]; exact n1, by rw [w]; exact n2⟩
  · obtain ⟨g1, w1⟩ := sub U f1 _ e1 (.inr rfl)
    obtain ⟨g2, w2⟩ := sub D f2 _ e2 (.inl rfl)
    obtain ⟨g, w⟩ := fin g1 g2 (by rw [w1, w2, add_zero])
    exact ⟨g, by rw [w]; exact n1, by rw [w]; exact n2⟩

end Mathri.F64
