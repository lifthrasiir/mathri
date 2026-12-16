/-
The branches of `Mathri.Atan.F32.P1.Fn` from the checked pieces (`Mathri.Atan.F32.P1.Br`): the
bounds of their inputs hold (`EnvOK`), so the result is within 2 ulp of any `F` within `A` of the
ideal sum (`lo_core`, the branches on `u = a` or `q`); above `1/2` (`hi_core`), `w = (1 - a)/2` is
exact and `u = RN(√w)` lies in the piece's `[ulo, uhi]`, within `rb uhi` of `√w`, and the result is
within 2 ulp of any `F` within `r` of `C + D + k·arcsin √w` (`A` holds the polynomial's error and
the rounding of `u`, through `|P| ≤ 1/5`).
-/
module

public import Mathri.Atan.F32.P1.Fn
public import Mathri.Atan.F32.P1.Approx

@[expose] public section

namespace Mathri.Atan.P1

open Mathri.F32 Mathri.Atan Mathri.Atan.F32.P1.Data FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sinh (hb)

set_option exponentiation.threshold 2000

/-- The inputs `[u, w, k, C, D]`. -/
def env5 {α : Type} (u w k C D : α) : ℕ → α
  | 0 => u
  | 1 => w
  | 2 => k
  | 3 => C
  | _ => D

theorem Cst.ab_ok {c : Cst} (h : c.ok = true) : c.ab.ok (d32 c.w) (c.q : ℝ) := by
  simp only [Cst.ok, Bool.and_eq_true] at h
  obtain ⟨f, v⟩ := F32.of_decodes h.1
  refine ⟨f, by simp [Cst.ab], by simp [Cst.ab], by simp [Cst.ab, v], fun g hg => ?_⟩
  simp only [Cst.ab, Option.some.injEq] at hg
  subst hg; rw [v]; exact of_isMul h.2

theorem grid149 {x : Binary32} (hx : Fin32 x) : ∃ n : ℤ, val x = n * 2 ^ (-149 : ℤ) := by
  obtain ⟨m, e, h, -, he⟩ := onGrid_val hx
  refine ⟨m * 2 ^ (e + 149).toNat, ?_⟩
  rw [h]; push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
  ring_nf

theorem gOf_ok {x : Binary32} (hx : Fin32 x) {lo : ℚ} (hlo : (lo : ℝ) ≤ |val x|) :
    ∃ n : ℤ, val x = n * 2 ^ (gOf lo) := by
  unfold gOf
  split_ifs with h
  · set E := lowE 4 (max (lg lo - 2) (-160)) lo
    have hE : (2 : ℝ) ^ E ≤ |val x| := by
      rw [← p2_eq]; exact le_trans (by exact_mod_cast h) hlo
    rcases le_total (E - 23) (-149) with hle | hle
    · rw [max_eq_right hle]; exact grid149 hx
    · rw [max_eq_left hle]; exact exists_int_of_le (onGrid_val hx) E hE
  · exact grid149 hx

theorem onG_ok {x : ℚ} (h : onG x = true) : OnGrid (x : ℝ) := by
  unfold onG at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨hm, hl⟩, hg⟩
  · subst h; exact ⟨0, 0, by simp, by norm_num, by norm_num⟩
  · obtain ⟨n, hn⟩ := of_isMul hm
    refine ⟨n, gOf x, hn, ?_, hg⟩
    have hl' : |(x : ℝ)| < 2 ^ (gOf x + 24) := by rw [← p2_eq]; exact_mod_cast hl
    have hp : (0 : ℝ) < 2 ^ gOf x := zpow_pos (by norm_num) _
    rw [hn, abs_mul, abs_of_pos hp, zpow_add₀ (by norm_num)] at hl'
    have h3 : |(n : ℝ)| < 2 ^ (24 : ℤ) := lt_of_mul_lt_mul_right (by linarith only [hl']) hp.le
    have h4 : |(n : ℝ)| < 2 ^ 24 := by simpa using h3
    exact_mod_cast h4

theorem zero_ok : (⟨0, 0, 0, none⟩ : Ab).ok (d32 wZero32) 0 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := wZero32) (q := 0) (by decide +kernel)
  exact ⟨f, by simp, by simp, by simp [v], fun _ h => by simp at h⟩

/-! ## The conditions of a piece -/

theorem Kind.pOK_c {k : Kind} {p : Piece} (h : k.pOK p = true) :
    k.kcd.1.ok = true ∧ k.kcd.2.1.ok = true ∧ k.kcd.2.2.ok = true ∧ (0 : ℚ) ≤ p.lo := by
  unfold Kind.pOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.1.1.1.1.1⟩

theorem Kind.pOK_hi {k : Kind} {p : Piece} (hk : k.hi = true) (h : k.pOK p = true) :
    (1 / 2 : ℚ) ≤ p.lo ∧ p.hi ≤ 1 ∧ 0 ≤ p.ulo ∧ p.ulo * p.ulo ≤ (1 - p.hi) / 2 ∧
      (1 - p.lo) / 2 ≤ p.uhi * p.uhi ∧ onG p.ulo = true ∧ onG p.uhi = true ∧ p.uhi ≤ 1 ∧
      p.ulo ≤ p.uhi := by
  unfold Kind.pOK at h
  simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## The branches on `a` or `q` -/

/-- The constants of a branch. -/
abbrev Kind.kF (k : Kind) : Binary32 := d32 k.kcd.1.w
abbrev Kind.cF (k : Kind) : Binary32 := d32 k.kcd.2.1.w
abbrev Kind.dF (k : Kind) : Binary32 := d32 k.kcd.2.2.w

/-- **A branch on `u = a`** (`asin`, `acos` below `1/2`, `atan`): within 2 ulp of any `F` within
`A` of the ideal sum on the piece of `a`. -/
theorem lo_core {k : Kind} {ps : List Piece} (hk : k.hi = false) (hδ : k.dom.2.2 = 0)
    (h : k.allOK ps = true) {a : Binary32} (fa : Fin32 a) (hL : (k.dom.1 : ℝ) ≤ val a)
    (hH : val a ≤ k.dom.2.1) {F : ℝ}
    (hF : ∀ p : Piece, (p.lo : ℝ) ≤ val a → val a ≤ p.hi →
      |F - (cT.evR (env5 (val a) 0 (k.kcd.1.q : ℝ) k.kcd.2.1.q k.kcd.2.2.q) +
        k.d.evR (env5 (val a) 0 (k.kcd.1.q : ℝ) k.kcd.2.1.q k.kcd.2.2.q))| ≤ (k.A p : ℝ)) :
    Fin32 (cT.evF (env5 a (d32 wZero32) k.kF k.cF k.dF) +
      k.d.evF (env5 a (d32 wZero32) k.kF k.cF k.dF)) ∧
      |val (cT.evF (env5 a (d32 wZero32) k.kF k.cF k.dF) +
        k.d.evF (env5 a (d32 wZero32) k.kF k.cF k.dF)) - F| ≤ 2 ^ (1 : ℤ) * ulp F := by
  obtain ⟨p, -, hok, hp1, hp2⟩ := Kind.piece h hL hH (Or.inl hδ)
  obtain ⟨c1, c2, c3, hlo0⟩ := Kind.pOK_c (Kind.pOK_of hok)
  refine kindOK_sound hok ?_ (hF p hp1 hp2)
  intro i A hA
  simp only [Kind.Γ, hk, Bool.false_eq_true, ↓reduceIte] at hA
  match i, hA with
  | 0, hA =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hA; subst hA
    refine ⟨fa, hp1, hp2, by simp [env5], fun g hg => ?_⟩
    simp only [Option.some.injEq] at hg; subst hg
    exact gOf_ok fa (hp1.trans (le_abs_self _))
  | 1, hA => simp at hA; subst hA; exact zero_ok
  | 2, hA => simp at hA; subst hA; exact Cst.ab_ok c1
  | 3, hA => simp at hA; subst hA; exact Cst.ab_ok c2
  | 4, hA => simp at hA; subst hA; exact Cst.ab_ok c3
  | n + 5, hA => simp at hA

/-! ## The branches above `1/2` -/

/-- `w = (1 - a)·0.5` is exact for `1/2 ≤ a ≤ 1`, a multiple of `2^-25`. -/
theorem w_exact {a : Binary32} (fa : Fin32 a) (h0 : (1 / 2 : ℝ) ≤ val a) (h1 : val a ≤ 1) :
    Fin32 ((d32 wOne32 - a) * d32 wHalf32) ∧
      val ((d32 wOne32 - a) * d32 wHalf32) = (1 - val a) / 2 ∧
      ∃ n : ℤ, val ((d32 wOne32 - a) * d32 wHalf32) = n * 2 ^ (-25 : ℤ) := by
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  obtain ⟨fh, vh⟩ := F32.of_decodes (w := wHalf32) (q := 1 / 2) (by decide +kernel)
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) (-1) (by
    rw [abs_of_pos (by linarith only [h0])]; norm_num; linarith only [h0])
  have hn' : val a = n * 2 ^ (-24 : ℤ) := by rw [hn]; norm_num
  have hn1 : (n : ℝ) ≤ 2 ^ 24 := by
    have : (n : ℝ) * 2 ^ (-24 : ℤ) ≤ 1 := by rw [← hn']; exact h1
    have h2 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
    rw [h2] at this; linarith only [this]
  have hn0 : (2 : ℝ) ^ 23 ≤ n := by
    have : (1 / 2 : ℝ) ≤ (n : ℝ) * 2 ^ (-24 : ℤ) := by rw [← hn']; exact h0
    have h2 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
    rw [h2] at this; linarith only [this]
  have hn1' : n ≤ 2 ^ 24 := by exact_mod_cast hn1
  have hn0' : 2 ^ 23 ≤ n := by exact_mod_cast hn0
  have hb : |(2 ^ 24 - n : ℤ)| < 2 ^ 24 := by rw [abs_lt]; constructor <;> omega
  have e1 : (1 : ℝ) - val a = ((2 ^ 24 - n : ℤ) : ℝ) * 2 ^ (-24 : ℤ) := by
    rw [hn']; push_cast; norm_num; ring
  have g1 : OnGrid ((1 : ℝ) - val a) := by rw [e1]; exact onGrid_of_int _ _ hb (by norm_num)
  have fs : Fin32 (d32 wOne32 - a) := sub_fin f1 fa (by
    rw [v1]; push_cast; rw [abs_of_nonneg (by linarith only [h1])]
    linarith only [h0, show (1 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num])
  have vs : val (d32 wOne32 - a) = 1 - val a := by
    rw [sub_exact fs (by rw [v1]; push_cast; exact g1), v1]; push_cast; ring
  have e2 : (1 - val a) * (1 / 2) = ((2 ^ 24 - n : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
    rw [e1, show (-25 : ℤ) = -24 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num; ring
  have fm : Fin32 ((d32 wOne32 - a) * d32 wHalf32) := mul_fin fs fh (by
    rw [vs, vh, abs_mul, abs_of_nonneg (by linarith only [h1])]; push_cast
    nlinarith only [h0, h1, show (1 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num])
  have vm : val ((d32 wOne32 - a) * d32 wHalf32) = (1 - val a) / 2 := by
    rw [mul_val fm, vs, vh]; push_cast
    rw [roundAt_of_onGrid (by rw [e2]; exact onGrid_of_int _ _ hb (by norm_num))]; ring
  exact ⟨fm, vm, ⟨2 ^ 24 - n, by rw [vm, ← e2]; ring⟩⟩

/-- `RN` keeps the order with a grid point below. -/
theorem rn_ge {v : ℝ} {q : ℝ} (hq : OnGrid q) (h : q ≤ v) : q ≤ Model.roundAt fmt v := by
  have := Model.roundAt_mono fmt h; rwa [roundAt_of_onGrid hq] at this

theorem rn_le {v : ℝ} {q : ℝ} (hq : OnGrid q) (h : v ≤ q) : Model.roundAt fmt v ≤ q := by
  have := Model.roundAt_mono fmt h; rwa [roundAt_of_onGrid hq] at this

/-- `u = RN(√w)` above `1/2`: in the piece's `[ulo, uhi]`, on the grid of the checker. -/
theorem u_ok {p : Piece} (h3 : 0 ≤ p.ulo)
    (h4 : p.ulo * p.ulo ≤ (1 - p.hi) / 2) (h5 : (1 - p.lo) / 2 ≤ p.uhi * p.uhi)
    (h6 : onG p.ulo = true) (h7 : onG p.uhi = true) (h9 : p.ulo ≤ p.uhi)
    {w : Binary32} (fw : Fin32 w) {n : ℤ} (hn : val w = n * 2 ^ (-25 : ℤ))
    (hwl : ((1 - p.hi) / 2 : ℚ) ≤ val w) (hwh : val w ≤ ((1 - p.lo) / 2 : ℚ)) :
    (⟨p.ulo, p.uhi, 0, some (gOf (max p.ulo (1 / 2 ^ 13)))⟩ : Ab).ok (ExecFloat.Binary.sqrt w)
      (val (ExecFloat.Binary.sqrt w)) := by
  have hw0 : 0 ≤ val w := le_trans (by
    have : (0 : ℝ) ≤ ((p.ulo * p.ulo : ℚ) : ℝ) := by push_cast; positivity
    exact this.trans (by exact_mod_cast h4)) hwl
  have fu := sqrt_fin fw hw0
  have vu := sqrt_val fw hw0
  have hul : (p.ulo : ℝ) ≤ √(val w) := by
    have : ((p.ulo : ℝ)) ^ 2 ≤ val w := by
      refine le_trans ?_ hwl; rw [sq]; exact_mod_cast h4
    have h3' : (0 : ℝ) ≤ p.ulo := by exact_mod_cast h3
    calc (p.ulo : ℝ) = √((p.ulo : ℝ) ^ 2) := (Real.sqrt_sq h3').symm
      _ ≤ √(val w) := Real.sqrt_le_sqrt this
  have huh : √(val w) ≤ (p.uhi : ℝ) := by
    have : val w ≤ ((p.uhi : ℝ)) ^ 2 := by
      refine hwh.trans ?_; rw [sq]; exact_mod_cast h5
    have h3' : (0 : ℝ) ≤ p.uhi := by exact_mod_cast h3.trans h9
    calc √(val w) ≤ √((p.uhi : ℝ) ^ 2) := Real.sqrt_le_sqrt this
      _ = p.uhi := Real.sqrt_sq h3'
  have gl := rn_ge (onG_ok h6) hul
  have gh := rn_le (onG_ok h7) huh
  rw [← vu] at gl gh
  refine ⟨fu, gl, gh, by simp, fun g hg => ?_⟩
  simp only [Option.some.injEq] at hg; subst hg
  by_cases hz : val (ExecFloat.Binary.sqrt w) = 0
  · exact ⟨0, by rw [hz]; simp⟩
  refine gOf_ok fu ?_
  have hu0 : 0 ≤ val (ExecFloat.Binary.sqrt w) := by
    rw [vu]; exact rn_ge ⟨0, 0, by simp, by norm_num, by norm_num⟩ (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hu0]; push_cast
  refine max_le gl ?_
  have hw : val w ≠ 0 := fun h => hz (by rw [vu, h, Real.sqrt_zero, roundAt_of_onGrid
    ⟨0, 0, by simp, by norm_num, by norm_num⟩])
  have hn1 : (1 : ℝ) ≤ n := by
    have hn0 : (0 : ℝ) ≤ n := by
      have : (0 : ℝ) ≤ n * 2 ^ (-25 : ℤ) := hn ▸ hw0
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have : (n : ℝ) ≠ 0 := fun h => hw (by rw [hn, h, zero_mul])
    have : (0 : ℤ) < n := by
      rcases lt_or_eq_of_le hn0 with h | h
      · exact_mod_cast h
      · exact absurd h.symm this
    exact_mod_cast this
  have hs : (1 / 2 ^ 13 : ℝ) ≤ √(val w) := by
    rw [Real.le_sqrt (by norm_num) hw0, hn]
    have : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
    rw [this]; nlinarith only [hn1]
  rw [vu]
  exact rn_ge (by
    refine ⟨1, -13, by norm_num, by norm_num, by norm_num⟩) hs

/-- **A branch above `1/2`** (`asin`, `acos`): within 2 ulp of any `F` within `A` of the ideal sum
on `u = RN(√w)` as computed and `w = (1 - a)/2`. -/
theorem hi_core {k : Kind} {ps : List Piece} (hk : k.hi = true) (hδ : k.dom.2.2 = 1 / 2 ^ 24)
    (hL : k.dom.1 = 1 / 2)
    (h : k.allOK ps = true) {a : Binary32} (fa : Fin32 a) (h0 : (1 / 2 : ℝ) ≤ val a)
    (hH : val a ≤ k.dom.2.1) (h1 : val a ≤ 1) {F : ℝ}
    (hF : ∀ p : Piece, k.pOK p = true → (p.lo : ℝ) ≤ val a → val a ≤ p.hi →
      (p.ulo : ℝ) ≤ val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)) →
      val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)) ≤ p.uhi →
      |F - (cT.evR (env5 (val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)))
          ((1 - val a) / 2) (k.kcd.1.q : ℝ) k.kcd.2.1.q k.kcd.2.2.q) +
        k.d.evR (env5 (val (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32)))
          ((1 - val a) / 2) (k.kcd.1.q : ℝ) k.kcd.2.1.q k.kcd.2.2.q))| ≤ (k.A p : ℝ)) :
    let σ := env5 (ExecFloat.Binary.sqrt ((d32 wOne32 - a) * d32 wHalf32))
      ((d32 wOne32 - a) * d32 wHalf32) k.kF k.cF k.dF
    Fin32 (cT.evF σ + k.d.evF σ) ∧ |val (cT.evF σ + k.d.evF σ) - F| ≤ 2 ^ (1 : ℤ) * ulp F := by
  intro σ
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) (-1) (by
    rw [abs_of_pos (by linarith only [h0])]; norm_num; linarith only [h0])
  have hn' : val a = n * (1 / 2 ^ 24 : ℚ) := by rw [hn]; norm_num
  obtain ⟨p, -, hok, hp1, hp2⟩ := Kind.piece h (by rw [hL]; push_cast; exact h0) hH
    (Or.inr ⟨n, by rw [hδ]; exact hn'⟩)
  have hpo := Kind.pOK_of hok
  obtain ⟨c1, c2, c3, -⟩ := Kind.pOK_c hpo
  obtain ⟨-, -, g3, g4, g5, g6, g7, -, g9⟩ := Kind.pOK_hi hk hpo
  obtain ⟨fw, vw, m, hm⟩ := w_exact fa h0 h1
  have hwl : (((1 - p.hi) / 2 : ℚ) : ℝ) ≤ val ((d32 wOne32 - a) * d32 wHalf32) := by
    rw [vw]; push_cast; linarith only [hp2]
  have hwh : val ((d32 wOne32 - a) * d32 wHalf32) ≤ (((1 - p.lo) / 2 : ℚ) : ℝ) := by
    rw [vw]; push_cast; linarith only [hp1]
  have hu := u_ok g3 g4 g5 g6 g7 g9 fw hm hwl hwh
  refine kindOK_sound hok ?_ (hF p hpo hp1 hp2 hu.2.1 hu.2.2.1)
  intro i A hA
  simp only [Kind.Γ, hk, ↓reduceIte] at hA
  match i, hA with
  | 0, hA => simp only [List.getElem?_cons_zero, Option.some.injEq] at hA; subst hA; exact hu
  | 1, hA =>
    simp at hA; subst hA
    refine ⟨fw, ?_, ?_,
      by simp only [σ, env5, vw, sub_self, abs_zero, Rat.cast_zero, le_refl], fun g hg => ?_⟩
    · simp only [env5]; push_cast; linarith only [hp2]
    · simp only [env5]; push_cast; linarith only [hp1]
    · simp only [Option.some.injEq] at hg; subst hg; exact ⟨m, by simp only [σ, env5]; exact hm⟩
  | 2, hA => simp at hA; subst hA; exact Cst.ab_ok c1
  | 3, hA => simp at hA; subst hA; exact Cst.ab_ok c2
  | 4, hA => simp at hA; subst hA; exact Cst.ab_ok c3
  | n + 5, hA => simp at hA

end Mathri.Atan.P1
