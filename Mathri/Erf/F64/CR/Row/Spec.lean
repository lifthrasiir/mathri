/-
`mathri_erf_cr` with FMA in two stages (docs/erf.md, `Mathri.Erf.erfRowFn`): to nearest the first
stage of `Mathri.Erf.F64.CR.Row.Fn`, whose accepted results are `erf x` rounded (`erfRow_acc`), from
the checks of its rows (`ErfRowOK`) alone; a rejected `x`, the ends and the other modes take the program
of every mode, correctly rounded on the axiom `Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erf.F64.CR.Row.Dir
public import Mathri.Erf.F64.CR.Row.Fn
public import Mathri.Erf.F64.CR.Row.Zero
public import Mathri.Erf.Spec
public import Mathri.F64.Directed
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg)

set_option exponentiation.threshold 2000

/-- The checks of the rows. -/
structure ErfRowOK (T : List (BitVec 64)) : Prop where
  cells : ∀ j : ℕ, 1 ≤ j → j < 96 → ∃ C F,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4)) C = true ∧
    rowOK 0 1 (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4))
      (rwAt T (BitVec.ofNat 32 j <<< 4) 12) C.s0 C.eP F = true
  zero : ∃ F N n m e₁, zeroOK (rowW T (BitVec.ofNat 32 0 <<< 4) (BitVec.ofNat 32 0 <<< 4))
      (rwAt T (BitVec.ofNat 32 0 <<< 4) 12) F N n m e₁ = true

/-- `|x|` from its word, in a range of words between normal numbers. -/
theorem row_range {x : Binary64} {lo hi : ℕ} (h0 : 2 ^ 52 ≤ lo) (h1 : lo < hi) (h2 : hi < 0x7ff0000000000000)
    (h : (absW x - BitVec.ofNat 64 lo).toNat < hi - lo) :
    Fin64 x ∧ Fin64 (f64w (absW x).toNat) ∧ val (f64w (absW x).toNat) = |val x| ∧
      wordAbs lo ≤ |val x| ∧ |val x| < wordAbs hi := by
  have hw := sp64_absW x
  have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
  have hr : lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi := by
    rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat] at h; omega
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := sp64_abs hx (by omega)
  exact ⟨hx, a1, a3.trans a4.symm, word_ge hx h0 (not_lt.2 hr.1), (word_cmp hx (by omega)).1 hr.2⟩

/-- A binary64 of magnitude at least `2^-60` is a multiple of `2^-112`; so is the reduced argument. -/
theorem row_grid {a : ℝ} (ha : OnGrid a) (h0 : 1 / 2 ^ 60 ≤ |a|) (j : ℕ) :
    ∃ k : ℤ, (a - j / 16) * 2 ^ 112 = k := by
  obtain ⟨n, hn⟩ := exists_int_of_le ha (-60) (by
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact h0)
  refine ⟨n - j * 2 ^ 108, ?_⟩
  rw [hn, show (2 : ℝ) ^ (-60 - 52 : ℤ) = 1 / 2 ^ 112 by norm_num]
  push_cast; ring

/-- `RN` is odd. -/
theorem rn_neg (v : ℝ) : Model.roundAt fmt (-v) = -Model.roundAt fmt v := by
  have := Model.roundAt_neg fmt v
  exact this

/-- **What the first stage accepts is `erf x` rounded.** -/
theorem erfRow_acc {T : List (BitVec 64)} (h : ErfRowOK T) {x : Binary64}
    (hr : (absW x - BitVec.ofNat 64 erLo).toNat < erN)
    (hacc : rowAcc (erfRowK T (f64w (absW x).toNat)) (rwAt T (rwJ (f64w (absW x).toNat) <<< 4) 12)) :
    Fin64 x ∧ val x ≠ 0 ∧
    Fin64 (a64Sgn (ztY (erfRowK T (f64w (absW x).toNat)).1 (erfRowK T (f64w (absW x).toNat)).2) x) ∧
      val (a64Sgn (ztY (erfRowK T (f64w (absW x).toNat)).1 (erfRowK T (f64w (absW x).toNat)).2) x) =
        Model.roundAt fmt (erf (val x)) ∧
      val (a64Sgn (ztY (erfRowK T (f64w (absW x).toNat)).1 (erfRowK T (f64w (absW x).toNat)).2) x) ≠ 0 ∧
      |val (a64Sgn (ztY (erfRowK T (f64w (absW x).toNat)).1 (erfRowK T (f64w (absW x).toNat)).2) x)| ≤
        8 := by
  obtain ⟨hx, fa, va, a0, a1⟩ := row_range (lo := erLo) (hi := 0x4017e00000000000)
    (by unfold erLo; norm_num) (by unfold erLo; norm_num) (by norm_num) hr
  have e0 : wordAbs erLo = 1 / 2 ^ 30 := by unfold wordAbs erLo; norm_num
  have e1 : wordAbs 0x4017e00000000000 = 191 / 32 := by unfold wordAbs; norm_num
  rw [e0] at a0
  rw [e1] at a1
  generalize f64w (absW x).toNat = a at *
  have hx0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at a0; norm_num at a0
  refine ⟨hx, hx0, ?_⟩
  -- on `a`
  have key : Fin64 (ztY (erfRowK T a).1 (erfRowK T a).2) ∧
      val (ztY (erfRowK T a).1 (erfRowK T a).2) = Model.roundAt fmt (erf (val a)) ∧
      val (ztY (erfRowK T a).1 (erfRowK T a).2) ≠ 0 ∧
      |val (ztY (erfRowK T a).1 (erfRowK T a).2)| ≤ 8 := by
    have a0' : 0 ≤ val a := by rw [va]; exact abs_nonneg _
    obtain ⟨j, hj, hJ, hd, fz, vz⟩ := row_red fa a0' (by rw [va]; linarith only [a1])
    have hg : ∃ k : ℤ, val (rwZ a) * 2 ^ 112 = k := by
      rw [vz]
      refine row_grid (onGrid_val fa) ?_ j
      rw [abs_of_nonneg a0', va]
      exact le_trans (by norm_num) a0
    unfold rowAcc erfRowK at hacc
    unfold erfRowK
    rw [hJ] at hacc ⊢
    have hj96 : j < 96 := by
      have h1 := (abs_le.1 hd).1
      rw [va] at h1
      have : (j : ℝ) < 96 := by linarith only [h1, a1]
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · obtain ⟨F, N, n, m, e₁, h0⟩ := h.zero
      have ez : val (rwZ a) = val a := by rw [vz]; simp
      have := zeroOK_spec h0 fz (by rw [ez, abs_of_nonneg a0', va]; exact a0)
        (by rw [vz]; exact hd) hg hacc
      rwa [ez] at this
    · obtain ⟨C, F, hp, hk⟩ := h.cells j hj1 hj96
      refine rowOK_spec hp hk (Or.inl rfl) fz (by rw [vz]; exact hd) hg fz (by push_cast; ring)
        (f := erf (val a)) (by rw [vz]; push_cast; rw [zero_add, one_mul]; congr 1; ring) ?_ hacc
      have h1 := FloatLib.Numerics.erf_lt_one (val a)
      have h2 := FloatLib.Numerics.erf_lt_one (-val a)
      rw [erf_neg] at h2
      rw [abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨k1, k2, k3, k4⟩ := key
  generalize ztY (erfRowK T a).1 (erfRowK T a).2 = y at *
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  rw [sp64_sgn]
  split_ifs with hs
  · have : val a = val x := by rw [va, abs_of_nonneg (s1 hs)]
    rw [this] at k2
    exact ⟨k1, k2, k3, k4⟩
  · have : val a = -val x := by rw [va, abs_of_nonpos (s2 (by omega))]
    rw [this, erf_neg, rn_neg] at k2
    exact ⟨neg_fin k1, by rw [val_neg k1, k2, neg_neg], by rw [val_neg k1]; exact neg_ne_zero.2 k3,
      by rw [val_neg k1, abs_neg]; exact k4⟩

/-- The program: to nearest two stages, in the other modes `g`. -/
def erfRowFn (T : List (BitVec 64)) (cold dir : String) (g : Fn1D) (name : String) : Fn1D :=
  rowRn name dir (erfRowIR T g cold) g

theorem erfRowFn_run (T : List (BitVec 64)) (cold dir : String) (g : Fn1D) (name : String) :
    (erfRowFn T cold dir g name).run = erfRowF T g.run := by
  funext x
  unfold erfRowFn
  rw [rowRn_run, erfRowIR_eval]

private theorem erfRowF_cases {T : List (BitVec 64)} (h : ErfRowOK T) (g : Binary64 → Binary64)
    (x : Binary64) : erfRowF T g x = g x ∨ (Fin64 x ∧ val x ≠ 0 ∧ Fin64 (erfRowF T g x) ∧
      val (erfRowF T g x) = Model.roundAt fmt (erf (val x)) ∧ val (erfRowF T g x) ≠ 0 ∧
      |val (erfRowF T g x)| ≤ 8) := by
  unfold erfRowF
  split_ifs with h1 h2
  · exact .inr (erfRow_acc h h1 h2)
  · exact .inl rfl
  · exact .inl rfl

/-- **`mathri_erf_cr` in round-to-nearest.** -/
theorem erfRow_spec {T : List (BitVec 64)} (h : ErfRowOK T) {g : Fn1D} (hg : ErfSpec64CR g.run)
    (cold dir name : String) : ErfSpec64CR (erfRowFn T cold dir g name).run := by
  rw [erfRowFn_run]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfRowF T g.run x = g.run x := fun x hx => by
    rcases erfRowF_cases h g.run x with e | ⟨e1, e2, -⟩
    · exact e
    · exact absurd ⟨e1, e2⟩ hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases erfRowF_cases h g.run x with e | ⟨-, -, e1, e2, -⟩
    · rw [e]; exact g1 x hx
    · exact ⟨e1, e2⟩
  · rw [off x fun h => nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

/-- **`mathri_erf_cr` in every mode.** -/
theorem erfRow_isRound {T : List (BitVec 64)} (h : ErfRowOK T) {g : Fn1D}
    (hg : ∀ (m : Mode) {x : Binary64}, Fin64 x → erf (val x) ≠ 0 → IsRound m (erf (val x)) (g.runM m x))
    (cold dir name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : erf (val x) ≠ 0) :
    IsRound m (erf (val x)) ((erfRowFn T cold dir g name).runM m x) := by
  by_cases hm : m = .nearest
  · subst hm
    rw [Fn1D.runM_nearest, erfRowFn_run]
    have g0 := hg .nearest hx h0
    rw [Fn1D.runM_nearest] at g0
    rcases erfRowF_cases h g.run x with e | ⟨-, -, e1, e2, e3, e4⟩
    · rw [e]; exact g0
    · unfold IsRound
      rw [ite_eq_left (by
        rw [← e2]; refine e4.trans ?_
        rw [maxR, posMax_eq]; norm_num)]
      exact ⟨e1, e2, fun h => absurd (e2.trans h) e3⟩
  · unfold erfRowFn
    rw [rowRn_runM name dir hm]; exact hg m hx h0

/-! ## No run fails -/

section
variable {Γ : List Ty} {t : Ty} {ρ : Env Γ}

theorem noFail_let {nm : String} {s : Ty} {e : Exp Γ s} {b : Exp (s :: Γ) t}
    (he : e.hasFail = false) (hb : ∀ v, b.failsP rwPool (.cons v ρ) = false) :
    (Exp.let_ nm e b).failsP rwPool ρ = false := by
  show (e.failsP rwPool ρ || b.failsP rwPool _) = false
  rw [Exp.failsP_of_hasFail rwPool e he, hb]; rfl

theorem noFail_unpack {nms : List String} {ts : List Ty} {e : Exp Γ (.tup ts)}
    {b : Exp (ts.reverseAux Γ) t}
    (he : e.hasFail = false) (hb : ∀ v, b.failsP rwPool (Env.pushT v ρ) = false) :
    (Exp.unpack e b nms).failsP rwPool ρ = false := by
  show (e.failsP rwPool ρ || b.failsP rwPool _) = false
  rw [Exp.failsP_of_hasFail rwPool e he, hb]; rfl

theorem noFail_ite {c : Exp Γ .bool} {a b : Exp Γ t} (hc : c.hasFail = false)
    (ha : a.failsP rwPool ρ = false) (hb : b.failsP rwPool ρ = false) :
    (Exp.ite c a b).failsP rwPool ρ = false := by
  show (c.failsP rwPool ρ || if c.evalP rwPool ρ then a.failsP rwPool ρ else b.failsP rwPool ρ) = false
  rw [Exp.failsP_of_hasFail rwPool c hc, ha, hb, ite_self]; rfl

theorem noFail_cold {g : Fn1D} (hg : ∀ x, g.fails x = false) (cold : String) {x : Exp Γ .f64}
    (hx : x.hasFail = false) : (g.cold cold x).failsP rwPool ρ = false := by
  show ((x.failsP rwPool ρ || false) || g.fails (x.evalP rwPool ρ)) = false
  rw [Exp.failsP_of_hasFail rwPool x hx, hg]; rfl

theorem noFail_dir {g : Fn1D} (hg : ∀ x, g.fails x = false) (dir : String) {x : Exp Γ .f64}
    (hx : x.hasFail = false) : (dirCall g dir x).failsP rwPool ρ = false := by
  show ((x.failsP rwPool ρ || false) || g.fails (x.evalP rwPool ρ)) = false
  rw [Exp.failsP_of_hasFail rwPool x hx, hg]; rfl

end

/-- No run fails if none of `g` does. -/
theorem erfRowFn_noFail (T : List (BitVec 64)) (cold dir : String) {g : Fn1D} (name : String)
    (hg : ∀ x, g.fails x = false) (x : Binary64) : (erfRowFn T cold dir g name).fails x = false := by
  unfold Fn1D.fails erfRowFn rowRn erfRowIR
  refine noFail_ite rfl ?_ (noFail_dir hg _ rfl)
  refine noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_ite rfl ?_ (noFail_cold hg _ rfl)
  refine noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ =>
    noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ => ?_
  refine noFail_unpack rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ => ?_
  exact noFail_ite rfl (Exp.failsP_of_hasFail _ _ rfl _) (noFail_cold hg _ rfl)

end Mathri.Erf
