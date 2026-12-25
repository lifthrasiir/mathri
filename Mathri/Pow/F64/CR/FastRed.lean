/-
The fast paths of the binary64 powers behind any reduction (`Red`): `Red.cr`, `Red.p0` and `Red.enc`
(`Mathri.Pow.F64.CR.FastEnds`), and what they prove where their flag is `0`. A result off the range of binary64
is one of them.
-/
module

public import Mathri.Pow.F64.CR.FastEnds
import Mathri.Pow.F64.CR.DdStage
import Mathri.Pow.F64.Far
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.FastPoly
import Mathri.F64.TQ
import Mathri.Real.Exp2
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44 p0TabOK wP1)
open Mathri.Pow.F64.Dd (ddExpOK)

set_option exponentiation.threshold 2000

/-- A reduction: where the guard `g` holds, `red` gives `y, r, s0, ll` (`Red.OK`). -/
structure Red (α : Ty) where
  g : Exp [α, .f64] .bool
  red : Exp [α, .f64] (.tup [.f64, .f64, .f64, .f64])
  gF : g.hasFail = false
  redF : red.hasFail = false

/-- What the reduction promises for the exponent `X`: it is next to `y·L`, for the `L` that
`s0 + ll + log2(1 + r)` stands for. -/
def Red.OK {α : Ty} (R : Red α) (X : Binary64 → α.denote → ℝ) : Prop :=
  ∀ (x : Binary64) (a : α.denote), R.g.evalP P0 (.cons a (.cons x .nil)) = true →
    let t := R.red.evalP P0 (.cons a (.cons x .nil))
    ∃ L : ℝ, InL L t.2.1 t.2.2.1 t.2.2.2.1 ∧ Fin64 t.1 ∧ 1 / 2 ^ 70 ≤ |val t.1| ∧
      |val t.1| ≤ 2 ^ 64 ∧ |X x a - val t.1 * L| ≤ 1 / 2 ^ 90

namespace Red

variable {α : Ty} (R : Red α) (E : List (BitVec 64))

/-- The correctly rounded fast path. -/
def cr : Exp [α, .f64] (.tup [.f64, .u64]) :=
  .unpack R.red (fkIR (fsExp E) wP1 wTl fsqIR crLastIR (farIR1 wHi wLo (v# 2)))

/-- The faithful fast path. -/
def p0 : Exp [α, .f64] (.tup [.f64, .u64]) :=
  .unpack R.red (fkIR (fsExp E) wTh0 wTl fsq0IR p0LastIR (farIR0 (fsExp E) wHi wLo))

/-- The strict enclosure. -/
def enc : Exp [α, .f64] (.tup [.f64, .f64, .u64]) :=
  .unpack R.red (fkIR (fsExp E) wTh wTlIn fsqIR inLastIR (farIR2 wHi wLo (v# 2)))

theorem cr_nf : (R.cr E).hasFail = false := by
  change (R.red.hasFail || _) = false; rw [R.redF]; rfl
theorem p0_nf : (R.p0 E).hasFail = false := by
  change (R.red.hasFail || _) = false; rw [R.redF]; rfl
theorem enc_nf : (R.enc E).hasFail = false := by
  change (R.red.hasFail || _) = false; rw [R.redF]; rfl

private theorem fsqIR_eval {Δ : List Ty} (ρ : Env Δ) (rr re e2 tl Tt : Exp Δ .f64)
    (h1 : re.evalP P0 ρ = rr.evalP P0 ρ + tl.evalP P0 ρ)
    (h2 : e2.evalP P0 ρ = re.evalP P0 ρ * re.evalP P0 ρ) :
    (fsqIR rr re e2 tl Tt).evalP P0 ρ = fsq (rr.evalP P0 ρ) (tl.evalP P0 ρ) (Tt.evalP P0 ρ) := by
  simp only [fsqIR, Exp.evalP, h1, h2]; rfl

private theorem fsq0IR_eval {Δ : List Ty} (ρ : Env Δ) (rr re e2 tl Tt : Exp Δ .f64)
    (h1 : re.evalP P0 ρ = rr.evalP P0 ρ + tl.evalP P0 ρ)
    (h2 : e2.evalP P0 ρ = re.evalP P0 ρ * re.evalP P0 ρ) :
    (fsq0IR rr re e2 tl Tt).evalP P0 ρ = fsq0 (rr.evalP P0 ρ) (tl.evalP P0 ρ) (Tt.evalP P0 ρ) := by
  simp only [fsq0IR, Exp.evalP, h1, h2]; rfl

variable {E} {R} {X : Binary64 → α.denote → ℝ}

/-- What the range test and the kernel give, for the three programs. -/
private theorem use (hR : R.OK X) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {x : Binary64}
    {a : α.denote}
    (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true) {β : Type} {A B : BitVec 64}
    {Q : Binary64 → Binary64 → Binary64 → Binary64} {last : Binary64 → Binary64 → Binary64 → Binary64 → β}
    {far : Binary64 → Binary64 → Binary64 → β}
    {z : β} (hA0 : 2 ^ 52 ≤ A.toNat) (hA : A.toNat < 0x7ff0000000000000)
    (hB0 : 2 ^ 52 ≤ B.toNat) (hB : B.toNat < 0x7ff0000000000000) {A' B' : ℝ}
    (hA' : wordAbs A.toNat = A') (hB' : wordAbs B.toNat = B') (hA1 : A' ≤ 1020) (hB1 : B' ≤ 1 / 64)
    (hz : z = let t := R.red.evalP P0 (.cons a (.cons x .nil))
      fkRun (fsExp E) A B Q last far t.1 t.2.1 t.2.2.1 t.2.2.2.1) :
    (∃ rr tl Tt T re : Binary64, z = last T (Q rr tl Tt) tl re ∧ Fin64 tl ∧ |val tl| < B' ∧
      |X x a| ≤ A' + 1 / 32 ∧
      Ker (X x a) (78 / 10 / 2 ^ 53 * |val tl| + 149 / 100 / 2 ^ 62 + 1 / 2 ^ 88) T (fsq rr tl Tt) ∧
      Ker (X x a) (1 / 2 ^ 55) T (fsq0 rr tl Tt)) ∨
    ∃ v tl th : Binary64, z = far v tl th ∧ Fin64 th ∧ |X x a - val th| ≤ 1 / 127 * |val th| + 1 / 2 ^ 90 ∧
      (-1085 ≤ val th → val th ≤ 0 → Fin64 tl → |val tl| < 1 / 64 → |X x a - val th| ≤ 1 / 32 ∧
        Ker (X x a + 128) (1 / 2 ^ 55) (fsTd (fsExp E) v) (fsq0 (th - (v - d64 wSH44)) tl (fsTtd (fsExp E) v))) := by
  obtain ⟨L, H, fy, y1, y2, hX⟩ := hR x a hg
  simp only at hz H fy y1 y2 hX
  generalize R.red.evalP P0 (.cons a (.cons x .nil)) = t at *
  unfold fkRun at hz
  simp only at hz
  by_cases hr : fsRangeW A B (t.1 * fsSh t.2.1 t.2.2.1)
      (fsTl t.1 (fsSh t.2.1 t.2.2.1) (fsLo t.2.1 t.2.2.1 t.2.2.2.1)) = true
  swap
  · rw [ite_eq_right hr] at hz
    obtain ⟨fP, hf⟩ := th_far H fy y1 y2 hX
    exact .inr ⟨_, _, _, hz, fP, hf, fun b1 b2 _ b3 => fk0d_spec hE hE' H fy y1 y2 hX fP b1 b2 b3⟩
  rw [ite_eq_left hr] at hz
  obtain ⟨⟨fP, a1⟩, ft, a2⟩ := fsRangeW_spec hA0 hA hB0 hB hr
  rw [hA'] at a1
  rw [hB'] at a2
  have a1' := a1.trans_le hA1
  have a2' := a2.trans_le hB1
  have xb := fk_X H fy y1 y2 hX a1' a2'
  exact .inl ⟨_, _, _, _, _, hz, ft, a2, by linarith only [xb, a1], fk_spec hE hE' H fy y1 y2 hX fP a1' a2',
    fk0_spec hE hE' H fy y1 y2 hX fP a1' a2'⟩

/-- Off the range: one of the three values. -/
private theorem far_use {β : Type} {hi lo mid : β} {Y : ℝ} {th : Binary64} (ft : Fin64 th)
    (h : |Y - val th| ≤ 1 / 127 * |val th| + 1 / 2 ^ 90) :
    (farE wHi wLo hi lo mid th = hi ∧ 1024 ≤ Y) ∨ (farE wHi wLo hi lo mid th = lo ∧ Y ≤ -1076) ∨
      farE wHi wLo hi lo mid th = mid ∧ -1085 ≤ val th := by
  have w1 : Fin64 (d64 wHi) ∧ val (d64 wHi) = 1033 := by
    have := of_decodes (w := wHi) (q := 1033) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have w2 : Fin64 (d64 wLo) ∧ val (d64 wLo) = -1085 := by
    have := of_decodes (w := wLo) (q := -1085) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  unfold farE
  split_ifs with h1 h2
  · have := (lt_iff w1.1 ft).1 (of_decide_eq_true h1)
    rw [w1.2] at this
    exact .inl ⟨rfl, x_high h this.le⟩
  · have := (lt_iff ft w2.1).1 (of_decide_eq_true h2)
    rw [w2.2] at this
    exact .inr (.inl ⟨rfl, x_low h this.le⟩)
  · refine .inr (.inr ⟨rfl, ?_⟩)
    by_contra hc
    exact h2 (decide_eq_true ((lt_iff ft w2.1).2 (by rw [w2.2]; exact not_le.1 hc)))

/-- The scaled result: within an ulp. -/
private theorem dnRun_spec {X : ℝ} {T q : Binary64} {p : ℤ} (hp : 0 ≤ p) (K : Ker (X + 128) (1 / 2 ^ 55) T q)
    (h1 : -1086 ≤ X) (h2 : X ≤ 1) : Fin64 (dn (ExecFloat.Binary.fma T q T)) ∧
      |val (dn (ExecFloat.Binary.fma T q T)) - (2 : ℝ) ^ X| ≤ 2 ^ p * ulp ((2 : ℝ) ^ X) := by
  have m := K.top (by norm_num) (by rw [abs_le]; constructor <;> linarith only [h1, h2])
  have hV := K.hV
  have eV : (2 : ℝ) ^ (X + 128) = (2 : ℝ) ^ X * 2 ^ (128 : ℤ) := by
    rw [Mathri.Real.two_rpow_add, show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int]
  rw [eV, abs_sub_comm, show val T * (1 + val q) = val T * val q + val T by ring] at hV
  have hV' := hV
  rw [mul_comm (val T) (1 / 2 ^ 55)] at hV'
  obtain ⟨fz, ez⟩ := fma_tq_faithful' K.fT K.fq K.t0 m (K.q1.trans (by norm_num)) hV' le_rfl
  have p1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have hq := mul_le_mul_of_nonneg_left K.q1 K.t0.le
  rw [← abs_of_pos K.t0, ← abs_mul, abs_of_pos K.t0] at hq
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have a0 : 0 < val T * val q + val T := by linarith only [q1, K.t0]
  have vz := fma_val fz
  refine down fz (Mathri.Real.two_rpow_pos X) ?_ (ez.trans (le_mul_of_one_le_left ((abs_nonneg _).trans ez) p1)) fun g => ?_
  · rw [vz]
    have r := round_err (val T * val q + val T)
    have b := abs_le_of_sub (weaken_η r)
    rw [abs_of_pos a0] at b
    have k1 : (1 : ℝ) ≤ 2 ^ (1021 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have k2 : (4 : ℝ) * 2 ^ (1021 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      rw [show (1023 : ℤ) = 2 + 1021 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
    generalize (2 : ℝ) ^ (1021 : ℤ) = A at *
    linarith only [b, q2, m, k1, k2, K.t0]
  · -- below the normal numbers `z` is rounded on a finer grid
    have a1 : val T * val q + val T < 2 ^ (-894 : ℤ) := by
      by_contra hc
      have o := onGrid_of_int 1 (-894) (by norm_num) (by norm_num)
      rw [Int.cast_one, one_mul] at o
      have := Model.roundAt_mono fmt (not_lt.1 hc)
      rw [roundAt_of_onGrid o, ← vz] at this
      exact absurd (g.trans_le this) (not_lt.2 (le_abs_self _))
    have r : |val (ExecFloat.Binary.fma T q T) - (val T * val q + val T)| ≤ ulp (val T * val q + val T) / 2 := by
      rw [vz]; exact Model.abs_roundAt_sub_le fmt _
    have b := ulp_le_of_lt (E := -894) a0.ne' (by norm_num) (by rw [abs_of_pos a0]; exact a1)
    have e1 : (2 : ℝ) ^ (-946 : ℤ) = 2 * 2 ^ (-894 - 53 : ℤ) := by
      rw [show (-946 : ℤ) = 1 + (-894 - 53) by norm_num, zpow_add₀ (by norm_num), zpow_one]
    have e2 : (2 : ℝ) ^ (-894 : ℤ) = 2 ^ 53 * 2 ^ (-894 - 53 : ℤ) := by
      rw [show (-894 : ℤ) = 53 + (-894 - 53) by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [e1]
    rw [e2] at a1
    have G := two_zpow_pos (-894 - 53)
    have t := abs_sub_le (val (ExecFloat.Binary.fma T q T)) (val T * val q + val T) ((2 : ℝ) ^ X * 2 ^ (128 : ℤ))
    have c := mul_le_mul_of_nonneg_right p1 G.le
    generalize (2 : ℝ) ^ (-894 - 53 : ℤ) = A at *
    generalize (2 : ℝ) ^ p = P at *
    generalize (2 : ℝ) ^ X * 2 ^ (128 : ℤ) = W at *
    generalize val T * val q = Z at *
    rw [show (P - 1 / 2) * (2 * A) = 2 * (P * A) - A by ring]
    have t1 : val T ≤ 1002 / 1000 * (2 ^ 53 * A) := by linarith only [a1, q1, K.t0]
    have t2 : val T * (1 / 2 ^ 55) ≤ 1002 / 1000 / 4 * A := by
      refine (mul_le_mul_of_nonneg_right t1 (by positivity)).trans (le_of_eq ?_); ring
    linarith only [t, r, b, hV, t2, c, G]

private theorem word1 : ((1#64 : BitVec 64) = 0#64) → False := by decide

theorem cr_spec (hR : R.OK X) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {x : Binary64}
    {a : α.denote}
    (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((R.cr E).evalP P0 (.cons a (.cons x .nil))).2.1 = 0#64) :
    RN64 ((R.cr E).evalP P0 (.cons a (.cons x .nil))).1 ((2 : ℝ) ^ X x a) := by
  rcases use hR hE hE' hg (A := wP1) (B := wTl)
    (Q := fsq) (last := fun T q tl re => ((crLast T q tl re).1, (crLast T q tl re).2, ())) (far := fun _ _ => farV wHi wLo)
    (z := (R.cr E).evalP P0 (.cons a (.cons x .nil))) (by decide) (by decide)
    (by decide) (by decide) (A' := 1012) (B' := 1 / 64)
    (by change wordAbs 0x408fa00000000000 = 1012; unfold wordAbs; norm_num)
    (by change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num) (by norm_num) le_rfl
    (fkIR_eval (fsExp E) _ _ fsqIR crLastIR _ fsq _ _ fsqIR_eval
      (fun q T j b e2 re rr v tl ρ => by
        simp only [crLastIR, widthIR, Exp.evalP, Env.get, Mathri.Pow.ofBits_abs]; rfl)
      (fun _ _ _ _ => rfl) _ _ _ _ _) with ⟨rr, tl, Tt, T, re, hz, ft, t1, xb, K, -⟩ | ⟨v, tl, th, hz, ft, hX, hD⟩
  · rw [hz] at h ⊢
    obtain ⟨r1, r2⟩ := fsEnd_spec ft t1 K h
    exact ⟨fun _ => ⟨r1, r2⟩, fun g => absurd g (not_le.2 (Dd.rpow_lt_ovf (by linarith only [xb])))⟩
  · rw [hz] at h ⊢
    unfold farV at h ⊢
    rcases far_use ft hX with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, t0⟩
    · rw [e]; exact high_rn k
    · rw [e]; exact low_rn k
    · rw [e] at h; exact (word1 h).elim

theorem p0_spec (hR : R.OK X) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {x : Binary64}
    {a : α.denote} {p : ℤ} (hp : 0 ≤ p)
    (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((R.p0 E).evalP P0 (.cons a (.cons x .nil))).2.1 = 0#64) :
    Close64 ((R.p0 E).evalP P0 (.cons a (.cons x .nil))).1 ((2 : ℝ) ^ X x a) p := by
  rcases use hR hE hE' hg (A := wTh0) (B := wTl)
    (Q := fsq0) (last := fun T q tl re => ((p0Last T q tl re).1, (p0Last T q tl re).2, ())) (far := farV0 (fsExp E))
    (z := (R.p0 E).evalP P0 (.cons a (.cons x .nil))) (by decide) (by decide)
    (by decide) (by decide) (A' := 1020) (B' := 1 / 64)
    (by change wordAbs 0x408fe00000000000 = 1020; unfold wordAbs; norm_num)
    (by change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num) (by norm_num) le_rfl
    (fkIR_eval (fsExp E) _ _ fsq0IR p0LastIR _ fsq0 _ _ fsq0IR_eval
      (fun q T j b e2 re rr v tl ρ => rfl) (fun _ _ _ _ => rfl) _ _ _ _ _)
    with ⟨rr, tl, Tt, T, re, hz, -, -, xb, -, K⟩ | ⟨v, tl, th, hz, ft, hX, hD⟩
  · rw [hz]
    have m := K.top (by norm_num) (by linarith only [xb])
    have f := fma_tq_faithful' K.fT K.fq K.t0 m (K.q1.trans (by norm_num)) (ε := 1 / 2 ^ 55) (Y := (2 : ℝ) ^ X x a) (by
      have := K.hV
      rw [abs_sub_comm] at this
      rw [show val T * val (fsq0 rr tl Tt) + val T = val T * (1 + val (fsq0 rr tl Tt)) by ring,
        mul_comm (1 / 2 ^ 55 : ℝ)]
      exact this) le_rfl
    exact .inl ⟨f.1, f.2.trans (le_mul_of_one_le_left ((abs_nonneg _).trans f.2)
      (one_le_zpow₀ (by norm_num) hp))⟩
  · rw [hz] at h ⊢
    unfold farV0 at h ⊢
    rcases far_use ft hX with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, t0⟩
    · rw [e]; exact high_close p k
    · rw [e]; exact low_close hp k
    · rw [e] at h ⊢
      unfold dnV at h ⊢
      split_ifs at h ⊢ with h1 h2
      · have w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
          have := of_decodes (w := 0) (q := 0) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; norm_num⟩
        have t1 := (lt_iff ft w0.1).1 (of_decide_eq_true h1)
        rw [w0.2] at t1
        obtain ⟨fl, l1⟩ := fs_lt (by decide) (by decide) (of_decide_eq_true h2)
        rw [show wordAbs wTl.toNat = 1 / 64 by
          change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num] at l1
        obtain ⟨x1, K⟩ := hD t0 t1.le fl l1
        exact .inl (dnRun_spec hp K (by linarith only [(abs_le.1 x1).1, t0]) (by linarith only [(abs_le.1 x1).2, t1]))
      · exact (word1 h).elim
      · exact (word1 h).elim

theorem enc_spec (hR : R.OK X) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {x : Binary64}
    {a : α.denote}
    (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((R.enc E).evalP P0 (.cons a (.cons x .nil))).2.2.1 = 0#64) :
    let z := (R.enc E).evalP P0 (.cons a (.cons x .nil))
    EnclX z.1 z.2.1 ((2 : ℝ) ^ X x a) := by
  rcases use hR hE hE' hg (A := wTh) (B := wTlIn)
    (Q := fsq) (last := fun T q tl re => ((inLast T q tl re).1, (inLast T q tl re).2.1, (inLast T q tl re).2.2, ()))
    (far := fun _ _ => farIn)
    (z := (R.enc E).evalP P0 (.cons a (.cons x .nil))) (by decide) (by decide)
    (by decide) (by decide) (A' := 896)
    (B' := 15 / 1024) (by change wordAbs 0x408c000000000000 = 896; unfold wordAbs; norm_num)
    (by change wordAbs 0x3f8e000000000000 = 15 / 1024; unfold wordAbs; norm_num) (by norm_num) (by norm_num)
    (fkIR_eval (fsExp E) _ _ fsqIR inLastIR _ fsq _ _ fsqIR_eval
      (fun q T j b e2 re rr v tl ρ => by
        simp only [inLastIR, widthIR, Exp.evalP, Env.get, Mathri.Pow.ofBits_abs]; rfl)
      (fun _ _ _ _ => rfl) _ _ _ _ _) with ⟨rr, tl, Tt, T, re, hz, ft, t1, xb, K, -⟩ | ⟨v, tl, th, hz, ft, hX, hD⟩
  swap
  · rw [hz] at h ⊢
    unfold farIn at h ⊢
    rcases far_use ft hX with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, t0⟩
    · rw [e]; exact high_in k
    · rw [e]; exact low_in k
    · rw [e] at h; exact (word1 h).elim
  rw [hz] at h ⊢
  simp only [inLast] at h ⊢
  have tl0 := abs_nonneg (val tl)
  have m := K.mid (by linarith only [t1]) (by linarith only [xb])
  obtain ⟨fe, e2, e3⟩ := fseIn_spec ft t1
  obtain ⟨fw, i, i1, w1, w2⟩ := nbrWE_spec (s := re) K.fT fe m.1 m.2 (le_trans (by positivity) e2) e3
  refine nbr_tqw (κ := 15 / 10000) (ε := 78 / 10 / 2 ^ 53 * |val tl| + 149 / 100 / 2 ^ 62 + 1 / 2 ^ 88)
    K.fT K.fq fw ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans m.1) m.2 (by norm_num) K.q1 i1 w1 ?_ ?_ h
  · have := K.hV
    rw [abs_sub_comm] at this
    rw [show val T * val (fsq rr tl Tt) + val T = val T * (1 + val (fsq rr tl Tt)) by ring,
      mul_comm _ (val T)]
    exact this
  · have := mul_lt_mul_of_pos_right (by linarith only [e2, tl0, t1] :
      78 / 10 / 2 ^ 53 * |val tl| + 149 / 100 / 2 ^ 62 + 1 / 2 ^ 88 +
        (15 / 10000 / 2 ^ 53 + 1 / 2 ^ 100) < val (fseIn tl) - 1 / 2 ^ 100) K.t0
    linarith only [this, w2]

end Red

end Mathri.Pow.F64.Fs
